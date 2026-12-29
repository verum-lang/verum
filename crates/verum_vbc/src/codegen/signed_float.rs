//! Eliminate the scalar conversion frame only after both selected bodies
//! have been relocated. A selector or a bare primitive name is not evidence.
use super::VbcCodegen;
use crate::{
    instruction::{Instruction as I, Opcode, Reg},
    module::{FunctionDescriptor, FunctionId, SourceDefinitionIdentity, VbcModule},
    types::{StringId, TypeId, TypeRef},
    value_use::ValueUsePlan,
};
use verum_common::{List, Maybe};

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const FLOAT: TypeRef = TypeRef::Concrete(TypeId::FLOAT);

#[derive(Clone, Debug)]
pub(super) struct Site {
    pc: usize,
    method: FunctionId,
    definition: SourceDefinitionIdentity,
}

pub(super) struct Sites {
    seal: [u8; 32],
    sites: List<Site>,
}

impl VbcCodegen {
    pub(super) fn record_signed_conversion(&mut self, method: FunctionId) {
        let Some(decl) = self.declared_callable_descriptors.get(&method) else {
            return;
        };
        let Some(definition) = decl.source_definition else {
            return;
        };
        if decl.source_receiver.as_ref() == Some(&INT) && decl.return_type == FLOAT {
            self.ctx.registers.value_uses.conversions.push(Site {
                pc: self.ctx.instructions.len(),
                method,
                definition,
            });
        }
    }
}

impl Sites {
    pub(super) fn seal(body: &[I], sites: List<Site>) -> Maybe<Self> {
        (!sites.is_empty()).then(|| Self {
            seal: ValueUsePlan::body_hash(body),
            sites,
        })
    }
}

impl VbcCodegen {
    /// Mutating a descriptor invalidates the module's name index. Resolve
    /// every selected site on one immutable image before publishing changes.
    pub(super) fn lower_signed_conversions(
        &self,
        module: &mut VbcModule,
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) {
        if self.conversion_sites.is_empty() {
            return;
        }
        let mut changes = List::new();
        for (index, caller) in self.functions.iter().enumerate() {
            let Some(group) = self.conversion_sites.get(&caller.descriptor.id) else {
                continue;
            };
            if ValueUsePlan::body_hash(&caller.instructions) != group.seal {
                continue;
            }
            let Some(body) = module.functions[index].instructions.as_deref() else {
                continue;
            };
            for site in &group.sites {
                let Some(method) = lookup(site.method) else {
                    continue;
                };
                let Some(I::CallM {
                    dst,
                    receiver,
                    method_id,
                    args,
                }) = body.get(site.pc)
                else {
                    continue;
                };
                if args.count == 0 && proven(module, method, site.definition, StringId(*method_id))
                {
                    changes.push((index, site.pc, *dst, *receiver));
                }
            }
        }
        // One instruction for one instruction. Control targets, source
        // positions and ownership receipts still refer to the same slots.
        for (index, pc, dst, src) in changes {
            let body = module.functions[index]
                .instructions
                .as_mut()
                .expect("relocated body");
            body[pc] = I::CvtIF { dst, src };
        }
    }
}

fn unary(f: &FunctionDescriptor, input: &TypeRef, output: &TypeRef) -> bool {
    f.has_source_body
        && f.source_signature.is_some()
        && f.declaration_identity
            .as_ref()
            .is_some_and(|id| id.lexical_parent.is_none())
        && f.source_definition
            .is_some_and(|id| id.version == verum_ast::source_definition::VERSION)
        && f.closure_capture_count.is_none()
        && f.intrinsic_name.is_none()
        && f.func_id_base == 0
        && !f.is_generator
        && f.contexts.is_empty()
        && matches!(&f.params[..], [p] if &p.type_ref == input)
        && &f.return_type == output
        && matches!(f.semantic_params.as_deref(), Some([Some(p)]) if p == input)
        && f.semantic_return.as_ref() == Some(output)
}

fn proven(
    module: &VbcModule,
    method: FunctionId,
    definition: SourceDefinitionIdentity,
    key: StringId,
) -> bool {
    let Some(f) = module.get_function(method) else {
        return false;
    };
    let Some(selector) = module.get_string(key) else {
        return false;
    };
    if f.name != key
        || module.functions_named(selector).count() != 1
        || f.source_definition != Some(definition)
        || definition.implementation_scope.is_none()
        || f.origin_module.and_then(|id| module.get_string(id)) != Some("core.base.primitives")
        || module.source_instance_method(selector, 0) != Some(method)
        || f.parent_type != Some(TypeId::INT)
        || f.source_receiver.as_ref() != Some(&INT)
        || !unary(f, &INT, &FLOAT)
    {
        return false;
    }
    let Some(
        [
            I::Mov {
                dst: arg,
                src: Reg(0),
            },
            I::CallG {
                dst,
                func_id,
                type_args,
                args,
            },
            I::Mov { dst: out, src },
            I::Ret { value },
        ],
    ) = f.instructions.as_deref()
    else {
        return false;
    };
    if args.count != 1
        || args.start != *arg
        || *src != *dst
        || *value != *out
        || type_args.as_slice() != [INT, FLOAT]
        || [arg, dst, out].iter().any(|r| r.0 >= f.register_count)
    {
        return false;
    }
    let Some(helper) = module.get_function(FunctionId(*func_id)) else {
        return false;
    };
    let Some(identity) = &helper.declaration_identity else {
        return false;
    };
    let Some(name) = module.get_string(identity.source_name) else {
        return false;
    };
    let Some(op) = crate::intrinsics::lookup_intrinsic(name) else {
        return false;
    };
    let [input, output] = &helper.type_params[..] else {
        return false;
    };
    let parameter = TypeRef::Generic(input.id);
    if helper.origin_module.and_then(|id| module.get_string(id))
        != Some("core.intrinsics.conversion")
        || helper.parent_type.is_some()
        || helper.source_receiver.is_some()
        || !helper.is_generic
        || input.id == output.id
        || op.intrinsic.name != "int_to_float"
        || !op.is_pure
        || op.primary_opcode != Some(Opcode::CvtIF)
        || !unary(helper, &parameter, &TypeRef::Generic(output.id))
    {
        return false;
    }
    // Both cleanup edges must dispose of the input alone. At this concrete
    // instantiation it is an Int, so neither edge has a destructor to run.
    matches!(helper.instructions.as_deref(), Some([
        I::TryBegin { handler_offset: 6 },
        I::CvtIF { dst, src: Reg(0) },
        I::Mov { dst: out, src },
        I::DropTyped { src: Reg(0), type_ref: normal },
        I::TryEnd,
        I::Ret { value },
        I::DropTyped { src: Reg(0), type_ref: unwind },
        I::RethrowException,
    ]) if dst == src && value == out && normal == &parameter && unwind == &parameter
        && dst.0 != 0 && out.0 != 0 && dst.0 < helper.register_count && out.0 < helper.register_count)
}
