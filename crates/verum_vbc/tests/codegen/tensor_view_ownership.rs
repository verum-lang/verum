//! TensorView<T> owns a DynTensor<T>, which in turn owns its TensorHandle.
use crate::{
    Instruction, Reg, VbcModule,
    types::{TypeId, TypeParamId, TypeRef},
};

fn tensor_type(module: &VbcModule, name: &str) -> TypeId {
    let full = format!("core.math.tensor.{name}");
    let mut matches = module.types.iter().filter(|ty| {
        ty.origin_module.and_then(|id| module.get_string(id)) == Some("core.math.tensor")
            && module
                .get_string(ty.name)
                .is_some_and(|n| n == name || n == full)
    });
    let id = matches.next().expect(name).id;
    assert!(matches.next().is_none(), "ambiguous descriptor for {full}");
    id
}

fn body<'a>(module: &'a VbcModule, method: &str) -> &'a [Instruction] {
    let name = format!("core.math.tensor.{method}");
    let id = module.find_function_by_name(&name).expect(&name);
    module
        .get_function(id)
        .unwrap()
        .instructions
        .as_deref()
        .expect(&name)
}

// Follow the actual register from the typed copy into the target's first
// field. A list copy, a namesake owner or a raw borrowed store cannot pass.
fn owns_base(code: &[Instruction], owner: TypeId, base: &TypeRef, source: Reg) -> bool {
    use Instruction::*;
    code.windows(2).enumerate().any(|(i, pair)| {
        let [
            CloneTyped { dst, src, type_ref },
            SetF {
                obj,
                field_idx: 0,
                value,
            },
        ] = pair
        else {
            return false;
        };
        src == &source
            && dst == value
            && type_ref == base
            && code[..i].iter().rev().find_map(|op| match op {
                New { dst, type_id, .. } if dst == obj => Some(*type_id),
                _ => None,
            }) == Some(owner.0)
    })
}

pub(super) fn check(module: &VbcModule) {
    use Instruction::*;
    let handle = TypeRef::Concrete(tensor_type(module, "TensorHandle"));
    let tensor = tensor_type(module, "DynTensor");
    let view = tensor_type(module, "TensorView");
    let element = TypeRef::Generic(TypeParamId(0));
    let base = TypeRef::Instantiated {
        base: tensor,
        args: vec![element.clone()],
    };
    let checked = module
        .find_function_by_name("core.math.tensor.DynTensor.from_checked_handle")
        .expect("checked tensor constructor");
    assert!(
        owns_base(
            body(module, "DynTensor.from_checked_handle"),
            tensor,
            &handle,
            Reg(0)
        ),
        "DynTensor must own the checked storage handle"
    );

    // as_strided receives a borrowed, erased handle. Its checked result
    // becomes the view base, including the typed copy branch for generic T.
    let code = body(module, "TensorView.as_strided");
    let source = code
        .windows(5)
        .find_map(|ops| match ops {
            [
                Deref {
                    dst: raw,
                    ref_reg: Reg(0),
                },
                CloneTyped { src, dst, type_ref },
                Mov {
                    src: owned,
                    dst: arg,
                },
                CallG {
                    dst: result,
                    func_id,
                    type_args,
                    args,
                },
                Mov {
                    src: from,
                    dst: local,
                },
            ] if src == raw
                && type_ref == &handle
                && owned == dst
                && *func_id == checked.0
                && type_args.as_slice() == std::slice::from_ref(&element)
                && args.count == 1
                && args.start == *arg
                && from == result =>
            {
                Some(*local)
            }
            _ => None,
        })
        .expect("as_strided must pass an owned handle to the checked constructor for T");
    assert!(
        owns_base(code, view, &base, source),
        "as_strided must own the checked tensor"
    );
    for name in ["TensorView.transpose", "TensorView.permute"] {
        let code = body(module, name);
        assert!(
            code.windows(4).any(|ops| matches!(ops,
                [New { .. }, GetF { obj: Reg(0), field_idx: 0, dst }, ..]
                if owns_base(ops, view, &base, *dst)
            )),
            "{name} must retain the source view's typed base"
        );
    }
}

#[test]
fn borrowed_or_mistyped_values_cannot_satisfy_an_owned_store() {
    use Instruction::*;
    let base = TypeRef::Concrete(TypeId(31));
    let mut ops = [
        New {
            dst: Reg(1),
            type_id: 45,
            field_count: 1,
        },
        CloneTyped {
            dst: Reg(2),
            src: Reg(0),
            type_ref: base.clone(),
        },
        SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(2),
        },
    ];
    let check = |ops: &[Instruction]| owns_base(ops, TypeId(45), &base, Reg(0));
    assert!(check(&ops));
    assert!(!owns_base(&ops, TypeId(46), &base, Reg(0)));
    assert!(!owns_base(
        &ops,
        TypeId(45),
        &TypeRef::Concrete(TypeId(32)),
        Reg(0)
    ));
    assert!(!owns_base(&ops, TypeId(45), &base, Reg(3)));
    ops[1] = Mov {
        dst: Reg(2),
        src: Reg(0),
    };
    assert!(!check(&ops));
}
