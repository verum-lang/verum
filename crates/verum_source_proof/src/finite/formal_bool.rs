//! Opt-in, single-declaration receiver for one unconditional Bool equation.
//! Supply receiver-approved source bytes and a declaration in a bounded host.
//! No source rewriting, attribute erasure, machine arithmetic or codegen claims.
use super::{
    ImplementationBinding, Surface, diagnostic::Counterexample, elaborate_for, unsupported,
};
use crate::{
    SourceBinding, SourceRequest,
    guard_intent::{self, Primitive},
    scoped::Error,
};
use verum_ast::{BinOp, Expr, ExprKind, UnOp, decl::FunctionDecl, literal::LiteralKind};
use verum_common::{List, Maybe, span::FileId};
use verum_lexer::{Lexer, TokenKind};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    limits::ReplayLimits,
    projection::replay_supervised_at,
    proof_checker::Term,
};

pub const PROFILE: &str = "verum-source-formal-bool/1";

fn limit() -> Error {
    Error::Inconclusive {
        code: "formal_bool_limit",
        message: "Formal Bool source exceeds the admission budget".into(),
    }
}

fn surface(error: guard_intent::Error) -> Error {
    match error {
        guard_intent::Error::Limit => limit(),
        _ => unsupported("expected an exact @verify(formal) Boolean function"),
    }
}

// Both sides use the ordinary finite elaborator's typed equality. Only a
// single top-level equality is admitted, so it cannot repeatedly copy a
// nested RHS. Parentheses count towards depth even around result.
pub(super) fn validate(source: &str, decl: &FunctionDecl) -> Result<(), Error> {
    let (params, result) = guard_intent::signature(source, decl).map_err(surface)?;
    // Count the actual markers, including attributes that can disappear
    // during parsing of a block. A marker in a comment is not a token.
    let [marker] = decl.attributes.as_slice() else {
        return Err(unsupported("one verification attribute required"));
    };
    for token in Lexer::new(source, decl.span.file_id) {
        let token = token.map_err(|_| unsupported("unexpected token in Bool source"))?;
        // The general attribute parser permits a trailing comma and
        // erases it from the argument list. This profile requires one
        // strategy in the verify_strategy_list grammar.
        if matches!(token.kind, TokenKind::Comma)
            && (marker.span.start..marker.span.end).contains(&token.span.start)
        {
            return Err(unsupported("unexpected separator in the verification marker"));
        }
        if matches!(token.kind, TokenKind::At) && token.span.start != marker.span.start {
            return Err(unsupported(
                "extra attribute outside the verification marker",
            ));
        }
    }
    if result != Primitive::Bool
        || params.iter().any(|(_, ty)| *ty != Primitive::Bool)
        || !decl.requires.is_empty()
    {
        return Err(unsupported(
            "all inputs and output must be Bool without preconditions",
        ));
    }
    let [post] = decl.ensures.as_slice() else {
        return Err(unsupported("one explicit Boolean equation required"));
    };
    let body = guard_intent::body_expression(decl).map_err(surface)?;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Role {
        Equation,
        Operand,
        Logic,
    }
    let mut pending: List<(&Expr, Role, usize)> = List::from_single((post, Role::Equation, 0));
    pending.push((body, Role::Logic, 0));
    let mut seen = false;
    let mut left = 512usize;
    while let Some((expr, role, depth)) = pending.pop() {
        if depth >= 32 {
            return Err(limit());
        }
        left = left.checked_sub(1).ok_or_else(limit)?;
        match (&expr.kind, role) {
            (ExprKind::Paren(inner), _) => pending.push((inner, role, depth + 1)),
            (
                ExprKind::Binary {
                    op: BinOp::Eq,
                    left,
                    right,
                },
                Role::Equation,
            ) => {
                pending.push((right, Role::Operand, depth + 1));
                pending.push((left, Role::Operand, depth + 1));
            }
            (_, Role::Equation) => return Err(unsupported("expected a strict Boolean equality")),
            (ExprKind::Path(path), _) => {
                let ident = path
                    .as_ident()
                    .ok_or_else(|| unsupported("unqualified names required"))?;
                if ident.as_str() == "result" {
                    if seen || role != Role::Operand {
                        return Err(unsupported("result must be exactly one equality operand"));
                    }
                    seen = true;
                }
            }
            (ExprKind::Literal(value), _) if matches!(value.kind, LiteralKind::Bool(_)) => {}
            (
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr,
                },
                _,
            ) => pending.push((expr, Role::Logic, depth + 1)),
            (
                ExprKind::Binary {
                    op: BinOp::And | BinOp::Or,
                    left,
                    right,
                },
                _,
            ) => {
                pending.push((right, Role::Logic, depth + 1));
                pending.push((left, Role::Logic, depth + 1));
            }
            _ => {
                return Err(unsupported(
                    "only Boolean variables, literals, !, && and || supported",
                ));
            }
        }
    }
    if !seen {
        return Err(unsupported("missing result operand"));
    }
    Ok(())
}

/// A rejected induction candidate alone says nothing about the existence
/// of a counterexample. Only the independent false-instance judgment does.
pub struct Review {
    pub source: SourceBinding,
    pub implementation: ImplementationBinding,
    pub candidate: Judgment,
    pub native: admission::Report,
    pub counterexample: Maybe<Counterexample>,
}

fn parse(request: &SourceRequest) -> Result<verum_ast::Module, Error> {
    if request.profile != PROFILE {
        return Err(unsupported("explicit formal Bool profile required"));
    }
    if request.source.len() > admission::MAX_BYTES {
        return Err(limit());
    }
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(&request.source, FileId::new(0))
        .map_err(|errors| {
            if errors.iter().any(|e| e.kind.is_resource_limit()) {
                limit()
            } else {
                Error::Rejected("source parse error".into())
            }
        })?;
    if module.items.len() != 1 {
        return Err(unsupported("one standalone function required"));
    }
    Ok(module)
}

/// Produces and checks a candidate locally. For evidence supplied by another
/// party, establish the receiver's source and exact root with [Approved] first.
pub fn check(request: &SourceRequest) -> Result<Review, Error> {
    let module = parse(request)?;
    let artifact = elaborate_for(
        &request.source,
        &module,
        &request.declaration,
        Surface::FormalBool,
    )?;
    let [obligation] = artifact.candidates.as_slice() else {
        return Err(unsupported("one closed obligation required"));
    };
    let candidate = Judgment {
        profile: admission::PROFILE.into(),
        statement: artifact.certificate.claimed_type.clone(),
        certificate: artifact.certificate,
    };
    let bytes = serde_json::to_vec(&candidate).map_err(|_| limit())?;
    let native = admission::replay(&bytes);
    let counterexample = if native.is_consistent() && native.outcome == ReplayOutcome::Rejected {
        Counterexample::prove(&obligation.binding, &candidate.statement)
    } else {
        None
    };
    Ok(Review {
        source: artifact.source,
        implementation: artifact.implementation,
        candidate,
        native,
        counterexample,
    })
}

/// Failure to bind the requested source to the receiver's target. No
/// preparation error establishes a counterexample to the contract.
#[derive(Debug, PartialEq, Eq)]
pub enum BindingError {
    Source,
    Declaration,
    Statement,
    Assignment,
    Elaboration(Error),
}

/// Immutable receiver-owned binding. Only the kernel judgment travels
/// through the native worker. It does not authenticate the source or sender.
pub struct Approved {
    source: SourceBinding,
    arity: usize,
    statement: Term,
}

impl Approved {
    /// Pin all three inputs independently before reading any evidence.
    /// Reconstruct the root without producing a proof or reading a Review.
    /// Run source parsing and elaboration in a separately bounded host.
    pub fn prepare(
        request: &SourceRequest,
        source_sha256: &str,
        declaration: &str,
        expected: &Term,
    ) -> Result<Self, BindingError> {
        if request.declaration != declaration {
            return Err(BindingError::Declaration);
        }
        if request.source.len() > admission::MAX_BYTES {
            return Err(BindingError::Elaboration(limit()));
        }
        if crate::sha256(request.source.as_bytes()) != source_sha256 {
            return Err(BindingError::Source);
        }
        let module = parse(request).map_err(BindingError::Elaboration)?;
        let mut root = None;
        let (source, _, _) = super::collect(
            &request.source,
            &module,
            declaration,
            Surface::FormalBool,
            &mut |domains, predicate, binding| {
                if root.is_some() || binding.kind != super::ObligationKind::FunctionContract {
                    return Err(unsupported("one closed function contract required"));
                }
                if domains.len() > super::proof::MAX_PARAMETERS
                    || super::input_cases(domains)? > super::proof::MAX_LEAVES
                {
                    return Err(limit());
                }
                root = Some((
                    domains.len(),
                    Term::Let {
                        value: Box::new(super::abstract_over(domains, predicate)),
                        body: Box::new(super::proof::goal(domains, &[], &super::boolean(), 0)),
                    },
                ));
                Ok(())
            },
        )
        .map_err(BindingError::Elaboration)?;
        let (arity, statement) = root
            .filter(|(_, root)| root == expected)
            .ok_or(BindingError::Statement)?;
        Ok(Self {
            source,
            arity,
            statement,
        })
    }

    pub fn source(&self) -> &SourceBinding {
        &self.source
    }

    pub fn statement(&self) -> &Term {
        &self.statement
    }

    /// Bind a concrete negative claim before receiving any evidence. Arguments
    /// are the complete positional Bool tuple in declaration order. This
    /// neither searches for a witness nor assumes that the contract fails.
    pub fn false_at<'a>(&'a self, arguments: &'a [bool]) -> Result<FalseAt<'a>, BindingError> {
        if arguments.len() != self.arity {
            return Err(BindingError::Assignment);
        }
        let Term::Let { value, .. } = &self.statement else {
            return Err(BindingError::Statement);
        };
        let statement = super::diagnostic::false_statement(
            value.as_ref().clone(),
            arguments.iter().copied().map(super::truth),
        );
        Ok(FalseAt {
            contract: self,
            arguments,
            statement,
        })
    }

    /// The receiver selects and authenticates the worker and policy.
    /// A matching root still requires a successful independent replay.
    pub fn replay_supervised(
        &self,
        worker: &std::path::Path,
        evidence: &[u8],
        limits: ReplayLimits,
    ) -> admission::Report {
        replay_supervised_at(&self.statement, worker, evidence, limits)
    }
}

/// Immutable negative claim attached to the approved universal goal.
/// Only successful replay of this exact instance proves a violation.
pub struct FalseAt<'a> {
    contract: &'a Approved,
    arguments: &'a [bool],
    statement: Term,
}

impl FalseAt<'_> {
    pub fn contract(&self) -> &Approved {
        self.contract
    }

    pub fn arguments(&self) -> &[bool] {
        self.arguments
    }

    pub fn statement(&self) -> &Term {
        &self.statement
    }

    /// Construct a candidate even for a satisfying input. Do not interpret
    /// production or a rejected proof as a verdict on the universal contract.
    pub fn candidate(&self) -> Judgment {
        Judgment {
            profile: admission::PROFILE.into(),
            statement: self.statement.clone(),
            certificate: super::diagnostic::false_candidate(self.statement.clone()),
        }
    }

    /// Replay the supplied bytes under this receiver-selected point. No
    /// producer-side report or assignment is consulted.
    pub fn replay_supervised(
        &self,
        worker: &std::path::Path,
        evidence: &[u8],
        limits: ReplayLimits,
    ) -> admission::Report {
        replay_supervised_at(&self.statement, worker, evidence, limits)
    }
}
