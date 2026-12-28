//! Fold integer constants in specialized bodies before the native merge.
//! Each replacement keeps its instruction index but may change its wire width.

use super::SpecializationError;
use crate::instruction::{BinaryIntOp, Instruction};
use verum_common::Map;

/// Fold a constant integer binary op.  Returns None for ops we don't fold
/// (division/modulo by zero, or ops with non-trivial semantics we skip:
/// Pow can overflow, unsigned/bitwise/shift are left to LLVM/interp).
fn fold_int_binop(op: BinaryIntOp, a: i64, b: i64) -> Option<i64> {
    Some(match op {
        BinaryIntOp::Add => a.wrapping_add(b),
        BinaryIntOp::Sub => a.wrapping_sub(b),
        BinaryIntOp::Mul => a.wrapping_mul(b),
        BinaryIntOp::Div if b != 0 => a.wrapping_div(b),
        BinaryIntOp::Mod if b != 0 => a.wrapping_rem(b),
        _ => return None,
    })
}

/// Post-specialization bytecode optimizer.
pub struct SpecializationOptimizer {
    /// Whether to enable constant folding.
    pub constant_fold: bool,
    /// Whether to enable dead code elimination.
    pub dead_code_elim: bool,
    /// Whether to enable peephole optimization.
    pub peephole: bool,
    /// Maximum optimization iterations.
    pub max_iterations: usize,
    /// Statistics.
    pub stats: OptimizationStats,
}

/// Optimization statistics.
#[derive(Debug, Clone, Default)]
pub struct OptimizationStats {
    /// Constants folded.
    pub constants_folded: usize,
    /// Instructions eliminated.
    pub instructions_eliminated: usize,
    /// Peephole patterns applied.
    pub peepholes_applied: usize,
    /// Copy propagation applied.
    pub copies_propagated: usize,
    /// Total optimization iterations.
    pub iterations: usize,
}

impl Default for SpecializationOptimizer {
    fn default() -> Self {
        Self {
            constant_fold: true,
            dead_code_elim: true,
            peephole: true,
            max_iterations: 3,
            stats: OptimizationStats::default(),
        }
    }
}

impl SpecializationOptimizer {
    /// Creates a new optimizer with default settings.
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an optimizer with all passes disabled.
    pub fn disabled() -> Self {
        Self {
            constant_fold: false,
            dead_code_elim: false,
            peephole: false,
            max_iterations: 0,
            stats: OptimizationStats::default(),
        }
    }

    /// Validate all destinations, including when transformations are disabled.
    /// A fold can change the byte width of an instruction between a branch and
    /// its target. Work in instruction indices until the final encoding.
    pub fn optimize(&mut self, mut bytecode: Vec<u8>) -> Result<Vec<u8>, SpecializationError> {
        let mut instrs = crate::bytecode::decode_relocatable(&bytecode).map_err(|error| {
            let (offset, message) = match error {
                crate::VbcError::InvalidInstructionEncoding { offset, reason } => (offset, reason),
                other => (0, other.to_string()),
            };
            SpecializationError::InvalidBytecode { offset, message }
        })?;
        if !self.constant_fold || self.max_iterations == 0 {
            return Ok(bytecode);
        }

        // A fold is one-for-one, so the same set of join points is valid
        // throughout. Never import constants from only one predecessor.
        let entries = super::resource_branches::entry_points(&mut instrs);
        let initial = self.stats.constants_folded;
        for iteration in 0..self.max_iterations {
            self.stats.iterations = iteration + 1;
            let before = self.stats.constants_folded;
            self.fold_constants(&mut instrs, &entries);
            if self.stats.constants_folded == before {
                break;
            }
        }

        if self.stats.constants_folded != initial {
            bytecode.clear();
            if !crate::bytecode::RelocationLayout::default().append(&instrs, &mut bytecode) {
                return Err(SpecializationError::InvalidBytecode {
                    offset: 0,
                    message: "unrepresentable control target after constant folding".into(),
                });
            }
        }
        Ok(bytecode)
    }

    fn fold_constants(&mut self, instrs: &mut [Instruction], entries: &[bool]) {
        let mut consts = Map::new();
        for (instr, &entry) in instrs.iter_mut().zip(entries) {
            if entry {
                consts.clear();
            }
            match instr {
                Instruction::LoadI { dst, value } => {
                    consts.insert(dst.0, *value);
                }
                Instruction::LoadSmallI { dst, value } => {
                    consts.insert(dst.0, *value as i64);
                }
                Instruction::BinaryI { op, dst, a, b } => {
                    if let (Some(&va), Some(&vb)) = (consts.get(&a.0), consts.get(&b.0))
                        && let Some(folded) = fold_int_binop(*op, va, vb)
                    {
                        let d = *dst;
                        *instr = Instruction::LoadI {
                            dst: d,
                            value: folded,
                        };
                        consts.insert(d.0, folded);
                        self.stats.constants_folded += 1;
                        continue;
                    }
                    consts.remove(&dst.0);
                }
                _ => {
                    // May write an un-modelled register; drop everything.
                    consts.clear();
                }
            }
        }
    }

    /// Returns the optimization statistics.
    pub fn stats(&self) -> &OptimizationStats {
        &self.stats
    }

    /// Resets the statistics.
    pub fn reset_stats(&mut self) {
        self.stats = OptimizationStats::default();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_optimizer_default() {
        let opt = SpecializationOptimizer::default();
        assert!(opt.constant_fold);
        assert!(opt.dead_code_elim);
        assert!(opt.peephole);
    }

    #[test]
    fn test_optimizer_disabled() {
        let opt = SpecializationOptimizer::disabled();
        assert!(!opt.constant_fold);
        assert!(!opt.dead_code_elim);
        assert!(!opt.peephole);
    }

    #[test]
    fn test_constant_folding() {
        use crate::instruction::{BinaryIntOp, Reg};
        // LoadI r0=5; LoadI r1=7; Mul r2,r0,r1  →  the Mul folds to LoadI r2=35.
        let instrs = vec![
            Instruction::LoadI {
                dst: Reg(0),
                value: 5,
            },
            Instruction::LoadI {
                dst: Reg(1),
                value: 7,
            },
            Instruction::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::RetV,
        ];
        let mut bytecode = Vec::new();
        crate::bytecode::encode_instructions_with_fixup(&instrs, &mut bytecode);

        let mut opt = SpecializationOptimizer::new();
        let out = opt.optimize(bytecode).unwrap();
        let decoded = crate::bytecode::decode_instructions(&out).expect("valid bytecode");

        assert!(
            decoded.iter().any(|i| matches!(
                i,
                Instruction::LoadI { dst, value } if dst.0 == 2 && *value == 35
            )),
            "Mul r2,r0,r1 should fold to LoadI r2=35; got {:?}",
            decoded
        );
        assert!(opt.stats.constants_folded >= 1);
    }

    #[test]
    fn test_jump_survives_size_changing_fold() {
        use crate::instruction::{BinaryIntOp, Reg};
        // A fold BEFORE a jump changes an instruction's byte size; the jump's
        // target instruction must be preserved.  Program:
        //   0: LoadI r0=5
        //   1: LoadI r1=7
        //   2: Mul r2,r0,r1      (folds to LoadI r2=35 — different byte size)
        //   3: Jmp +2            (idx 3+2=5 → land on instr 5 = RetV, skip instr 4)
        //   4: LoadI r3=999      (must remain skipped)
        //   5: RetV
        let instrs = vec![
            Instruction::LoadI {
                dst: Reg(0),
                value: 5,
            },
            Instruction::LoadI {
                dst: Reg(1),
                value: 7,
            },
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::Jmp { offset: 2 },
            Instruction::LoadI {
                dst: Reg(3),
                value: 999,
            },
            Instruction::RetV,
        ];
        let mut bytecode = Vec::new();
        crate::bytecode::encode_instructions_with_fixup(&instrs, &mut bytecode);

        let mut opt = SpecializationOptimizer::new();
        let out = opt.optimize(bytecode).unwrap();
        let decoded = crate::bytecode::decode_instructions(&out).expect("valid bytecode");

        // Re-normalize the output's jump to an instruction index and confirm it
        // still targets the RetV (index of RetV in the decoded stream), not the
        // skipped LoadI r3=999.
        let norm = crate::bytecode::decode_relocatable(&out).expect("valid jump");
        let jmp_idx = norm
            .iter()
            .position(|i| matches!(i, Instruction::Jmp { .. }))
            .expect("a Jmp");
        let target_off = match norm[jmp_idx] {
            Instruction::Jmp { offset } => offset,
            _ => unreachable!(),
        };
        let target_idx = (jmp_idx as i32 + target_off) as usize;
        assert!(
            matches!(decoded.get(target_idx), Some(Instruction::RetV)),
            "jump must still land on RetV after the fold; target_idx={} decoded={:?}",
            target_idx,
            decoded
        );
    }

    #[test]
    fn test_passthrough_when_disabled() {
        use crate::instruction::Reg;
        // A disabled optimizer must round-trip the stream unchanged in meaning.
        let instrs = vec![
            Instruction::LoadI {
                dst: Reg(0),
                value: 42,
            },
            Instruction::RetV,
        ];
        let mut bytecode = Vec::new();
        crate::bytecode::encode_instructions_with_fixup(&instrs, &mut bytecode);

        let mut opt = SpecializationOptimizer::disabled();
        let out = opt.optimize(bytecode.clone()).unwrap();
        // decode→(no fold)→encode must reproduce the same instruction stream.
        let a = crate::bytecode::decode_instructions(&bytecode).unwrap();
        let b = crate::bytecode::decode_instructions(&out).unwrap();
        assert_eq!(a, b);
    }
}
