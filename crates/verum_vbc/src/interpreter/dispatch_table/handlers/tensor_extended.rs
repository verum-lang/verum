//! Tensor extended opcode handler for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::{alloc_list_from_values, alloc_tensor_value, tensor_handle_ptr};
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
use super::method_dispatch::{make_none_value, make_some_value};
use super::string_helpers::{alloc_string_value, extract_string};
use crate::instruction::{
    Opcode, TensorBinaryOp, TensorExtSubOpcode, TensorReduceOp, TensorSubOpcode, TensorUnaryOp,
};
use crate::value::Value;

// ============================================================================
// Tensor Extended Handler (0xFC)
// ============================================================================

/// Checked raw-handle extraction for tensor extended kernel handles (T0379).
/// Nil maps to null (preserving existing nil-in -> nil-out behavior);
/// non-pointer values return `InterpreterError::TypeMismatch`.
#[inline]
fn checked_kernel_handle_ptr<T>(
    val: Value,
    expected: &'static str,
    operation: &'static str,
) -> InterpreterResult<*mut T> {
    if val.is_nil() {
        Ok(std::ptr::null_mut())
    } else if val.is_regular_ptr() {
        Ok(val.as_ptr::<T>())
    } else {
        Err(InterpreterError::TypeMismatch {
            expected,
            got: "non-pointer",
            operation,
        })
    }
}

/// Handler for TensorExtended opcode (0xFC).
///
/// This dispatches to tensor operations based on the sub-opcode byte.
/// Uses the tensor.rs module for actual tensor computations.
pub(in super::super) fn handle_tensor_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Historical bare permission instructions have no length prefix. Reading
    // their scope/register as a length can authorize a different resource.
    // They remain decodable for migration, but execution requires the existing
    // escaped carrier emitted by the canonical encoder.
    let sub_op = state
        .operand_bytecode()
        .and_then(|bytes| bytes.get(state.pc() as usize))
        .and_then(|byte| TensorExtSubOpcode::from_byte(*byte));
    if matches!(
        sub_op,
        Some(
            TensorExtSubOpcode::PermissionCheckWire
                | TensorExtSubOpcode::PermissionAssert
                | TensorExtSubOpcode::PermissionStatsRead
                | TensorExtSubOpcode::PermissionStatsClear
        )
    ) {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: "unescaped permission instruction must be re-encoded before execution".into(),
        });
    }
    dispatch_enveloped(state, tensor_extended_body)
}

/// `TensorExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition (T0193).
///
/// The envelope matters more here than anywhere else: one `sub_op` byte is
/// shared by intrinsics with DIFFERENT param counts (`TENSOR_UNOP` vs
/// `TENSOR_SIGMOID`), so the arm's read count genuinely cannot be derived from
/// the sub-op alone. Only the emitter-written length knows how many bytes the
/// instruction occupies.
fn tensor_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    // `0xFF`-marker dispatch: `emit_intrinsic_tensor_ext_extended` emits
    // `TensorExtended { sub_op: 0xFF, operands: [ext_sub_op, dst, ...] }`
    // for entry-point intrinsics (regex_find / regex_replace /
    // regex_captures) and any future intrinsic whose `TensorExtSubOpcode`
    // value would collide with a `TensorSubOpcode` value at the primary-
    // dispatch byte.
    //
    // The marker `0xFF` itself collides with `TensorSubOpcode::BatchNorm
    // = 0xFF`. Without this short-circuit the primary `from_byte` match
    // takes the BatchNorm arm and the dispatcher never reaches the
    // ext-op handler — every regex_find / regex_replace /
    // regex_captures call silently no-op'd, callers then None-
    // destructured wrongly (text/regex audit §D). Pre-fix sweep
    // reported 8/31 unit tests; this short-circuit unblocks the
    // remaining 23 (full regex query API surface).
    //
    // The marker collision is documented at
    // `verum_vbc::instruction::TensorSubOpcode::BatchNorm`. Long-term
    // fix is to reserve a never-used `TensorSubOpcode` byte for the
    // marker; this short-circuit guarantees correct dispatch today.
    let sub_op_byte_effective = if sub_op_byte == 0xFF {
        read_u8(state)?
    } else {
        sub_op_byte
    };
    // After the 0xFF unwrap, route through the EXT-op handler arm
    // directly — the primary `from_byte` would otherwise mis-classify
    // ext-op values that fall inside the TensorSubOpcode range
    // (RegexFind = 0x0A overlaps Nop = 0x0A; RegexReplace = 0x0B
    // overlaps CvtIF; etc.).
    let sub_op = if sub_op_byte == 0xFF {
        None
    } else {
        TensorSubOpcode::from_byte(sub_op_byte_effective)
    };
    let sub_op_byte = sub_op_byte_effective;

    use super::super::super::kernel::tokenizer::{
        TokenizerHandle, dispatch_tokenizer_decode, dispatch_tokenizer_encode,
        dispatch_tokenizer_load_bpe, dispatch_tokenizer_load_pretrained,
        dispatch_tokenizer_load_spm, dispatch_tokenizer_spm_decode, dispatch_tokenizer_spm_encode,
    };
    use super::super::super::kernel::{
        ActorMeshHandle, ParameterHandle, ProcessGroupHandle, RdmaRefHandle, ReduceOp,
        dispatch_actor_new_id, dispatch_all_gather, dispatch_all_reduce, dispatch_arange_usize,
        dispatch_barrier, dispatch_bincount, dispatch_broadcast, dispatch_bucket_gradients,
        dispatch_cholesky, dispatch_collective_gather, dispatch_collective_scatter,
        dispatch_complex_mul, dispatch_complex_pow, dispatch_cond, dispatch_contract,
        dispatch_cross, dispatch_diag, dispatch_dist_get_rank, dispatch_dist_new_group,
        dispatch_dist_world_group, dispatch_eig, dispatch_eig_symmetric, dispatch_einsum,
        dispatch_expm, dispatch_flip, dispatch_format_value, dispatch_from_array,
        dispatch_function_schema_to_json, dispatch_gather, dispatch_gather_nd,
        dispatch_generate_request_id, dispatch_get_grad, dispatch_inverse, dispatch_irfft,
        dispatch_json_schema_to_json, dispatch_kron, dispatch_logm, dispatch_lstsq, dispatch_lu,
        dispatch_matrix_power, dispatch_mesh_select, dispatch_nanmean,
        dispatch_nansum, dispatch_norm, dispatch_p2p_recv, dispatch_p2p_send,
        dispatch_paged_attention, dispatch_parse_function_calls, dispatch_parse_tool_call,
        dispatch_pmap_all_gather, dispatch_pmap_pmax, dispatch_pmap_pmean, dispatch_pmap_psum,
        dispatch_pmap_transform, dispatch_qr, dispatch_random_float_01,
        dispatch_rank, dispatch_rdma_check_valid, dispatch_rdma_create_ref, dispatch_rdma_fetch,
        dispatch_rdma_write, dispatch_reduce_scatter, dispatch_regex_captures, dispatch_regex_find,
        dispatch_regex_find_all, dispatch_regex_is_match, dispatch_regex_replace,
        dispatch_regex_replace_all, dispatch_regex_split, dispatch_repeat, dispatch_rfft,
        dispatch_roll, dispatch_sample_temperature, dispatch_sample_top_p, dispatch_schur,
        dispatch_set_grad, dispatch_solve, dispatch_ssm_scan, dispatch_sum_all, dispatch_svd,
        dispatch_tanh, dispatch_tensor_from_slice_usize, dispatch_tensor_norm, dispatch_tril,
        dispatch_trisolve, dispatch_triu, dispatch_uniform, dispatch_vmap_transform,
    };
    use super::super::super::tensor::DType;
    use super::super::super::tensor::{
        PoolOp, TensorHandle, tensor_argmin, tensor_batch_matmul, tensor_batch_norm,
        tensor_clone, tensor_conv2d, tensor_layer_norm, tensor_permute, tensor_pool2d,
        tensor_softmax, tensor_topk,
    };

    match sub_op {
        Some(TensorSubOpcode::Pool) => {
            let op_byte = read_u8(state)?;
            let dst = read_reg(state)?;
            let input_reg = read_reg(state)?;
            let kernel_len = read_varint(state)? as usize;
            let mut kernel_size = Vec::with_capacity(kernel_len);
            for _ in 0..kernel_len {
                kernel_size.push(read_u8(state)? as usize);
            }
            let stride_len = read_varint(state)? as usize;
            let mut stride = Vec::with_capacity(stride_len);
            for _ in 0..stride_len {
                stride.push(read_u8(state)? as usize);
            }
            let padding_len = read_varint(state)? as usize;
            let mut padding = Vec::with_capacity(padding_len);
            for _ in 0..padding_len {
                padding.push(read_u8(state)? as usize);
            }

            let op = match op_byte {
                0x00 => PoolOp::Max,
                0x01 => PoolOp::Avg,
                0x02 => PoolOp::Sum,
                _ => PoolOp::Max,
            };

            let input_val = state.get_reg(input_reg);
            let input_ptr = tensor_handle_ptr(input_val);

            if !input_ptr.is_null() {
                let input_handle = unsafe { &*input_ptr };
                let kh = kernel_size.first().copied().unwrap_or(2);
                let kw = kernel_size.get(1).copied().unwrap_or(kh);
                let sh = stride.first().copied().unwrap_or(1);
                let sw = stride.get(1).copied().unwrap_or(sh);
                let ph = padding.first().copied().unwrap_or(0);
                let pw = padding.get(1).copied().unwrap_or(ph);

                if let Some(result) = tensor_pool2d(input_handle, op, (kh, kw), (sh, sw), (ph, pw))
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Register-based tensor operations (from intrinsic calls)
        // All arguments come from registers, values extracted at runtime.
        // ================================================================
        Some(TensorSubOpcode::NewFromArgs) => {
            // tensor_new(shape, dtype) — create zero-filled tensor
            let dst = read_reg(state)?;
            let shape_reg = read_reg(state)?;
            let dtype_reg = read_reg(state)?;

            let shape = extract_shape_from_register(state, shape_reg)?;
            let dtype_val = state.get_reg(dtype_reg).as_i64() as u8;
            let dtype = DType::from_type_id(dtype_val);

            if let Some(tensor) = TensorHandle::zeros(&shape, dtype) {
                let carrier = alloc_tensor_value(state, tensor)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::FillFromArgs) => {
            // tensor_fill(shape, value, dtype)
            let dst = read_reg(state)?;
            let shape_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let dtype_reg = read_reg(state)?;

            let shape = extract_shape_from_register(state, shape_reg)?;
            let fill_raw = state.get_reg(value_reg);
            let fill_val = super::bytecode_io::tensor_numeric_value(fill_raw)
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "tensor fill requires a scalar value".into(),
                })?;
            let dtype = scalar_dtype(state.get_reg(dtype_reg))?;
            let tensor = TensorHandle::full(&shape, dtype, fill_val).ok_or_else(|| {
                InterpreterError::InvalidOperand { message: "filled tensor shape or allocation is unsupported".into() }
            })?;
            let carrier = alloc_tensor_value(state, tensor)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::FromSliceArgs) => {
            // tensor_from_slice(data, shape, dtype) — create tensor from data list
            let dst = read_reg(state)?;
            let data_reg = read_reg(state)?;
            let shape_reg = read_reg(state)?;
            let dtype_reg = read_reg(state)?;

            let shape = extract_shape_from_register(state, shape_reg)?;
            let dtype = scalar_dtype(state.get_reg(dtype_reg))?;
            let data = extract_f64_list_from_register(state, data_reg)?;
            let tensor = super::super::super::tensor::tensor_from_slice(&data, &shape, dtype)
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "tensor data length must match a supported shape and element type".into(),
                })?;
            let carrier = alloc_tensor_value(state, tensor)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::BinopFromArgs) => {
            // tensor_binop(a, b, op)
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let op = TensorBinaryOp::from_byte(read_tensor_code(state, TensorBinaryOp::Max as u8)?);
            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a = unsafe { &*a_ptr };
                let b = unsafe { &*b_ptr };
                if let Some(result) = super::super::super::tensor::tensor_binop(a, b, op) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::UnopFromArgs) => {
            // tensor_unop(tensor, op)
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let op = TensorUnaryOp::from_byte(read_tensor_code(state, TensorUnaryOp::Erfc as u8)?);
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_unop(src, op) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::MatmulFromArgs) => {
            // tensor_matmul(a, b)
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a = unsafe { &*a_ptr };
                let b = unsafe { &*b_ptr };
                if let Some(result) = super::super::super::tensor::tensor_matmul(a, b) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ReduceFromArgs) => {
            // Moded registry wire (T0193): [dst][mode][...]
            //   mode 0 → tensor_reduce(t, op, axis)   (axis<0 = all)
            //   mode 1 → tensor_reduce_all(t, op)     (no axis reg)
            //   mode 2 → tensor_reduce_keepdim(t, op, axis) — the
            //            reduced dimension is re-inserted as size 1.
            let dst = read_reg(state)?;
            let mode = read_u8(state)?;
            if mode > 2 {
                return Err(InterpreterError::InvalidOperand { message: "unknown tensor reduction mode".into() });
            }
            let src_reg = read_reg(state)?;
            let op = TensorReduceOp::from_byte(read_tensor_code(state, TensorReduceOp::Any as u8)?);
            let axis = if mode == 1 {
                None
            } else {
                let reg = read_reg(state)?;
                let axis = state.get_reg(reg).try_as_i64().ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "tensor reduction axis must be an integer".into(),
                })?;
                usize::try_from(axis).ok()
            };
            let source = super::cbgr_helpers::read_live_reference(state, state.get_reg(src_reg))?;
            let owner = state.heap.tensor_owner(source)?;
            // SAFETY: the retained kernel owner contains an initialized TensorHandle.
            let src = unsafe { &*owner.data_ptr().cast::<crate::interpreter::tensor::TensorHandle>() };
            let reduced = crate::interpreter::tensor::tensor_reduce(src, axis, op)
                .ok_or_else(|| InterpreterError::InvalidOperand { message: "cannot reduce this tensor axis or element type".into() })?;
            let result = if let (2, Some(axis)) = (mode, axis) {
                crate::interpreter::tensor::tensor_unsqueeze(&reduced, axis as i32)
                    .ok_or_else(|| InterpreterError::InvalidOperand { message: "cannot retain reduced dimension".into() })?
            } else { reduced };
            let carrier = alloc_tensor_value(state, result)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ReshapeFromArgs) => {
            // tensor_reshape(tensor, shape)
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let shape_reg = read_reg(state)?;

            let new_shape = extract_shape_from_register(state, shape_reg)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_reshape(src, &new_shape) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TransposeFromArgs) => {
            // tensor_transpose(tensor)
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_transpose(src) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SliceFromArgs) => {
            // tensor_slice(tensor, ranges) — ranges is a list of [start, end] pairs
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let ranges_reg = read_reg(state)?;

            let bounds = extract_indices_from_register(state, ranges_reg)?;
            if bounds.len() % 2 != 0 {
                return Err(InterpreterError::InvalidOperand { message: "tensor slice requires start and end for each axis".into() });
            }
            let ranges = verum_common::List::from_iter(bounds.chunks_exact(2).map(|pair| (pair[0], pair[1])));
            let source = super::cbgr_helpers::read_live_reference(state, state.get_reg(src_reg))?;
            let owner = state.heap.tensor_owner(source)?;
            // SAFETY: the live owner carries this initialized tensor throughout the slice operation.
            let source = unsafe { &*owner.data_ptr().cast::<TensorHandle>() };
            let result = super::super::super::tensor::tensor_slice(source, &ranges)
                .ok_or_else(|| InterpreterError::InvalidOperand { message: "tensor slice is outside its axes".into() })?;
            let carrier = alloc_tensor_value(state, result)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(operation @ (TensorSubOpcode::Complex128FromComponents | TensorSubOpcode::Complex128Components)) => {
            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            let carrier = super::cbgr_helpers::read_live_reference(state, state.get_reg(src))?;
            let owner = state.heap.tensor_owner(carrier)?;
            // SAFETY: the live tensor owner retains its initialized header throughout the copy.
            let input = unsafe { &*owner.data_ptr().cast::<TensorHandle>() };
            let pack = operation == TensorSubOpcode::Complex128FromComponents;
            let output = super::super::super::tensor::tensor_complex128_components(input, pack)
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "invalid dtype, shape or storage for complex128 tensor components".into(),
                })?;
            let result = alloc_tensor_value(state, output)?;
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::StorageGeometry) => {
            use crate::instruction::TensorGeometryField;
            let dst = read_reg(state)?;
            let field = TensorGeometryField::from_byte(read_u8(state)?).ok_or_else(|| InterpreterError::InvalidOperand {
                message: "unknown tensor geometry field".into(),
            })?;
            let src = read_reg(state)?;
            let axis = if field.needs_axis() {
                let reg = read_reg(state)?;
                Some(state.get_reg(reg).try_as_i64().and_then(|axis| usize::try_from(axis).ok())
                    .ok_or_else(|| InterpreterError::InvalidOperand { message: "tensor geometry requires a nonnegative axis".into() })?)
            } else { None };
            let source = super::cbgr_helpers::read_live_reference(state, state.get_reg(src))?;
            let owner = state.heap.tensor_owner(source)?;
            // SAFETY: the live owner carries an initialized tensor. No allocations occur while reading its header.
            let handle = unsafe { &*owner.data_ptr().cast::<crate::interpreter::tensor::TensorHandle>() };
            let rank = usize::from(handle.ndim);
            let value = match (field, axis) {
                (TensorGeometryField::Rank, None) => rank as i64,
                (TensorGeometryField::Dtype, None) => handle.dtype as i64,
                (TensorGeometryField::Extent, Some(i)) if i < rank => handle.shape[i] as i64,
                (TensorGeometryField::Stride, Some(i)) if i < rank => handle.strides[i] as i64,
                _ => return Err(InterpreterError::InvalidOperand { message: "tensor geometry axis out of bounds".into() }),
            };
            state.set_reg(dst, Value::from_i64(value));
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::IndexValue) => {
            let dst = read_reg(state)?;
            let source = read_reg(state)?;
            let position = read_reg(state)?;
            let index = state.get_reg(position).try_as_i64()
                .and_then(|n| usize::try_from(n).ok());
            let carrier = state.get_reg(source);
            let tensor = if carrier.is_regular_ptr() && state.heap.contains(carrier.as_ptr()) {
                // SAFETY: the interpreter owns this live allocation. Its TENSOR header
                // is checked before the payload is interpreted as a TensorHandle.
                unsafe { tensor_handle_ptr(carrier).as_ref() }
            } else {
                None
            };
            let value = tensor.zip(index).and_then(|(tensor, index)| tensor.index_value(index))
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "expected a valid nonnegative entry in a rank-one index tensor".into(),
                })?;
            state.set_reg(dst, Value::from_i64(value as i64));
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::GetElementFromArgs) => {
            // tensor_get_element(tensor, index) — get element at flat index
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let index_reg = read_reg(state)?;

            let index = state.get_reg(index_reg).as_i64() as usize;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(val) = src.get_element_f64(index) {
                    state.set_reg(dst, Value::from_f64(val));
                } else {
                    state.set_reg(dst, Value::from_f64(0.0));
                }
            } else {
                state.set_reg(dst, Value::from_f64(0.0));
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SetElementFromArgs) => {
            // tensor_set_element(tensor, index, value) — set element at flat index, returns new tensor
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let index_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;

            let index = state.get_reg(index_reg).as_i64() as usize;
            let value_raw = state.get_reg(value_reg);
            let value = super::bytecode_io::tensor_numeric_value(value_raw)
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "tensor element write requires a scalar value".into(),
                })?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(mut result) = super::super::super::tensor::tensor_clone(src) {
                    // Dtype-converting write (T0176/T0193).
                    result.set_element_f64(index, value);
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Argmin) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_u8(state)? as i8;
            let _keepdim = read_u8(state)? != 0;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis as i32) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((idx, _val)) = tensor_argmin(src_handle, axis_opt) {
                    state.set_reg(dst, Value::from_i64(idx as i64));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Solve) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_solve(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Gather) => {
            // Registry wire (T0193): tensor_gather(t, dim, indices)
            // — .vr argument order; dim arrives in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_operand_i64(state)? as i8;
            let index_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let index_val = state.get_reg(index_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let index_ptr = tensor_handle_ptr(index_val);

            if !src_ptr.is_null() && !index_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                let index_handle = unsafe { &*index_ptr };
                if let Some(result) = dispatch_gather(src_handle, index_handle, axis) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Permute) => {
            // Registry wire (T0193): tensor_permute(t, perm) — the
            // permutation arrives as a List register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axes = read_operand_shape(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = tensor_permute(src_handle, &axes) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // Decompositions on the registry wire (T0193): the .vr
        // surface returns ONE handle, so each op returns its
        // documented PRIMARY factor — QR → Q, SVD → singular
        // values, LU → U, Eig/Eigh → eigenvalues. The full
        // multi-factor surface is tracked under the T0179 epic.
        Some(TensorSubOpcode::QR) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((q, _r)) = dispatch_qr(src_handle) {
                    let carrier = alloc_tensor_value(state, q)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SVD) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((_u, s, _vh)) = dispatch_svd(src_handle) {
                    let carrier = alloc_tensor_value(state, s)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::LU) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((_p, _l, u)) = dispatch_lu(src_handle) {
                    let carrier = alloc_tensor_value(state, u)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Eig) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((eigenvalues, _eigenvectors)) = dispatch_eig(src_handle) {
                    let carrier = alloc_tensor_value(state, eigenvalues)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Softmax) => {
            // Moded registry wire (T0193): [dst][mode][t][axis-reg]
            //   mode 0 → softmax, mode 1 → log-softmax.
            // axis < 0 normalizes over all elements.
            let dst = read_reg(state)?;
            let mode = read_u8(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_operand_i64(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis as i32) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                let result = if mode == 1 {
                    super::super::super::tensor::tensor_log_softmax(src_handle, axis_opt)
                } else {
                    tensor_softmax(src_handle, axis_opt)
                };
                if let Some(result) = result {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::LayerNorm) => {
            // Registry wire (T0193):
            // tensor_layer_norm(t, normalized_shape, weight, bias).
            // `normalized_shape` is accepted and ignored — the
            // kernel always normalizes the last axis (documented in
            // core/intrinsics/tensor.vr). eps is the standard 1e-5.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let _normalized_shape = read_reg(state)?;
            let gamma_reg = read_reg(state)?;
            let beta_reg = read_reg(state)?;
            let eps = 1e-5f64;

            let src_val = state.get_reg(src_reg);
            let gamma_val = state.get_reg(gamma_reg);
            let beta_val = state.get_reg(beta_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let gamma_ptr = tensor_handle_ptr(gamma_val);
            let beta_ptr = tensor_handle_ptr(beta_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                let gamma = if gamma_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*gamma_ptr })
                };
                let beta = if beta_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*beta_ptr })
                };
                if let Some(result) = tensor_layer_norm(src_handle, gamma, beta, eps) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::BatchNorm) => {
            // Registry wire (T0193):
            // tensor_batch_norm(t, mean, var, weight, bias) — the
            // .vr argument order; eps is the standard 1e-5.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let mean_reg = read_reg(state)?;
            let var_reg = read_reg(state)?;
            let gamma_reg = read_reg(state)?;
            let beta_reg = read_reg(state)?;
            let eps = 1e-5f64;

            let src_val = state.get_reg(src_reg);
            let gamma_val = state.get_reg(gamma_reg);
            let beta_val = state.get_reg(beta_reg);
            let mean_val = state.get_reg(mean_reg);
            let var_val = state.get_reg(var_reg);

            let src_ptr = tensor_handle_ptr(src_val);
            let gamma_ptr = tensor_handle_ptr(gamma_val);
            let beta_ptr = tensor_handle_ptr(beta_val);
            let mean_ptr = tensor_handle_ptr(mean_val);
            let var_ptr = tensor_handle_ptr(var_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                let gamma = if gamma_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*gamma_ptr })
                };
                let beta = if beta_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*beta_ptr })
                };
                let mean = if mean_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*mean_ptr })
                };
                let var = if var_ptr.is_null() {
                    None
                } else {
                    Some(unsafe { &*var_ptr })
                };
                // Inference mode (training=false) - use running statistics
                if let Some(result) =
                    tensor_batch_norm(src_handle, gamma, beta, mean, var, eps, false)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Conv) => {
            // Moded registry wire (T0193): [dst][mode][input][kernel]
            //   mode 0 → tensor_conv (1-D inputs are viewed as
            //            NCHW (1,1,1,L) / (1,1,1,K) and the result
            //            squeezed back to 1-D)
            //   mode 1 → tensor_conv2d (NCHW input, OIHW kernel)
            // stride (1,1), padding (0,0), dilation (1,1), groups 1.
            let dst = read_reg(state)?;
            let mode = read_u8(state)?;
            let input_reg = read_reg(state)?;
            let weight_reg = read_reg(state)?;

            let input_val = state.get_reg(input_reg);
            let weight_val = state.get_reg(weight_reg);

            let input_ptr = tensor_handle_ptr(input_val);
            let weight_ptr = tensor_handle_ptr(weight_val);

            if !input_ptr.is_null() && !weight_ptr.is_null() {
                let input_handle = unsafe { &*input_ptr };
                let weight_handle = unsafe { &*weight_ptr };

                let result = if mode == 0 && input_handle.ndim == 1 && weight_handle.ndim == 1 {
                    // 1-D convolution via the 2-D kernel.
                    let l = input_handle.shape[0];
                    let k = weight_handle.shape[0];
                    let input4 =
                        super::super::super::tensor::tensor_reshape(input_handle, &[1, 1, 1, l]);
                    let weight4 =
                        super::super::super::tensor::tensor_reshape(weight_handle, &[1, 1, 1, k]);
                    match (input4, weight4) {
                        (Some(i4), Some(w4)) => {
                            tensor_conv2d(&i4, &w4, None, (1, 1), (0, 0), (1, 1), 1).and_then(
                                |out| {
                                    let n = out.numel;
                                    super::super::super::tensor::tensor_reshape(&out, &[n])
                                },
                            )
                        }
                        _ => None,
                    }
                } else {
                    tensor_conv2d(
                        input_handle,
                        weight_handle,
                        None,
                        (1, 1),
                        (0, 0),
                        (1, 1),
                        1,
                    )
                };

                if let Some(result) = result {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::BatchMatmul) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = tensor_batch_matmul(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Argmax) => {
            // Registry wire (T0193): tensor_argmax(t, axis) → I64
            // index TENSOR (axis < 0 → 1-element tensor with the
            // flat global argmax; axis ≥ 0 → per-lane indices with
            // that dimension removed). Uniform handle return keeps
            // the .vr `-> handle` contract composable with
            // tensor_get_scalar on both tiers.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_operand_i64(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis as i32) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) =
                    super::super::super::tensor::tensor_argmax_tensor(src_handle, axis_opt)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Topk) => {
            // Registry wire (T0193): tensor_topk(t, k, axis) — the
            // single-dst contract returns the VALUES tensor (sorted,
            // largest-first). The paired indices tensor needs a
            // multi-output surface — tracked under the T0179 epic.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let k = read_operand_i64(state)?.max(0) as usize;
            let axis = read_operand_i64(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis as i32) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((values, _indices)) =
                    tensor_topk(src_handle, k, axis_opt, true, true)
                {
                    let carrier = alloc_tensor_value(state, values)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Reduction Variants (0x10-0x1F)
        // ====================================================================
        Some(TensorSubOpcode::Nansum) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_u8(state)? as i8;
            let keepdim = read_u8(state)? != 0;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_nansum(src_handle, axis_opt, keepdim) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Nanmean) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axis = read_u8(state)? as i8;
            let keepdim = read_u8(state)? != 0;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let axis_opt = if axis < 0 { None } else { Some(axis) };

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_nanmean(src_handle, axis_opt, keepdim) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Advanced Indexing (0x20-0x2F)
        // ====================================================================
        Some(TensorSubOpcode::Flip) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let axes_len = read_varint(state)? as usize;
            let mut axes = Vec::with_capacity(axes_len);
            for _ in 0..axes_len {
                axes.push(read_u8(state)? as usize);
            }

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_flip(src_handle, &axes) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Roll) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let shift = read_signed_varint(state)? as i32;
            let axis = read_u8(state)? as i8;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_roll(src_handle, shift, axis) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Linear System Solvers (0x30-0x3F)
        // ====================================================================
        Some(TensorSubOpcode::Lstsq) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_lstsq(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TriSolve) => {
            // Registry wire (T0193): tensor_tri_solve(a, b) — lower
            // triangular, no transpose, non-unit diagonal (flags 0).
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let flags = 0u8;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_trisolve(a_handle, b_handle, flags) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Matrix Decompositions (0x40-0x5F)
        // ====================================================================
        Some(TensorSubOpcode::EigSymmetric) => {
            // Registry wire (T0193): single-dst → eigenvalues.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((eigenvalues, _eigenvectors)) = dispatch_eig_symmetric(src_handle) {
                    let carrier = alloc_tensor_value(state, eigenvalues)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Schur) => {
            let t_reg = read_reg(state)?;
            let z_reg = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((t, z)) = dispatch_schur(src_handle) {
                    let t_carrier = alloc_tensor_value(state, t)?;
                    let z_carrier = alloc_tensor_value(state, z)?;
                    state.set_reg(t_reg, t_carrier);
                    state.set_reg(z_reg, z_carrier);
                } else {
                    state.set_reg(t_reg, Value::nil());
                    state.set_reg(z_reg, Value::nil());
                }
            } else {
                state.set_reg(t_reg, Value::nil());
                state.set_reg(z_reg, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Matrix Properties (0x60-0x6F)
        // ====================================================================
        Some(TensorSubOpcode::Rank) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let tol = read_f64(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(rank) = dispatch_rank(src_handle, tol) {
                    state.set_reg(dst, Value::from_i64(rank as i64));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cond) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let p = read_u8(state)? as i8;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(cond) = dispatch_cond(src_handle, p) {
                    state.set_reg(dst, Value::from_f64(cond));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Norm) => {
            // Registry wire (T0193): tensor_norm(t, p, dim) — order
            // and axis arrive in registers; dim < 0 → whole tensor.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let ord = read_operand_f64(state)?;
            let axis = read_operand_i64(state)? as i8;
            let axis_opt = if axis < 0 { None } else { Some(axis) };

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_norm(src_handle, ord, axis_opt) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Advanced Operations (0x70-0x7F)
        // ====================================================================
        Some(TensorSubOpcode::Kron) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_kron(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cross) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let _axis = read_u8(state)? as i8; // Read but currently unused

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_cross(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Contract) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let axis_a = read_u8(state)? as usize;
            let axis_b = read_u8(state)? as usize;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_contract(a_handle, b_handle, axis_a, axis_b) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::MatrixPower) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let n = read_signed_varint(state)? as i32;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_matrix_power(src_handle, n) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Expm) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_expm(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Logm) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_logm(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Inverse) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_inverse(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Rfft) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let n = read_varint(state)? as usize;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_rfft(src_handle, n) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Irfft) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let n = read_varint(state)? as usize;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_irfft(src_handle, n) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ComplexMul) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_handle = unsafe { &*a_ptr };
                let b_handle = unsafe { &*b_ptr };
                if let Some(result) = dispatch_complex_mul(a_handle, b_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ComplexPow) => {
            let dst = read_reg(state)?;
            let base_reg = read_reg(state)?;
            let exp_reg = read_reg(state)?;

            let base_val = state.get_reg(base_reg);
            let exp_val = state.get_reg(exp_reg);
            let base_ptr = tensor_handle_ptr(base_val);
            let exp_ptr = tensor_handle_ptr(exp_val);

            if !base_ptr.is_null() && !exp_ptr.is_null() {
                let base_handle = unsafe { &*base_ptr };
                let exp_handle = unsafe { &*exp_ptr };
                if let Some(result) = dispatch_complex_pow(base_handle, exp_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SsmScan) => {
            let dst = read_reg(state)?;
            let op = read_u8(state)?;
            let init_reg = read_reg(state)?;
            let elements_reg = read_reg(state)?;
            let dim = read_u8(state)? as i8;

            let init_val = state.get_reg(init_reg);
            let elements_val = state.get_reg(elements_reg);
            let init_ptr = tensor_handle_ptr(init_val);
            let elements_ptr = tensor_handle_ptr(elements_val);

            if !init_ptr.is_null() && !elements_ptr.is_null() {
                let init_handle = unsafe { &*init_ptr };
                let elements_handle = unsafe { &*elements_ptr };
                if let Some(result) = dispatch_ssm_scan(op, init_handle, elements_handle, dim) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Uniform) => {
            let dst = read_reg(state)?;
            let shape_len = read_u8(state)? as usize;
            let mut shape = Vec::with_capacity(shape_len);
            for _ in 0..shape_len {
                shape.push(read_varint(state)? as usize);
            }
            let low_reg = read_reg(state)?;
            let high_reg = read_reg(state)?;

            let low_val = state.get_reg(low_reg);
            let high_val = state.get_reg(high_reg);
            let low = if low_val.is_float() {
                low_val.as_f64()
            } else {
                0.0
            };
            let high = if high_val.is_float() {
                high_val.as_f64()
            } else {
                1.0
            };

            if let Some(result) = dispatch_uniform(&shape, low, high, DType::F64) {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Bincount) => {
            let dst = read_reg(state)?;
            let indices_reg = read_reg(state)?;
            let num_bins = read_varint(state)? as usize;

            let indices_val = state.get_reg(indices_reg);
            let indices_ptr = tensor_handle_ptr(indices_val);

            if !indices_ptr.is_null() {
                let indices_handle = unsafe { &*indices_ptr };
                if let Some(result) = dispatch_bincount(indices_handle, num_bins) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::GatherNd) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let indices_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let indices_val = state.get_reg(indices_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let indices_ptr = tensor_handle_ptr(indices_val);

            if !src_ptr.is_null() && !indices_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                let indices_handle = unsafe { &*indices_ptr };
                if let Some(result) = dispatch_gather_nd(src_handle, indices_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ArangeUsize) => {
            let dst = read_reg(state)?;
            let start_reg = read_reg(state)?;
            let end_reg = read_reg(state)?;
            let step_reg = read_reg(state)?;

            let start_val = state.get_reg(start_reg);
            let end_val = state.get_reg(end_reg);
            let step_val = state.get_reg(step_reg);
            let start = if start_val.is_int() {
                start_val.as_i64() as usize
            } else {
                0
            };
            let end = if end_val.is_int() {
                end_val.as_i64() as usize
            } else {
                0
            };
            let step = if step_val.is_int() {
                step_val.as_i64() as usize
            } else {
                1
            };

            if let Some(result) = dispatch_arange_usize(start, end, step) {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Extended Tensor Operations (0x80-0x8F)
        // ====================================================================
        Some(TensorSubOpcode::Repeat) => {
            // Registry wire (T0193): tensor_repeat(t, repeats) —
            // a scalar register (whole-tensor repeat count).
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let times = read_operand_i64(state)?.max(0) as usize;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_repeat(src_handle, times) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Tanh) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_tanh(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SumAll) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_sum_all(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::FromArray) => {
            // Registry wire (T0193): tensor_from_array(data) — the
            // data arrives as a List register; result is 1-D F64.
            let dst = read_reg(state)?;
            let values = read_operand_f64_list(state)?;

            if let Some(result) = dispatch_from_array(&values, DType::F64) {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::IsTraining) => {
            let dst = read_reg(state)?;
            let is_training = state.context_stack.get_training_mode();
            state.set_reg(dst, Value::from_bool(is_training));
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RandomFloat01) => {
            let dst = read_reg(state)?;
            let random = dispatch_random_float_01();
            state.set_reg(dst, Value::from_f64(random));
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Tokenizer Operations (0x90-0x9F)
        // ====================================================================
        Some(TensorSubOpcode::TokenizerLoadBpe) => {
            let dst = read_reg(state)?;
            let vocab_path_reg = read_reg(state)?;
            let merges_path_reg = read_reg(state)?;

            // Get paths from string table via registers
            let vocab_val = state.get_reg(vocab_path_reg);
            let merges_val = state.get_reg(merges_path_reg);
            let vocab_id = if vocab_val.is_int() {
                vocab_val.as_i64() as u32
            } else {
                0
            };
            let merges_id = if merges_val.is_int() {
                merges_val.as_i64() as u32
            } else {
                0
            };
            let vocab_path = state
                .module
                .get_string(crate::types::StringId(vocab_id))
                .unwrap_or("");
            let merges_path = state
                .module
                .get_string(crate::types::StringId(merges_id))
                .unwrap_or("");

            if let Some(tokenizer) = dispatch_tokenizer_load_bpe(vocab_path, merges_path) {
                // T0202: tokenizer handles are NOT tensors — their consumers read
                // a raw Box pointer, so the producer must box raw too (not the TENSOR
                // carrier). Opaque-handle leak is pre-existing, out of T0202's scope.
                let ptr = Box::into_raw(Box::new(tokenizer));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerLoadPretrained) => {
            let dst = read_reg(state)?;
            let model_name_reg = read_reg(state)?;

            let model_name_val = state.get_reg(model_name_reg);
            let model_name_id = if model_name_val.is_int() {
                model_name_val.as_i64() as u32
            } else {
                0
            };
            let model_name = state
                .module
                .get_string(crate::types::StringId(model_name_id))
                .unwrap_or("");

            if let Some(tokenizer) = dispatch_tokenizer_load_pretrained(model_name) {
                // T0202: tokenizer handles are NOT tensors — their consumers read
                // a raw Box pointer, so the producer must box raw too (not the TENSOR
                // carrier). Opaque-handle leak is pre-existing, out of T0202's scope.
                let ptr = Box::into_raw(Box::new(tokenizer));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerEncode) => {
            let dst = read_reg(state)?;
            let tokenizer_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;

            let tokenizer_val = state.get_reg(tokenizer_reg);
            let tokenizer_ptr = checked_kernel_handle_ptr::<TokenizerHandle>(
                tokenizer_val,
                "TokenizerHandle pointer",
                "TensorExtended::Tokenizer",
            )?;
            let text_val = state.get_reg(text_reg);
            let text_id = if text_val.is_int() {
                text_val.as_i64() as u32
            } else {
                0
            };
            let text = state
                .module
                .get_string(crate::types::StringId(text_id))
                .unwrap_or("");

            if !tokenizer_ptr.is_null() {
                let tokenizer = unsafe { &*tokenizer_ptr };
                if let Some(tokens) = dispatch_tokenizer_encode(tokenizer, text) {
                    // Store tokens as a tensor
                    let token_values: Vec<f64> = tokens.iter().map(|&t| t as f64).collect();
                    if let Some(result) = dispatch_from_array(&token_values, DType::I64) {
                        let carrier = alloc_tensor_value(state, result)?;
                        state.set_reg(dst, carrier);
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerDecode) => {
            let dst = read_reg(state)?;
            let tokenizer_reg = read_reg(state)?;
            let tokens_reg = read_reg(state)?;

            let tokenizer_val = state.get_reg(tokenizer_reg);
            let tokenizer_ptr = checked_kernel_handle_ptr::<TokenizerHandle>(
                tokenizer_val,
                "TokenizerHandle pointer",
                "TensorExtended::Tokenizer",
            )?;
            let tokens_val = state.get_reg(tokens_reg);
            let tokens_ptr = tensor_handle_ptr(tokens_val);

            if !tokenizer_ptr.is_null() && !tokens_ptr.is_null() {
                let tokenizer = unsafe { &*tokenizer_ptr };
                let tokens_handle = unsafe { &*tokens_ptr };
                // Extract tokens from tensor - use data_ptr_f64 and numel
                let numel = tokens_handle.numel;
                let data_ptr = tokens_handle.data_ptr_f64();
                let tokens: Vec<u32> = if !data_ptr.is_null() {
                    unsafe { std::slice::from_raw_parts(data_ptr, numel) }
                        .iter()
                        .map(|&f| f as u32)
                        .collect()
                } else {
                    vec![]
                };
                if let Some(text) = dispatch_tokenizer_decode(tokenizer, &tokens) {
                    // T0140: runtime strings allocate on the heap —
                    // no module mutation involved (the old comment
                    // predated `alloc_string_value`).
                    let text_val = alloc_string_value(state, &text)?;
                    state.set_reg(dst, text_val);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerLoadSpm) => {
            let dst = read_reg(state)?;
            let model_path_reg = read_reg(state)?;

            let model_path_val = state.get_reg(model_path_reg);
            let model_path_id = if model_path_val.is_int() {
                model_path_val.as_i64() as u32
            } else {
                0
            };
            let model_path = state
                .module
                .get_string(crate::types::StringId(model_path_id))
                .unwrap_or("");

            if let Some(tokenizer) = dispatch_tokenizer_load_spm(model_path) {
                // T0202: tokenizer handles are NOT tensors — their consumers read
                // a raw Box pointer, so the producer must box raw too (not the TENSOR
                // carrier). Opaque-handle leak is pre-existing, out of T0202's scope.
                let ptr = Box::into_raw(Box::new(tokenizer));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerSpmEncode) => {
            let dst = read_reg(state)?;
            let tokenizer_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;

            let tokenizer_val = state.get_reg(tokenizer_reg);
            let tokenizer_ptr = checked_kernel_handle_ptr::<TokenizerHandle>(
                tokenizer_val,
                "TokenizerHandle pointer",
                "TensorExtended::Tokenizer",
            )?;
            let text_val = state.get_reg(text_reg);
            let text_id = if text_val.is_int() {
                text_val.as_i64() as u32
            } else {
                0
            };
            let text = state
                .module
                .get_string(crate::types::StringId(text_id))
                .unwrap_or("");

            if !tokenizer_ptr.is_null() {
                let tokenizer = unsafe { &*tokenizer_ptr };
                if let Some(tokens) = dispatch_tokenizer_spm_encode(tokenizer, text) {
                    let token_values: Vec<f64> = tokens.iter().map(|&t| t as f64).collect();
                    if let Some(result) = dispatch_from_array(&token_values, DType::I64) {
                        let carrier = alloc_tensor_value(state, result)?;
                        state.set_reg(dst, carrier);
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TokenizerSpmDecode) => {
            let dst = read_reg(state)?;
            let tokenizer_reg = read_reg(state)?;
            let tokens_reg = read_reg(state)?;

            let tokenizer_val = state.get_reg(tokenizer_reg);
            let tokenizer_ptr = checked_kernel_handle_ptr::<TokenizerHandle>(
                tokenizer_val,
                "TokenizerHandle pointer",
                "TensorExtended::Tokenizer",
            )?;
            let tokens_val = state.get_reg(tokens_reg);
            let tokens_ptr = tensor_handle_ptr(tokens_val);

            if !tokenizer_ptr.is_null() && !tokens_ptr.is_null() {
                let tokenizer = unsafe { &*tokenizer_ptr };
                let tokens_handle = unsafe { &*tokens_ptr };
                let numel = tokens_handle.numel;
                let data_ptr = tokens_handle.data_ptr_f64();
                let tokens: Vec<u32> = if !data_ptr.is_null() {
                    unsafe { std::slice::from_raw_parts(data_ptr, numel) }
                        .iter()
                        .map(|&f| f as u32)
                        .collect()
                } else {
                    vec![]
                };
                if let Some(text) = dispatch_tokenizer_spm_decode(tokenizer, &tokens) {
                    state.set_reg(dst, Value::nil());
                    let _ = text;
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Sampling Operations (0xA0-0xAF)
        // ====================================================================
        Some(TensorSubOpcode::SampleTopP) => {
            let dst = read_reg(state)?;
            let logits_reg = read_reg(state)?;
            let p_reg = read_reg(state)?;

            let logits_val = state.get_reg(logits_reg);
            let logits_ptr = tensor_handle_ptr(logits_val);
            let p_val = state.get_reg(p_reg);
            let p = if p_val.is_float() {
                p_val.as_f64()
            } else {
                0.9
            };

            if !logits_ptr.is_null() {
                let logits_handle = unsafe { &*logits_ptr };
                if let Some(token) = dispatch_sample_top_p(logits_handle, p) {
                    state.set_reg(dst, Value::from_i64(token as i64));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SampleTemperature) => {
            let dst = read_reg(state)?;
            let logits_reg = read_reg(state)?;
            let temperature_reg = read_reg(state)?;

            let logits_val = state.get_reg(logits_reg);
            let logits_ptr = tensor_handle_ptr(logits_val);
            let temperature_val = state.get_reg(temperature_reg);
            let temperature = if temperature_val.is_float() {
                temperature_val.as_f64()
            } else {
                1.0
            };

            if !logits_ptr.is_null() {
                let logits_handle = unsafe { &*logits_ptr };
                if let Some(token) = dispatch_sample_temperature(logits_handle, temperature) {
                    state.set_reg(dst, Value::from_i64(token as i64));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PagedAttention) => {
            let dst = read_reg(state)?;
            let q_reg = read_reg(state)?;
            let kv_cache_reg = read_reg(state)?;
            let block_table_reg = read_reg(state)?;
            let context_len_reg = read_reg(state)?;

            let q_val = state.get_reg(q_reg);
            let kv_val = state.get_reg(kv_cache_reg);
            let block_val = state.get_reg(block_table_reg);
            let q_ptr = tensor_handle_ptr(q_val);
            let kv_ptr = tensor_handle_ptr(kv_val);
            let block_ptr = tensor_handle_ptr(block_val);
            let context_len_val = state.get_reg(context_len_reg);
            let context_len = if context_len_val.is_int() {
                context_len_val.as_i64() as usize
            } else {
                0
            };

            if !q_ptr.is_null() && !kv_ptr.is_null() && !block_ptr.is_null() {
                let q_handle = unsafe { &*q_ptr };
                let kv_handle = unsafe { &*kv_ptr };
                let block_handle = unsafe { &*block_ptr };
                if let Some(result) =
                    dispatch_paged_attention(q_handle, kv_handle, block_handle, context_len)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Inference Utility Operations (0xB0-0xBF)
        // ====================================================================
        Some(TensorSubOpcode::ParseToolCall) => {
            let dst = read_reg(state)?;
            let action_reg = read_reg(state)?;

            let action_val = state.get_reg(action_reg);
            let action_id = if action_val.is_int() {
                action_val.as_i64() as u32
            } else {
                0
            };
            let action = state
                .module
                .get_string(crate::types::StringId(action_id))
                .unwrap_or("");

            if let Some((_tool, _args)) = dispatch_parse_tool_call(action) {
                // Return tuple would need allocation
                state.set_reg(dst, Value::nil());
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::FormatValue) => {
            let dst = read_reg(state)?;
            let value_reg = read_reg(state)?;

            let value = state.get_reg(value_reg);
            let formatted = dispatch_format_value(&value);
            // T0140: heap-allocated runtime string, not nil.
            let text_val = alloc_string_value(state, &formatted)?;
            state.set_reg(dst, text_val);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::TensorFromSliceUsize) => {
            let dst = read_reg(state)?;
            let values_reg = read_reg(state)?;
            let values = super::bytecode_io::extract_indices_from_register(state, values_reg)?;
            let tensor = dispatch_tensor_from_slice_usize(&values).ok_or_else(|| {
                InterpreterError::InvalidOperand { message: "could not allocate index tensor".into() }
            })?;
            let carrier = alloc_tensor_value(state, tensor)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::QuantizedMatmul) => quantized_matmul_operands(state),

        Some(TensorSubOpcode::TensorNorm) => {
            let dst = read_reg(state)?;
            let x_reg = read_reg(state)?;

            let x_val = state.get_reg(x_reg);
            let x_ptr = tensor_handle_ptr(x_val);

            if !x_ptr.is_null() {
                let x_handle = unsafe { &*x_ptr };
                if let Some(norm) = dispatch_tensor_norm(x_handle) {
                    state.set_reg(dst, Value::from_f64(norm));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::GenerateRequestId) => {
            let dst = read_reg(state)?;
            let request_id = dispatch_generate_request_id();
            // T0140: heap-allocated runtime string, not nil.
            let text_val = alloc_string_value(state, &request_id)?;
            state.set_reg(dst, text_val);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::JsonSchemaToJson) => {
            let dst = read_reg(state)?;
            let schema_reg = read_reg(state)?;
            let schema = state.get_reg(schema_reg);
            let _json = dispatch_json_schema_to_json(&schema);
            state.set_reg(dst, Value::nil());
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::FunctionSchemaToJson) => {
            let dst = read_reg(state)?;
            let schema_reg = read_reg(state)?;
            let schema = state.get_reg(schema_reg);
            let _json = dispatch_function_schema_to_json(&schema);
            state.set_reg(dst, Value::nil());
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ParseFunctionCalls) => {
            let dst = read_reg(state)?;
            let response_reg = read_reg(state)?;

            let response_val = state.get_reg(response_reg);
            let response_id = if response_val.is_int() {
                response_val.as_i64() as u32
            } else {
                0
            };
            let response = state
                .module
                .get_string(crate::types::StringId(response_id))
                .unwrap_or("");

            if let Some(_calls) = dispatch_parse_function_calls(response) {
                state.set_reg(dst, Value::nil());
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Distributed/Collective Operations (0xC0-0xCF)
        // ====================================================================
        Some(TensorSubOpcode::AllReduce) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;
            let op_byte = read_u8(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;

            // Convert u8 to ReduceOp
            let op = match op_byte {
                0 => ReduceOp::Sum,
                1 => ReduceOp::Mean,
                2 => ReduceOp::Max,
                3 => ReduceOp::Min,
                4 => ReduceOp::Prod,
                _ => ReduceOp::Sum,
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) = dispatch_all_reduce(tensor_handle, group_handle, op) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::AllGather) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) = dispatch_all_gather(tensor_handle, group_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Broadcast) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let src_rank_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;
            let src_rank_val = state.get_reg(src_rank_reg);
            let src_rank = if src_rank_val.is_int() {
                src_rank_val.as_i64() as usize
            } else {
                0
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) = dispatch_broadcast(tensor_handle, src_rank, group_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ReduceScatter) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;
            let op_byte = read_u8(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;

            // Convert u8 to ReduceOp
            let op = match op_byte {
                0 => ReduceOp::Sum,
                1 => ReduceOp::Mean,
                2 => ReduceOp::Max,
                3 => ReduceOp::Min,
                4 => ReduceOp::Prod,
                _ => ReduceOp::Sum,
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) = dispatch_reduce_scatter(tensor_handle, group_handle, op) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Barrier) => {
            let group_reg = read_reg(state)?;
            let group_val = state.get_reg(group_reg);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;

            if !group_ptr.is_null() {
                let group_handle = unsafe { &*group_ptr };
                dispatch_barrier(group_handle);
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PmapPsum) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let axis_name_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let axis_val = state.get_reg(axis_name_reg);
            let axis_id = if axis_val.is_int() {
                axis_val.as_i64() as u32
            } else {
                0
            };
            let axis_name = state
                .module
                .get_string(crate::types::StringId(axis_id))
                .unwrap_or("");

            if !tensor_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                if let Some(result) = dispatch_pmap_psum(tensor_handle, axis_name) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PmapPmean) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let axis_name_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let axis_val = state.get_reg(axis_name_reg);
            let axis_id = if axis_val.is_int() {
                axis_val.as_i64() as u32
            } else {
                0
            };
            let axis_name = state
                .module
                .get_string(crate::types::StringId(axis_id))
                .unwrap_or("");

            if !tensor_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                if let Some(result) = dispatch_pmap_pmean(tensor_handle, axis_name) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PmapPmax) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let axis_name_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let axis_val = state.get_reg(axis_name_reg);
            let axis_id = if axis_val.is_int() {
                axis_val.as_i64() as u32
            } else {
                0
            };
            let axis_name = state
                .module
                .get_string(crate::types::StringId(axis_id))
                .unwrap_or("");

            if !tensor_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                if let Some(result) = dispatch_pmap_pmax(tensor_handle, axis_name) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PmapAllGather) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let axis_name_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let axis_val = state.get_reg(axis_name_reg);
            let axis_id = if axis_val.is_int() {
                axis_val.as_i64() as u32
            } else {
                0
            };
            let axis_name = state
                .module
                .get_string(crate::types::StringId(axis_id))
                .unwrap_or("");

            if !tensor_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                if let Some(result) = dispatch_pmap_all_gather(tensor_handle, axis_name) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::VmapTransform) => {
            let dst = read_reg(state)?;
            let _func_reg = read_reg(state)?;
            let _in_axes_reg = read_reg(state)?;
            let _out_axes_reg = read_reg(state)?;

            let _ = dispatch_vmap_transform();
            state.set_reg(dst, Value::nil());
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::PmapTransform) => {
            let dst = read_reg(state)?;
            let _func_reg = read_reg(state)?;
            let _axis_name_reg = read_reg(state)?;
            let _in_axes_reg = read_reg(state)?;
            let _out_axes_reg = read_reg(state)?;

            let _ = dispatch_pmap_transform();
            state.set_reg(dst, Value::nil());
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Process Group Operations (0xCB-0xCD)
        // ====================================================================
        Some(TensorSubOpcode::DistWorldGroup) => {
            let dst = read_reg(state)?;
            let group = dispatch_dist_world_group();
            // T0202: process-group handles are NOT tensors — raw box (consumer-matched).
            let ptr = Box::into_raw(Box::new(group));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::DistNewGroup) => {
            let dst = read_reg(state)?;
            let ranks_reg = read_reg(state)?;

            let ranks_val = state.get_reg(ranks_reg);
            let ranks_ptr = tensor_handle_ptr(ranks_val);

            if !ranks_ptr.is_null() {
                let ranks_handle = unsafe { &*ranks_ptr };
                let numel = ranks_handle.numel;
                let data_ptr = ranks_handle.data_ptr_f64();
                let ranks: Vec<usize> = if !data_ptr.is_null() {
                    unsafe { std::slice::from_raw_parts(data_ptr, numel) }
                        .iter()
                        .map(|&f| f as usize)
                        .collect()
                } else {
                    vec![]
                };
                let group = dispatch_dist_new_group(&ranks);
                // T0202: process-group handles are NOT tensors — raw box (consumer-matched).
                let ptr = Box::into_raw(Box::new(group));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::DistGetRank) => {
            let dst = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let group_val = state.get_reg(group_reg);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;

            if !group_ptr.is_null() {
                let group_handle = unsafe { &*group_ptr };
                let rank = dispatch_dist_get_rank(group_handle);
                state.set_reg(dst, Value::from_i64(rank as i64));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Point-to-Point Operations (0xCE-0xCF)
        // ====================================================================
        Some(TensorSubOpcode::P2PSend) => {
            let tensor_reg = read_reg(state)?;
            let dst_rank_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;
            let dst_rank_val = state.get_reg(dst_rank_reg);
            let dst_rank = if dst_rank_val.is_int() {
                dst_rank_val.as_i64() as usize
            } else {
                0
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                dispatch_p2p_send(tensor_handle, dst_rank, group_handle);
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::P2PRecv) => {
            let dst = read_reg(state)?;
            let src_rank_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let group_val = state.get_reg(group_reg);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;
            let src_rank_val = state.get_reg(src_rank_reg);
            let src_rank = if src_rank_val.is_int() {
                src_rank_val.as_i64() as usize
            } else {
                0
            };

            if !group_ptr.is_null() {
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) = dispatch_p2p_recv(src_rank, group_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Additional Collective Operations (0xD0-0xD1)
        // ====================================================================
        Some(TensorSubOpcode::CollectiveGather) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let dst_rank_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;
            let dst_rank_val = state.get_reg(dst_rank_reg);
            let dst_rank = if dst_rank_val.is_int() {
                dst_rank_val.as_i64() as usize
            } else {
                0
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) =
                    dispatch_collective_gather(tensor_handle, dst_rank, group_handle)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::CollectiveScatter) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;
            let src_rank_reg = read_reg(state)?;
            let group_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let group_val = state.get_reg(group_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);
            let group_ptr = checked_kernel_handle_ptr::<ProcessGroupHandle>(
                group_val,
                "ProcessGroupHandle pointer",
                "TensorExtended::ProcessGroup",
            )?;
            let src_rank_val = state.get_reg(src_rank_reg);
            let src_rank = if src_rank_val.is_int() {
                src_rank_val.as_i64() as usize
            } else {
                0
            };

            if !tensor_ptr.is_null() && !group_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let group_handle = unsafe { &*group_ptr };
                if let Some(result) =
                    dispatch_collective_scatter(tensor_handle, src_rank, group_handle)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Gradient Operations (0xD2-0xD5)
        // ====================================================================
        Some(TensorSubOpcode::BucketGradients) => {
            let dst = read_reg(state)?;
            let gradients_reg = read_reg(state)?;
            let bucket_size_reg = read_reg(state)?;

            let gradients_val = state.get_reg(gradients_reg);
            let gradients_ptr = tensor_handle_ptr(gradients_val);
            let bucket_size_val = state.get_reg(bucket_size_reg);
            let bucket_size = if bucket_size_val.is_int() {
                bucket_size_val.as_i64() as usize
            } else {
                25_000_000
            };

            if !gradients_ptr.is_null() {
                // BucketGradients takes a list of tensors; for single tensor, wrap it
                let gradients_handle = unsafe { &*gradients_ptr };
                let gradients_list = vec![gradients_handle.clone()];
                let buckets = dispatch_bucket_gradients(&gradients_list, bucket_size);
                // Return first bucket for simplicity
                if let Some(first) = buckets.into_iter().next() {
                    let carrier = alloc_tensor_value(state, first)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::GetGrad) => {
            let dst = read_reg(state)?;
            let param_reg = read_reg(state)?;

            let param_val = state.get_reg(param_reg);
            let param_ptr = checked_kernel_handle_ptr::<ParameterHandle>(
                param_val,
                "ParameterHandle pointer",
                "TensorExtended::Parameter",
            )?;

            if !param_ptr.is_null() {
                let param_handle = unsafe { &*param_ptr };
                if let Some(grad) = dispatch_get_grad(param_handle) {
                    let carrier = alloc_tensor_value(state, grad)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SetGrad) => {
            let param_reg = read_reg(state)?;
            let grad_reg = read_reg(state)?;

            let param_val = state.get_reg(param_reg);
            let grad_val = state.get_reg(grad_reg);
            let param_ptr = checked_kernel_handle_ptr::<ParameterHandle>(
                param_val,
                "ParameterHandle pointer",
                "TensorExtended::Parameter",
            )?;
            let grad_ptr = tensor_handle_ptr(grad_val);

            if !param_ptr.is_null() && !grad_ptr.is_null() {
                let param_handle = unsafe { &mut *param_ptr };
                let grad_handle = unsafe { (*grad_ptr).clone() };
                dispatch_set_grad(param_handle, grad_handle);
            }
            Ok(DispatchResult::Continue)
        }

        // GRAD_BACKWARD: apply a pullback to a cotangent seed.
        //
        // `tape_reg` holds the handle `GRAD_END` produced and `seed_reg` the
        // output cotangent. This is the backward half of reverse mode; the
        // forward half recorded the tape between GRAD_BEGIN and GRAD_END.
        Some(TensorSubOpcode::ModuleBackward) => {
            let dst = read_reg(state)?;
            let tape_reg = read_reg(state)?;
            let seed_reg = read_reg(state)?;

            use super::super::super::autodiff_record::reverse_error;
            if state.scalar_recording.is_some() {
                return Err(reverse_error("nested gradient recordings require higher-order differentiation"));
            }
            let handle = state.get_reg(tape_reg).try_as_i64()
                .and_then(|value| u32::try_from(value).ok()).filter(|&value| value != 0)
                .ok_or_else(|| reverse_error("expected a live reverse tape handle"))?;
            let seed = state.get_reg(seed_reg).try_as_f64()
                .ok_or_else(|| reverse_error("expected a Float cotangent seed"))?;
            let gradients = state.grad_tape.run_pullback(handle, seed)
                .ok_or_else(|| reverse_error("cannot evaluate the recorded pullback"))?;
            let [gradient] = gradients.as_slice() else {
                return Err(reverse_error("a scalar pullback requires one recorded input"));
            };
            state.set_reg(dst, Value::from_f64(*gradient));
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Actor Mesh Operations (0xD6-0xD7)
        // ====================================================================
        Some(TensorSubOpcode::MeshSelect) => {
            let dst = read_reg(state)?;
            let mesh_reg = read_reg(state)?;
            let coords_reg = read_reg(state)?;

            let mesh_val = state.get_reg(mesh_reg);
            let coords_val = state.get_reg(coords_reg);
            let mesh_ptr = checked_kernel_handle_ptr::<ActorMeshHandle>(
                mesh_val,
                "ActorMeshHandle pointer",
                "TensorExtended::ActorMesh",
            )?;
            let coords_ptr = tensor_handle_ptr(coords_val);

            if !mesh_ptr.is_null() && !coords_ptr.is_null() {
                let mesh_handle = unsafe { &*mesh_ptr };
                let coords_handle = unsafe { &*coords_ptr };
                let numel = coords_handle.numel;
                let data_ptr = coords_handle.data_ptr_f64();
                let coords: Vec<usize> = if !data_ptr.is_null() {
                    unsafe { std::slice::from_raw_parts(data_ptr, numel) }
                        .iter()
                        .map(|&f| f as usize)
                        .collect()
                } else {
                    vec![]
                };
                let result = dispatch_mesh_select(mesh_handle, &coords);
                // T0202: mesh handles are NOT tensors — raw box (consumer-matched).
                let ptr = Box::into_raw(Box::new(result));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ActorNewId) => {
            let dst = read_reg(state)?;
            let actor_id = dispatch_actor_new_id();
            // T0202: actor-id handles are NOT tensors — raw box (consumer-matched).
            let ptr = Box::into_raw(Box::new(actor_id));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // RDMA Operations (0xD8-0xDB)
        // ====================================================================
        Some(TensorSubOpcode::RdmaCreateRef) => {
            let dst = read_reg(state)?;
            let tensor_reg = read_reg(state)?;

            let tensor_val = state.get_reg(tensor_reg);
            let tensor_ptr = tensor_handle_ptr(tensor_val);

            if !tensor_ptr.is_null() {
                let tensor_handle = unsafe { &*tensor_ptr };
                let rdma_ref = dispatch_rdma_create_ref(tensor_handle);
                // T0202: rdma-ref handles are NOT tensors — raw box (consumer-matched).
                let ptr = Box::into_raw(Box::new(rdma_ref));
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RdmaFetch) => {
            let dst = read_reg(state)?;
            let rdma_ref_reg = read_reg(state)?;

            let rdma_ref_val = state.get_reg(rdma_ref_reg);
            let rdma_ref_ptr = checked_kernel_handle_ptr::<RdmaRefHandle>(
                rdma_ref_val,
                "RdmaRefHandle pointer",
                "TensorExtended::RdmaRef",
            )?;

            if !rdma_ref_ptr.is_null() {
                let rdma_ref_handle = unsafe { &*rdma_ref_ptr };
                if let Some(result) = dispatch_rdma_fetch(rdma_ref_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RdmaWrite) => {
            let rdma_ref_reg = read_reg(state)?;
            let tensor_reg = read_reg(state)?;

            let rdma_ref_val = state.get_reg(rdma_ref_reg);
            let tensor_val = state.get_reg(tensor_reg);
            let rdma_ref_ptr = checked_kernel_handle_ptr::<RdmaRefHandle>(
                rdma_ref_val,
                "RdmaRefHandle pointer",
                "TensorExtended::RdmaRef",
            )?;
            let tensor_ptr = tensor_handle_ptr(tensor_val);

            if !rdma_ref_ptr.is_null() && !tensor_ptr.is_null() {
                let rdma_ref_handle = unsafe { &mut *rdma_ref_ptr };
                let tensor_handle = unsafe { &*tensor_ptr };
                dispatch_rdma_write(rdma_ref_handle, tensor_handle);
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RdmaCheckValid) => {
            let dst = read_reg(state)?;
            let rdma_ref_reg = read_reg(state)?;

            let rdma_ref_val = state.get_reg(rdma_ref_reg);
            let rdma_ref_ptr = checked_kernel_handle_ptr::<RdmaRefHandle>(
                rdma_ref_val,
                "RdmaRefHandle pointer",
                "TensorExtended::RdmaRef",
            )?;

            if !rdma_ref_ptr.is_null() {
                let rdma_ref_handle = unsafe { &*rdma_ref_ptr };
                let valid = dispatch_rdma_check_valid(rdma_ref_handle);
                state.set_reg(dst, Value::from_bool(valid));
            } else {
                state.set_reg(dst, Value::from_bool(false));
            }
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Regex Operations (0xE0-0xE3)
        // ====================================================================
        Some(TensorSubOpcode::RegexFindAll) => {
            // `Regex.find_all(text) -> List<Text>` — collect every match
            // as a Verum Text, return a heap-allocated List.
            //
            // Pre-fix the bridge interpreted `pattern_val` / `text_val`
            // as StringId integers — but Verum Text values arrive as
            // small-string-encoded Values OR heap-string pointers, never
            // as numeric StringId. The lookup `module.get_string(...)`
            // would either miss (empty string) or coincidentally hit an
            // unrelated string ID. Even when the strings decoded, the
            // matches were discarded (`let Some(_matches)`) and the
            // intercept always wrote `Value::nil()` to `dst` — every
            // user-side `r.find_all(...)` saw an empty / null List and
            // panicked at the next `SetIdx` write (audit §B).
            //
            // Fix: extract strings via the canonical `extract_string`
            // helper, run the Rust-side regex, materialise each match
            // as a freshly-allocated Verum Text, and bundle them into
            // a real List via `alloc_list_from_values`.
            let dst = read_reg(state)?;
            let pattern_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;

            let pattern_val = state.get_reg(pattern_reg);
            let text_val = state.get_reg(text_reg);
            let pattern = extract_string(&pattern_val, state);
            let text = extract_string(&text_val, state);

            let result = match dispatch_regex_find_all(&pattern, &text) {
                Some(matches) => {
                    let mut values: Vec<Value> = Vec::with_capacity(matches.len());
                    for m in &matches {
                        values.push(alloc_string_value(state, m)?);
                    }
                    alloc_list_from_values(state, values)?
                }
                None => alloc_list_from_values(state, Vec::new())?,
            };
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RegexReplaceAll) => {
            // `Regex.replace_all(text, replacement) -> Text` — substitute
            // every match. On invalid pattern, mirror the input text
            // (matches Rust's `regex::Regex::replace_all` failure mode
            // collapse). Audit §E.
            let dst = read_reg(state)?;
            let pattern_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;
            let replacement_reg = read_reg(state)?;

            let pattern = extract_string(&state.get_reg(pattern_reg), state);
            let text = extract_string(&state.get_reg(text_reg), state);
            let replacement = extract_string(&state.get_reg(replacement_reg), state);

            let result_text = dispatch_regex_replace_all(&pattern, &text, &replacement)
                .unwrap_or_else(|| text.clone());
            let result_val = alloc_string_value(state, &result_text)?;
            state.set_reg(dst, result_val);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RegexIsMatch) => {
            // `Regex.is_match(text) -> Bool`. Pre-fix the intercept
            // attempted to read `pattern_val` / `text_val` as numeric
            // StringIds — but Verum Text values arrive as small-string
            // Values or heap-string pointers, never as numeric IDs.
            // For literal patterns the small-string bits sometimes
            // coincided with a real StringId in the module's pool, so
            // exactly those tests passed; every non-literal pattern
            // (`\d+`, anchors, alternation) saw an empty pattern and
            // returned false (audit §A).  Fix: extract strings via the
            // canonical helper.
            let dst = read_reg(state)?;
            let pattern_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;

            let pattern = extract_string(&state.get_reg(pattern_reg), state);
            let text = extract_string(&state.get_reg(text_reg), state);

            let is_match = dispatch_regex_is_match(&pattern, &text);
            state.set_reg(dst, Value::from_bool(is_match));
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::RegexSplit) => {
            // `Regex.split(text) -> List<Text>` — splits the input at
            // every match of the pattern.  Same architectural class as
            // RegexFindAll's pre-fix bug (audit §C/§B).  On pattern
            // compile failure, return a 1-element list containing the
            // input text unchanged (mirrors the noop-on-error policy
            // used by replace_all).
            let dst = read_reg(state)?;
            let pattern_reg = read_reg(state)?;
            let text_reg = read_reg(state)?;

            let pattern = extract_string(&state.get_reg(pattern_reg), state);
            let text = extract_string(&state.get_reg(text_reg), state);

            let result = match dispatch_regex_split(&pattern, &text) {
                Some(parts) => {
                    let mut values: Vec<Value> = Vec::with_capacity(parts.len());
                    for p in &parts {
                        values.push(alloc_string_value(state, p)?);
                    }
                    alloc_list_from_values(state, values)?
                }
                None => {
                    let mut values: Vec<Value> = Vec::with_capacity(1);
                    values.push(alloc_string_value(state, &text)?);
                    alloc_list_from_values(state, values)?
                }
            };
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Shape Manipulation Operations
        // ====================================================================
        Some(TensorSubOpcode::Squeeze) => {
            // Registry wire (T0193): tensor_squeeze(t) — squeeze
            // every size-1 dimension (the .vr surface takes no dim).
            use super::super::super::tensor::tensor_squeeze;

            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = tensor_squeeze(src, None) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Unsqueeze) => {
            // Registry wire (T0193): tensor_unsqueeze(t, dim) — dim
            // arrives in a register, not as an inline byte.
            use super::super::super::tensor::tensor_unsqueeze;

            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let dim = read_operand_i64(state)? as i32;

            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = tensor_unsqueeze(src, dim) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cmp) => {
            // Registry wire (T0193): tensor_cmp(a, b, op) — op code
            // (0=eq 1=ne 2=lt 3=le 4=gt 5=ge) arrives in a register.
            use super::super::super::tensor::{CompareOp, tensor_cmp};

            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let op = match read_tensor_code(state, CompareOp::Ge as u8)? {
                0 => CompareOp::Eq,
                1 => CompareOp::Ne,
                2 => CompareOp::Lt,
                3 => CompareOp::Le,
                4 => CompareOp::Gt,
                5 => CompareOp::Ge,
                _ => unreachable!("checked comparison discriminant"),
            };

            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);

            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a = unsafe { &*a_ptr };
                let b = unsafe { &*b_ptr };
                if let Some(result) = tensor_cmp(a, b, op) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Where) => {
            use super::super::super::tensor::tensor_where;

            let dst = read_reg(state)?;
            let cond_reg = read_reg(state)?;
            let x_reg = read_reg(state)?;
            let y_reg = read_reg(state)?;

            let cond_val = state.get_reg(cond_reg);
            let x_val = state.get_reg(x_reg);
            let y_val = state.get_reg(y_reg);

            let cond_ptr = tensor_handle_ptr(cond_val);
            let x_ptr = tensor_handle_ptr(x_val);
            let y_ptr = tensor_handle_ptr(y_val);

            if !cond_ptr.is_null() && !x_ptr.is_null() && !y_ptr.is_null() {
                let cond = unsafe { &*cond_ptr };
                let x = unsafe { &*x_ptr };
                let y = unsafe { &*y_ptr };
                if let Some(result) = tensor_where(cond, x, y) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Clamp) => {
            use super::super::super::tensor::tensor_clamp;

            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let min_reg = read_reg(state)?;
            let max_reg = read_reg(state)?;

            let src_val = state.get_reg(src_reg);
            let min_val = state.get_reg(min_reg);
            let max_val = state.get_reg(max_reg);

            let src_ptr = tensor_handle_ptr(src_val);
            let min_f = if min_val.is_float() {
                min_val.as_f64()
            } else {
                min_val.as_i64() as f64
            };
            let max_f = if max_val.is_float() {
                max_val.as_f64()
            } else {
                max_val.as_i64() as f64
            };

            if !src_ptr.is_null() {
                let src = unsafe { &*src_ptr };
                if let Some(result) = tensor_clamp(src, min_f, max_f) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cast) => {
            // Registry wire (T0193): tensor_cast(t, dtype) — the
            // dtype id arrives in a register (see DTYPE_* constants
            // in core/intrinsics/tensor.vr).
            use super::super::super::tensor::tensor_cast;

            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let dtype_reg = read_reg(state)?;
            let dtype = scalar_dtype(state.get_reg(dtype_reg))?;
            let source = super::cbgr_helpers::read_live_reference(state, state.get_reg(src_reg))?;
            let owner = state.heap.tensor_owner(source)?;
            // SAFETY: the live owner stores an initialized tensor throughout the conversion.
            let src = unsafe { &*owner.data_ptr().cast::<crate::interpreter::tensor::TensorHandle>() };
            let result = tensor_cast(src, dtype)
                .ok_or_else(|| InterpreterError::InvalidOperand { message: "unsupported tensor dtype conversion".into() })?;
            let carrier = alloc_tensor_value(state, result)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        // ====================================================================
        // Newly wired TensorSubOpcodes (31 ops)
        // ====================================================================
        Some(TensorSubOpcode::Clone) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_clone(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // Registry wire ([dst][arg-regs]; T0193): values come from
        // registers, never from inline immediates — the emitter
        // packs the .vr call's argument registers verbatim.
        Some(TensorSubOpcode::Arange) => {
            // tensor_arange(start, end, step)
            let dst = read_reg(state)?;
            let start = read_operand_f64(state)?;
            let end = read_operand_f64(state)?;
            let step = read_operand_f64(state)?;
            if let Some(result) =
                super::super::super::tensor::tensor_arange(start, end, step, DType::F64)
            {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Linspace) => {
            // tensor_linspace(start, end, steps)
            let dst = read_reg(state)?;
            let start = read_operand_f64(state)?;
            let end = read_operand_f64(state)?;
            let steps = read_operand_i64(state)?.max(0) as usize;
            if let Some(result) =
                super::super::super::tensor::tensor_linspace(start, end, steps, DType::F64)
            {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Identity) => {
            // tensor_eye(n)
            let dst = read_reg(state)?;
            let n = read_operand_i64(state)?.max(0) as usize;
            if let Some(result) = super::super::super::tensor::tensor_identity(n, DType::F64) {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Rand) => {
            // Moded random factory: [dst][mode][args...]
            //   mode 0 → tensor_rand(shape)      uniform [0,1)
            //   mode 1 → tensor_randn(shape)     standard normal
            //   mode 2 → tensor_randint(low, high, shape)
            let dst = read_reg(state)?;
            let mode = read_u8(state)?;
            let result = match mode {
                1 => {
                    let shape = read_operand_shape(state)?;
                    super::super::super::tensor::tensor_randn(&shape, DType::F64)
                }
                2 => {
                    let low = read_operand_i64(state)?;
                    let high = read_operand_i64(state)?;
                    let shape = read_operand_shape(state)?;
                    super::super::super::tensor::tensor_randint(low, high, &shape, DType::I64)
                }
                _ => {
                    let shape = read_operand_shape(state)?;
                    super::super::super::tensor::tensor_rand(&shape, DType::F64)
                }
            };
            if let Some(result) = result {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Dot) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);
            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_h = unsafe { &*a_ptr };
                let b_h = unsafe { &*b_ptr };
                if let Some(result) = super::super::super::tensor::tensor_dot(a_h, b_h) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Outer) => {
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);
            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_h = unsafe { &*a_ptr };
                let b_h = unsafe { &*b_ptr };
                if let Some(result) = super::super::super::tensor::tensor_outer(a_h, b_h) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Lerp) => {
            // Registry wire (T0193): tensor_lerp(a, b, weight) —
            // the weight arrives in a register.
            let dst = read_reg(state)?;
            let a_reg = read_reg(state)?;
            let b_reg = read_reg(state)?;
            let t = read_operand_f64(state)?;
            let a_val = state.get_reg(a_reg);
            let b_val = state.get_reg(b_reg);
            let a_ptr = tensor_handle_ptr(a_val);
            let b_ptr = tensor_handle_ptr(b_val);
            if !a_ptr.is_null() && !b_ptr.is_null() {
                let a_h = unsafe { &*a_ptr };
                let b_h = unsafe { &*b_ptr };
                if let Some(result) = super::super::super::tensor::tensor_lerp(a_h, b_h, t) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Det) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_det(src_handle) {
                    state.set_reg(dst, Value::from_f64(result));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Trace) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_trace(src_handle) {
                    state.set_reg(dst, Value::from_f64(result));
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::BroadcastToShape) => {
            // Registry wire (T0193): tensor_broadcast(t, shape) —
            // the target shape arrives as a List register. This is
            // where TENSOR_BROADCAST / TENSOR_EXPAND /
            // TENSOR_BROADCAST_TO point now (they used to hit the
            // DISTRIBUTED collective-broadcast arm).
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let shape = read_operand_shape(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) =
                    super::super::super::tensor::tensor_broadcast(src_handle, &shape)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Contiguous) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_clone(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::ToDevice) => {
            // Registry wire (T0193): tensor_to_device(t, device) —
            // device id in a register; the CPU interpreter clones.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let _device = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_clone(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(operation @ (TensorSubOpcode::Concat | TensorSubOpcode::Stack)) => {
            let dst = read_reg(state)?;
            let handles = read_operand_tensor_list(state)?;
            let axis_reg = read_reg(state)?;
            let axis = state.get_reg(axis_reg).try_as_i64().ok_or_else(|| InterpreterError::InvalidOperand {
                message: format!("{operation:?} requires an integer axis"),
            })?;
            // The handles refer to live tensor carriers. No allocation or user code
            // runs between reading them and completing this CPU operation.
            let tensors: Vec<_> = handles.iter().map(|&p| unsafe { &*p }).collect();
            let first = tensors.first().ok_or_else(|| InterpreterError::InvalidOperand {
                message: format!("{operation:?} requires at least one tensor"),
            })?;
            let rank = i64::from(first.ndim) + i64::from(operation == TensorSubOpcode::Stack);
            let dimension = if axis < 0 { rank + axis } else { axis };
            if !(0..rank).contains(&dimension) {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("{operation:?} axis {axis} out of range for rank {rank}"),
                });
            }
            use super::super::super::tensor::{tensor_concat, tensor_stack};
            let join = if operation == TensorSubOpcode::Stack { tensor_stack } else { tensor_concat };
            let result = join(&tensors, dimension as usize).ok_or_else(|| InterpreterError::InvalidOperand {
                message: format!("{operation:?} could not join the supplied tensor layouts"),
            })?;
            let carrier = alloc_tensor_value(state, result)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cumulative) => {
            // Registry wire (T0193): tensor_cumulative(t, op, axis)
            // — .vr argument order (op: 0=sum 1=prod; axis < 0
            // walks the flattened tensor).
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let op_byte = read_operand_i64(state)? as u8;
            let axis = read_operand_i64(state)?;
            let op = match op_byte {
                0 => super::super::super::tensor::CumulativeOp::Sum,
                1 => super::super::super::tensor::CumulativeOp::Prod,
                2 => super::super::super::tensor::CumulativeOp::Max,
                _ => super::super::super::tensor::CumulativeOp::Min,
            };
            let axis_opt = if axis < 0 { None } else { Some(axis as i32) };
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) =
                    super::super::super::tensor::tensor_cumulative(src_handle, op, axis_opt)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Split) => {
            // Registry wire (T0193): tensor_split(t, chunks, dim) —
            // chunk count and dim arrive in registers; the result is
            // a List of chunk handles.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let chunks = read_operand_i64(state)?.max(1) as usize;
            let axis = read_operand_i64(state)?.max(0) as usize;
            let sizes = vec![chunks];
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(results) =
                    super::super::super::tensor::tensor_split(src_handle, &sizes, axis)
                {
                    let mut values = Vec::with_capacity(results.len());
                    for r in results {
                        let carrier = alloc_tensor_value(state, r)?;
                        values.push(carrier);
                    }
                    let list = alloc_list_from_values(state, values)?;
                    state.set_reg(dst, list);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SplitAt) => {
            // Registry wire (T0193): tensor_split_at(t, pos, dim) —
            // single dst holding a 2-element List [left, right].
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let pos = read_operand_i64(state)?.max(0) as usize;
            let axis = read_operand_i64(state)?.max(0) as usize;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some((a, b)) =
                    super::super::super::tensor::tensor_split_at(src_handle, pos, axis)
                {
                    let a_carrier = alloc_tensor_value(state, a)?;
                    let b_carrier = alloc_tensor_value(state, b)?;
                    let values = vec![a_carrier, b_carrier];
                    let list = alloc_list_from_values(state, values)?;
                    state.set_reg(dst, list);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Diag) => {
            // Registry wire (T0193): diag(t, k) — k in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let offset = read_operand_i64(state)? as i32;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_diag(src_handle, offset) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Triu) => {
            // Registry wire (T0193): triu(t, k) — k in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let offset = read_operand_i64(state)? as i32;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_triu(src_handle, offset) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Tril) => {
            // Registry wire (T0193): tril(t, k) — k in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let offset = read_operand_i64(state)? as i32;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_tril(src_handle, offset) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Cholesky) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = dispatch_cholesky(src_handle, false) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Einsum) => {
            // Registry wire (T0193): tensor_einsum(expr, tensors) —
            // the equation is a runtime Text register, the operands
            // a List of handles (or one bare handle).
            let dst = read_reg(state)?;
            let expr_reg = read_reg(state)?;
            let handles = read_operand_tensor_list(state)?;
            let equation = extract_string(&state.get_reg(expr_reg), state);
            if handles.is_empty() || equation.is_empty() {
                state.set_reg(dst, Value::nil());
                return Ok(DispatchResult::Continue);
            }
            let refs: Vec<&TensorHandle> = handles.iter().map(|&p| unsafe { &*p }).collect();
            if let Some(result) = dispatch_einsum(&equation, &refs) {
                let carrier = alloc_tensor_value(state, result)?;
                state.set_reg(dst, carrier);
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::MaskedFill) => {
            // Registry wire (T0193): tensor_masked_fill(t, mask,
            // value) — the fill value arrives in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let mask_reg = read_reg(state)?;
            let value = read_operand_f64(state)?;
            let src_val = state.get_reg(src_reg);
            let mask_val = state.get_reg(mask_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let mask_ptr = tensor_handle_ptr(mask_val);
            if !src_ptr.is_null() && !mask_ptr.is_null() {
                let s = unsafe { &*src_ptr };
                let m = unsafe { &*mask_ptr };
                if let Some(result) = super::super::super::tensor::tensor_masked_fill(s, m, value) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::MaskedSelect) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let mask_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let mask_val = state.get_reg(mask_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let mask_ptr = tensor_handle_ptr(mask_val);
            if !src_ptr.is_null() && !mask_ptr.is_null() {
                let s = unsafe { &*src_ptr };
                let m = unsafe { &*mask_ptr };
                if let Some(result) = super::super::super::tensor::tensor_masked_select(s, m) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Nonzero) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) = super::super::super::tensor::tensor_nonzero(src_handle) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::OneHot) => {
            let dst = read_reg(state)?;
            let indices_reg = read_reg(state)?;
            let classes = read_reg(state)?;
            let dtype = read_reg(state)?;
            let dtype = scalar_dtype(state.get_reg(dtype))?;
            let num_classes = state.get_reg(classes).try_as_i64()
                .and_then(|n| usize::try_from(n).ok());
            let value = super::cbgr_helpers::read_live_reference(state, state.get_reg(indices_reg))?;
            let owner = state.heap.tensor_owner(value)?;
            // SAFETY: tensor_owner checks the live managed allocation and its kernel-issued payload.
            let indices = unsafe { &*owner.data_ptr().cast::<TensorHandle>() };
            let result = num_classes.and_then(|n| {
                super::super::super::tensor::tensor_one_hot(indices, n, dtype)
            }).ok_or_else(|| InterpreterError::InvalidOperand {
                message: "one-hot encoding requires a vector of valid class indices and a supported output shape".into(),
            })?;
            let carrier = alloc_tensor_value(state, result)?;
            state.set_reg(dst, carrier);
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::GetScalar) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(scalar) = src_handle.get_scalar_f64() {
                    state.set_reg(dst, Value::from_f64(scalar));
                } else {
                    state.set_reg(dst, Value::from_f64(0.0));
                }
            } else {
                state.set_reg(dst, Value::from_f64(0.0));
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::SetScalar) => {
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let value = read_f64(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(mut result) = super::super::super::tensor::tensor_clone(src_handle) {
                    if result.numel > 0 {
                        let data_ptr = result.data_ptr_f64_mut();
                        if !data_ptr.is_null() {
                            unsafe {
                                *data_ptr = value;
                            }
                        }
                    }
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::Index) => {
            // Moded registry wire (T0193): [dst][mode][...]
            //   mode 0 → tensor_index(t, indices):        select
            //            along axis 0 by an index tensor
            //   mode 1 → tensor_index_select(t, dim, indices)
            let dst = read_reg(state)?;
            let mode = read_u8(state)?;
            let src_reg = read_reg(state)?;
            let (axis, index_reg) = if mode == 1 {
                let dim = read_operand_i64(state)?.max(0) as usize;
                (dim, read_reg(state)?)
            } else {
                (0usize, read_reg(state)?)
            };
            let src_val = state.get_reg(src_reg);
            let idx_val = state.get_reg(index_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            let idx_ptr = tensor_handle_ptr(idx_val);
            if !src_ptr.is_null() && !idx_ptr.is_null() {
                let s = unsafe { &*src_ptr };
                let i = unsafe { &*idx_ptr };
                if let Some(result) = super::super::super::tensor::tensor_index_select(s, i, axis) {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        Some(TensorSubOpcode::LeakyRelu) => {
            // Registry wire (T0193): leaky_relu(t, slope) — the
            // slope arrives in a register.
            let dst = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let alpha = read_operand_f64(state)?;
            let src_val = state.get_reg(src_reg);
            let src_ptr = tensor_handle_ptr(src_val);
            if !src_ptr.is_null() {
                let src_handle = unsafe { &*src_ptr };
                if let Some(result) =
                    super::super::super::tensor::tensor_leaky_relu(src_handle, alpha)
                {
                    let carrier = alloc_tensor_value(state, result)?;
                    state.set_reg(dst, carrier);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // TensorExtSubOpcode fallback — check extended tensor ops
        // ================================================================
        //
        // Two emission paths feed into this arm:
        //
        //   (a) Direct dispatch — the codegen emits TensorExtended with
        //       sub_op = TensorExtSubOpcode value (e.g. RmsNorm = 0x01).
        //       `TensorSubOpcode::from_byte` rejects (no overlap in the
        //       0x01..=0x09 reserved band) and we drop here with
        //       `sub_op_byte` already holding the right value.
        //
        //   (b) 0xFF-marker dispatch — `emit_intrinsic_tensor_ext_extended`
        //       (the path used by `regex_find` / `regex_replace` /
        //       `regex_captures`, plus other entry-point intrinsics whose
        //       enum value would collide with a TensorSubOpcode) emits
        //       TensorExtended with `sub_op: 0xFF` and packs the actual
        //       `ext_sub_op` value as the FIRST operand byte. We
        //       recognise the marker and consume that byte here so the
        //       arms below see the canonical ext-op value via
        //       `ext_sub_op`.
        //
        // Pre-fix this branch read `TensorExtSubOpcode::from_byte(sub_op_byte)`
        // directly even when `sub_op_byte == 0xFF`, missing every
        // 0xFF-marker dispatch. `regex_find` / `regex_replace` /
        // `regex_captures` then silently never reached their handlers
        // — the user-side then panicked at pattern-match destructure
        // (audit text/regex §D / §E and partial §A surface).
        _ => {
            let ext_op = TensorExtSubOpcode::from_byte(sub_op_byte);
            match ext_op {
                Some(TensorExtSubOpcode::RmsNorm) => {
                    // Registry wire (T0193): tensor_rms_norm(t, weight)
                    // — weight is a plain register (nil ptr → no gamma);
                    // eps is the standard 1e-5.
                    let dst = read_reg(state)?;
                    let input_reg = read_reg(state)?;
                    let gamma_reg = Some(read_reg(state)?);
                    let eps = 1e-5f64;

                    let input_val = state.get_reg(input_reg);
                    let input_ptr = tensor_handle_ptr(input_val);

                    if !input_ptr.is_null() {
                        let input_handle = unsafe { &*input_ptr };
                        // Resolve optional gamma tensor
                        let gamma_handle: Option<&TensorHandle> = gamma_reg.and_then(|g_reg| {
                            let g_val = state.get_reg(g_reg);
                            let g_ptr = tensor_handle_ptr(g_val);
                            if !g_ptr.is_null() {
                                Some(unsafe { &*g_ptr })
                            } else {
                                None
                            }
                        });
                        // Delegate to tensor_rms_norm helper
                        if let Some(result) = super::super::super::tensor::tensor_rms_norm(
                            input_handle,
                            gamma_handle,
                            eps,
                        ) {
                            let carrier = alloc_tensor_value(state, result)?;
                            state.set_reg(dst, carrier);
                        } else {
                            state.set_reg(dst, Value::nil());
                        }
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::FlashAttention) => {
                    // Registry wire (T0193):
                    // tensor_flash_attention(q, k, v) — scaled
                    // dot-product attention softmax(Q·Kᵀ/√d_k)·V,
                    // non-causal, no mask (the extended surface is
                    // tracked under the T0179 epic).
                    let dst = read_reg(state)?;
                    let q_reg = read_reg(state)?;
                    let k_reg = read_reg(state)?;
                    let v_reg = read_reg(state)?;
                    let _mask_reg: Option<crate::instruction::Reg> = None;
                    let causal = false;

                    let q_val = state.get_reg(q_reg);
                    let k_val = state.get_reg(k_reg);
                    let v_val = state.get_reg(v_reg);
                    let scale_val = {
                        let q_probe = tensor_handle_ptr(q_val);
                        if q_probe.is_null() {
                            1.0
                        } else {
                            let q = unsafe { &*q_probe };
                            let d_k = if q.ndim > 1 { q.shape[1] } else { 1 };
                            1.0 / (d_k.max(1) as f64).sqrt()
                        }
                    };

                    let q_ptr = tensor_handle_ptr(q_val);
                    let k_ptr = tensor_handle_ptr(k_val);
                    let v_ptr = tensor_handle_ptr(v_val);

                    if !q_ptr.is_null() && !k_ptr.is_null() && !v_ptr.is_null() {
                        let q = unsafe { &*q_ptr };
                        let k = unsafe { &*k_ptr };
                        let v = unsafe { &*v_ptr };

                        let seq_len = q.shape[0];
                        let d_k = if q.ndim > 1 { q.shape[1] } else { 1 };
                        let v_dim = if v.ndim > 1 { v.shape[1] } else { 1 };

                        // Work with f64 for computation (cast from source dtype)
                        let q_data = q.data_ptr_f64();
                        let k_data = k.data_ptr_f64();
                        let v_data = v.data_ptr_f64();

                        // Compute Q * K^T (seq_len x seq_len attention scores)
                        let mut scores = vec![0.0f64; seq_len * seq_len];
                        unsafe {
                            for i in 0..seq_len {
                                for j in 0..seq_len {
                                    if causal && j > i {
                                        scores[i * seq_len + j] = f64::NEG_INFINITY;
                                        continue;
                                    }
                                    let mut dot = 0.0;
                                    for dk in 0..d_k {
                                        let qi = if i * d_k + dk < q.numel {
                                            *q_data.add(i * d_k + dk)
                                        } else {
                                            0.0
                                        };
                                        let kj = if j * d_k + dk < k.numel {
                                            *k_data.add(j * d_k + dk)
                                        } else {
                                            0.0
                                        };
                                        dot += qi * kj;
                                    }
                                    scores[i * seq_len + j] = dot * scale_val;
                                }
                            }

                            // Apply mask if provided
                            if let Some(m_reg) = _mask_reg {
                                let m_val = state.get_reg(m_reg);
                                let m_ptr = tensor_handle_ptr(m_val);
                                if !m_ptr.is_null() {
                                    let mask = &*m_ptr;
                                    let mask_data = mask.data_ptr_f64();
                                    for (i, s) in scores.iter_mut().enumerate() {
                                        if i < mask.numel && *mask_data.add(i) == 0.0 {
                                            *s = f64::NEG_INFINITY;
                                        }
                                    }
                                }
                            }
                        }

                        // Softmax per row
                        for i in 0..seq_len {
                            let row_start = i * seq_len;
                            let row_end = row_start + seq_len;
                            let row = &mut scores[row_start..row_end];
                            let max_val = row.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
                            let sum: f64 = row.iter().map(|&x| (x - max_val).exp()).sum();
                            if sum > 0.0 {
                                for x in row.iter_mut() {
                                    *x = (*x - max_val).exp() / sum;
                                }
                            }
                        }

                        // Multiply by V: result[i] = sum_j scores[i][j] * V[j]
                        if let Some(result) = TensorHandle::zeros(&[seq_len, v_dim], q.dtype) {
                            if let Some(ref dst_data) = result.data {
                                unsafe {
                                    let out_ptr = (*dst_data.as_ptr()).as_mut_ptr() as *mut f64;
                                    for i in 0..seq_len {
                                        for j in 0..seq_len {
                                            let s = scores[i * seq_len + j];
                                            for d in 0..v_dim {
                                                let vj = if j * v_dim + d < v.numel {
                                                    *v_data.add(j * v_dim + d)
                                                } else {
                                                    0.0
                                                };
                                                *out_ptr.add(i * v_dim + d) += s * vj;
                                            }
                                        }
                                    }
                                }
                            }
                            let carrier = alloc_tensor_value(state, result)?;
                            state.set_reg(dst, carrier);
                        } else {
                            state.set_reg(dst, Value::nil());
                        }
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::Fft) => {
                    // Registry wire (T0193): tensor_fft(t) — forward
                    // transform over the (last) dimension.
                    let dst = read_reg(state)?;
                    let src_reg = read_reg(state)?;
                    let inverse = false;

                    let src_val = state.get_reg(src_reg);
                    let src_ptr = tensor_handle_ptr(src_val);

                    if !src_ptr.is_null() {
                        let src = unsafe { &*src_ptr };
                        let n = src.numel;
                        if n == 0 {
                            state.set_reg(dst, Value::nil());
                        } else if inverse {
                            // Use existing dispatch_irfft helper
                            if let Some(result) = dispatch_irfft(src, n) {
                                let carrier = alloc_tensor_value(state, result)?;
                                state.set_reg(dst, carrier);
                            } else {
                                state.set_reg(dst, Value::nil());
                            }
                        } else {
                            // Use existing dispatch_rfft helper
                            if let Some(result) = dispatch_rfft(src, n) {
                                let carrier = alloc_tensor_value(state, result)?;
                                state.set_reg(dst, carrier);
                            } else {
                                state.set_reg(dst, Value::nil());
                            }
                        }
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::Scatter) => {
                    // Registry wire (T0193):
                    // tensor_scatter(t, dim, indices, src) — the .vr
                    // argument order; assign mode.
                    let dst = read_reg(state)?;
                    let src_reg = read_reg(state)?;
                    let axis = read_operand_i64(state)?.max(0) as u8;
                    let index_reg = read_reg(state)?;
                    let values_reg = read_reg(state)?;
                    let _mode = 0u8; // 0=assign, 1=add, 2=mul

                    let src_val = state.get_reg(src_reg);
                    let index_val = state.get_reg(index_reg);
                    let values_val = state.get_reg(values_reg);
                    let src_ptr = tensor_handle_ptr(src_val);
                    let index_ptr = tensor_handle_ptr(index_val);
                    let values_ptr = tensor_handle_ptr(values_val);

                    if !src_ptr.is_null() && !index_ptr.is_null() && !values_ptr.is_null() {
                        let src = unsafe { &*src_ptr };
                        let index = unsafe { &*index_ptr };
                        let values = unsafe { &*values_ptr };

                        // Clone src into mutable result, then scatter values into it
                        if let Some(mut result) = tensor_clone(src) {
                            let _ = super::super::super::tensor::tensor_scatter(
                                &mut result,
                                values,
                                index,
                                axis as usize,
                            );
                            let carrier = alloc_tensor_value(state, result)?;
                            state.set_reg(dst, carrier);
                        } else {
                            state.set_reg(dst, Value::nil());
                        }
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::ContiguousView) => {
                    // Contiguous view: dst, src — return a contiguous copy
                    let dst = read_reg(state)?;
                    let src_reg = read_reg(state)?;

                    let src_val = state.get_reg(src_reg);
                    let src_ptr = tensor_handle_ptr(src_val);

                    if !src_ptr.is_null() {
                        let src = unsafe { &*src_ptr };
                        if let Some(result) = tensor_clone(src) {
                            let carrier = alloc_tensor_value(state, result)?;
                            state.set_reg(dst, carrier);
                        } else {
                            state.set_reg(dst, Value::nil());
                        }
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::RandomU64) => {
                    // Random u64: dst
                    let dst = read_reg(state)?;
                    // Use a simple xorshift64 PRNG
                    use std::time::SystemTime;
                    let seed = SystemTime::now()
                        .duration_since(SystemTime::UNIX_EPOCH)
                        .map(|d| d.as_nanos() as u64)
                        .unwrap_or(42);
                    // xorshift64
                    let mut x = seed;
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    state.set_reg(dst, Value::from_i64(x as i64));
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::RandomFloat) => {
                    // Random float: dst, low, high
                    let dst = read_reg(state)?;
                    let low_reg = read_reg(state)?;
                    let high_reg = read_reg(state)?;
                    let low = state.get_reg(low_reg).as_f64();
                    let high = state.get_reg(high_reg).as_f64();
                    // Simple PRNG for random float in [low, high)
                    use std::time::SystemTime;
                    let seed = SystemTime::now()
                        .duration_since(SystemTime::UNIX_EPOCH)
                        .map(|d| d.as_nanos() as u64)
                        .unwrap_or(42);
                    let mut x = seed;
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    let normalized = (x as f64) / (u64::MAX as f64); // [0, 1)
                    let result = low + normalized * (high - low);
                    state.set_reg(dst, Value::from_f64(result));
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::GlobalAllocator) => {
                    // Return a global allocator handle (stub: integer ID)
                    let dst = read_reg(state)?;
                    state.set_reg(dst, Value::from_i64(1)); // Allocator ID 1 (global)
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::MemNewId) => {
                    // Allocate new memory ID (incrementing counter)
                    let dst = read_reg(state)?;
                    // Use a simple atomic counter
                    static NEXT_MEM_ID: std::sync::atomic::AtomicI64 =
                        std::sync::atomic::AtomicI64::new(1);
                    let id = NEXT_MEM_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    state.set_reg(dst, Value::from_i64(id));
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::MemAllocTensor) => {
                    // Allocate tensor with shape/dtype: dst, shape_reg, dtype
                    let dst = read_reg(state)?;
                    let shape_reg = read_reg(state)?;
                    let dtype_byte = read_u8(state)?;

                    let shape_val = state.get_reg(shape_reg);
                    let shape_ptr = tensor_handle_ptr(shape_val);

                    let shape: Vec<usize> = if !shape_ptr.is_null() {
                        let sh = unsafe { &*shape_ptr };
                        let n = sh.shape[0];
                        let dp = sh.data_ptr_f64();
                        (0..n).map(|i| unsafe { *dp.add(i) } as usize).collect()
                    } else {
                        vec![1]
                    };

                    let dtype = DType::from_type_id(dtype_byte);
                    if let Some(result) = TensorHandle::zeros(&shape, dtype) {
                        let carrier = alloc_tensor_value(state, result)?;
                        state.set_reg(dst, carrier);
                    } else {
                        state.set_reg(dst, Value::nil());
                    }
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::RegexFind) => {
                    // `Regex.find(text) -> Maybe<Text>` — first match.
                    // Encode Maybe<Text> via canonical make_some_value /
                    // make_none_value helpers. Pre-fix wrote
                    // `Value::nil()` for both Some and None branches;
                    // user-side then panicked at pattern-match
                    // destructure (audit text/regex §D).
                    let dst = read_reg(state)?;
                    let pattern_reg = read_reg(state)?;
                    let text_reg = read_reg(state)?;
                    let pattern = extract_string(&state.get_reg(pattern_reg), state);
                    let text = extract_string(&state.get_reg(text_reg), state);
                    let result = match dispatch_regex_find(&pattern, &text) {
                        Some(m) => {
                            let s = alloc_string_value(state, &m)?;
                            make_some_value(state, s)?
                        }
                        None => make_none_value(state)?,
                    };
                    state.set_reg(dst, result);
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::RegexReplace) => {
                    // `Regex.replace(text, replacement) -> Text` — first
                    // match only. Mirror RegexReplaceAll's noop-on-error
                    // policy.
                    let dst = read_reg(state)?;
                    let pattern_reg = read_reg(state)?;
                    let text_reg = read_reg(state)?;
                    let replacement_reg = read_reg(state)?;
                    let pattern = extract_string(&state.get_reg(pattern_reg), state);
                    let text = extract_string(&state.get_reg(text_reg), state);
                    let replacement =
                        extract_string(&state.get_reg(replacement_reg), state);
                    let result_text = dispatch_regex_replace(&pattern, &text, &replacement)
                        .unwrap_or_else(|| text.clone());
                    let result_val = alloc_string_value(state, &result_text)?;
                    state.set_reg(dst, result_val);
                    Ok(DispatchResult::Continue)
                }

                Some(TensorExtSubOpcode::RegexCaptures) => {
                    // `Regex.captures(text) -> Maybe<List<Text>>` — first
                    // match's capture groups ordered as `[whole, g1, g2,
                    // …]`. Non-participating groups become empty strings
                    // (canonical Rust regex convention preserved at the
                    // bridge layer).
                    let dst = read_reg(state)?;
                    let pattern_reg = read_reg(state)?;
                    let text_reg = read_reg(state)?;
                    let pattern = extract_string(&state.get_reg(pattern_reg), state);
                    let text = extract_string(&state.get_reg(text_reg), state);
                    let result = match dispatch_regex_captures(&pattern, &text) {
                        Some(caps) => {
                            let mut values: Vec<Value> = Vec::with_capacity(caps.len());
                            for c in &caps {
                                values.push(alloc_string_value(state, c)?);
                            }
                            let list = alloc_list_from_values(state, values)?;
                            make_some_value(state, list)?
                        }
                        None => make_none_value(state)?,
                    };
                    state.set_reg(dst, result);
                    Ok(DispatchResult::Continue)
                }

                // #12 / P3.2 — atomic permission assert.
                // Read scope_tag (u8 immediate) and target_id (u64
                // packed into Int register). On Allow proceeds
                // silently; on Deny raises a runtime panic with a
                // PermissionDenied message that catch frames can
                // intercept as a typed exception.
                //

                // Auto-emitted by codegen before tagged-intrinsic
                // calls so the gate is mandatory at the bytecode
                // level — opt-in invocations of check_permission
                // remain available for code that wants to surface
                // a typed Result instead of a panic.
                Some(TensorExtSubOpcode::PermissionAssert) => {
                    use crate::interpreter::permission::PermissionScope;
                    let scope_byte = read_u8(state)?;
                    let target_reg = read_reg(state)?;
                    let target_val = state.get_reg(target_reg);
                    let target_id = if target_val.is_int() {
                        target_val.as_i64() as u64
                    } else {
                        0
                    };
                    let scope = match scope_byte {
                        0 => PermissionScope::Syscall,
                        1 => PermissionScope::FileSystem,
                        2 => PermissionScope::Network,
                        3 => PermissionScope::Process,
                        4 => PermissionScope::Memory,
                        5 => PermissionScope::Cryptography,
                        6 => PermissionScope::Time,
                        // Unknown scope tag → conservative: treat
                        // as Syscall so a malformed call site
                        // errs on stronger gating, not weaker.
                        _ => PermissionScope::Syscall,
                    };
                    crate::interpreter::permission::assert_permission(state, scope, target_id)?;
                    Ok(DispatchResult::Continue)
                }

                // #12 / P3.2 — wire-level bridge to PermissionRouter.
                // Read scope_tag (u32 packed into Int) and target_id
                // (u64 packed into Int), route through
                // `state.check_permission`, write back 0 (Allow) or
                // 1 (Deny). The router itself holds the warm-path
                // cache so repeats hit ≤2ns regardless of scope.
                Some(TensorExtSubOpcode::PermissionCheckWire) => {
                    use crate::interpreter::permission::{PermissionDecision, PermissionScope};
                    let dst = read_reg(state)?;
                    let scope_reg = read_reg(state)?;
                    let target_reg = read_reg(state)?;
                    let scope_val = state.get_reg(scope_reg);
                    let target_val = state.get_reg(target_reg);

                    // Decode scope tag — values outside the known
                    // enum collapse to Syscall (the most-restricted
                    // namespace) so a malformed callsite errs on
                    // the side of stronger gating rather than
                    // weaker.
                    let scope_tag = if scope_val.is_int() {
                        scope_val.as_i64() as u32
                    } else {
                        0
                    };
                    let scope = match scope_tag {
                        0 => PermissionScope::Syscall,
                        1 => PermissionScope::FileSystem,
                        2 => PermissionScope::Network,
                        3 => PermissionScope::Process,
                        4 => PermissionScope::Memory,
                        5 => PermissionScope::Cryptography,
                        6 => PermissionScope::Time,
                        _ => PermissionScope::Syscall,
                    };
                    let target_id = if target_val.is_int() {
                        target_val.as_i64() as u64
                    } else {
                        0
                    };

                    let decision = state.check_permission(scope, target_id);
                    let tag: i64 = match decision {
                        PermissionDecision::Allow => 0,
                        PermissionDecision::Deny => 1,
                    };
                    state.set_reg(dst, Value::from_i64(tag));
                    Ok(DispatchResult::Continue)
                }

                // #101 — read a single PermissionRouterStats
                // field. Selectors mirror the field order in
                // PermissionRouterStats; out-of-range
                // collapses to 0 so version-skew between
                // callers and runtime fails open instead of
                // panicking.
                Some(TensorExtSubOpcode::PermissionStatsRead) => {
                    let dst = read_reg(state)?;
                    let selector_reg = read_reg(state)?;
                    let selector_val = state.get_reg(selector_reg);
                    let selector = if selector_val.is_int() {
                        selector_val.as_i64() as u32
                    } else {
                        0
                    };
                    let stats = state.permission_router.stats;
                    let value: u64 = match selector {
                        0 => stats.total,
                        1 => stats.last_entry_hits,
                        2 => stats.map_hits,
                        3 => stats.policy_invocations,
                        4 => stats.denials,
                        _ => 0,
                    };
                    state.set_reg(dst, Value::from_i64(value as i64));
                    Ok(DispatchResult::Continue)
                }

                // #101 — clear all stats (cache itself preserved).
                Some(TensorExtSubOpcode::PermissionStatsClear) => {
                    let dst = read_reg(state)?;
                    state.permission_router.stats =
                        crate::interpreter::permission::PermissionRouterStats::default();
                    state.set_reg(dst, Value::unit());
                    Ok(DispatchResult::Continue)
                }

                None => Err(InterpreterError::NotImplemented {
                    feature: "tensor sub-opcode",
                    opcode: Some(Opcode::TensorExtended),
                }),
            }
        }
    }
}

// ============================================================================
// Register-operand helpers (T0193)
// ============================================================================
// The registry emitter packs `[dst][arg-regs...]` — every value an
// arm needs lives in a register. These helpers read them with the
// NaN-box-tolerant conversions the FromArgs arms already used
// inline, so re-shaped arms stay small.

/// Both wire encodings consume four live tensor owners in the same order.
pub(super) fn quantized_matmul_operands(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    use crate::interpreter::{heap::Object, kernel::dispatch_quantized_matmul, tensor::TensorHandle};
    let dst = read_reg(state)?;
    let operand = |state: &mut InterpreterState| -> InterpreterResult<Object> {
        let reg = read_reg(state)?;
        let value = super::cbgr_helpers::read_live_reference(state, state.get_reg(reg))?;
        state.heap.tensor_owner(value)
    };
    let owners = [operand(state)?, operand(state)?, operand(state)?, operand(state)?];
    let [input, weight, scale, zero_point] = owners.each_ref().map(|owner| {
        // SAFETY: tensor_owner checks the live managed allocation and its kernel-issued payload.
        unsafe { &*owner.data_ptr().cast::<TensorHandle>() }
    });
    let result = dispatch_quantized_matmul(input, weight, scale, zero_point)
        .ok_or_else(|| InterpreterError::InvalidOperand {
            message: "incompatible quantized matrix dimensions or element types".into(),
        })?;
    let carrier = alloc_tensor_value(state, result)?;
    state.set_reg(dst, carrier);
    Ok(DispatchResult::Continue)
}

fn scalar_dtype(value: Value) -> InterpreterResult<crate::interpreter::tensor::DType> {
    value.try_as_i64()
        .and_then(|code| u8::try_from(code).ok())
        .and_then(crate::interpreter::tensor::DType::from_byte)
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "invalid tensor element dtype".into() })
}

/// Operation families use contiguous discriminants in the checked instruction table.
fn read_tensor_code(state: &mut InterpreterState, last: u8) -> InterpreterResult<u8> {
    let reg = read_reg(state)?;
    state.get_reg(reg).try_as_i64()
        .and_then(|code| u8::try_from(code).ok())
        .filter(|&code| code <= last)
        .ok_or_else(|| InterpreterError::InvalidOperand { message: "invalid tensor operation code".into() })
}

/// Reads the next operand register from the stream, then its Value
/// as f64. (Two steps because `read_reg` needs `&mut state`.)
fn read_operand_f64(state: &mut InterpreterState) -> InterpreterResult<f64> {
    let r = read_reg(state)?;
    Ok(reg_f64(state, r))
}

/// Reads the next operand register, then its Value as i64.
fn read_operand_i64(state: &mut InterpreterState) -> InterpreterResult<i64> {
    let r = read_reg(state)?;
    Ok(reg_i64(state, r))
}

/// Reads the next operand register, then extracts a shape list.
fn read_operand_shape(state: &mut InterpreterState) -> InterpreterResult<verum_common::List<usize>> {
    let r = read_reg(state)?;
    extract_shape_from_register(state, r)
}

/// Reads the next operand register, then extracts an f64 list.
fn read_operand_f64_list(state: &mut InterpreterState) -> InterpreterResult<verum_common::List<f64>> {
    let r = read_reg(state)?;
    extract_f64_list_from_register(state, r)
}

/// Reads the next operand register, then extracts tensor handles.
fn read_operand_tensor_list(
    state: &mut InterpreterState,
) -> InterpreterResult<verum_common::List<*mut crate::interpreter::tensor::TensorHandle>> {
    use crate::interpreter::tensor::TensorHandle;
    use super::cbgr_helpers::read_live_reference;

    let reg = read_reg(state)?;
    let value = read_live_reference(state, state.get_reg(reg))?;
    if let Ok(owner) = state.heap.tensor_owner(value) {
        return Ok(verum_common::List::from_iter([owner.data_ptr().cast::<TensorHandle>()]));
    }
    read_tensor_sequence(
        state, value, "expected a tensor or a live sequence of tensor storage",
        check_tensor_sequence_length::<*mut TensorHandle>,
        |item| {
            let item = read_live_reference(state, item)?;
            Ok(state.heap.tensor_owner(item)?.data_ptr().cast::<TensorHandle>())
        },
    )
}

/// Reads a register's Value as f64 (accepts Float, Int, Bool).
fn reg_f64(state: &InterpreterState, reg: crate::instruction::Reg) -> f64 {
    let v = state.get_reg(reg);
    if v.is_float() {
        v.as_f64()
    } else if v.is_bool() {
        v.as_bool() as i64 as f64
    } else {
        v.as_i64() as f64
    }
}

/// Reads a register's Value as i64 (accepts Int, Float, Bool).
fn reg_i64(state: &InterpreterState, reg: crate::instruction::Reg) -> i64 {
    let v = state.get_reg(reg);
    if v.is_float() {
        v.as_f64() as i64
    } else if v.is_bool() {
        v.as_bool() as i64
    } else {
        v.as_i64()
    }
}
