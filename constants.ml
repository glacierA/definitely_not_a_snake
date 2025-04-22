open Assembly
open Types

let keywords = ["let"; "type"; "def"]

let built_in_helpers = ["?print"; "?input"; "?print_stack"; "?equal"; "?try_gc"; "?set_stack_bottom"]

let built_in_functions = ["print"; "equal"]

let generic_type = TyVar "$tau1"

let built_in_types =
  [ ("?print", TyArr ([generic_type], generic_type));
    ("?equal", TyArr ([generic_type; generic_type], TyBool)) ]
;;

let const_true = HexConst 0xFFFFFFFFFFFFFFFFL

let const_false = HexConst 0x7FFFFFFFFFFFFFFFL

let const_nil = HexConst 0x0000000000000001L

let bool_mask = HexConst 0x8000000000000000L

let bool_tag = 0x000000000000000FL

let bool_tag_mask = 0x00000000000000FL

let num_tag = 0x0000000000000000L

let num_tag_mask = 0x0000000000000001L

let tuple_tag = 0x0000000000000001L

let tuple_tag_mask = 0x000000000000000FL

let closure_tag = 0x0000000000000005L

let closure_tag_mask = 0x000000000000000FL

let variant_tag = 0x0000000000000007L

let variant_tag_mask = 0x000000000000000FL

let first_six_args_registers = [RDI; RSI; RDX; RCX; R8; R9]

let usable_registers = [R10; R12; R13; R14; RBX]

let first_function_arg = RegOffset (2, RBP)

let heap_reg = R15

let heap_end_reg = R14

let scratch_reg = R11

let err_function = "?error"

let err_COMP_NOT_NUM = "error_comp_not_number"

let err_ARITH_NOT_NUM = "error_arith_not_number"

let err_LOGIC_NOT_BOOL = "error_logic_not_bool"

let err_IF_NOT_BOOL = "error_if_not_bool"

let err_OVERFLOW = "error_overflow"

let err_GET_NOT_TUPLE = "error_get_not_tuple"

let err_GET_LOW_INDEX = "error_get_low_index"

let err_GET_HIGH_INDEX = "error_get_high_index"

let err_GET_NOT_NUM = "error_get_not_num"

let err_NIL_DEREF = "error_nil_deref"

let err_OUT_OF_MEMORY = "error_out_of_memory"

let err_SET_NOT_TUPLE = "error_set_not_tuple"

let err_SET_LOW_INDEX = "error_set_low_index"

let err_SET_NOT_NUM = "error_set_not_num"

let err_SET_HIGH_INDEX = "error_set_high_index"

let err_CALL_NOT_CLOSURE = "error_call_not_closure"

let err_CALL_ARITY_ERR = "error_call_arity_error"

let err_WRONG_DESTRUCTURE_SIZE = "error_wrong_destructure_size"

let error_table =
  [ (err_COMP_NOT_NUM, 1L);
    (err_ARITH_NOT_NUM, 2L);
    (err_LOGIC_NOT_BOOL, 3L);
    (err_IF_NOT_BOOL, 4L);
    (err_OVERFLOW, 5L);
    (err_GET_NOT_TUPLE, 6L);
    (err_GET_LOW_INDEX, 7L);
    (err_GET_HIGH_INDEX, 8L);
    (err_GET_NOT_NUM, 9L);
    (err_NIL_DEREF, 10L);
    (err_OUT_OF_MEMORY, 11L);
    (err_SET_NOT_TUPLE, 12L);
    (err_SET_LOW_INDEX, 13L);
    (err_SET_NOT_NUM, 14L);
    (err_SET_HIGH_INDEX, 15L);
    (err_CALL_NOT_CLOSURE, 16L);
    (err_CALL_ARITY_ERR, 17L);
    (err_WRONG_DESTRUCTURE_SIZE, 18L) ]
;;
