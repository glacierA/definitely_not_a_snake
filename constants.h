#ifndef CONSTANTS_H
#define CONSTANTS_H
#include <stdlib.h>
#include <stdint.h>

static const uint64_t NUM_TAG_MASK = 0x0000000000000001;
static const uint64_t BOOL_TAG_MASK = 0x000000000000000F;
static const uint64_t TUPLE_TAG_MASK = 0x000000000000000F;
static const uint64_t CLOSURE_TAG_MASK = 0x000000000000000F;
static const uint64_t FWD_PTR_TAG_MASK = 0x000000000000000F;
static const uint64_t VARIANT_TAG_MASK = 0x000000000000000F;
static const uint64_t NUM_TAG = 0x0000000000000000;
static const uint64_t BOOL_TAG = 0x000000000000000F;
static const uint64_t TUPLE_TAG = 0x0000000000000001;
static const uint64_t CLOSURE_TAG = 0x0000000000000005;
static const uint64_t FWD_PTR_TAG = 0x0000000000000003;
static const uint64_t VARIANT_TAG = 0x0000000000000007;
static const uint64_t BOOL_TRUE = 0xFFFFFFFFFFFFFFFF;
static const uint64_t BOOL_FALSE = 0x7FFFFFFFFFFFFFFF;
static const uint64_t NIL = ((uint64_t)NULL | TUPLE_TAG);

static const uint64_t ERR_COMP_NOT_NUM = 1;
static const uint64_t ERR_ARITH_NOT_NUM = 2;
static const uint64_t ERR_LOGIC_NOT_BOOL = 3;
static const uint64_t ERR_IF_NOT_BOOL = 4;
static const uint64_t ERR_OVERFLOW = 5;
static const uint64_t ERR_GET_NOT_TUPLE = 6;
static const uint64_t ERR_GET_LOW_INDEX = 7;
static const uint64_t ERR_GET_HIGH_INDEX = 8;
static const uint64_t ERR_GET_NOT_NUM = 9;
static const uint64_t ERR_NIL_DEREF = 10;
static const uint64_t ERR_OUT_OF_MEMORY = 11;
static const uint64_t ERR_SET_NOT_TUPLE = 12;
static const uint64_t ERR_SET_LOW_INDEX = 13;
static const uint64_t ERR_SET_NOT_NUM = 14;
static const uint64_t ERR_SET_HIGH_INDEX = 15;
static const uint64_t ERR_CALL_NOT_CLOSURE = 16;
static const uint64_t ERR_CALL_ARITY_ERR = 17;
static const uint64_t ERR_WRONG_DESTRUCTURE_SIZE = 18;

#endif