#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include "constants.h"
#include "gc.h"

typedef uint64_t SNAKEVAL;

#define RETURN_IF_FWD_PTR(garter_val_addr, tag)            \
                                                           \
  {                                                        \
    uint64_t *addr = (uint64_t *)(val - CLOSURE_TAG);      \
    uint64_t heap_val = (*addr) - tag;                     \
    if ((heap_val & FWD_PTR_TAG_MASK) == FWD_PTR_TAG)      \
    {                                                      \
      uint64_t heap_val_ptr = (heap_val - FWD_PTR_TAG);    \
      *garter_val_addr = ((heap_val - FWD_PTR_TAG) + tag); \
      return heap_top;                                     \
    }                                                      \
  }
void printHelp(FILE *out, SNAKEVAL val);
extern uint64_t tupleCounter;
extern uint64_t *STACK_BOTTOM;
extern uint64_t *FROM_S;
extern uint64_t *FROM_E;
extern uint64_t *TO_S;
extern uint64_t *TO_E;

void naive_print_heap(uint64_t *heap, uint64_t *heap_end)
{
  printf("In naive_print_heap from %p to %p\n", heap, heap_end);
  for (uint64_t i = 0; i < (uint64_t)(heap_end - heap); i += 1)
  {
    printf("  %ld/%p: %p (%ld)\n", i, (heap + i), (uint64_t *)(*(heap + i)), *(heap + i));
  }
}

// Implement the functions below

void smarter_print_heap(uint64_t *from_start, uint64_t *from_end, uint64_t *to_start, uint64_t *to_end)
{
  // Print out the entire heap (both semispaces), and
  // try to print values readably when possible
}

void move_old_heap_values(uint64_t num_values, uint64_t *addr, uint64_t *new_heap_addr)
{
  for (int idx = 0; idx < num_values; idx++)
  {
    uint64_t free_var = addr[idx];
    new_heap_addr[idx] = free_var;
  }
}

uint64_t *copy_new_heap_values(int num_elements, uint64_t *heap_top, uint64_t *new_heap_addr)
{
  for (int idx = 0; idx < num_elements; idx++)
  {
    heap_top = copy_if_needed(&new_heap_addr[idx], heap_top);
  }
  return heap_top;
}
int maybe_add_padding(int num)
{
  if (num % 2 == 1)
  {
    return num + 1;
  }
  return num;
}

void update_pointers(uint64_t *new_heap_addr, uint64_t *garter_val_addr, uint64_t *addr, uint64_t tag)
{
  uint64_t new_heap_addr_non_pointer = (uint64_t)new_heap_addr;
  *garter_val_addr = (new_heap_addr_non_pointer + tag);
  addr[0] = (new_heap_addr_non_pointer + FWD_PTR_TAG);
  addr[1] = tag;
}

uint64_t *copy_heap_structure(uint64_t *garter_val_addr, uint64_t *heap_top, uint64_t tag, int metadata_size)
{
  uint64_t val = *garter_val_addr;
  uint64_t *addr = (uint64_t *)(val - tag);
  uint64_t *new_heap_addr = heap_top;
  uint64_t heap_val = *addr;
  if ((heap_val & FWD_PTR_TAG_MASK) == FWD_PTR_TAG)
  {
    uint64_t heap_val_ptr = (heap_val - FWD_PTR_TAG);
    *garter_val_addr = (heap_val_ptr + tag);
    return heap_top;
  }
  for (int i = 0; i < metadata_size; i++)
  {
    new_heap_addr[i] = addr[i];
  }
  uint64_t elements_to_copy;
  switch (tag)
  {
  case CLOSURE_TAG:
    elements_to_copy = addr[2]; /*Number of free_vars*/
    break;
  case TUPLE_TAG:
    elements_to_copy = addr[0] / 2; /*Size of tuple*/
    break;
  case VARIANT_TAG:
    elements_to_copy = addr[1] / 2; /* elements in variant type*/
    break;
  default:
    fprintf(stderr, "Unrecognized tag for garbage collection: %d.\n", tag);
    break;
  }
  int num_words_needed = maybe_add_padding(metadata_size + elements_to_copy);
  move_old_heap_values(elements_to_copy, &addr[metadata_size], &new_heap_addr[metadata_size]);
  update_pointers(new_heap_addr, garter_val_addr, addr, tag);
  heap_top += num_words_needed;
  heap_top = copy_new_heap_values(elements_to_copy, heap_top, new_heap_addr + metadata_size);
  return heap_top;
}
/*
  Copies a Garter value from the given address to the new heap,
  but only if the value is heap-allocated and needs copying.

  Arguments:
    garter_val_addr: the *address* of some Garter value, which contains a Garter value,
                     i.e. a tagged word.
                     It may or may not be a pointer to a heap-allocated value...
    heap_top: the location at which to begin copying, if any copying is needed

  Return value:
    The new top of the heap, at which to continue allocations

  Side effects:
    If the data needed to be copied, then this replaces the value at its old location
    with a forwarding pointer to its new location
 */
uint64_t *copy_if_needed(uint64_t *garter_val_addr, uint64_t *heap_top)
{
  uint64_t val = garter_val_addr[0];
  if (val == NIL)
  {
    return heap_top;
  }
  else if ((val & NUM_TAG_MASK) == NUM_TAG)
  {
    return heap_top;
  }
  else if (val == BOOL_TRUE)
  {
    return heap_top;
  }
  else if (val == BOOL_FALSE)
  {
    return heap_top;
  }
  else if ((val & CLOSURE_TAG_MASK) == CLOSURE_TAG)
  {
    return copy_heap_structure(garter_val_addr, heap_top, CLOSURE_TAG, 3);
  }
  else if ((val & TUPLE_TAG_MASK) == TUPLE_TAG)
  {
    return copy_heap_structure(garter_val_addr, heap_top, TUPLE_TAG, 1);
  }
  else if ((val & FWD_PTR_TAG_MASK) == FWD_PTR_TAG)
  {
    uint64_t val_ptr = (val - FWD_PTR_TAG);
    uint64_t tag = garter_val_addr[1];
    *garter_val_addr = (val_ptr + tag);
  }
  else if ((val & VARIANT_TAG_MASK) == VARIANT_TAG)
  {
    return copy_heap_structure(garter_val_addr, heap_top, VARIANT_TAG, 2);
  }
  else
  {
    fprintf(stderr, "Unknown value detected during garbage collection: %#018lx", val);
    exit(1);
  }
  return heap_top;
}

/*
  Implements Cheney's garbage collection algorithm.

  Arguments:
    bottom_frame: the base pointer of our_code_starts_here, i.e. the bottommost Garter frame
    top_frame: the base pointer of the topmost Garter stack frame
    top_stack: the current stack pointer of the topmost Garter stack frame
    from_start and from_end: bookend the from-space of memory that is being compacted
    to_start: the beginning of the to-space of memory

  Returns:
    The new location within to_start at which to allocate new data
 */
uint64_t *gc(uint64_t *bottom_frame, uint64_t *top_frame, uint64_t *top_stack, uint64_t *from_start, uint64_t *from_end, uint64_t *to_start)
{

  uint64_t *old_top_frame = top_frame;
  uint64_t *original_heap = to_start;
  // printf("PRINT HEAP OLD HEAP\n");
  // naive_print_heap(from_start, from_end);
  // printf("STACK BOTTOM: %p\n", STACK_BOTTOM);
  do
  {
    // printf("NEW FUNCTION STACK FRAME: %p\n", top_frame);

    // naive_print_heap(original_heap, to_start);
    // CAREFULLY CONSIDER: do you need `top_stack + 1`?
    for (uint64_t *cur_word = top_stack; cur_word < top_frame; cur_word++)
    {
      // printf("Current Word: %p, Data: %llx\n", cur_word, *cur_word);
      to_start = copy_if_needed(cur_word, to_start);
    }
    /* Shift to next stack frame:
     * [top_frame] points to the saved RBP, which is the RBP of the next stack frame,
     * [top_frame + 8] is the return address, and
     * [top_frame + 16] is therefore the next frame's stack-top
     */
    top_stack = top_frame + 2;
    old_top_frame = top_frame;
    top_frame = (uint64_t *)(*top_frame);

  } while ((uint64_t)old_top_frame < (uint64_t)bottom_frame); // Use the old stack frame to decide if there's more GC'ing to do
  // CAREFULLY CONSIDER: Should this be `<=` or `<`?
  // after copying and GC'ing all the stack frames, return the new allocation starting point
  // printf("PRINT HEAP NEW HEAP\n");
  // naive_print_heap(original_heap, to_start);
  return to_start;
}
