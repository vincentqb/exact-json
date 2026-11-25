#include <lean/lean.h>
#include <time.h>

extern lean_object * exactjson_value_read(uint8_t sp, lean_object * max_depth, lean_object * bytes);

LEAN_EXPORT lean_obj_res exactjson_read_nanos(uint8_t sp, b_lean_obj_arg max_depth, b_lean_obj_arg bytes) {
  struct timespec start, stop;
  lean_inc(max_depth);
  lean_inc(bytes);
  clock_gettime(CLOCK_MONOTONIC, &start);
  lean_object * result = exactjson_value_read(sp, max_depth, bytes);
  clock_gettime(CLOCK_MONOTONIC, &stop);
  lean_dec(result);
  uint64_t nanos = (uint64_t)(stop.tv_sec - start.tv_sec) * 1000000000ull + (uint64_t)(stop.tv_nsec - start.tv_nsec);
  return lean_uint64_to_nat(nanos);
}
