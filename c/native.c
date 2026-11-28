#include <lean/lean.h>
#include <time.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>

extern lean_object * exactjson_value_read(uint8_t sp, lean_object * max_depth, lean_object * bytes);
extern lean_object * exactjson_value_render(lean_object * v);
extern lean_object * exactjson_read_stream(uint8_t sp, lean_object * max_depth, lean_object * bytes);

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

static void exactjson_counter_fail(const char * what) {
  fprintf(stderr, "exactjson: cannot count user-space instructions: %s: %s\n", what, strerror(errno));
  abort();
}

static int exactjson_counter_open(void) {
  struct perf_event_attr attr;
  memset(&attr, 0, sizeof attr);
  attr.size = sizeof attr;
  attr.type = PERF_TYPE_HARDWARE;
  attr.config = PERF_COUNT_HW_INSTRUCTIONS;
  attr.disabled = 1;
  attr.exclude_kernel = 1;
  attr.exclude_hv = 1;
  int fd = (int)syscall(SYS_perf_event_open, &attr, 0, -1, -1, 0);
  if (fd < 0) exactjson_counter_fail("perf_event_open");
  if (ioctl(fd, PERF_EVENT_IOC_RESET, 0) != 0) exactjson_counter_fail("PERF_EVENT_IOC_RESET");
  return fd;
}

static void exactjson_counter_start(int fd) {
  if (ioctl(fd, PERF_EVENT_IOC_ENABLE, 0) != 0) exactjson_counter_fail("PERF_EVENT_IOC_ENABLE");
}

static uint64_t exactjson_counter_stop(int fd) {
  if (ioctl(fd, PERF_EVENT_IOC_DISABLE, 0) != 0) exactjson_counter_fail("PERF_EVENT_IOC_DISABLE");
  uint64_t count = 0;
  if (read(fd, &count, sizeof count) != (ssize_t)sizeof count) exactjson_counter_fail("read");
  close(fd);
  return count;
}

LEAN_EXPORT lean_obj_res exactjson_read_instructions(uint8_t sp, b_lean_obj_arg max_depth, b_lean_obj_arg bytes) {
  int fd = exactjson_counter_open();
  lean_inc(max_depth);
  lean_inc(bytes);
  exactjson_counter_start(fd);
  lean_object * result = exactjson_value_read(sp, max_depth, bytes);
  uint64_t count = exactjson_counter_stop(fd);
  lean_dec(result);
  return lean_uint64_to_nat(count);
}

LEAN_EXPORT lean_obj_res exactjson_render_instructions(b_lean_obj_arg v) {
  int fd = exactjson_counter_open();
  lean_inc(v);
  exactjson_counter_start(fd);
  lean_object * result = exactjson_value_render(v);
  uint64_t count = exactjson_counter_stop(fd);
  lean_dec(result);
  return lean_uint64_to_nat(count);
}

LEAN_EXPORT lean_obj_res exactjson_stream_instructions(uint8_t sp, b_lean_obj_arg max_depth, b_lean_obj_arg bytes) {
  int fd = exactjson_counter_open();
  lean_inc(max_depth);
  lean_inc(bytes);
  exactjson_counter_start(fd);
  lean_object * result = exactjson_read_stream(sp, max_depth, bytes);
  uint64_t count = exactjson_counter_stop(fd);
  lean_dec(result);
  return lean_uint64_to_nat(count);
}
