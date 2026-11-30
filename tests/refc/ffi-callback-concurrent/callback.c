#include "callback.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

int64_t invoke_callback(int64_t (*callback)(int64_t)) { return callback(42); }

int64_t invoke_string(char *(*callback)(int64_t)) {
  char *label = callback(42);
  int64_t ok = label && strcmp(label, "callback-42") == 0;
  free(label);
  return ok;
}

int64_t invoke_pointer(void *(*callback)(void *)) {
  static int value = 42;
  return callback(&value) == &value;
}

static void *call_worker(void *context) {
  int64_t (**callback)(int64_t) = context;
  (*callback)(42);
  return NULL;
}

int64_t invoke_on_foreign_thread(int64_t (*callback)(int64_t)) {
  pthread_t worker;
  if (pthread_create(&worker, NULL, call_worker, &callback) != 0)
    return -1;
  return pthread_join(worker, NULL) == 0 ? 0 : -1;
}

int64_t invoke_string_arg(int64_t (*callback)(char *)) {
  char input[] = "input";
  return callback(input);
}
