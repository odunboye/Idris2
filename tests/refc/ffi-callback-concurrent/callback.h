#pragma once

#include <stdint.h>

int64_t invoke_callback(int64_t (*callback)(int64_t));

int64_t invoke_string(char *(*callback)(int64_t));
int64_t invoke_pointer(void *(*callback)(void *));
int64_t invoke_on_foreign_thread(int64_t (*callback)(int64_t));
int64_t invoke_string_arg(int64_t (*callback)(char *));
