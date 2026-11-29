#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
c++ -std=c++17 -O2 -Wall -Wextra -Wpedantic check_stage3.cpp -o .build/check_stage3
.build/check_stage3
