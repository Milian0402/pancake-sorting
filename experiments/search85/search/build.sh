#!/bin/sh
# From the search directory, compile only the optional discovery helpers.
set -eu
cd "$(dirname "$0")"
mkdir -p compiled
for name in layer better pairs h8 hh beam8 beam16; do
    "${CXX:-c++}" -std=c++17 -O3 -fPIC -shared "$name.cpp" -o "compiled/$name.so"
done
