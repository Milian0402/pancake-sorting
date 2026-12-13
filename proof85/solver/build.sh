#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-c++}
mkdir -p .build
"$CXX" -std=c++17 -O3 -Wall -Wextra make_tables.cpp -o .build/make_tables
.build/make_tables > .build/tables.tmp
mv .build/tables.tmp .build/tables.inc
"$CXX" -std=c++17 -O3 -Wall -Wextra -Wpedantic -I.build -fPIC -shared pancakes.cpp scale.cpp -o .build/pancakes.tmp
mv .build/pancakes.tmp .build/pancakes.so
