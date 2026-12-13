#!/bin/sh
# Run in proof85/benchmarks/classical. An invocation of build compiles both
# versions. A run reuses that build, so rebuild after any source change.
set -eu
cd "$(dirname "$0")"
cxx=${CXX:-c++}
compile() {
    "$cxx" -std=c++17 -O3 -Wall -Wextra -Wpedantic "$@"
}
build() {
    python3 prepare_refs.py
    make -C ../.. native CXX="$cxx"
    compile .build/old/make_tables.cpp -o .build/old/tables
    .build/old/tables > .build/old/.build/tables.inc
    compile -I.build/old -I.build/old/.build -c prior.cpp -o .build/prior.o
    set -- -I.build -I../../solver -I../../solver/.build
    compile "$@" -c native.cpp -o .build/native.o
    compile "$@" -c historical.cpp -o .build/historical.o
    compile "$@" bench.cpp .build/native.o .build/historical.o .build/prior.o -o .build/bench
    compile "$@" -DPANCAKE_EXECUTE bench.cpp .build/native.o .build/historical.o .build/prior.o -o .build/array-bench
    compile "$@" audit.cpp -o .build/audit
    "$cxx" --version
}
case "${1:-}" in
    build) build ;;
    python)
        compile -I.build -I../../solver -I../../solver/.build -fPIC -shared bindings.cpp -o .build/measure.so
        python3 python_cost.py "${2:-.build/python}" ;;
    cpython)
        make -C ../.. python-native CXX="$cxx"
        CXX="$cxx" python3 python_cost.py build
        python3 python_cost.py "${2:-.build/cpython}" --extension ;;
    footprint)
        compile -I.build -I../../solver -I../../solver/.build footprint.cpp \
            .build/native.o .build/historical.o .build/prior.o -o .build/footprint
        python3 footprint.py "${2:-.build/footprint-data}" ;;
    refinements)
        compile -I.build -I../../solver -I../../solver/.build test_refinements.cpp -o .build/refinements
        .build/refinements "${2:-100000}" ;;
    audit) .build/audit "${2:-9}" "${3:-20000}" ;;
    all)
        for group in uniform structured legacy repeat validation large; do
            sh run.sh "$group"
        done ;;
    *)
        plan=${1:-smoke}
        driver=.build/bench
        case "$plan" in
            smoke) seed=0x9fe5ab42 ;;
            motion-checked) seed=0x40b297ac ;;
            delivery-checked) seed=0x5ca39b7e ;;
            execute|execute-check|motion|delivery)
                seed=0x516433a0
                if [ "$plan" = delivery ]; then seed=0x5ca39b7e; fi
                if [ "$plan" = motion ]; then seed=0x40b297ac; fi
                if [ "$plan" = execute-check ]; then seed=0x7584b981; fi
                driver=.build/array-bench
                ;;
            uniform) seed=0x438f2a67 ;;
            covered) seed=0x381c57b9 ;;
            structured) seed=0xa28530df ;;
            legacy) seed=0x583f7409 ;;
            repeat) seed=0x974875cb ;;
            large) seed=0xb045afcb ;;
            validation) seed=0x11a62eff ;;
            equivalence) seed=0x3e400712 ;;
            *) echo "Use build, audit, python, cpython, footprint, smoke, equivalence, all or a plan name" >&2; exit 2 ;;
        esac
        out=${2:-.build/$plan}
        mkdir -p "$out"
        cp "plans/$plan" "$out/plan"
        "$driver" ../../lean "$out/plan" "$seed" "$out" 2>"$out/log" || {
            tail -n 10 "$out/log" >&2
            exit 1
        }
        tail -n 1 "$out/log"
        python3 summarize.py "$out"
        ;;
esac
