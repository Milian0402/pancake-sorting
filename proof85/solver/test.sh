#!/bin/sh
# Run the proof data checks first to construct .build/layouts.txt.
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-c++}
setname=${1:-smoke}
flags="-std=c++17 -O3 -Wall -Wextra -Wpedantic -I.build"
case "$setname" in
    smoke) tests="native quick rope local repairs scale" ;;
    full) tests="native quick rope local repairs scale endings recover traverse" ;;
    sanitize)
        flags="-std=c++17 -O1 -g -Wall -Wextra -Wpedantic -I.build -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer"
        tests="native quick rope local repairs scale endings recover" ;;
    *) echo "Use smoke, full or sanitize" >&2; exit 2 ;;
esac
.build/make_tables --lean > .build/small.tmp
cmp .build/small.tmp ../lean/small.txt
for test in $tests; do
    echo "Testing $test ($setname)"
    bin=".build/${setname}_$test"
    set --
    case "$test" in
        native|quick|scale) set -- pancakes.cpp scale.cpp ;;
    esac
    # flags is one of the fixed option strings above.
    # shellcheck disable=SC2086
    "$CXX" $flags "test_$test.cpp" "$@" -o "$bin"
    case "$test" in
        native|rope) "$bin" ;;
        quick) "$bin" "$setname" ;;
        repairs) "$bin" ../lean ../.build/layouts.txt ;;
        scale) if [ "$setname" = full ]; then "$bin" ../lean; else "$bin" ../lean quick; fi ;;
        *) "$bin" ../lean ;;
    esac
done
