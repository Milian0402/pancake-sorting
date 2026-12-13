# All paths are relative to proof85. The Lean project is independent of
# the 13/8 project in the parent directory.
PYTHON ?= python3
CXX ?= c++
LEAN_NUM_THREADS ?= 2
export LEAN_NUM_THREADS
CFLAGS85 = -std=c++17 -O3 -Wall -Wextra -Wpedantic
ENGINE = $(wildcard solver/*.hpp solver/*.h) solver/pancakes.cpp solver/scale.cpp

.PHONY: audit prepare verify verify-lean replay-lean compare-model test test-full test-lean smoke small-lean \
        native python-native all-distances sanitize test-compare benchmarks

# The default target doesn't need Lean or the previous branch.
audit: .build/ordinary .build/local
	cd .build && ./ordinary ../lean --fixtures
	.build/local lean/debut.txt --opening
	.build/local lean/gain.txt
	$(PYTHON) audit/atlas.py lean
	$(PYTHON) history/history.py
	$(PYTHON) audit/digest.py
	$(PYTHON) audit/results.py

.build/ordinary: audit/ordinary.cpp
	mkdir -p .build
	$(CXX) $(CFLAGS85) $< -o $@

.build/local: audit/local.cpp
	mkdir -p .build
	$(CXX) $(CFLAGS85) $< -o $@

native: solver/.build/pancakes.so

python-native: native
	CXX="$(CXX)" $(PYTHON) solver/build_extension.py

solver/.build/pancakes.so: $(ENGINE) solver/make_tables.cpp solver/build.sh
	CXX="$(CXX)" sh solver/build.sh

# The generators only encode the provided witnesses. Every result is
# checked again by Lean. The long build is incremental across invocations.
prepare:
	$(PYTHON) tools/prepare.py
	$(PYTHON) history/legacy.py lean

small-lean: prepare
	cd lean && lake build Direct.History Direct.Small Direct.Barriers

verify-lean: small-lean
	cd lean && lake build Direct.Certificate
	cd lean && lake build Direct.GainProof
	cd lean && lake build Direct.DebutProof
	cd lean && lake build Direct.Between tests certified
	cd lean && lake env lean -o .lake/build/lib/lean/Trust.olean Trust.lean
	cd lean && .lake/build/bin/tests

# Trust imports the theorem, the checked solvers and the historical results.
replay-lean: verify-lean
	cd lean && lake env leanchecker -v --fresh Trust

test-compare: native
	$(PYTHON) test_compare.py

smoke: audit test-compare
	$(PYTHON) solver/test_solver.py --through 7
	CXX="$(CXX)" sh solver/test.sh smoke

test: audit test-compare
	$(PYTHON) solver/test_solver.py --through 9
	CXX="$(CXX)" sh solver/test.sh full

test-lean: native verify-lean
	$(PYTHON) test_compare.py --lean
	$(PYTHON) solver/test_solver.py --through 9 --lean

# Relate the two evaluators directly, outside the independent new proof.
compare-model: verify-lean
	cd .. && lake build PancakeProof.Basic
	cd lean && LEAN_PATH="$$PWD/../../.lake/build/lib/lean" lake env lean ../Check79.lean

# Count the ordinary graph on both encodings, removing any effect of
# memoization. The Lean diagnostic only uses already built modules.
verify: test test-lean compare-model
	.build/ordinary lean --expanded > .build/expanded.log
	tail -n 1 .build/expanded.log > .build/expanded-cpp.txt
	cd lean && lake env lean --run ../audit/Counts.lean > ../.build/expanded-lean.txt
	diff -u .build/expanded-cpp.txt .build/expanded-lean.txt
	cat .build/expanded-lean.txt

all-distances: native
	$(CXX) $(CFLAGS85) -Isolver/.build solver/test_diameter.cpp solver/pancakes.cpp -o solver/.build/diameter
	solver/.build/diameter 12

sanitize: native audit
	CXX="$(CXX)" sh solver/test.sh sanitize

test-full: verify all-distances
	$(PYTHON) solver/test_solver.py --through 10 --lean
	$(PYTHON) test_compare.py --through 0 --paired --lean

# The 21/13 experiments are only needed for these comparisons.
benchmarks: native
	@test -n "$(BASELINE)" || (echo "Set BASELINE to the repository root with experiments/beam.so built"; exit 1)
	mkdir -p .build
	$(PYTHON) solver/compare.py "$(BASELINE)" .build/results.jsonl --seed 0x374086bf --fallback
	$(PYTHON) audit/results.py .build/results.jsonl
