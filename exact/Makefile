# The exact solver does not require the large proof85 build.
PYTHON ?= python3
CXX ?= c++
JOBS ?= 1
BOUND ?= ../proof85
B := .build
export LEAN_PATH := $(CURDIR)/$(B)
CXXFLAGS := -std=c++17 -O3 -fPIC -Wall -Wextra -Wpedantic
CHECK_C := $(addprefix $(B)/,ExactPancake.c SplitSearch.c SplitProof.c QuickCheck.c)
LOWERS := $(addprefix $(B)/Lower,$(addsuffix .olean,13 14 15 16 17 18 19 26))

# Python loads this library without a Lean host. On Linux, resolve all
# symbols when linking so an absent runtime fails the build immediately.
ifeq ($(shell uname -s),Linux)
CHECK_LDFLAGS := -Wl,-z,defs -lleanshared
endif

.PHONY: all native checked check-core smoke test exhaustive sanitize witnesses bridge verify benchmark audit
.DELETE_ON_ERROR:

all: $(B)/exact
native: $(B)/exact32.so
checked: $(B)/checked32.so

$(B):
	mkdir -p $@

$(B)/%.olean $(B)/%.c: %.lean ../lean-toolchain | $(B)
	lean -o $(B)/$*.olean -c $(B)/$*.c $<

$(B)/SplitSearch.olean $(B)/SplitSearch.c: $(B)/ExactPancake.olean
$(B)/SplitProof.olean $(B)/SplitProof.c: $(B)/SplitSearch.olean
$(B)/QuickCheck.olean $(B)/QuickCheck.c $(B)/Dual.olean: $(B)/SplitProof.olean

$(B)/exact: $(B)/ExactPancake.c
	leanc -O3 -o $@ $<

$(B)/fast.o: native/fast.cpp | $(B)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(B)/exact32.so: $(B)/fast.o
	$(CXX) -shared $< -o $@

$(B)/checked32.so: $(CHECK_C) native/inprocess.c $(B)/fast.o Makefile
	leanc -O3 -fPIC -shared $(filter-out Makefile,$^) $(CHECK_LDFLAGS) \
		"-Wl,-rpath,$$(lean --print-prefix)/lib/lean" -o $@

check-core: all native checked $(B)/Lower13.olean
	lean Trust.lean

smoke: check-core
	cd .. && $(PYTHON) -m exact.test_exact --through 7

test: check-core
	cd .. && $(PYTHON) -m exact.test_exact --through 9

exhaustive: check-core
	cd .. && $(PYTHON) -m exact.test_exact --through 10 --stress

sanitize: | $(B)
	$(CXX) $(CXXFLAGS) -O2 -fsanitize=address,undefined -fno-sanitize-recover=all \
		-fno-omit-frame-pointer -DSCALAR -Dexact32=scalar32 -c native/fast.cpp -o $(B)/scalar.o
	$(CXX) $(CXXFLAGS) -O2 -fsanitize=address,undefined -fno-sanitize-recover=all \
		-fno-omit-frame-pointer native/fast.cpp native/check_native.cpp $(B)/scalar.o -o $(B)/check-native
	$(B)/check-native

# Python partitions the search. Each generated leaf and each split is
# checked by Lean. Only the numerical examples require this computation.
$(B)/Lower%.olean: Witnesses.lean tools/witnesses.py $(B)/Dual.olean
	$(PYTHON) tools/witnesses.py --jobs $(JOBS) --size $*

$(B)/Witnesses.olean: Witnesses.lean $(LOWERS)
	lean -j1 -o $@ Witnesses.lean

witnesses: $(B)/Witnesses.olean $(B)/QuickCheck.olean
	lean VerifyAll.lean

# Run make -C proof85 verify-lean first. The exact build stays independent.
bridge: $(B)/ExactPancake.olean
	cd "$(BOUND)/lean" && LEAN_PATH="$(LEAN_PATH):$$(lake env printenv LEAN_PATH)" \
		lean "$(CURDIR)/ExactPancakeBridge.lean"

verify: witnesses bridge
	cd "$(BOUND)/lean" && LEAN_PATH="$(LEAN_PATH):$$(lake env printenv LEAN_PATH)" \
		lean "$(CURDIR)/ExactPancakeBounds.lean"

benchmark: all native checked
	$(MAKE) -C "$(BOUND)" native
	$(PYTHON) benchmarks/compare.py --proof85 "$(BOUND)" --output $(B)/timings.csv

audit: all
	$(PYTHON) benchmarks/compare.py --proof85 "$(BOUND)" --audit benchmarks/timings.csv
