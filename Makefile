.DEFAULT_GOAL := help
.PHONY: help verify verify-lean verify-audit verify-sorter verify-full test

PYTHON ?= python3

help:
	@printf '%s\n' \
	    'Pancake sorting in fewer than 1.6n flips' \
	    '' \
	    '  make verify-results             Check the published tables and examples offline' \
	    '  make -C proof85 smoke           Check certificates and exercise the native solver' \
	    '  make -C proof85 verify-lean     Check the full proof below 8/5 (several hours)' \
	    '  make -C exact test              Test the shortest-solution solver' \
	    '  make verify-pairs               Reproduce the matching histograms' \
	    '' \
	    'Earlier bounds' \
	    '  make verify-lean                Check the 13/8 proof' \
	    '  make verify-21                  Check the 21/13 proof' \
	    '' \
	    'See docs/VERIFY.md for requirements and the complete verification guide.'

verify-lean:
	$(PYTHON) src/audit_13_8_certificate.py --require-lean
	$(PYTHON) -O src/audit_13_8_certificate.py --require-lean

verify-audit:
	$(PYTHON) src/audit_13_8_certificate.py --skip-lean
	$(PYTHON) -O src/audit_13_8_certificate.py --skip-lean

verify-sorter:
	$(PYTHON) src/pancake_13_8_sorter.py --verify

test:
	PYTHONPATH=src $(PYTHON) -m unittest discover -s tests -v

verify: verify-audit test

verify-full: verify-lean verify-sorter test

# The 13/8 build above stays independent of the native 21/13 check.
.PHONY: verify-21 verify-experiments bench-21

proof21/crosscheck: proof21/crosscheck.cpp
	$(CXX) -O3 -std=c++17 -Wall -Wextra -pedantic $< -o $@

experiments/beam.so: experiments/beam.cpp experiments/build.sh
	CXX="$(CXX)" sh experiments/build.sh

verify-21: proof21/crosscheck experiments/beam.so
	lake build Combined Solver pancake checks bench21
	$(PYTHON) scripts/check_21_13.py
	cd proof21 && ./crosscheck
	.lake/build/bin/checks
	$(PYTHON) proof21/examples.py
	$(PYTHON) experiments/compare_all.py --smoke

# Slower, optional hypothesis checks. These are independent of the Lean proof.
verify-experiments: experiments/beam.so
	$(PYTHON) -c 'import sys; sys.exit(0 if __debug__ else "Enable Python assertions")'
	$(PYTHON) experiments/review79/concrete.py
	$(PYTHON) experiments/base/verify21.py
	$(PYTHON) experiments/base/verify.py
	$(PYTHON) experiments/base/crosscheck.py
	$(PYTHON) experiments/base/replay21.py
	$(PYTHON) experiments/base/negative.py
	$(PYTHON) experiments/check_open.py
	$(PYTHON) experiments/check_short.py
	$(PYTHON) experiments/threshold.py 4
	$(PYTHON) experiments/threshold.py 5
	$(PYTHON) experiments/check_dispatch.py
	$(PYTHON) experiments/test.py
	$(PYTHON) experiments/frontier71.py
	$(PYTHON) experiments/search85/check.py --physical
	$(PYTHON) experiments/search85/exact10.py

bench-21: experiments/beam.so
	lake build bench21
	$(PYTHON) experiments/compare_all.py --timing

# Exhibits accompanying the proof, history and benchmark report.
.PHONY: verify-results verify-patterns verify-pairs verify-archive-lean

verify-results:
	$(PYTHON) scripts/check_history.py
	$(PYTHON) scripts/check_results.py

# Only fetch-2009 contacts the archive. Keep the current proofs independent.
.PHONY: fetch-2009 verify-2009 test-2009
fetch-2009:
	$(PYTHON) -B scripts/cases_2009.py --download

verify-2009:
	$(PYTHON) -B scripts/cases_2009.py --check
	cd archive/case-tree && $(PYTHON) -B src/verify_published_certificate.py data/published_18_11_certificate.txt.gz

test-2009:
	$(PYTHON) -B -m unittest discover -s tests -p test_cases_2009.py -v

verify-archive-lean:
	$(PYTHON) scripts/check_archive_lean.py

.build/patterns: scripts/check_patterns.cpp
	mkdir -p .build
	$(CXX) -O3 -std=c++17 -Wall -Wextra -Wpedantic $< -o $@

verify-patterns: .build/patterns
	.build/patterns < data/patterns.csv

.build/pairup: archive/case-tree/research/2026-11-10/src/pairup.c
	mkdir -p .build
	$(CC) -O3 -std=c11 -pthread $< -o $@

verify-pairs: .build/pairup
	$(PYTHON) scripts/check_pairs.py .build/pairup
