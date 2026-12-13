.PHONY: verify verify-status refresh-status verify-fast verify-full verify-research verify-unit-game environment

PYTHON ?= python3

VERIFY_FAST_TESTS = \
  tests/test_unit_game.py \
  tests/test_half_free.py \
  tests/test_unit_game_campaign.py \
  tests/test_attach_ledger.py \
  tests/test_stuck_lookahead.py \
  tests/test_alternating_graph.py \
  tests/test_two_pairings.py \
  tests/test_parity_and_randomized_play.py \
  tests/test_randomized_run_game.py \
  tests/test_gap_potential.py \
  tests/test_september_replay.py \
  tests/test_monotone_seed_sort.py \
  tests/test_repository_status.py \
  tests/test_persistent_9_9i_completion_obstruction.py \
  tests/test_persistent_9_9i_certificate.py \
  tests/test_hard_recurrence.py \
  tests/test_all_exact_one_return_9_9i.py \
  tests/test_rmsg_replay.py \
  tests/test_rmsg_observe_close.py \
  tests/test_one_peel_route.py \
  tests/test_chain_lemma.py

environment:
	$(PYTHON) src/check_environment.py

refresh-status:
	$(PYTHON) src/verify_repository_status.py --expect-incomplete \
	  --json-out data/proof_status.json >/dev/null

verify-status:
	@tmp=$$(mktemp); \
	trap 'rm -f "$$tmp"' EXIT; \
	$(PYTHON) src/verify_repository_status.py --expect-incomplete \
	  --json-out "$$tmp" >/dev/null; \
	cmp data/proof_status.json "$$tmp"

verify-research:
	$(PYTHON) research/2026-09-13/checks/continue_replay.py >/dev/null
	$(PYTHON) research/2026-09-13/checks/faster_replay.py >/dev/null

verify-unit-game:
	@tmp=$$(mktemp); \
	trap 'rm -f "$$tmp"' EXIT; \
	$(PYTHON) src/check_unit_game.py > "$$tmp"; \
	cmp data/unit_game/check_summary.json "$$tmp"; \
	$(PYTHON) src/check_phi_moves.py 20000 1 > "$$tmp"; \
	cmp data/unit_game/phi_moves_summary.json "$$tmp"; \
	$(PYTHON) src/check_attach_coupling.py 3000 1 > "$$tmp"; \
	cmp data/unit_game/attach_coupling_summary.json "$$tmp"

.PHONY: check-2009
check-2009:
	$(PYTHON) -B ../../scripts/cases_2009.py --check

verify-fast: check-2009 verify-status verify-research verify-unit-game
	$(PYTHON) -m pytest -q $(VERIFY_FAST_TESTS)

verify: verify-fast

verify-full: check-2009
	$(PYTHON) src/check_environment.py --require-formal
	$(PYTHON) -m pytest -q
