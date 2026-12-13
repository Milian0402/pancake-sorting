.PHONY: verify verify-lean verify-audit verify-sorter verify-full test

PYTHON ?= python3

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
