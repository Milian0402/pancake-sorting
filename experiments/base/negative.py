"""Small corruption tests on in-memory copies. Leave the certificates untouched."""

import verify21 as audit
from verify21 import state, check_plan, key


def must_reject(test, description):
    try:
        test()
    except (AssertionError, KeyError):
        print("Rejected", description)
        return
    raise RuntimeError("Accepted tampering with " + description)


def main():
    first, second, third = audit.load()
    s = next(state(k) for k, v in third.items() if isinstance(v, list))
    v = third[key(s)]
    check_plan(s, v)
    must_reject(lambda: check_plan(s, [0] + v), "a zero cut")
    must_reject(lambda: check_plan(s, [1] * 60), "an unpaid plan")
    must_reject(lambda: check_plan(s, None), "a missing final plan")
    must_reject(lambda: check_plan(s, "impossible"), "false impossibility")
    p = next(
        state(k) for k, v in third.items() if isinstance(v, dict) and "observe" in v
    )
    v = third[key(p)]
    check_plan(p, v)
    v["children"].pop(next(iter(v["children"])))
    must_reject(lambda: check_plan(p, v), "a missing observation branch")


if __name__ == "__main__":
    main()
