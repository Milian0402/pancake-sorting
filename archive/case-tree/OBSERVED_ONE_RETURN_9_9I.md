# One-observation policy for the blocked one-return `9-9i` mode

This note isolates the only exact one-return positional mode that has no fixed
whole-gap escape, `core-g0-oldE-g0`. PR #50 proves that negative statement
exactly. The complete twelve-mode theorem is stated in
`ALL_EXACT_ONE_RETURN_9_9I.md`.

Work under the committed-bond potential from PR #51,

```text
Phi_M = 1799 S_M + 2395 B_M,
```

with flip cost `1100`. One exact archived return incurs debt `11`.

Observe the missing target neighbor of free endpoint `9`. The complete
canonical expansion has twenty outcomes:

- every compatible tracked free endpoint;
- a singleton endpoint in every elastic gap; and
- both orientations of a block endpoint in every elastic gap.

Every one of the twenty outcomes has a fixed paying object-boundary word.
No second observation is needed.

```text
terminal branches             20
minimum continuation slack    92
maximum continuation slack   688
maximum continuation flips     8
maximum observations            1
```

Charging `1/8` for the observation, the least net margin after the incoming
return is

```text
92 - 11 - 1/8 = 647/8,
```

or

```text
64*92 - 64*11 - 8 = 5176
```

at scale `64`.

`build_observed_one_return_9_9i_certificate.py` regenerates the twenty outcomes
with the repository observation operator and replays every retained word.
`verify_observed_one_return_9_9i_independent.py` imports neither the builder,
`cyclic_cases`, the return-mode constructor, nor the repository path verifier.
It independently implements target-degree checks, cycle checks,
canonicalization, observation expansion, symbolic reversal, contraction, and
potential accounting.

The committed-bond lifting theorem from PR #51 transports every retained
object-boundary word to arbitrary target-cycle completions and arbitrary gap
materializations. Some symbolic cuts can translate to a prefix containing zero
or one pancake when gaps are empty. Such a step is a tag transport or free
commitment, so the physical reversal is omitted while the certificate still
charges one flip. This can only improve the physical flip count.

Reproduce the policy with

```sh
python3 src/build_observed_one_return_9_9i_certificate.py \
  --output /tmp/observed-one-return.json
python3 src/verify_observed_one_return_9_9i_independent.py \
  /tmp/observed-one-return.json
python3 -m pytest -q tests/test_observed_one_return_9_9i.py
```
