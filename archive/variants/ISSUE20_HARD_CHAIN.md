# Issue #20 maximal hard-chain theorem

The all-block case with the largest possible hard-link count is closed for arbitrary size and arbitrary admissible run lengths:

```text
H=B-1  =>  a complete issue-20-paying sorting word exists.
```

The proof classifies the target-interval stack order as a Hamilton path in

```text
i -> i+2  or  i -> i-1.
```

Every path belongs to one of four parameterized families. Three families have explicit prefix-signed sorting formulas. The remaining all-minus path forces every interval to be a domino and is target-rotation equivalent to the positive reversed burnt stack.

That reverse class is handled without assuming an exact formula for even burnt stacks:

- six direct bases cover `B=4..9`;
- accepted exact values cover `B=10..27`;
- the solved odd-size theorems cover odd `B>=29`;
- `T(B)<=T(B-1)+2` gives `d(-f_B)<=3B/2+1` for even `B>=28`.

For this family,

```text
P(start)-P(terminal)=26B-21,
```

and every retained bound fits that budget. The all-block residual is now restricted to non-simple contractions with

```text
H<=B-2
```

and no simple top target interval of at least six runs.

See `notebook/issue20-max-hard-chain.md` and run:

```sh
python3 src/verify_issue20_max_hard_chain.py
python3 -m pytest -q tests/test_issue20_max_hard_chain.py
```
