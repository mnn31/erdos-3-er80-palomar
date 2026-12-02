# Erdős Problem 3 and Erdős's 1980 uniform tail question

Erdős (1980) asked whether, for every `ε > 0` and `k`, sets of integers `≥ N` with no `k`-term
arithmetic progression must have reciprocal sum below `ε` once `N` is large. This project proves in
Lean 4 with Mathlib that, for each `k ≥ 3`, this is equivalent to the `k`-term case of
[Erdős Problem 3](https://www.erdosproblems.com/3), and derives it for `k = 3` from a Kelley-Meka
type bound and for all `k` from Problem 3 (both explicit hypotheses).

`Challenge.lean` has the statements, `Solution.lean` the proofs. Definitions and statements follow
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Proofs and Lean formalization assisted with Claude (Anthropic).

```bash
lake exe cache get
lake build
```

Apache 2.0, see `LICENSE`.
