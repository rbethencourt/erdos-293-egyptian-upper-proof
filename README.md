# Erdős Problem #293 — Upper Bound (`Erdos293.erdos_293.upper_bound`)

Complete, self-contained Lean 4 formalization of the classical double-exponential upper bound
for Erdős Problem #293:

$$\exists C > 0,\ \exists K \ge 1,\ \forall k \ge K,\ \exists m,\ \operatorname{IsFirstMissing}(k, m) \land m \le \exp(\exp(C k)).$$

Matches `Erdos293.erdos_293.upper_bound` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
at commit `384a0d0e79b08027ae992a3feda8fa75c794806a` word-for-word.

## Proof Overview

For any strictly increasing $k$-term Egyptian fraction decomposition
$1 = \frac{1}{n_1} + \cdots + \frac{1}{n_k}$ with $1 \le n_1 < \cdots < n_k$, write
$\mathrm{pref} = [n_1, \dots, n_r]$ and $\mathrm{suff} = [n_{r+1}, \dots, n_k]$, and let
$P = \prod_{j=1}^r n_j$. Then $P \cdot \sum_{n \in \mathrm{suff}} \frac{1}{n}$ is a positive
integer, so

$$\frac{1}{P} \le \sum_{n \in \mathrm{suff}} \frac{1}{n} \le \frac{k - r}{n_{r+1}},$$

giving $n_{r+1} \le (k - r) P \le (k + 1) P$. Induction on $r$ yields
$\prod_{j=1}^r n_j \le (k + 1)^{2^r - 1}$, so every denominator occurring in a $k$-term
decomposition satisfies $m \le (k + 1)^{2^k}$.

Thus $M = (k + 1)^{2^k} + 1 > 1$ does not occur in any $k$-term decomposition. Taking
$m = \min\{n : 1 < n \land \neg \operatorname{Occurs}(k, n)\}$ via `Nat.find` gives
$\operatorname{IsFirstMissing}(k, m)$ and

$$m \le (k + 1)^{2^k} + 1 \le \exp(k \cdot 2^k + 1) \le \exp(\exp(3k))$$

for all $k \ge 1$ (taking $C = 3$ and $K = 1$).

## Verification

- Zero `sorry`, zero `native_decide`, standard axioms only: `[propext, Classical.choice, Quot.sound]`.
- `Challenge.lean` contains the exact definitions and theorem statement (with `by sorry`).
- `Solution.lean` re-exports the proved theorem from `Erdos293.lean`.
- `comparator.json` configures Palomar Comparator verification against `Challenge` and `Solution`.

```bash
lake exe cache get
lake build
```

## References

- [erdosproblems.com/293](https://www.erdosproblems.com/293)
- T. F. Bloom and W. van Doorn, *Optimal bounds for the length and number of unit fraction representations*, Appendix A.
- W. van Doorn and Q. Tang, *The smallest denominator not contained in a unit fraction decomposition of 1 with fixed length*, [arXiv:2512.22083v2](https://arxiv.org/abs/2512.22083v2).

## License

Apache-2.0.
