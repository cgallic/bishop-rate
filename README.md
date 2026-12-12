# How rarely is a bishop placement maximal?

Choose uniformly from all sets of nonattacking bishops on a fixed square board, including the empty set. The chance that no further bishop can be added tends to zero. This theorem gives its leading logarithmic decay rate. A procedure that places bishops until stuck samples a different distribution.

Let $A_n$ count all legal sets and $M_n$ count those maximal under inclusion. For $K_n>1$ satisfying $K_n\log K_n=n$, the main result is

$$\lim_{n\to\infty}\frac{\log(A_n/M_n)}{\sqrt{K_n}}=4.$$

For $n\ge5$ the absolute error in replacing the numerator by $4\sqrt{K_n}$ is at most $192\log n$. This bound is loose for small boards.

[Proof guide](Bishop-proof.pdf) describes the original Lean 4.19 development. [Attribution and literature](PRIORITY.md) explains what was known and the limits of the novelty search. Connor Gallic directed this project. OpenAI ChatGPT (Codex) developed the argument, wrote the formalization and text, and performed the checks. No independent human review is claimed.

## Reproduce with Lean 4.35.0 and the pinned Mathlib

With elan installed, run in this directory

```sh
lake exe cache get
lake build Solution Challenge
lake env lean --stdin <<'LEAN'
import Solution
#check BishopRate.maximalBishops
#print axioms BishopRate.maximalBishops
LEAN
lake comparator --config comparator.json
```

The expected axioms are propext, Classical.choice and Quot.sound. Solution.lean is self-contained apart from Mathlib. Challenge.lean contains the intentional unproved target for Comparator and is never imported by Solution. The Palomar workflow runs the registry's full mechanical preflight separately.

## License

Apache-2.0. See LICENSE.
