# Minimum-surface integral boxes are not always unique

Rotgé and Tenenbaum ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349)) ask whether, for every
volume $n \ge 1$ and every dimension $k \ge 2$, the integral box of volume $n$ with minimal surface
is unique up to the order of its edges. They prove it for $k = 2$ and report numerical checks for
$k \in \{3, 4, 5\}$ and $n \le 10^8$.

**The answer is no.** For

$$n = 3232819590 = 2 \cdot 3 \cdot 5 \cdot 7^3 \cdot 11 \cdot 13^4$$

the boxes $1183 \times 1617 \times 1690$ and $1274 \times 1365 \times 1859$ both have half-surface

$$1183 \cdot 1617 + 1617 \cdot 1690 + 1690 \cdot 1183 = 1274 \cdot 1365 + 1365 \cdot 1859 + 1859 \cdot 1274 = 6644911,$$

and no box of volume $n$ has a smaller surface. In dimension 3 this is the smallest counterexample:
an exhaustive search finds no other tie for any $n \le 10^{10}$.

## Lean proof

`Challenge.lean` states the result. Its definitions are copied verbatim from
[`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`](https://github.com/google-deepmind/formal-conjectures/blob/a61ab09632df039ef8381b6ac8accc5ce4d954d7/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean)
in google-deepmind/formal-conjectures, and the theorem is the negation of its
`minimum_surface_box_unique`:

```lean
theorem not_minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d
```

The proof is in `IntegralBoxUniqueness/Counterexample.lean`. Minimality is the only nontrivial
part. A box $x \le y \le z$ of volume $n$ with $x \le 486$ has $yz = n/x > 6644911$. Otherwise
$487 \le x \le 1478$, because $x^3 \le n$, and $y \le 2576$, because $487 y^2 \le n$. In that range
the kernel checks every divisor pair. The proof uses only `propext`, `Classical.choice`, and
`Quot.sound`, with no `native_decide`.

Build and check:

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

## Further results in Lean

These are not part of the registered statement, but they explain why a counterexample has to
be large.

- `IntegralBoxUniqueness/Interleave.lean`: two different boxes $a \le b \le c$ and
  $a' \le b' \le c'$ with the same volume and surface, named so that $a' < a$, satisfy
  $a' < a \le b < b' \le c' < c$ and $(c - b')^2 > c$.
- `IntegralBoxUniqueness/ThreePrimes.lean`: a tie between two minimal 3-dimensional boxes forces
  $n$ to have at least four distinct prime factors. So the minimal box is unique whenever $n$ has
  at most three. For the counterexample, these four primes are 7, 3, 2 and 5.

`paper/note.tex` is a short write-up.

## Search programs

`search/` has the C programs that found and confirmed the counterexample. Each uses OpenMP and a
segmented sieve.

- `tie3_seg.c` finds the minimum over boxes as the best completion of each possible smallest edge.
  The 2-dimensional optimum is unique, so this is exact. It found the only tie with $n \le 10^{10}$.
- `tie3_full_seg.c` enumerates every box with no shortcut. It confirms that no
  $n < 3232819590$ has a tie.
- `ties.c` checks every dimension $k \le 27$ for $n \le 10^8$ with a dynamic programme. It found no
  ties.

```text
gcc -O3 -march=native -fopenmp -o tie3_seg search/tie3_seg.c -lm
./tie3_seg 1 10000000000
```

## Registry

This repository follows the [Palomar](https://palomar-registry.org/) layout. Submissions go
through https://submit.palomar-registry.org/.

## Credits

Robert Smith. The searches and the Lean proof were written with
[Claude Code](https://claude.com/claude-code) (Claude Opus 5.5, Anthropic). The repository
structure comes from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

Licensed under the Apache License 2.0. The definitions are adapted from formal-conjectures, which
is also Apache-2.0.
