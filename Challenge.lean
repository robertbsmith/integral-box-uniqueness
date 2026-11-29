module

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Minimum-surface integral boxes are not always unique

Rotgé and Tenenbaum ask whether, for every volume $n \ge 1$ and every dimension $k \ge 2$, the
sorted tuple of edge lengths of an integral box of volume $n$ with minimal surface is unique
(J. Rotgé and G. Tenenbaum, *On integral boxes of minimal surface*, arXiv:2602.02349,
Introduction). The answer is no.

The definitions are copied verbatim from
`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
whose statement `minimum_surface_box_unique` is the proposition negated below.
-/

namespace IntegralBoxUniqueness

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

/-- **The uniqueness question has a negative answer.** It is not true that for every volume
$n \ge 1$ and every dimension $k \ge 2$ there is exactly one sorted minimum-surface box. A
witness is $n = 3232819590$, $k = 3$, with the boxes $1183 \times 1617 \times 1690$ and
$1274 \times 1365 \times 1859$. -/
theorem not_minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  sorry

end IntegralBoxUniqueness
