module

public import IntegralBoxUniqueness

public section

/-!
# Proved solution

Comparator checks that this declaration has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms.
-/

namespace IntegralBoxUniqueness

theorem not_minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d :=
  IntegralBoxUniqueness.not_unique

end IntegralBoxUniqueness
