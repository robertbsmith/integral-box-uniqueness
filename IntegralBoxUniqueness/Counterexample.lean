module

public import IntegralBoxUniqueness.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# The counterexample

For $N = 3232819590 = 2 \cdot 3 \cdot 5 \cdot 7^3 \cdot 11 \cdot 13^4$ the boxes
$1183 \times 1617 \times 1690$ and $1274 \times 1365 \times 1859$ both have half-surface
$6644911$, the minimum over all integral boxes of volume $N$.

Minimality: a box $x \le y \le z$ with $x \le 486$ has $yz = N / x > 6644911$. Otherwise
$487 \le x \le 1478$ (as $x^3 \le N$) and $y \le 2576$ (as $487 y^2 \le N$), and the kernel
checks every divisor pair in that range.
-/

namespace IntegralBoxUniqueness


local notation "N" => (3232819590 : ℕ)

/-- Every divisor pair `x | N`, `y | N / x` with `487 ≤ x ≤ 1478`, `x ≤ y ≤ 2576` gives a box
of half-surface at least `6644911`. Evaluated by the kernel. -/
def check : Bool :=
  (List.range 1479).all fun x => !(487 ≤ x && N % x == 0) ||
    (List.range 2577).all fun y => !(x ≤ y && N / x % y == 0) ||
      6644911 ≤ x * y + y * (N / x / y) + N / x / y * x

lemma check_eq_true : check = true := by decide +kernel

/-- Every box `x ≤ y ≤ z` of volume `N` has half-surface at least `6644911`. -/
lemma lower_bound {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (h : x * y * z = N) :
    6644911 ≤ x * y + y * z + z * x := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  rcases Nat.lt_or_ge x 487 with hs | hb
  · have : N ≤ 486 * (y * z) := by rw [← h, mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hx' : x < 1479 := by
    by_contra! hc
    have : 1479 * 1479 * 1479 ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hc (hc.trans hxy))
      (hc.trans (hxy.trans hyz))
    omega
  have hy' : y < 2577 := by
    by_contra! hc
    have : 487 * 2577 * 2577 ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hb hc) (hc.trans hyz)
    omega
  have hNx : N / x = y * z := by rw [← h, mul_assoc, Nat.mul_div_cancel_left _ hx]
  have := check_eq_true
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, decide_eq_true_eq] at this
  rcases this x hx' with (h' | h') | h'
  · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd ⟨y * z, by rw [← h, mul_assoc]⟩) h'
  · rcases h' y hy' with (h'' | h'') | h''
    · omega
    · simp [hNx] at h''
    · rwa [hNx, Nat.mul_div_cancel_left _ (by omega)] at h''

lemma isMinimizer {d : SideTuple N 3} (hd : IsAdmissible d)
    (hval : (d 1 : ℕ) * d 2 + d 0 * d 2 + d 0 * d 1 = 6644911) : IsMinimizer d := by
  have key : ∀ e : SideTuple N 3, halfSurfaceArea e = (e 1 : ℕ) * e 2 + e 0 * e 2 + e 0 * e 1 :=
    fun e => by
      simp [halfSurfaceArea, Fin.sum_univ_three,
        (by decide : Finset.univ.erase (0 : Fin 3) = {1, 2}),
        (by decide : Finset.univ.erase (1 : Fin 3) = {0, 2}),
        (by decide : Finset.univ.erase (2 : Fin 3) = {0, 1})]
  refine ⟨hd, fun e ⟨_, hm, hp⟩ => ?_⟩
  rw [key, key, hval]
  rw [Fin.prod_univ_three] at hp
  have := lower_bound (hm (by decide : (0 : Fin 3) ≤ 1)) (hm (by decide : (1 : Fin 3) ≤ 2)) hp
  linarith

/-- **The answer to the Rotgé–Tenenbaum question is no.** -/
theorem not_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  intro h
  obtain ⟨d, -, hu⟩ := h N (by norm_num) 3 (by norm_num)
  have h₁ := hu ![1183, 1617, 1690] (isMinimizer (by decide +kernel) (by decide +kernel))
  have h₂ := hu ![1274, 1365, 1859] (isMinimizer (by decide +kernel) (by decide +kernel))
  exact absurd (congrFun (h₁.trans h₂.symm) 0) (by decide)

end IntegralBoxUniqueness
