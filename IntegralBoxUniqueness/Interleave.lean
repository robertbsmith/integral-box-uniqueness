module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Int.Star
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Ties between 3-dimensional boxes interleave

If `a ≤ b ≤ c` and `a' ≤ b' ≤ c'` are different boxes with the same volume and the same
half-surface, named so that `a' < a`, then `a' < a ≤ b < b' ≤ c' < c` and `c < (c - b')^2`
(`interleave`). If `a = a'` the boxes are equal (`eq_of_first_eq`).
-/

namespace IntegralBoxUniqueness.Tie


/-- The cubic with roots `a, b, c`, evaluated at a side `y` of the other box, equals
`Δ y^2`. -/
lemma cubic_at_other_side (a b c a' b' c' : ℤ)
    (h3 : a * b * c = a' * b' * c')
    (h2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a') :
    (a' - a) * (a' - b) * (a' - c) = ((a' + b' + c') - (a + b + c)) * a' ^ 2 ∧
    (b' - a) * (b' - b) * (b' - c) = ((a' + b' + c') - (a + b + c)) * b' ^ 2 ∧
    (c' - a) * (c' - b) * (c' - c) = ((a' + b' + c') - (a + b + c)) * c' ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a' * h2 - h3
  · linear_combination b' * h2 - h3
  · linear_combination c' * h2 - h3

/-- The same identity seen from the first box, at its largest side `c`. -/
lemma cubic_at_c (a b c a' b' c' : ℤ)
    (h3 : a * b * c = a' * b' * c')
    (h2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a') :
    (c - a') * (c - b') * (c - c') = ((a + b + c) - (a' + b' + c')) * c ^ 2 := by
  linear_combination -c * h2 + h3

/-- **Interleaving.** Two sorted boxes of positive integers with the same volume and the
same half-surface, named so that `a' < a`, satisfy `a ≤ b < b' ≤ c' < c`, the sum of the
sides of the second box is strictly smaller, and `c < (c - b')^2`. -/
theorem interleave (a b c a' b' c' : ℤ)
    (ha' : 0 < a') (hab : a ≤ b) (hbc : b ≤ c) (hab' : a' ≤ b') (hbc' : b' ≤ c')
    (h3 : a * b * c = a' * b' * c')
    (h2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a')
    (hlt : a' < a) :
    b < b' ∧ c' < c ∧ a' + b' + c' < a + b + c ∧ c < (c - b') ^ 2 := by
  obtain ⟨fa, fb, fc⟩ := cubic_at_other_side a b c a' b' c' h3 h2
  set Δ := (a' + b' + c') - (a + b + c) with hΔdef
  have ha : 0 < a := lt_trans ha' hlt
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hb' : 0 < b' := lt_of_lt_of_le ha' hab'
  have hc' : 0 < c' := lt_of_lt_of_le hb' hbc'
  -- Step 1: Δ < 0, because all three factors of the cubic at a' are negative.
  have hΔ : Δ < 0 := by
    have h1 : 0 < (a' - a) * (a' - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h2' : (a' - a) * (a' - b) * (a' - c) < 0 := mul_neg_of_pos_of_neg h1 (by linarith)
    have hsq : 0 < a' ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    have : 0 ≤ Δ * a' ^ 2 := mul_nonneg hcon hsq.le
    linarith
  -- Step 2: c' < c, else the cubic at c' would be nonnegative.
  have hc'c : c' < c := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 ≤ (c' - a) * (c' - b) := mul_nonneg (by linarith) (by linarith)
    have h2' : 0 ≤ (c' - a) * (c' - b) * (c' - c) := mul_nonneg h1 (by linarith)
    have : Δ * c' ^ 2 < 0 := mul_neg_of_neg_of_pos hΔ (by positivity)
    linarith
  -- Step 3: b < b'. If b' ≤ b, either b' < a (then the volume of the second box is
  -- too small) or a ≤ b' ≤ b (then the cubic at b' is nonnegative).
  have hbb' : b < b' := by
    by_contra hcon
    push Not at hcon
    rcases lt_or_ge b' a with h | h
    · -- a' < a, b' < a ≤ b, c' < c: the second box has smaller volume.
      have e1 : a' * b' < a * b :=
        mul_lt_mul'' hlt (lt_of_lt_of_le h hab) ha'.le hb'.le
      have e2 : a' * b' * c' < a * b * c :=
        mul_lt_mul'' e1 hc'c (by positivity) hc'.le
      linarith
    · have h1 : (b' - a) * (b' - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2' : 0 ≤ (b' - a) * (b' - b) * (b' - c) := mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
      have : Δ * b' ^ 2 < 0 := mul_neg_of_neg_of_pos hΔ (by positivity)
      linarith
  refine ⟨hbb', hc'c, by linarith, ?_⟩
  -- Step 4: (c - a')(c - b')(c - c') = -Δ c^2 ≥ c^2, with 0 < c - c' ≤ c - b' and
  -- 0 < c - a' < c. Hence c (c - b')^2 > (c - a')(c - b')(c - c') ≥ c^2.
  have g := cubic_at_c a b c a' b' c' h3 h2
  have hneg : 1 ≤ (a + b + c) - (a' + b' + c') := by linarith
  set P := (c - b') * (c - c') with hP
  have hge : c ^ 2 ≤ (c - a') * P := by
    rw [hP, ← mul_assoc, g]
    exact le_mul_of_one_le_left (sq_nonneg c) hneg
  have hx : 0 < c - c' := by linarith
  have hpos : 0 < P := mul_pos (by linarith) hx
  have hlt2 : (c - a') * P < c * P := mul_lt_mul_of_pos_right (by linarith) hpos
  have hcP : c * c < c * P := by nlinarith
  have hcP' : c < P := lt_of_mul_lt_mul_left hcP hc.le
  have hPle : P ≤ (c - b') ^ 2 := by
    rw [hP, sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- If the smallest sides agree, the boxes are the same. -/
theorem eq_of_first_eq (a b c b' c' : ℤ) (ha : 0 < a)
    (hbc : b ≤ c) (hbc' : b' ≤ c')
    (h3 : a * b * c = a * b' * c')
    (h2 : a * b + b * c + c * a = a * b' + b' * c' + c' * a) :
    b = b' ∧ c = c' := by
  have hp : b * c = b' * c' := by
    have := h3; rw [mul_assoc, mul_assoc] at this
    exact mul_left_cancel₀ ha.ne' this
  have hs : b + c = b' + c' := by
    have : a * (b + c) = a * (b' + c') := by linarith
    exact mul_left_cancel₀ ha.ne' this
  -- (c - b)^2 = (b + c)^2 - 4bc is the same for both boxes, and both differences are
  -- nonnegative, so they are equal.
  have hsq : (c - b) ^ 2 = (c' - b') ^ 2 := by
    have e1 : (c - b) ^ 2 = (b + c) ^ 2 - 4 * (b * c) := by ring
    have e2 : (c' - b') ^ 2 = (b' + c') ^ 2 - 4 * (b' * c') := by ring
    rw [e1, e2, hs, hp]
  have hm : (c - b - (c' - b')) * ((c - b) + (c' - b')) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hm with h | h
  · constructor <;> linarith
  · constructor <;> linarith

end IntegralBoxUniqueness.Tie
