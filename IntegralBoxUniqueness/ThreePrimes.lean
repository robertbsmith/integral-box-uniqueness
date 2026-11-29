module

public import IntegralBoxUniqueness.Interleave
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Uniqueness in dimension 3 when `n` has at most three prime factors

A tie between two minimal 3-dimensional boxes forces four distinct primes (`four_primes`), so
the minimal box is unique when `n` has at most three distinct prime factors
(`unique_of_three_primes`).
-/

namespace IntegralBoxUniqueness.Tie


/-- `(a, b, c)` is a sorted 3-dimensional box of volume `n` with minimal surface. Half the
surface of a box `x, y, z` is `xy + yz + zx`. -/
def IsOpt3 (n a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a * b * c = n ∧
    ∀ x y z : ℕ, x * y * z = n → a * b + b * c + c * a ≤ x * y + y * z + z * x

/-- In an optimal box, `b * c` has no divisor strictly between `b` and `c`. -/
lemma IsOpt3.no_div_bc {n a b c d : ℕ} (h : IsOpt3 n a b c) (hd : d ∣ b * c)
    (h1 : b < d) (h2 : d < c) : False := by
  obtain ⟨ha, -, -, hn, hopt⟩ := h
  obtain ⟨e, he⟩ := hd
  have := hopt a d e (by rw [← hn, mul_assoc, mul_assoc, he])
  have hd0 : 0 < d := by omega
  -- d + e < b + c because (d - b)(c - d) > 0 and de = bc
  have key : d + e < b + c := by
    zify at he h1 h2 hd0 ⊢
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have : a * (d + e) < a * (b + c) := Nat.mul_lt_mul_of_pos_left key ha
  nlinarith

/-- In an optimal box, `a * c` has no divisor strictly between `a` and `c`. -/
lemma IsOpt3.no_div_ac {n a b c d : ℕ} (h : IsOpt3 n a b c) (hd : d ∣ a * c)
    (h1 : a < d) (h2 : d < c) : False := by
  obtain ⟨ha, hab, -, hn, hopt⟩ := h
  obtain ⟨e, he⟩ := hd
  have := hopt b d e (by rw [← hn, mul_assoc b d e, ← he]; ring)
  have hd0 : 0 < d := by omega
  have key : d + e < a + c := by
    zify at he h1 h2 hd0 ⊢
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have hb : 0 < b := by omega
  have : b * (d + e) < b * (a + c) := Nat.mul_lt_mul_of_pos_left key hb
  nlinarith

/-- If `x * y` does not divide `n`, some prime appears in `x * y` more often than in `n`. -/
lemma exists_prime_of_not_dvd {x y n : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hn : n ≠ 0)
    (h : ¬ x * y ∣ n) :
    ∃ p, p.Prime ∧ padicValNat p n < padicValNat p x + padicValNat p y := by
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hx hy) hn, Finsupp.le_def] at h
  push Not at h
  obtain ⟨p, hp⟩ := h
  have hpp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime (x * y) hnp] at hp
    omega
  refine ⟨p, hpp, ?_⟩
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply, Nat.factorization_def _ hpp,
    Nat.factorization_def _ hpp, Nat.factorization_def _ hpp] at hp
  exact hp

/-- **The valuation step.** If `(x - y₁)(x - y₂)(x - y₃) = D x^2` with `D ≠ 0` an integer, and
`v(y₁) + v(y₃) < v(x)`, then `v(x) = v(y₂)`. -/
lemma val_eq_of_identity {p : ℕ} [Fact p.Prime] (x y₁ y₂ y₃ : ℚ) (D : ℤ) (hD : D ≠ 0)
    (hx : x ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (h₁ : x ≠ y₁) (h₂ : x ≠ y₂) (h₃ : x ≠ y₃)
    (hid : (x - y₁) * (x - y₂) * (x - y₃) = D * x ^ 2)
    (hn₁ : 0 ≤ padicValRat p y₁) (hn₃ : 0 ≤ padicValRat p y₃)
    (hv : padicValRat p y₁ + padicValRat p y₃ < padicValRat p x) :
    padicValRat p x = padicValRat p y₂ := by
  have s₁ : x - y₁ = -y₁ + x := by ring
  have s₂ : x - y₂ = x + -y₂ := by ring
  have s₃ : x - y₃ = -y₃ + x := by ring
  have d₁ : x - y₁ ≠ 0 := sub_ne_zero.mpr h₁
  have d₂ : x - y₂ ≠ 0 := sub_ne_zero.mpr h₂
  have d₃ : x - y₃ ≠ 0 := sub_ne_zero.mpr h₃
  have v₁ : padicValRat p (x - y₁) = padicValRat p y₁ := by
    rw [s₁, padicValRat.add_eq_of_lt (by rw [← s₁]; exact d₁) (neg_ne_zero.mpr hy₁) hx
      (by rw [padicValRat.neg]; linarith), padicValRat.neg]
  have v₃ : padicValRat p (x - y₃) = padicValRat p y₃ := by
    rw [s₃, padicValRat.add_eq_of_lt (by rw [← s₃]; exact d₃) (neg_ne_zero.mpr hy₃) hx
      (by rw [padicValRat.neg]; linarith), padicValRat.neg]
  by_contra hne
  have v₂ : padicValRat p (x - y₂) ≤ padicValRat p x := by
    rw [s₂, padicValRat.add_eq_min (by rw [← s₂]; exact d₂) hx (neg_ne_zero.mpr hy₂)
      (by rw [padicValRat.neg]; exact hne)]
    exact min_le_left _ _
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hL := congrArg (padicValRat p) hid
  rw [padicValRat.mul (mul_ne_zero d₁ d₂) d₃, padicValRat.mul d₁ d₂,
    padicValRat.mul hD' (pow_ne_zero 2 hx), padicValRat.pow, v₁, v₃] at hL
  have hDv : 0 ≤ padicValRat p (D : ℚ) := by
    rw [padicValRat.of_int]; exact Int.natCast_nonneg _
  push_cast at hL
  linarith

/-- The cubic identity at each side of the first box, over `ℚ`. -/
lemma cubic_at_first (x a b c a' b' c' : ℚ) (hx : x = a ∨ x = b ∨ x = c)
    (h3 : a * b * c = a' * b' * c')
    (h2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a') :
    (x - a') * (x - b') * (x - c') = ((a + b + c) - (a' + b' + c')) * x ^ 2 := by
  rcases hx with rfl | rfl | rfl
  · linear_combination -x * h2 + h3
  · linear_combination -x * h2 + h3
  · linear_combination -x * h2 + h3

/-- **Four primes.** Let `(a, b, c)` be optimal for `n`, and let `a' ≤ b' ≤ c'` be another
box of volume `n` with the same half-surface and a smaller shortest side. Then `n` has at
least four distinct prime factors. -/
theorem four_primes {n a b c a' b' c' : ℕ} (hT : IsOpt3 n a b c)
    (ha' : 0 < a') (hab' : a' ≤ b') (hbc' : b' ≤ c') (hn' : a' * b' * c' = n)
    (he2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a') (hlt : a' < a) :
    4 ≤ n.primeFactors.card := by
  obtain ⟨ha, hab, hbc, hn, -⟩ := id hT
  -- interleaving, over ℤ
  have hint := interleave (a : ℤ) b c a' b' c' (by exact_mod_cast ha') (by exact_mod_cast hab)
    (by exact_mod_cast hbc) (by exact_mod_cast hab') (by exact_mod_cast hbc')
    (by exact_mod_cast (hn.trans hn'.symm)) (by exact_mod_cast he2) (by exact_mod_cast hlt)
  obtain ⟨hbb', hc'c, hsum, -⟩ := hint
  have hbb' : b < b' := by exact_mod_cast hbb'
  have hc'c : c' < c := by exact_mod_cast hc'c
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hb' : 0 < b' := by omega
  have hc' : 0 < c' := by omega
  have hn0 : n ≠ 0 := by rw [← hn]; positivity
  -- the four products x*y with x ∈ {a, b}, y ∈ {b', c'} do not divide n
  have han : a * (b * c) = n := by rw [← hn, mul_assoc]
  have hbn : b * (a * c) = n := by rw [← hn]; ring
  have nd1 : ¬ a * b' ∣ n := by
    intro h
    have h' : a * b' ∣ a * (b * c) := han ▸ h
    exact hT.no_div_bc (Nat.dvd_of_mul_dvd_mul_left ha h') hbb' (by omega)
  have nd2 : ¬ a * c' ∣ n := by
    intro h
    have h' : a * c' ∣ a * (b * c) := han ▸ h
    exact hT.no_div_bc (Nat.dvd_of_mul_dvd_mul_left ha h') (by omega) hc'c
  have nd3 : ¬ b * b' ∣ n := by
    intro h
    have h' : b * b' ∣ b * (a * c) := hbn ▸ h
    exact hT.no_div_ac (Nat.dvd_of_mul_dvd_mul_left hb h') (by omega) (by omega)
  have nd4 : ¬ b * c' ∣ n := by
    intro h
    have h' : b * c' ∣ b * (a * c) := hbn ▸ h
    exact hT.no_div_ac (Nat.dvd_of_mul_dvd_mul_left hb h') (by omega) hc'c
  -- valuations of n split over both boxes
  have vsplit : ∀ p, p.Prime →
      padicValNat p n = padicValNat p a + padicValNat p b + padicValNat p c ∧
      padicValNat p n = padicValNat p a' + padicValNat p b' + padicValNat p c' := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · rw [← hn, padicValNat.mul (by positivity) (by omega), padicValNat.mul (by omega) (by omega)]
    · rw [← hn', padicValNat.mul (by positivity) (by omega),
        padicValNat.mul (by omega) (by omega)]
  -- the integer D = (a+b+c) - (a'+b'+c') is nonzero
  set D : ℤ := ((a : ℤ) + b + c) - (a' + b' + c') with hD
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  have hq3 : (a : ℚ) * b * c = a' * b' * c' := by exact_mod_cast (hn.trans hn'.symm)
  have hq2 : (a : ℚ) * b + b * c + c * a = a' * b' + b' * c' + c' * a' := by exact_mod_cast he2
  have hDq : ((D : ℤ) : ℚ) = ((a : ℚ) + b + c) - (a' + b' + c') := by rw [hD]; push_cast; ring
  -- the valuation step for x ∈ {a, b} and y ∈ {b', c'} (o is the remaining side)
  have step : ∀ (x y o : ℕ), 0 < x → 0 < y → 0 < o → a' < x → x < y → x < o →
      (∀ p, p.Prime → padicValNat p n = padicValNat p a' + padicValNat p y + padicValNat p o) →
      ((x : ℚ) - a') * (x - y) * (x - o) = D * (x : ℚ) ^ 2 →
      ¬ x * y ∣ n → ∃ p, p.Prime ∧ padicValNat p x = padicValNat p y ∧
        padicValNat p n < 2 * padicValNat p x := by
    intro x y o hx0 hy0 ho0 hxa hxy hxo hv hid hnd
    obtain ⟨p, hp, hpv⟩ := exists_prime_of_not_dvd hx0.ne' hy0.ne' hn0 hnd
    have : Fact p.Prime := ⟨hp⟩
    have hvn := hv p hp
    have nn : ∀ m : ℕ, 0 ≤ padicValRat p (m : ℚ) := fun m => by
      rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
    have pos : ∀ m : ℕ, 0 < m → (m : ℚ) ≠ 0 := fun m hm => by exact_mod_cast hm.ne'
    have hnat : padicValNat p a' + padicValNat p o < padicValNat p x := by omega
    have hrat : padicValRat p (a' : ℚ) + padicValRat p (o : ℚ) < padicValRat p (x : ℚ) := by
      rw [padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]; exact_mod_cast hnat
    have key := val_eq_of_identity (p := p) (x : ℚ) a' y o D hD0 (pos x hx0) (pos a' ha')
      (pos y hy0) (pos o ho0) (by exact_mod_cast hxa.ne') (by exact_mod_cast hxy.ne)
      (by exact_mod_cast hxo.ne) hid (nn a') (nn o) hrat
    rw [padicValRat.of_nat, padicValRat.of_nat] at key
    have key' : padicValNat p x = padicValNat p y := by exact_mod_cast key
    exact ⟨p, hp, key', by omega⟩
  have idA := cubic_at_first (a : ℚ) a b c a' b' c' (Or.inl rfl) hq3 hq2
  have idB := cubic_at_first (b : ℚ) a b c a' b' c' (Or.inr (Or.inl rfl)) hq3 hq2
  rw [← hDq] at idA idB
  have vs1 : ∀ p, p.Prime →
      padicValNat p n = padicValNat p a' + padicValNat p b' + padicValNat p c' :=
    fun p hp => (vsplit p hp).2
  have vs2 : ∀ p, p.Prime →
      padicValNat p n = padicValNat p a' + padicValNat p c' + padicValNat p b' :=
    fun p hp => by have := (vsplit p hp).2; omega
  obtain ⟨p₁, hp₁, e₁, l₁⟩ := step a b' c' ha hb' hc' hlt (by omega) (by omega) vs1 idA nd1
  obtain ⟨p₂, hp₂, e₂, l₂⟩ := step b b' c' hb hb' hc' (by omega) hbb' (by omega) vs1 idB nd3
  obtain ⟨p₃, hp₃, e₃, l₃⟩ := step a c' b' ha hc' hb' hlt (by omega) (by omega) vs2
    (by linear_combination idA) nd2
  obtain ⟨p₄, hp₄, e₄, l₄⟩ := step b c' b' hb hc' hb' (by omega) (by omega) hbb' vs2
    (by linear_combination idB) nd4
  -- the four primes are distinct: two of them would give one prime more than half of n
  -- in two different sides of the same box
  have v₁ := vsplit p₁ hp₁; have v₂ := vsplit p₂ hp₂
  have v₃ := vsplit p₃ hp₃; have v₄ := vsplit p₄ hp₄
  have n12 : p₁ ≠ p₂ := by rintro rfl; omega
  have n13 : p₁ ≠ p₃ := by rintro rfl; omega
  have n14 : p₁ ≠ p₄ := by rintro rfl; omega
  have n23 : p₂ ≠ p₃ := by rintro rfl; omega
  have n24 : p₂ ≠ p₄ := by rintro rfl; omega
  have n34 : p₃ ≠ p₄ := by rintro rfl; omega
  -- each divides n
  have mem : ∀ p, p.Prime → 0 < padicValNat p n → p ∈ n.primeFactors := fun p hp hv =>
    Nat.mem_primeFactors.mpr ⟨hp, dvd_of_one_le_padicValNat hv, hn0⟩
  have m₁ := mem p₁ hp₁ (by omega); have m₂ := mem p₂ hp₂ (by omega)
  have m₃ := mem p₃ hp₃ (by omega); have m₄ := mem p₄ hp₄ (by omega)
  have hsub : ({p₁, p₂, p₃, p₄} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({p₁, p₂, p₃, p₄} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]),
      Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- **Uniqueness for `k = 3` when `n` has at most three distinct prime factors.** -/
theorem unique_of_three_primes {n a b c a' b' c' : ℕ}
    (hT : IsOpt3 n a b c) (hT' : IsOpt3 n a' b' c') (hω : n.primeFactors.card ≤ 3) :
    a = a' ∧ b = b' ∧ c = c' := by
  have he2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a' :=
    le_antisymm (hT.2.2.2.2 a' b' c' hT'.2.2.2.1) (hT'.2.2.2.2 a b c hT.2.2.2.1)
  rcases lt_trichotomy a' a with h | h | h
  · have := four_primes hT hT'.1 hT'.2.1 hT'.2.2.1 hT'.2.2.2.1 he2 h
    omega
  · subst h
    have ha : 0 < (a' : ℤ) := by exact_mod_cast hT.1
    have h3 : (a' : ℤ) * b * c = a' * b' * c' := by
      exact_mod_cast hT.2.2.2.1.trans hT'.2.2.2.1.symm
    have h2 : (a' : ℤ) * b + b * c + c * a' = a' * b' + b' * c' + c' * a' := by
      exact_mod_cast he2
    obtain ⟨h1, h2⟩ := eq_of_first_eq (a' : ℤ) b c b' c' ha (by exact_mod_cast hT.2.2.1)
      (by exact_mod_cast hT'.2.2.1) h3 h2
    exact ⟨rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have := four_primes hT' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 he2.symm h
    omega

end IntegralBoxUniqueness.Tie
