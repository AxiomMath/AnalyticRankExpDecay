module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.RootNumber.Coprime
import Mathlib.Tactic.Lemma

/-!
# The quadratic character, the completed twist and root numbers on local classes

The quadratic character `χ_Δ(n)` is multiplicative in `Δ`, which gives `χ_{δe} = χ_δ χ_e` for the
fixed-ramification split. The primitive central completion `Λ*_{g,Δ}` is the twisted
`L`-function times its gamma factor. On a local class `𝒞_{g,s,a}` the root number
`ε_{g,Δ}` is constant: it is `χ_e(-q_g)` times quantities depending only on `g`, and `χ_e(-q_g)`
depends only on the sign of `e` and on `e` modulo `Q_g`.

## Main results

* `quadraticCharacter_mul`: `χ_{ab}(n) = χ_a(n) χ_b(n)` for `a, b ≠ 0`.
* `quadraticCharacter_mul_of_bad_decomposition`: `χ_{δe} = χ_δ χ_e`.
* `primitiveCentralCompletion_eq_gamma_mul_twistL`: `Λ*_{g,Δ}(z)` through the gamma factor and
  `L(·, g ⊗ χ_Δ)`.
* `localClass_fundamental_odd_coprime`: the members of a local class are odd fundamental
  discriminants coprime to `2 q_g`.
* `primitiveRootNumber_const_localClass`: the root number is constant on each local class.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Multiplicativity of the Kronecker character in the numerator -/

/-- The sign factor of `quadraticCharacter` multiplies correctly for a product of two nonzero
integers. -/
private lemma quadraticCharacter_sign_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) :
    (if n < 0 ∧ a * b < 0 then (-1 : ℂ) else 1) =
      (if n < 0 ∧ a < 0 then (-1 : ℂ) else 1) * (if n < 0 ∧ b < 0 then (-1 : ℂ) else 1) := by
  by_cases hn : n < 0
  · have hmain : (if a * b < 0 then (-1 : ℂ) else 1) = (if a < 0 then (-1 : ℂ) else 1) *
        (if b < 0 then (-1 : ℂ) else 1) := by
      by_cases h1 : a < 0 <;> by_cases h2 : b < 0
      · have hnot : ¬ a * b < 0 :=
          not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) (le_of_lt h2))
        simp [h1, h2, hnot]
      · have hbpos : 0 < b := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hb)
        have hlt : a * b < 0 := mul_neg_of_neg_of_pos h1 hbpos
        simp [h1, h2, hlt]
      · have hapos : 0 < a := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm ha)
        have hlt : a * b < 0 := mul_neg_of_pos_of_neg hapos h2
        simp [h1, h2, hlt]
      · have hapos : 0 < a := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm ha)
        have hbpos : 0 < b := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hb)
        have hnot : ¬ a * b < 0 := not_lt_of_ge (mul_nonneg (le_of_lt hapos) (le_of_lt hbpos))
        simp [h1, h2, hnot]
    simpa [hn] using hmain
  · simp [hn]

/-- The value of the quadratic character at `0` for a product of two integers. -/
private lemma quadraticCharacter_zero_mul {a b : ℤ} :
    quadraticCharacter (a * b) 0 = quadraticCharacter a 0 * quadraticCharacter b 0 := by
  unfold quadraticCharacter
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  by_cases h1 : a.natAbs = 1 <;> by_cases h2 : b.natAbs = 1
  · have hC1 : (↑(a * b).natAbs : ℤ) = 1 := by
      exact_mod_cast (by rw [Int.natAbs_mul, h1, h2] : (a * b).natAbs = 1)
    simp only [hC1, h1, h2, ite_true, mul_one,
      Nat.cast_one]
  · have hC1 : ¬ (↑(a * b).natAbs : ℤ) = 1 := by
      intro h
      have h' : (a * b).natAbs = 1 := by exact_mod_cast h
      rw [Int.natAbs_mul, h1] at h'
      norm_num at h'
      exact h2 h'
    have hC3 : ¬ (↑b.natAbs : ℤ) = 1 := by
      intro h
      exact h2 (by exact_mod_cast h)
    simp only [hC1, h1, hC3, ite_true, ite_false, mul_zero,
      Nat.cast_one]
  · have hC1 : ¬ (↑(a * b).natAbs : ℤ) = 1 := by
      intro h
      have h' : (a * b).natAbs = 1 := by exact_mod_cast h
      rw [Int.natAbs_mul, h2] at h'
      norm_num at h'
      exact h1 h'
    have hC2 : ¬ (↑a.natAbs : ℤ) = 1 := by
      intro h
      exact h1 (by exact_mod_cast h)
    simp only [hC1, hC2, h2, ite_true, ite_false, mul_one,
      Nat.cast_one]
  · have hC1 : ¬ (↑(a * b).natAbs : ℤ) = 1 := by
      intro h
      have h' : (a * b).natAbs = 1 := by exact_mod_cast h
      rw [Int.natAbs_mul] at h'
      exact h1 (mul_eq_one.mp h').1
    have hC2 : ¬ (↑a.natAbs : ℤ) = 1 := by
      intro h
      exact h1 (by exact_mod_cast h)
    have hC3 : ¬ (↑b.natAbs : ℤ) = 1 := by
      intro h
      exact h2 (by exact_mod_cast h)
    simp only [hC1, hC2, hC3, ite_false, mul_zero]

/-- The quadratic character is multiplicative in its numerator. -/
lemma quadraticCharacter_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ) :
    quadraticCharacter (a * b) n = quadraticCharacter a n * quadraticCharacter b n := by
  classical
  by_cases hn : n = 0
  · subst n
    exact quadraticCharacter_zero_mul (a := a) (b := b)
  · unfold quadraticCharacter
    rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
    have hsign : (if n < 0 ∧ a * b < 0 then (-1 : ℂ) else 1) =
        (if n < 0 ∧ a < 0 then (-1 : ℂ) else 1) * (if n < 0 ∧ b < 0 then (-1 : ℂ) else 1) :=
      quadraticCharacter_sign_mul ha hb n
    rw [hsign]
    have hP : n.natAbs.factorization.prod (fun p k => kroneckerLocal (a * b) p ^ k) =
        n.natAbs.factorization.prod (fun p k => kroneckerLocal a p ^ k) *
          n.natAbs.factorization.prod (fun p k => kroneckerLocal b p ^ k) := by
      rw [← Finsupp.prod_mul]
      apply Finsupp.prod_congr
      intro p hp
      have hp_pf : p ∈ n.natAbs.primeFactors := by
        simpa [Nat.support_factorization] using hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
      rw [kroneckerLocal_mul a b hpp, mul_pow]
    rw [hP]
    ring

/-- Character identity for the fixed-ramification split: if `δ ∈ 𝒜_g`, `e` is an odd fundamental
discriminant with `(e, 2 q_g) = 1`, and `Δ = δ e` is fundamental, then
`χ_Δ(n) = χ_δ(n) χ_e(n)` for every integer `n` (the integer-argument Kronecker character). -/
theorem quadraticCharacter_mul_of_bad_decomposition (g : HolomorphicNewform) {delta e : ℤ}
    (hdelta : delta ∈ fixedDiscriminants g) (he : IsFundamental e) (n : ℤ) :
    quadraticCharacter (delta * e) n = quadraticCharacter delta n * quadraticCharacter e n :=
  quadraticCharacter_mul (ne_zero_of_mem_fixedDiscriminants hdelta) (IsFundamental.ne_zero he) n

/-! ### Gamma-product expression of the primitive central completion -/

/-- For `0 ≤ x` and `0 < y`, `((x / y) : ℂ) ^ z · (y : ℂ) ^ z = (x : ℂ) ^ z`. -/
private lemma cpow_quotient_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (z : ℂ) :
    (((x / y : ℝ) : ℂ) ^ z) * (((y : ℝ) : ℂ) ^ z) = ((x : ℝ) : ℂ) ^ z := by
  rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg hx (le_of_lt hy)) (le_of_lt hy) z]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [div_mul_cancel₀ x (ne_of_gt hy)]

/-- For `0 ≤ q`, `(√q : ℂ) ^ z = (q : ℂ) ^ (z / 2)`. -/
private lemma cpow_sqrt (q : ℝ) (hq : 0 ≤ q) (z : ℂ) :
    ((Real.sqrt q : ℝ) : ℂ) ^ z = (q : ℂ) ^ (z / 2) := by
  rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by norm_num; ring]
  rw [Complex.cpow_mul_ofReal_nonneg hq (1 / 2 : ℝ) z]
  congr 1
  rw [Real.sqrt_eq_rpow]

/-- The completed central `L`-function through the gamma factor: for a fundamental `Δ` and
`Re(k_g/2 + z) > 0`,
`Λ*_{g,Δ}(z) = (√q_{g_Δ} / (2π))^z · Γ(k_g/2 + z) / Γ(k_g/2) · L(1/2 + z, g ⊗ χ_Δ)`. -/
theorem primitiveCentralCompletion_eq_gamma_mul_twistL
    (g : HolomorphicNewform) {Delta : ℤ} {z : ℂ}
    (hz : 0 < ((weight g : ℂ) / 2 + z).re) :
    primitiveCentralCompletion g Delta z =
      (((Real.sqrt (level (primitiveTwist g Delta) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
        (Complex.Gamma ((weight g : ℂ) / 2 + z) / Complex.Gamma ((weight g : ℂ) / 2)) *
        twistL g Delta (1 / 2 + z) := by
  unfold primitiveCentralCompletion twistL unitaryL
  rw [weight_primitiveTwist g _]
  have hExp : (1 / 2 + z + ((weight g : ℂ) - 1) / 2) = ((weight g : ℂ) / 2 + z) := by ring
  rw [hExp]
  have hΓz : Complex.Gamma ((weight g : ℂ) / 2 + z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hz
  have hΓ' : (Complex.Gamma ((weight g : ℂ) / 2 + z) / Complex.Gamma ((weight g : ℂ) / 2)) *
      ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z) /
        Complex.Gamma ((weight g : ℂ) / 2 + z)) =
      (2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z) / Complex.Gamma ((weight g : ℂ) / 2) := by
    rw [div_mul_div_comm]
    rw [mul_comm (Complex.Gamma ((weight g : ℂ) / 2)) (Complex.Gamma ((weight g : ℂ) / 2 + z))]
    rw [mul_div_mul_left ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z))
      (Complex.Gamma ((weight g : ℂ) / 2)) hΓz]
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hpow : (2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2) *
        ((level (primitiveTwist g Delta) : ℕ) : ℂ) ^ (z / 2) =
      (((Real.sqrt (level (primitiveTwist g Delta) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
        (2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z) := by
    have hadd : (2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z) =
        (2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2) * (2 * Real.pi : ℂ) ^ z :=
      Complex.cpow_add (x := (2 * Real.pi : ℂ)) ((weight g : ℂ) / 2) z h2π
    have hq : (((Real.sqrt (level (primitiveTwist g Delta) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
          ((2 * Real.pi : ℂ) ^ z) =
        ((Real.sqrt (level (primitiveTwist g Delta) : ℝ) : ℂ) ^ z) := by
      simpa using cpow_quotient_mul (Real.sqrt (level (primitiveTwist g Delta) : ℝ))
        (2 * Real.pi) (Real.sqrt_nonneg _) (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) z
    have hsqrt : ((Real.sqrt (level (primitiveTwist g Delta) : ℝ) : ℂ) ^ z) =
        (((level (primitiveTwist g Delta) : ℕ) : ℂ) ^ (z / 2)) := by
      simpa using cpow_sqrt (level (primitiveTwist g Delta) : ℝ) (Nat.cast_nonneg _) z
    rw [hadd]
    rw [mul_comm ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) ((2 * Real.pi : ℂ) ^ z)]
    rw [← mul_assoc]
    rw [hq, hsqrt]
    rw [mul_comm]
  have hF : ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2) / Complex.Gamma ((weight g : ℂ) / 2)) *
        ((level (primitiveTwist g Delta) : ℕ) : ℂ) ^ (z / 2) =
      (((Real.sqrt (level (primitiveTwist g Delta) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
        (Complex.Gamma ((weight g : ℂ) / 2 + z) / Complex.Gamma ((weight g : ℂ) / 2)) *
        ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2 + z) /
          Complex.Gamma ((weight g : ℂ) / 2 + z)) := by
    rw [mul_assoc]
    rw [hΓ']
    rw [div_mul_eq_mul_div, mul_div_assoc']
    rw [hpow]
  dsimp
  rw [hF]
  ring

/-! ### Root numbers on local classes -/

/-- Members of a local class are odd fundamental discriminants coprime to `2 q_g`. -/
lemma localClass_fundamental_odd_coprime (g : HolomorphicNewform) {s a e : ℤ}
    (hs : s = -1 ∨ s = 1) (ha : IsCoprime a (classModulus g : ℤ)) (hsa : s * a ≡ 1 [ZMOD 4])
    (he : e ∈ localClass g s a) :
    IsFundamental e ∧ Odd e ∧ Nat.Coprime e.natAbs (2 * level g) := by
  rcases he with ⟨r, hr_pos, hsq_r, hr_eq, he_r⟩
  have hcop_rQ : Nat.Coprime r (classModulus g) := by
    have hcop_r : Nat.Coprime (r : ℤ).natAbs (classModulus g) := coprime_natAbs_of_modEq ha hr_eq
    simpa using hcop_r
  have hcop_r2q : Nat.Coprime r (2 * level g) := (coprime_classModulus_iff (g := g)).mp hcop_rQ
  have hodd_r : Odd r := odd_of_coprime hcop_rQ (two_dvd_classModulus g)
  have hen : e.natAbs = r := by
    rw [he_r]
    rcases hs with rfl | rfl <;> simp
  have hsq_e : Squarefree e := by
    apply Int.squarefree_natAbs.mp
    simpa [hen] using hsq_r
  have he4 : e % 4 = 1 := by
    rw [he_r]
    have hr4 : (r : ℤ) ≡ a [ZMOD (4 : ℤ)] :=
      Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (four_dvd_classModulus g)) hr_eq
    have hsr1 : s * (r : ℤ) ≡ 1 [ZMOD (4 : ℤ)] := (Int.ModEq.mul_left s hr4).trans hsa
    rw [Int.ModEq] at hsr1
    norm_num at hsr1
    exact hsr1
  refine ⟨fundamental_of_squarefree_mod_four hsq_e he4, ?_, ?_⟩
  · rw [he_r]
    have hodd_s : Odd s := by rcases hs with rfl | rfl <;> norm_num
    exact Odd.mul hodd_s (by exact_mod_cast hodd_r)
  · simpa [hen] using hcop_r2q

/-- The value of `χ_Δ(-m)` depends only on the sign of `Δ` and on the local values at the primes
dividing `m`. -/
private lemma quadraticCharacter_neg_nat {Δ Δ' : ℤ} {m : ℕ} (hm : m ≠ 0)
    (hsign : (Δ < 0 ↔ Δ' < 0))
    (hpri : ∀ p : ℕ, p.Prime → p ∣ m → kroneckerLocal Δ p = kroneckerLocal Δ' p) :
    quadraticCharacter Δ (-(m : ℤ)) = quadraticCharacter Δ' (-(m : ℤ)) := by
  unfold quadraticCharacter
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hn : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (ne_of_gt hmpos))
  rw [ite_eq_right hn, ite_eq_right hn]
  have hsign_eq : (if (-(m : ℤ) < 0 ∧ Δ < 0) then (-1 : ℂ) else 1) =
      (if (-(m : ℤ) < 0 ∧ Δ' < 0) then (-1 : ℂ) else 1) := by
    have hneg : -(m : ℤ) < 0 := neg_lt_zero.mpr (by exact_mod_cast hmpos)
    simp [hsign]
  rw [hsign_eq]
  congr 1
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  apply Finsupp.prod_congr
  intro p hp
  have hp_pf : p ∈ m.primeFactors := by
    simpa [Nat.support_factorization] using hp
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hpd : p ∣ m := (Nat.mem_primeFactors.mp hp_pf).2.1
  rw [hpri p hpp hpd]

/-- The value `χ_e(-q_g)` is constant on each local class. -/
private lemma quadraticCharacter_neg_level_const {g : HolomorphicNewform} {s a e e' : ℤ}
    (hs : s = -1 ∨ s = 1) (hsa : s * a ≡ 1 [ZMOD 4])
    (he : e ∈ localClass g s a) (he' : e' ∈ localClass g s a) :
    quadraticCharacter e (-(level g : ℤ)) = quadraticCharacter e' (-(level g : ℤ)) := by
  rcases he with ⟨r, hr_pos, _, hr_eq, he_r⟩
  rcases he' with ⟨r', hr'_pos, _, hr'_eq, he'_r'⟩
  have hrr' : (r : ℤ) ≡ (r' : ℤ) [ZMOD (classModulus g : ℤ)] := hr_eq.trans hr'_eq.symm
  have hee' : e ≡ e' [ZMOD (classModulus g : ℤ)] := by
    rw [he_r, he'_r']
    exact Int.ModEq.mul_left s hrr'
  have hpri : ∀ p : ℕ, p.Prime → p ∣ level g → kroneckerLocal e p = kroneckerLocal e' p := by
    intro p hp hpdvd
    have hpdvd2 : p ∣ 2 * level g := by
      simpa [mul_comm] using (dvd_mul_of_dvd_right hpdvd 2)
    have hpQ : p ∣ classModulus g := prime_dvd_classModulus_of_dvd_level hp hpdvd2
    have heq : quadraticCharacter e (p : ℤ) = quadraticCharacter e' (p : ℤ) :=
      quadraticCharacter_eq_of_modEq hp hpQ (eight_dvd_classModulus g) hee'
    rwa [quadraticCharacter_prime hp, quadraticCharacter_prime hp] at heq
  have hsign : (e < 0 ↔ e' < 0) := by
    rw [he_r, he'_r']
    rcases hs with rfl | rfl <;> constructor <;> intro _ <;> omega
  have hlevel_ne : level g ≠ 0 := by
    unfold level
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) g.one_le_q)
  exact quadraticCharacter_neg_nat hlevel_ne hsign hpri

/-- Fixed root number on a class: for `s ∈ {-1, 1}`, `a` coprime to `Q_g` and `s a ≡ 1 (mod 4)`
(the parameter range of the class `𝒞_{g,s,a}`), the root number `ε_{g,e}` of `g ⊗ χ_e` is
constant for `e ∈ 𝒞_{g,s,a}`.

This follows from the coprime twist root-number formula `primitiveRootNumber_of_coprime`
(Atkin–Li). -/
theorem primitiveRootNumber_const_localClass (g : HolomorphicNewform) {s a : ℤ}
    (hs : s = -1 ∨ s = 1) (ha : IsCoprime a (classModulus g : ℤ)) (hsa : s * a ≡ 1 [ZMOD 4]) :
    ∃ c : ℂ, ∀ e ∈ localClass g s a, primitiveRootNumber g e = c := by
  classical
  by_cases hn : ∃ e : ℤ, e ∈ localClass g s a
  · let e₀ : ℤ := Classical.choose hn
    have he₀ : e₀ ∈ localClass g s a := Classical.choose_spec hn
    refine ⟨primitiveRootNumber g e₀, ?_⟩
    intro e he
    have hfund_e : IsFundamental e := (localClass_fundamental_odd_coprime g hs ha hsa he).1
    have hcop_e : Nat.Coprime e.natAbs (2 * level g) :=
      (localClass_fundamental_odd_coprime g hs ha hsa he).2.2
    have hfund₀ : IsFundamental e₀ := (localClass_fundamental_odd_coprime g hs ha hsa he₀).1
    have hcop₀ : Nat.Coprime e₀.natAbs (2 * level g) :=
      (localClass_fundamental_odd_coprime g hs ha hsa he₀).2.2
    have hch : quadraticCharacter e (-(level g : ℤ)) = quadraticCharacter e₀ (-(level g : ℤ)) :=
      quadraticCharacter_neg_level_const (g := g) (hs := hs) (hsa := hsa) (he := he)
        (he' := he₀)
    rw [primitiveRootNumber_of_coprime g hfund_e hcop_e,
      primitiveRootNumber_of_coprime g hfund₀ hcop₀, hch]
  · refine ⟨0, ?_⟩
    intro e he
    exact False.elim (hn ⟨e, he⟩)


end AnalyticRankExpDecay

end
