module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Data.Finsupp.Pointwise

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Divisors.Basic
import AnalyticRankExpDecay.NumberTheory.Divisors.Convolution
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.DriftBounds
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init

/-!
# Coefficient majorants for the factors of the auxiliary polynomial

The auxiliary and companion polynomials are literal convolutions of a small factor (`M_y` or
`N_y`), the quadratic correction Taylor factor `E₂[±W]` and the retained block Taylor product
`∏*_{s < R_i} E_{k_s}[±P_s]`. This file bounds their coefficients by divisor-function envelopes:
`|E₂[±W](n)| ≤ e^{|A₂|} d₂(n) n^{-σ}` (the correction polynomial lives on `p`, `p²`, `p³` with
coefficients bounded through Deligne's bound), and `|A * ∏* E_{k_s}[±P_s](n)| ≤ d₂(n) n^{-σ}`.
For the second one an envelope `|F(n)| ≤ d₂(n) n^{-σ}` with a prime-support condition is
propagated through convolutions of factors on disjoint prime sets, and the block Taylor factors
are controlled by `2^h / h! ≤ h + 1`.

## Main results

* `literalTaylor_correction_coeff_le`: the envelope of `E₂[±W]`.
* `dirichletConvolution_retainedBlockTaylorProduct_coeff_le`: the envelope of the small factor
  times the retained block Taylor product.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The correction coefficient majorant -/

/-- The coefficient formula of the literal convolution. -/
private lemma dirichletConvolution_apply (A B : ℕ →₀ ℂ) (n : ℕ) :
    dirichletConvolution A B n = ∑ u ∈ (Finset.Icc 1 n).filter (· ∣ n), A u * B (n / u) := rfl

/-- `d₂(n)` is the number of divisors of `n`. -/
private lemma divisorFunction_two_eq_card (n : ℕ) :
    divisorFunction 2 n = n.divisors.card := by
  rw [divisorFunction_eq_zeta_pow, pow_two, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.zeta a *
    ArithmeticFunction.zeta b), Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hq : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)).ne'
  simp [ArithmeticFunction.zeta_apply, hd0, hq]

/-- The unit convolution: `(δ₁ * B)(n) = B(n)` for `n ≠ 0`. -/
private lemma conv_single_one_apply (B : ℕ →₀ ℂ) (n : ℕ) (hn : n ≠ 0) :
    dirichletConvolution (Finsupp.single 1 1) B n = B n := by
  rw [dirichletConvolution_apply, Finset.sum_eq_single 1]
  · simp
  · intro u hu hu1
    simp [Ne.symm hu1]
  · intro h
    exfalso
    apply h
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hn⟩, one_dvd n⟩

/-- Evaluation of `E₂[V]`. -/
private lemma literalTaylor_two_apply (V : ℕ →₀ ℂ) (n : ℕ) (hn : n ≠ 0) :
    literalTaylor 2 V n = Finsupp.single 1 1 n + V n +
      (1 / 2 : ℂ) * ∑ u ∈ n.divisors, V u * V (n / u) := by
  have h1 : literalPower V 1 = dirichletConvolution (Finsupp.single 1 1) V := rfl
  have h2 : literalPower V 2 =
      dirichletConvolution (dirichletConvolution (Finsupp.single 1 1) V) V := rfl
  have hsum : literalTaylor 2 V = ((Nat.factorial 0 : ℂ)⁻¹) • literalPower V 0 +
      ((Nat.factorial 1 : ℂ)⁻¹) • literalPower V 1 +
      ((Nat.factorial 2 : ℂ)⁻¹) • literalPower V 2 := by
    simp only [literalTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
  rw [hsum, h1, h2]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [conv_single_one_apply V n hn, dirichletConvolution_apply, filter_Icc_dvd_eq_divisors]
  have hin : ∀ u ∈ n.divisors,
      dirichletConvolution (Finsupp.single 1 1) V u * V (n / u) = V u * V (n / u) := by
    intro u hu
    rw [conv_single_one_apply V u (Nat.pos_of_mem_divisors hu).ne']
  rw [Finset.sum_congr rfl hin]
  simp [literalPower, Nat.factorial]

/-- `|b_{3,p}| ≤ 1` for a prime `p`, from `|λ_f(p)| ≤ 2`. -/
private lemma cubicLogCoeff_abs_le_one (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) : |cubicLogCoeff f p| ≤ 1 := by
  have hle := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
  set x := normalizedHeckeCoeff f p
  have h1 : -2 ≤ x := by linarith [neg_abs_le x]
  have h2 : x ≤ 2 := by linarith [le_abs_self x]
  unfold cubicLogCoeff
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x + 1)) (by linarith : (0 : ℝ) ≤ 2 - x)]
  · nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0 : ℝ) ≤ x + 2)]

/-- `(p ^ h : ℕ)^{-σ} = p^{-hσ}` as real powers. -/
private lemma natPow_rpow_neg (p h : ℕ) (σ : ℝ) :
    ((p ^ h : ℕ) : ℝ) ^ (-σ) = (p : ℝ) ^ (-((h : ℝ) * σ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- The correction polynomial at `0` is `-A₂`. -/
private lemma correctionPolynomial_zero (f : HolomorphicNewform) (S : Finset ℕ) (σ y z : ℝ) :
    correctionPolynomial f S σ y z 0 = -((quadraticDrift f S σ y z : ℝ) : ℂ) := by
  unfold correctionPolynomial
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro p hp
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
  simp [hpP.ne_zero]

/-- The correction polynomial vanishes at `1`. -/
private lemma correctionPolynomial_one (f : HolomorphicNewform) (S : Finset ℕ) (σ y z : ℝ) :
    correctionPolynomial f S σ y z 1 = 0 := by
  unfold correctionPolynomial
  rw [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_zero]
  · simp
  intro p hp
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
  simp [hpP.one_lt.ne']

/-- At most one prime `p` has `p² = m` or `p³ = m`. -/
private lemma prime_sq_or_cube_unique {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpm : p ^ 2 = m ∨ p ^ 3 = m) (hqm : q ^ 2 = m ∨ q ^ 3 = m) : p = q := by
  have hdiv : ∀ {a b : ℕ}, a.Prime → b.Prime → ∀ {i j : ℕ}, 0 < i → a ^ i = b ^ j → a = b := by
    intro a b ha hb i j hi hab
    have h1 : a ∣ b ^ j := by
      rw [← hab]; exact dvd_pow_self a hi.ne'
    exact (Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow h1)
  rcases hpm with h | h <;> rcases hqm with h' | h'
  · exact hdiv hp hq (by norm_num) (h.trans h'.symm)
  · exact hdiv hp hq (by norm_num) (h.trans h'.symm)
  · exact hdiv hp hq (by norm_num) (h.trans h'.symm)
  · exact hdiv hp hq (by norm_num) (h.trans h'.symm)

/-- `|W(m)| ≤ m^{-σ}` for every index `m ≠ 0`, away from the constant term. -/
private lemma correctionPolynomial_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (σ y z : ℝ) (m : ℕ) (hm : m ≠ 0) :
    ‖correctionPolynomial f S σ y z m‖ ≤ (m : ℝ) ^ (-σ) := by
  classical
  set HC := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) with hHC
  have hW : correctionPolynomial f S σ y z m =
      ∑ p ∈ HC, (Finsupp.single (p ^ 2)
          (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) +
        Finsupp.single (p ^ 3)
          (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * σ)) : ℝ)) : ℂ)) m := by
    unfold correctionPolynomial
    rw [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      ite_eq_right (Ne.symm hm), zero_add]
  have hterm : ∀ p ∈ HC, ‖(Finsupp.single (p ^ 2)
          (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) +
        Finsupp.single (p ^ 3)
          (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * σ)) : ℝ)) : ℂ)) m‖ ≤
        if p ^ 2 = m ∨ p ^ 3 = m then (m : ℝ) ^ (-σ) else 0 := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h23 : p ^ 2 ≠ p ^ 3 := by
      intro h
      have := Nat.pow_right_injective hpP.two_le h
      omega
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h2 : p ^ 2 = m
    · have h3 : p ^ 3 ≠ m := by rw [← h2]; exact Ne.symm h23
      rw [ite_eq_left (Or.inl h2), ite_eq_left h2, ite_eq_right h3, add_zero, ← h2,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp0 _),
        natPow_rpow_neg]
      have := quadraticLogCoeff_norm_le_one hRP f hpP
      push_cast
      nlinarith [Real.rpow_nonneg hp0 (-(2 * σ))]
    · rw [ite_eq_right h2, zero_add]
      by_cases h3 : p ^ 3 = m
      · rw [ite_eq_left (Or.inr h3), ite_eq_left h3, ← h3, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp0 _), natPow_rpow_neg]
        have := cubicLogCoeff_abs_le_one hRP f hpP
        push_cast
        nlinarith [Real.rpow_nonneg hp0 (-(3 * σ))]
      · simp [h2, h3]
  rw [hW]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (HC.filter (fun p => p ^ 2 = m ∨ p ^ 3 = m)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    have hpP : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have hqP : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    exact prime_sq_or_cube_unique hpP hqP (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hc : ((HC.filter (fun p => p ^ 2 = m ∨ p ^ 3 = m)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hr : 0 ≤ (m : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith

/-- Correction factor majorant: for either sign `ε`, every literal coefficient of `E₂[ε W]`,
`W` the correction polynomial with its constant term placed at the index `1`, has absolute
value at most `e^{|A₂|} d₂(n) n^{-σ}`. -/
theorem literalTaylor_correction_coeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (σ y z : ℝ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    ‖literalTaylor 2 (ε • constantAtUnit (correctionPolynomial f S σ y z)) n‖ ≤
      Real.exp |quadraticDrift f S σ y z| * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ) := by
  classical
  set W := correctionPolynomial f S σ y z with hWdef
  set a := |quadraticDrift f S σ y z| with ha
  set V := ε • constantAtUnit W with hV
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have ha0 : 0 ≤ a := abs_nonneg _
  have hU : ∀ m, constantAtUnit W m = Finsupp.single 1 (W 0) m + (if m = 0 then 0 else W m) := by
    intro m
    simp only [constantAtUnit, Finsupp.add_apply, Finsupp.erase_apply]
  have hVapp : ∀ m, V m = ε * constantAtUnit W m := fun m => by
    simp [hV, Finsupp.smul_apply, smul_eq_mul]
  have hV0 : V 0 = 0 := by
    rw [hVapp, hU]
    simp
  have hV1 : ‖V 1‖ = a := by
    rw [hVapp, hU, norm_mul, hε1, one_mul, Finsupp.single_eq_same, ite_eq_right one_ne_zero,
      hWdef, correctionPolynomial_one, add_zero, correctionPolynomial_zero, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
  have hVm : ∀ m, 2 ≤ m → ‖V m‖ ≤ (m : ℝ) ^ (-σ) := by
    intro m hm
    rw [hVapp, hU, norm_mul, hε1, one_mul, Finsupp.single_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), zero_add]
    exact correctionPolynomial_norm_le hRP f S σ y z m (by omega)
  have hexp1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hconv0 : ∀ A B : ℕ →₀ ℂ, dirichletConvolution A B 0 = 0 := by
    intro A B
    rw [dirichletConvolution_apply]
    simp
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have hz : literalTaylor 2 V 0 = 0 := by
        have hp : ∀ k, literalPower V k 0 = 0 := by
          intro k
          cases k with
          | zero => simp [literalPower]
          | succ k => exact hconv0 _ _
        simp [literalTaylor, Finsupp.coe_finsetSum, Finset.sum_apply, hp]
      rw [hz]
      simp [divisorFunction]
    · rw [literalTaylor_two_apply V 1 one_ne_zero, Nat.divisors_one, Finset.sum_singleton,
        Nat.div_one, Finsupp.single_eq_same, divisorFunction_two_eq_card, Nat.divisors_one,
        Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one, mul_one]
      have hq := Real.quadratic_le_exp_of_nonneg ha0
      calc ‖(1 : ℂ) + V 1 + 1 / 2 * (V 1 * V 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖V 1‖ + ‖(1 / 2 : ℂ)‖ * (‖V 1‖ * ‖V 1‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
            gcongr
            exact norm_add_le _ _
        _ = 1 + a + a ^ 2 / 2 := by
            rw [hV1]
            norm_num
            ring
        _ ≤ Real.exp a := hq
  · have hn0 : n ≠ 0 := by omega
    rw [literalTaylor_two_apply V n hn0, Finsupp.single_apply, ite_eq_right (by omega), zero_add,
      divisorFunction_two_eq_card]
    set t := (n : ℝ) ^ (-σ) with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hterm : ∀ u ∈ n.divisors, ‖V u * V (n / u)‖ ≤ (1 + a) * t := by
      intro u hu
      have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
      have hdvd : u ∣ n := Nat.dvd_of_mem_divisors hu
      have hq0 : 0 < n / u := Nat.div_pos (Nat.divisor_le hu) hu0
      have hmul : u * (n / u) = n := Nat.mul_div_cancel' hdvd
      rw [norm_mul]
      rcases Nat.lt_or_ge u 2 with hu1 | hu2
      · have hu1' : u = 1 := by omega
        subst hu1'
        rw [hV1, Nat.div_one]
        have := hVm n hn
        nlinarith [norm_nonneg (V n)]
      · rcases Nat.lt_or_ge (n / u) 2 with hq1 | hq2
        · have hq1' : n / u = 1 := by omega
          rw [hq1', hV1]
          have hun : u = n := by rw [← hmul, hq1', mul_one]
          rw [hun]
          have := hVm n hn
          nlinarith [norm_nonneg (V n)]
        · have h1 := hVm u hu2
          have h2 := hVm (n / u) hq2
          have hsplit : t = (u : ℝ) ^ (-σ) * ((n / u : ℕ) : ℝ) ^ (-σ) := by
            rw [ht, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hmul]
          have hp := mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          nlinarith
    have hsum : ‖∑ u ∈ n.divisors, V u * V (n / u)‖ ≤ (n.divisors.card : ℝ) * ((1 + a) * t) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hd2 : (2 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h
        · rw [h]; exact Nat.one_mem_divisors.mpr hn0
        · rw [h]; exact Nat.mem_divisors_self n hn0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by omega)] at hc
      exact_mod_cast hc
    have hVn := hVm n hn
    have hmain : ‖V n + 1 / 2 * ∑ u ∈ n.divisors, V u * V (n / u)‖ ≤
        t + 1 / 2 * ((n.divisors.card : ℝ) * ((1 + a) * t)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      linarith
    refine hmain.trans ?_
    set d := (n.divisors.card : ℝ)
    have h1a : 0 ≤ (1 + a) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hexp1 (mul_nonneg (by linarith : (0 : ℝ) ≤ d) ht0)]

/-! ### Coprime-support envelopes for the disjoint coefficient majorant -/

/-- The coefficient envelope `|F(n)| ≤ d₂(n) n^{-σ}` on `n ≠ 0`, together with the support
condition that `F(n) ≠ 0` forces every prime factor of `n` into the prime set `T`. -/
private def CoeffEnv (σ : ℝ) (T : ℕ → Prop) (F : ℕ →₀ ℂ) : Prop :=
  ∀ n, n ≠ 0 → ‖F n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) ∧
    (F n ≠ 0 → ∀ p, p.Prime → p ∣ n → T p)

private lemma coeffEnv_mono {σ : ℝ} {T T' : ℕ → Prop} (h : ∀ p, p.Prime → T p → T' p)
    {F : ℕ →₀ ℂ} (hF : CoeffEnv σ T F) : CoeffEnv σ T' F := by
  intro n hn
  refine ⟨(hF n hn).1, fun hne p hp hpn => h p hp ((hF n hn).2 hne p hp hpn)⟩

private lemma coeffEnv_unit (σ : ℝ) (T : ℕ → Prop) : CoeffEnv σ T (Finsupp.single 1 1) := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    refine ⟨by simp, fun _ p hp hpn => absurd (Nat.le_of_dvd one_pos hpn) (by
      have := hp.two_le; omega)⟩
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm h1)]
    refine ⟨by rw [norm_zero]; positivity, fun h => absurd rfl h⟩

/-- Convolution of envelopes with disjoint prime sets: at most one factor-split of `n`
contributes, and `d₂` is multiplicative on the coprime split. -/
private lemma coeffEnv_conv {σ : ℝ} {T₁ T₂ : ℕ → Prop}
    (hdisj : ∀ p, p.Prime → T₁ p → ¬ T₂ p) {F G : ℕ →₀ ℂ}
    (hF : CoeffEnv σ T₁ F) (hG : CoeffEnv σ T₂ G) :
    CoeffEnv σ (fun p => T₁ p ∨ T₂ p) (dirichletConvolution F G) := by
  intro n hn
  rw [dirichletConvolution_apply, filter_Icc_dvd_eq_divisors]
  have hcopr : ∀ u v : ℕ, (∀ p, p.Prime → p ∣ u → T₁ p) → (∀ p, p.Prime → p ∣ v → T₂ p) →
      Nat.Coprime u v := by
    intro u v hu hv
    exact Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp h1 h2 =>
      hdisj p hp (hu p hp h2) (hv p hp h1))
  by_cases hex : ∃ u ∈ n.divisors, F u ≠ 0 ∧ G (n / u) ≠ 0
  · obtain ⟨u₀, hu₀, hFu, hGu⟩ := hex
    have hu0 : u₀ ≠ 0 := (Nat.pos_of_mem_divisors hu₀).ne'
    have hdv : u₀ ∣ n := Nat.dvd_of_mem_divisors hu₀
    have hv0 : n / u₀ ≠ 0 := (Nat.div_pos (Nat.divisor_le hu₀) (Nat.pos_of_ne_zero hu0)).ne'
    have hmul : u₀ * (n / u₀) = n := Nat.mul_div_cancel' hdv
    have hs1 := (hF u₀ hu0).2 hFu
    have hs2 := (hG _ hv0).2 hGu
    have huniq : ∀ u ∈ n.divisors, u ≠ u₀ → F u * G (n / u) = 0 := by
      intro u hu hne
      by_contra hne0
      have hFu' : F u ≠ 0 := left_ne_zero_of_mul hne0
      have hGu' : G (n / u) ≠ 0 := right_ne_zero_of_mul hne0
      have hu0' : u ≠ 0 := (Nat.pos_of_mem_divisors hu).ne'
      have hdv' : u ∣ n := Nat.dvd_of_mem_divisors hu
      have hv0' : n / u ≠ 0 := (Nat.div_pos (Nat.divisor_le hu) (Nat.pos_of_ne_zero hu0')).ne'
      have ht1 := (hF u hu0').2 hFu'
      have ht2 := (hG _ hv0').2 hGu'
      have h1 : u ∣ u₀ := (hcopr u (n / u₀) ht1 hs2).dvd_of_dvd_mul_right (by rw [hmul]; exact hdv')
      have h2 : u₀ ∣ u := (hcopr u₀ (n / u) hs1 ht2).dvd_of_dvd_mul_right
        (by rw [Nat.mul_div_cancel' hdv']; exact hdv)
      exact hne (Nat.dvd_antisymm h1 h2)
    rw [Finset.sum_eq_single u₀ huniq (fun h => absurd hu₀ h)]
    constructor
    · rw [norm_mul]
      have hcop := hcopr u₀ (n / u₀) hs1 hs2
      have hd : (n.divisors.card : ℝ) =
          (u₀.divisors.card : ℝ) * ((n / u₀).divisors.card : ℝ) := by
        have := Nat.Coprime.card_divisors_mul hcop
        rw [hmul] at this
        rw [this]
        push_cast
        ring
      have hr : (n : ℝ) ^ (-σ) = (u₀ : ℝ) ^ (-σ) * ((n / u₀ : ℕ) : ℝ) ^ (-σ) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hmul]
      have hb := mul_le_mul (hF u₀ hu0).1 (hG _ hv0).1 (norm_nonneg _)
        (by positivity)
      rw [hd, hr]
      linarith
    · intro _ p hp hpn
      have : p ∣ u₀ * (n / u₀) := by rw [hmul]; exact hpn
      rcases (Nat.Prime.dvd_mul hp).mp this with h | h
      · exact Or.inl (hs1 p hp h)
      · exact Or.inr (hs2 p hp h)
  · push Not at hex
    have hz : ∑ u ∈ n.divisors, F u * G (n / u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      by_cases h : F u = 0
      · simp [h]
      · simp [hex u hu h]
    rw [hz]
    refine ⟨by rw [norm_zero]; positivity, fun h => absurd rfl h⟩

private lemma coeffEnv_prod {σ : ℝ} (R : ℕ) (F : ℕ → ℕ →₀ ℂ) (T : ℕ → ℕ → Prop)
    (hF : ∀ s < R, CoeffEnv σ (T s) (F s))
    (hdisj : ∀ s t, s < t → t < R → ∀ p, p.Prime → T s p → ¬ T t p) :
    CoeffEnv σ (fun p => ∃ s < R, T s p) (dirichletConvolutionProd R F) := by
  induction R with
  | zero =>
    exact coeffEnv_mono (fun p _ h => absurd h (by simp)) (coeffEnv_unit σ (fun _ => False))
  | succ R ih =>
    rw [dirichletConvolutionProd_succ]
    have h1 := ih (fun s hs => hF s (by omega)) (fun s t hst ht => hdisj s t hst (by omega))
    have h2 := hF R (by omega)
    have hc := coeffEnv_conv (T₁ := fun p => ∃ s < R, T s p) (T₂ := T R)
      (fun p hp ⟨s, hs, hTs⟩ => hdisj s R hs (by omega) p hp hTs) h1 h2
    refine coeffEnv_mono ?_ hc
    rintro p _ (⟨s, hs, hTs⟩ | hT)
    · exact ⟨s, by omega, hTs⟩
    · exact ⟨R, by omega, hT⟩

/-! ### The block Taylor envelope -/

/-- `2^h / h! ≤ h + 1`. -/
private lemma two_pow_div_factorial_le (h : ℕ) :
    (2 : ℝ) ^ h / (h.factorial : ℝ) ≤ (h : ℝ) + 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
    have hf : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
    have hh : (0 : ℝ) < (h + 1 : ℕ) := by positivity
    rw [show (2 : ℝ) ^ h * 2 / (((h + 1 : ℕ) : ℝ) * (h.factorial : ℝ)) =
      (2 ^ h / h.factorial) * (2 / ((h + 1 : ℕ) : ℝ)) by field_simp]
    have h2 : 2 / ((h + 1 : ℕ) : ℝ) ≤ 1 + 1 / ((h + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hh]; push_cast; field_simp; nlinarith
    have hpos : 0 ≤ 2 / ((h + 1 : ℕ) : ℝ) := by positivity
    calc (2 ^ h / h.factorial) * (2 / ((h + 1 : ℕ) : ℝ))
          ≤ ((h : ℝ) + 1) * (2 / ((h + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right ih hpos
      _ = 2 := by push_cast; field_simp
      _ ≤ ((h + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

/-- The multinomial weight `∏_{p ∣ n} 2^{v_p(n)} / v_p(n)!`. -/
private noncomputable def twoPowWeight (n : ℕ) : ℝ :=
  n.factorization.prod fun _ e => (2 : ℝ) ^ e / (e.factorial : ℝ)

private lemma twoPowWeight_nonneg (n : ℕ) : 0 ≤ twoPowWeight n := by
  unfold twoPowWeight Finsupp.prod
  exact Finset.prod_nonneg fun _ _ => by positivity

private lemma ite_twoPowWeight_nonneg (P : Prop) [Decidable P] (n : ℕ) :
    0 ≤ if P then twoPowWeight n else 0 := by
  split_ifs
  · exact twoPowWeight_nonneg n
  · exact le_rfl

private lemma twoPowWeight_le_card (n : ℕ) (hn : n ≠ 0) :
    twoPowWeight n ≤ (n.divisors.card : ℝ) := by
  rw [Nat.card_divisors hn]
  unfold twoPowWeight Finsupp.prod
  rw [Nat.support_factorization]
  push_cast
  gcongr with p hp
  exact two_pow_div_factorial_le _

private lemma twoPowWeight_one : twoPowWeight 1 = 1 := by
  simp [twoPowWeight]

/-- Removing one prime `p ∣ n`: `Ω(n/p) + 1 = Ω(n)` and `2 B(n/p) = v_p(n) B(n)`. -/
private lemma div_prime_weights {n p : ℕ} (hp : p ∈ n.primeFactors) :
    totalPrimeDegree (n / p) + 1 = totalPrimeDegree n ∧
      2 * twoPowWeight (n / p) = (n.factorization p : ℝ) * twoPowWeight n := by
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hfac : ∀ q, (n / p).factorization q = n.factorization q - if q = p then 1 else 0 := by
    intro q
    rw [Nat.factorization_div hpn, hpP.factorization, Finsupp.tsub_apply,
      Finsupp.single_apply]
    by_cases hq : q = p
    · simp [hq]
    · simp [hq, Ne.symm hq]
  have hv : 1 ≤ n.factorization p := (hpP.dvd_iff_one_le_factorization hn).mp hpn
  have hsupp : (n / p).factorization.support ⊆ n.primeFactors := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpn) hn hq
  have hsupp' : n.factorization.support ⊆ n.primeFactors := by
    rw [Nat.support_factorization]
  constructor
  · unfold totalPrimeDegree
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl),
      Finsupp.sum_of_support_subset _ hsupp' _ (fun _ _ => rfl),
      ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp]
    have hrest : ∑ x ∈ n.primeFactors.erase p, (n / p).factorization x =
        ∑ x ∈ n.primeFactors.erase p, n.factorization x := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hfac, ite_eq_right (Finset.ne_of_mem_erase hq), Nat.sub_zero]
    rw [hrest, hfac, ite_eq_left rfl]
    omega
  · unfold twoPowWeight
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => by simp),
      Finsupp.prod_of_support_subset _ hsupp' _ (fun _ _ => by simp),
      ← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp]
    have hrest : ∏ x ∈ n.primeFactors.erase p,
        (2 : ℝ) ^ (n / p).factorization x / ((n / p).factorization x).factorial =
        ∏ x ∈ n.primeFactors.erase p, (2 : ℝ) ^ n.factorization x /
          (n.factorization x).factorial := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [hfac, ite_eq_right (Finset.ne_of_mem_erase hq), Nat.sub_zero]
    rw [hrest, hfac, ite_eq_left rfl]
    obtain ⟨w, hw⟩ : ∃ w, n.factorization p = w + 1 := ⟨n.factorization p - 1, by omega⟩
    rw [hw, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
    have hf : (0 : ℝ) < w.factorial := by exact_mod_cast Nat.factorial_pos w
    push_cast
    field_simp

/-- Coefficients of the literal powers of a prime-supported sequence with `|c_p| ≤ 2 p^{-σ}`. -/
private lemma literalPower_env {σ : ℝ} {T : ℕ → Prop} {P : ℕ →₀ ℂ}
    (hP : ∀ m, ‖P m‖ ≤ 2 * (m : ℝ) ^ (-σ) ∧ (P m ≠ 0 → m.Prime ∧ T m)) (a : ℕ) :
    ∀ n, n ≠ 0 → ‖literalPower P a n‖ ≤
      (a.factorial : ℝ) * (if totalPrimeDegree n = a then twoPowWeight n else 0) *
        (n : ℝ) ^ (-σ) ∧ (literalPower P a n ≠ 0 → ∀ p, p.Prime → p ∣ n → T p) := by
  induction a with
  | zero =>
    intro n hn
    have h0 : literalPower P 0 = Finsupp.single 1 1 := rfl
    rw [h0]
    by_cases h1 : n = 1
    · subst h1
      refine ⟨?_, fun _ p hp hpn => absurd (Nat.le_of_dvd one_pos hpn) (by
        have := hp.two_le; omega)⟩
      simp [totalPrimeDegree, twoPowWeight_one]
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm h1), norm_zero]
      refine ⟨?_, fun h => absurd rfl h⟩
      have := twoPowWeight_nonneg n
      split_ifs <;> positivity
  | succ a ih =>
    intro n hn
    have hsucc : literalPower P (a + 1) = dirichletConvolution (literalPower P a) P := rfl
    rw [hsucc, dirichletConvolution_apply, filter_Icc_dvd_eq_divisors]
    -- reindex the divisor sum over the complementary divisor, then restrict to primes
    have hre : ∑ u ∈ n.divisors, literalPower P a u * P (n / u) =
        ∑ p ∈ n.primeFactors, literalPower P a (n / p) * P p := by
      have hc : ∑ u ∈ n.divisors, literalPower P a u * P (n / u) =
          ∑ u ∈ n.divisors, literalPower P a (n / (n / u)) * P (n / u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hn]
      rw [hc, Nat.sum_div_divisors n (fun d => literalPower P a (n / d) * P d)]
      symm
      refine Finset.sum_subset (fun p hp => Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mem_primeFactors hp, hn⟩) fun d hd hnd => ?_
      have hPd : P d = 0 := by
        by_contra hne
        exact hnd (Nat.mem_primeFactors.mpr ⟨((hP d).2 hne).1, Nat.dvd_of_mem_divisors hd, hn⟩)
      rw [hPd, mul_zero]
    rw [hre]
    constructor
    · refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ n.primeFactors, ‖literalPower P a (n / p) * P p‖ ≤
          (a.factorial : ℝ) * ((if totalPrimeDegree n = a + 1 then
            (n.factorization p : ℝ) * twoPowWeight n else 0) * (n : ℝ) ^ (-σ)) := by
        intro p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hq0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn)
          hpP.pos).ne'
        obtain ⟨hΩ, hB⟩ := div_prime_weights hp
        have h1 := (ih (n / p) hq0).1
        have h2 := (hP p).1
        have hr : (n : ℝ) ^ (-σ) = ((n / p : ℕ) : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
            Nat.div_mul_cancel hpn]
        rw [norm_mul]
        have hnn := ite_twoPowWeight_nonneg (totalPrimeDegree (n / p) = a) (n / p)
        refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [hr]
        by_cases ha : totalPrimeDegree (n / p) = a
        · rw [ite_eq_left ha, ite_eq_left (by omega)]
          rw [← hB]
          ring
        · rw [ite_eq_right ha, ite_eq_right (by omega)]
          ring
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      by_cases ha : totalPrimeDegree n = a + 1
      · simp only [ite_eq_left ha]
        rw [← Finset.sum_mul]
        have hsum : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) = (a + 1 : ℕ) := by
          rw [← ha]
          unfold totalPrimeDegree
          rw [Finsupp.sum, Nat.support_factorization]
          push_cast
          rfl
        rw [hsum, Nat.factorial_succ]
        push_cast
        ring
      · simp [ite_eq_right ha]
    · intro hne q hq hqn
      obtain ⟨p, hp, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hq0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn)
          hpP.pos).ne'
      have hA : literalPower P a (n / p) ≠ 0 := left_ne_zero_of_mul hne'
      have hPp : P p ≠ 0 := right_ne_zero_of_mul hne'
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      rcases (Nat.Prime.dvd_mul hq).mp (hmul ▸ hqn) with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpP).mp h]
        exact ((hP p).2 hPp).2
      · exact (ih (n / p) hq0).2 hA q hq h

/-- The literal Taylor polynomial of a prime-supported sequence with `|c_p| ≤ 2 p^{-σ}` has the
`d₂(n) n^{-σ}` envelope. -/
private lemma literalTaylor_env {σ : ℝ} {T : ℕ → Prop} {P : ℕ →₀ ℂ}
    (hP : ∀ m, ‖P m‖ ≤ 2 * (m : ℝ) ^ (-σ) ∧ (P m ≠ 0 → m.Prime ∧ T m)) (k : ℕ) :
    CoeffEnv σ T (literalTaylor k P) := by
  intro n hn
  have hval : literalTaylor k P n =
      ∑ a ∈ Finset.range (k + 1), ((a.factorial : ℂ)⁻¹) * literalPower P a n := by
    simp [literalTaylor, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [hval]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (k + 1), ‖((a.factorial : ℂ)⁻¹) * literalPower P a n‖ ≤
        (if totalPrimeDegree n = a then twoPowWeight n else 0) * (n : ℝ) ^ (-σ) := by
      intro a _
      have h := (literalPower_env hP a n hn).1
      have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      rw [inv_mul_le_iff₀ hf]
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hs : ∑ a ∈ Finset.range (k + 1),
        (if totalPrimeDegree n = a then twoPowWeight n else 0) ≤ twoPowWeight n := by
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact twoPowWeight_nonneg n
    have hr : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact mul_le_mul_of_nonneg_right (hs.trans (twoPowWeight_le_card n hn)) hr
  · intro hne
    obtain ⟨a, _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (literalPower_env hP a n hn).2 (right_ne_zero_of_mul hne')

/-! ### The individual factor envelopes -/

private lemma finsetSum_single_apply (s : Finset ℕ) (c : ℕ → ℂ) (m : ℕ) :
    (∑ p ∈ s, Finsupp.single p (c p)) m = if m ∈ s then c m else 0 := by
  classical
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  simp [Finsupp.single_apply]

/-- The block Taylor factor `E_k[ε P_s]` has the envelope on the block's primes. -/
private lemma blockTaylor_env (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y lower upper : ℝ) (k : ℕ) {ε : ℂ} (hε : ‖ε‖ = 1) :
    CoeffEnv σ (fun p => p ∉ S ∧ y < (p : ℝ) ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper)
      (literalTaylor k (ε • blockPolynomial f S σ y lower upper)) := by
  classical
  refine literalTaylor_env (fun m => ?_) k
  have hval : (ε • blockPolynomial f S σ y lower upper) m =
      ε * (if m ∈ (Finset.range (Nat.floor upper + 1)).filter
        (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper) then
        (normalizedHeckeCoeff f m : ℂ) * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) := by
    rw [Finsupp.smul_apply, smul_eq_mul, blockPolynomial, finsetSum_single_apply]
  rw [hval]
  have hr : 0 ≤ (m : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  split_ifs with hm
  · have hm' := (Finset.mem_filter.mp hm).2
    refine ⟨?_, fun _ => ⟨hm'.1, hm'.2⟩⟩
    rw [norm_mul, hε, one_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right (abs_normalizedHeckeCoeff_prime_le_two hRP f hm'.1) hr
  · refine ⟨by rw [mul_zero, norm_zero]; positivity, fun h => absurd (mul_zero ε) h⟩

private lemma reciprocalLocalCoeff_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (h : ℕ) : ‖reciprocalLocalCoeff f p h‖ ≤ (h : ℝ) + 1 := by
  match h with
  | 0 => simp [reciprocalLocalCoeff]
  | 1 =>
    simp only [reciprocalLocalCoeff, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
    norm_num
    linarith
  | 2 => norm_num [reciprocalLocalCoeff]
  | h + 3 =>
    simp only [reciprocalLocalCoeff, norm_zero]
    positivity

private lemma reciprocalCoeff_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖reciprocalCoeff f S n‖ ≤ (n.divisors.card : ℝ) := by
  classical
  unfold reciprocalCoeff
  split_ifs
  · rw [norm_zero]; positivity
  · rw [norm_prod, Nat.card_divisors hn]
    push_cast
    gcongr with p hp
    exact reciprocalLocalCoeff_norm_le hRP f (Nat.prime_of_mem_primeFactors hp) _

private lemma heckeCoeff_abs_le_card (hRP : RamanujanPetersson) (f : HolomorphicNewform) {n : ℕ}
    (hn : n ≠ 0) : |normalizedHeckeCoeff f n| ≤ (n.divisors.card : ℝ) := by
  rw [normalizedHeckeCoeff_eq_prod_primeFactors f
    (Nat.one_le_iff_ne_zero.mpr hn),
    Finset.abs_prod, Nat.card_divisors hn]
  push_cast
  gcongr with p hp
  exact abs_normalizedHeckeCoeff_prime_pow_le hRP f p (Nat.prime_of_mem_primeFactors hp) _

/-- The small-prime factor `M_y` or `N_y` has the envelope on the primes `p ≤ y` outside `S`. -/
private lemma smallFactor_env (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y : ℝ) (ny : ℕ) (A : ℕ →₀ ℂ)
    (hA : A = smallReciprocal f S σ y ny ∨ A = smallNumerator f S σ y ny) :
    CoeffEnv σ (fun p => p ∉ S ∧ (p : ℝ) ≤ y) A := by
  classical
  intro n hn
  have hr : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set U := (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter
      (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ S ∧ (p : ℝ) ≤ y) ∧ totalPrimeDegree n ≤ ny)
    with hU
  obtain ⟨c, hc, hAc⟩ : ∃ c : ℂ, ‖c‖ ≤ (n.divisors.card : ℝ) ∧
      A n = if n ∈ U then c * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0 := by
    rcases hA with rfl | rfl
    · exact ⟨reciprocalCoeff f S n, reciprocalCoeff_norm_le hRP f S hn, by
        rw [smallReciprocal, finsetSum_single_apply]⟩
    · refine ⟨(normalizedHeckeCoeff f n : ℂ), ?_, by rw [smallNumerator, finsetSum_single_apply]⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact heckeCoeff_abs_le_card hRP f hn
  rw [hAc]
  split_ifs with hm
  · refine ⟨?_, fun _ p hp hpn => ((Finset.mem_filter.mp hm).2.1 p hp hpn)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hc hr
  · exact ⟨by rw [norm_zero]; positivity, fun h => absurd rfl h⟩

/-- Disjoint factor coefficient majorant: for admissible band data, `A = M_y` or `A = N_y`, and
either sign `ε`, every literal coefficient of `A * ∏*_{0 ≤ s < R_i} E_{k_s}[ε P_s]` has absolute
value at most `d₂(n) n^{-σ}`, where `σ = 1/2 + j/L`. -/
theorem dirichletConvolution_retainedBlockTaylorProduct_coeff_le (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (S : Finset ℕ) {D : ℝ} {J j i : ℕ}
    (hband : ModelBandData D J j i) (A : ℕ →₀ ℂ)
    (hA : A = smallReciprocal f S (modelSigma D j) (smallPrimeCutoff D J i)
        (smallPrimeDegree D J i) ∨
      A = smallNumerator f S (modelSigma D j) (smallPrimeCutoff D J i)
        (smallPrimeDegree D J i))
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    ‖dirichletConvolution A (retainedBlockTaylorProduct f S D J j i ε) n‖ ≤
      (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-modelSigma D j) := by
  classical
  set σ := modelSigma D j with hσ
  set y := smallPrimeCutoff D J i with hy
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hAenv := smallFactor_env hRP f S σ y (smallPrimeDegree D J i) A hA
  let Tb : ℕ → ℕ → Prop := fun s p => p ∉ S ∧ y < (p : ℝ) ∧
    blockLowerEndpoint D J i s < (p : ℝ) ∧ (p : ℝ) ≤ blockEndpoint D J i s
  have hBenv : CoeffEnv σ (fun p => ∃ s < retainedCount D j i, Tb s p)
      (retainedBlockTaylorProduct f S D J j i ε) := by
    refine coeffEnv_prod (retainedCount D j i) _ Tb
      (fun s _ => blockTaylor_env hRP f S σ y _ _ (blockDegree D s) hε1) ?_
    intro s t hst ht p _ hs htp
    have ht0 : t ≠ 0 := by omega
    have hlow : blockLowerEndpoint D J i t = blockEndpoint D J i (t - 1) := by
      simp [blockLowerEndpoint, ht0]
    have hle : blockEndpoint D J i s ≤ blockEndpoint D J i (t - 1) := by
      rcases Nat.lt_or_ge s (t - 1) with h | h
      · exact (block_endpoints_strict D J j i hband s (t - 1) h (by omega)).le
      · have : s = t - 1 := by omega
        rw [this]
    have h1 := hs.2.2.2
    have h2 := htp.2.2.1
    rw [hlow] at h2
    linarith
  have hconv := coeffEnv_conv (T₁ := fun p => p ∉ S ∧ (p : ℝ) ≤ y)
    (T₂ := fun p => ∃ s < retainedCount D j i, Tb s p)
    (fun p _ h1 ⟨s, _, h2⟩ => by linarith [h1.2, h2.2.1]) hAenv hBenv
  by_cases hn : n = 0
  · subst hn
    rw [dirichletConvolution_apply]
    simp [divisorFunction]
  · rw [divisorFunction_two_eq_card]
    exact (hconv n hn).1


end AnalyticRankExpDecay
