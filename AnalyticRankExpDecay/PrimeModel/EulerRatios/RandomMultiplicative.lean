module

public import AnalyticRankExpDecay.PrimeModel.Defs

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.PrimeModel.EulerRatios.BlockPolynomials
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The random multiplicative function of the prime model

The prime model decodes a random state `ω : ℕ → Fin 3` into values `ξ_p ∈ {-1, 0, 1}` at the good
primes; with the prescribed values `eta` at the fixed primes `S` this gives the random completely
multiplicative function `n ↦ multiplicativeState (fixedState S eta ω) n`. This file proves two
groups of estimates for it. First, one coordinate at a time: the local second moment of an inverse
good Euler factor, hence a lower bound for the finite Euler prefix (`prefixEuler_norm_ge`) and the
finite tail bound for the ratio of two Euler prefixes (`exists_modelNorm_prefixEuler_div_le`).
Second, the moment bound for random Dirichlet polynomials: flipping one good coordinate preserves
the model measure, so a product of state values with an odd exponent at some good prime has
expectation zero, and the `K`-th moment of `∑ b_n ξ(n) n^{-σ}` is dominated by the even-exponent
majorant `momentMajorant` (`integral_norm_sum_pow_le`, `tuple_sum_le_majorant`).

## Main results

* `prefixEuler_norm_ge`: in an allowed state the finite Euler prefix is bounded below.
* `exists_modelNorm_prefixEuler_div_le`: `‖Π_T(s)/Π_{D^θ}(s)‖_{2,ν} ≪ (1 + (δ log D θ)⁻¹)⁵` on
  `Re s = 1/2 + δ/2`.
* `fixedState`, `ae_decode_eq_fixedState`: the state with its prescribed coordinates at `S`.
* `EvenAt`, `integral_norm_sum_pow_le`: only indices with even exponents at the good primes
  contribute to the moments of a random Dirichlet polynomial.
* `momentMajorant`, `tuple_sum_le_majorant`: the majorant of the moment bound.
-/
@[expose] public section

open Filter Topology MeasureTheory

namespace AnalyticRankExpDecay

/-! ### One coordinate of the model -/

/-- The expectation of a function of one good coordinate. -/
private theorem integral_coord_eq {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (g : Fin 3 → ℝ) :
    ∫ ω, g (ω p) ∂(primeModelMeasure nu S eta hnu heta) =
      (1 - nu p) / 2 * g 0 + nu p * g 1 + (1 - nu p) / 2 * g 2 := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  have hmap : (primeModelMeasure nu S eta hnu heta).map (fun ω => ω p) =
      primeModelCoordinate nu S eta p := by
    unfold primeModelMeasure
    exact Measure.infinitePi_map_eval _ p
  rw [← integral_map (measurable_pi_apply p).aemeasurable
    (measurable_of_finite g).aestronglyMeasurable, hmap]
  have hcoord : primeModelCoordinate nu S eta p = primeStateMeasure nu p := by
    simp [primeModelCoordinate, hpS, hp]
  rw [hcoord]
  obtain ⟨h0, h1⟩ := hnu p hp hpS
  have hfin : ∀ (a : ℝ) (i : Fin 3), IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac i) :=
    fun a i => ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have := hfin (primeStateLaw nu p 0) 0
  have := hfin (primeStateLaw nu p 1) 1
  have := hfin (primeStateLaw nu p 2) 2
  simp only [primeStateMeasure, Fin.sum_univ_three]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [primeStateLaw, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by simp; linarith), ENNReal.toReal_ofReal (by simp; linarith),
    ENNReal.toReal_ofReal (by simp; linarith)]
  simp

/-- The second moment of an inverse local factor, by a third-order expansion. -/
private theorem inv_local_sq_le {lam : ℝ} (hlam : |lam| ≤ 2) {y : ℂ} (hy : ‖y‖ ≤ 3 / 4)
    (hQ1 : 1 / 16 ≤ ‖1 - (lam : ℂ) * y + y ^ 2‖)
    (hQ2 : 1 / 16 ≤ ‖1 - (lam : ℂ) * (-y) + (-y) ^ 2‖) :
    ‖(1 - (lam : ℂ) * y + y ^ 2)⁻¹‖ ^ 2 + ‖(1 - (lam : ℂ) * (-y) + (-y) ^ 2)⁻¹‖ ^ 2 ≤
      2 + 20 * ‖y‖ ^ 2 + 1000000 * ‖y‖ ^ 4 := by
  set c₁ : ℝ := lam
  set c₂ : ℝ := lam ^ 2 - 1
  set c₃ : ℝ := lam ^ 3 - 2 * lam
  have hl2 : lam ^ 2 ≤ 4 := by nlinarith [abs_nonneg lam, sq_abs lam]
  have hc₂ : |c₂| ≤ 3 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg lam]
  have hc₃ : |c₃| ≤ 12 := by
    simp only [c₃]
    have : |lam ^ 3 - 2 * lam| ≤ |lam| ^ 3 + 2 * |lam| := by
      calc |lam ^ 3 - 2 * lam| ≤ |lam ^ 3| + |2 * lam| := abs_sub _ _
        _ = |lam| ^ 3 + 2 * |lam| := by rw [abs_pow, abs_mul]; norm_num
    have : |lam| ^ 3 ≤ 8 := by
      calc |lam| ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hlam 3
        _ = 8 := by norm_num
    linarith
  have hc₁ : |c₁| ≤ 2 := hlam
  -- the remainder
  have key : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → 1 / 16 ≤ ‖1 - (lam : ℂ) * z + z ^ 2‖ →
      ‖(1 - (lam : ℂ) * z + z ^ 2)⁻¹ - (1 + (c₂ : ℂ) * z ^ 2 + ((c₁ : ℂ) * z + (c₃ : ℂ) * z ^ 3))‖
        ≤ 640 * ‖z‖ ^ 4 := by
    intro z hz hQ
    have hQ0 : (1 - (lam : ℂ) * z + z ^ 2) ≠ 0 := by
      intro h; rw [h, norm_zero] at hQ; norm_num at hQ
    have hid : (1 - (lam : ℂ) * z + z ^ 2)⁻¹ - (1 + (c₂ : ℂ) * z ^ 2 + ((c₁ : ℂ) * z + (c₃ : ℂ) * z
        ^ 3))
        = (((lam * c₃ - c₂ : ℝ) : ℂ) * z ^ 4 - (c₃ : ℂ) * z ^ 5) / (1 - (lam : ℂ) * z + z ^ 2) := by
      field_simp
      simp only [c₁, c₂, c₃]
      push_cast
      ring
    rw [hid, norm_div]
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hnum : ‖((lam * c₃ - c₂ : ℝ) : ℂ) * z ^ 4 - (c₃ : ℂ) * z ^ 5‖ ≤ 40 * ‖z‖ ^ 4 := by
      have h1 : |lam * c₃ - c₂| ≤ 28 := by
        calc |lam * c₃ - c₂| ≤ |lam * c₃| + |c₂| := abs_sub _ _
          _ = |lam| * |c₃| + |c₂| := by rw [abs_mul]
          _ ≤ 2 * 12 + 3 := by nlinarith [abs_nonneg lam, abs_nonneg c₃]
          _ = 27 := by norm_num
          _ ≤ 28 := by norm_num
      calc _ ≤ ‖((lam * c₃ - c₂ : ℝ) : ℂ) * z ^ 4‖ + ‖(c₃ : ℂ) * z ^ 5‖ := norm_sub_le _ _
        _ = |lam * c₃ - c₂| * ‖z‖ ^ 4 + |c₃| * ‖z‖ ^ 5 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, norm_pow,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 28 * ‖z‖ ^ 4 + 12 * ‖z‖ ^ 4 := by
            have h4 : 0 ≤ ‖z‖ ^ 4 := by positivity
            have h5 : ‖z‖ ^ 5 ≤ ‖z‖ ^ 4 := by
              rw [pow_succ]; exact mul_le_of_le_one_right h4 hz1
            nlinarith [abs_nonneg c₃]
        _ = 40 * ‖z‖ ^ 4 := by ring
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg z) 4]
  -- the polynomial part
  set E : ℂ := 1 + (c₂ : ℂ) * y ^ 2
  set O : ℂ := (c₁ : ℂ) * y + (c₃ : ℂ) * y ^ 3
  have hEn : ‖E‖ ≤ 1 + 3 * ‖y‖ ^ 2 := by
    calc ‖E‖ ≤ ‖(1 : ℂ)‖ + ‖(c₂ : ℂ) * y ^ 2‖ := norm_add_le _ _
      _ = 1 + |c₂| * ‖y‖ ^ 2 := by rw [norm_one, norm_mul, Complex.norm_real, norm_pow,
          Real.norm_eq_abs]
      _ ≤ 1 + 3 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hOn : ‖O‖ ≤ 2 * ‖y‖ + 12 * ‖y‖ ^ 3 := by
    calc ‖O‖ ≤ ‖(c₁ : ℂ) * y‖ + ‖(c₃ : ℂ) * y ^ 3‖ := norm_add_le _ _
      _ = |c₁| * ‖y‖ + |c₃| * ‖y‖ ^ 3 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * ‖y‖ + 12 * ‖y‖ ^ 3 := by
          nlinarith [norm_nonneg y, pow_nonneg (norm_nonneg y) 3]
  have hpar := parallelogram_law_with_norm ℝ E O
  have hy0 := norm_nonneg y
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hEO : ‖E + O‖ ^ 2 + ‖E - O‖ ^ 2 ≤ 2 + 20 * ‖y‖ ^ 2 + 1000 * ‖y‖ ^ 4 := by
    rw [hpar]
    have hE2 : ‖E‖ ^ 2 ≤ 1 + 6 * ‖y‖ ^ 2 + 9 * ‖y‖ ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg E) hEn 2; nlinarith
    have hO2 : ‖O‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 + 400 * ‖y‖ ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg O) hOn 2
      have h6 : ‖y‖ ^ 6 ≤ ‖y‖ ^ 4 := by
        have : ‖y‖ ^ 2 ≤ 1 := by nlinarith
        nlinarith [pow_nonneg hy0 4]
      nlinarith [pow_nonneg hy0 4]
    nlinarith
  -- combine
  have hplus : (1 + (c₂ : ℂ) * y ^ 2 + ((c₁ : ℂ) * y + (c₃ : ℂ) * y ^ 3)) = E + O := rfl
  have hminus : (1 + (c₂ : ℂ) * (-y) ^ 2 + ((c₁ : ℂ) * (-y) + (c₃ : ℂ) * (-y) ^ 3)) = E - O := by
    simp only [E, O]; ring
  have hR1 := key y hy hQ1
  have hR2 := key (-y) (by rwa [norm_neg]) hQ2
  rw [hplus] at hR1
  rw [hminus, norm_neg] at hR2
  have hEO1 : ‖E + O‖ ≤ 10 := by
    have := norm_add_le E O
    nlinarith [pow_nonneg hy0 3]
  have hEO2 : ‖E - O‖ ≤ 10 := by
    have := norm_sub_le E O
    nlinarith [pow_nonneg hy0 3]
  have hsq : ∀ (u v : ℂ), ‖u - v‖ ≤ 640 * ‖y‖ ^ 4 → ‖v‖ ≤ 10 →
      ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + 430000 * ‖y‖ ^ 4 := by
    intro u v huv hv
    have hu : ‖u‖ ≤ ‖v‖ + 640 * ‖y‖ ^ 4 := by
      calc ‖u‖ = ‖v + (u - v)‖ := by ring_nf
        _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h4 : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ hy0 hy1
    have h40 : 0 ≤ ‖y‖ ^ 4 := by positivity
    have := pow_le_pow_left₀ (norm_nonneg u) hu 2
    have hvY : ‖v‖ * ‖y‖ ^ 4 ≤ 10 * ‖y‖ ^ 4 := mul_le_mul_of_nonneg_right hv h40
    have hYY : ‖y‖ ^ 4 * ‖y‖ ^ 4 ≤ ‖y‖ ^ 4 := mul_le_of_le_one_left h40 h4
    nlinarith [norm_nonneg v]
  have h1 := hsq _ _ hR1 hEO1
  have h2 := hsq _ _ hR2 hEO2
  nlinarith

/-- The local second moment of an inverse good factor. -/
private theorem local_inv_moment_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {nu : ℕ → ℝ} {eta : ℕ → ℂ} (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes f) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ∫ ω, ‖((reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s)))⁻¹‖ ^
        (2 : ℝ)
        ∂(primeModelMeasure nu (badPrimes f) eta hnu heta) ≤
      1 + 10 * ‖(p : ℂ) ^ (-s)‖ ^ 2 + 500000 * ‖(p : ℂ) ^ (-s)‖ ^ 4 := by
  set y := (p : ℂ) ^ (-s)
  have hy : ‖y‖ ≤ 3 / 4 := by
    have := norm_state_mul_cpow_le hp (ξ := 1) (by simp) hs
    rwa [one_mul] at this
  have hlev : ¬ p ∣ level f := by
    intro h
    apply hpS
    unfold badPrimes
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right h 2,
      by have := f.one_le_q; unfold level at h ⊢; positivity⟩
  have hQ : ∀ x : ℂ, (reciprocalLocalPolynomial f p).eval x =
      1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * x + x ^ 2 := by
    intro x; simp [reciprocalLocalPolynomial, hlev]
  have hlam : |normalizedHeckeCoeff f p| ≤ 2 := by
    have := abs_normalizedHeckeCoeff_prime_pow_le hRP f p hp 1
    norm_num at this; linarith
  have hQ1 := (local_eval_bounds hRP f hp hy).2
  have hQ2 := (local_eval_bounds hRP f hp (x := -y) (by rwa [norm_neg])).2
  rw [hQ] at hQ1 hQ2
  have hmain := inv_local_sq_le hlam hy hQ1 hQ2
  have hfun : (fun ω : ℕ → Fin 3 =>
      ‖((reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * y))⁻¹‖ ^ (2 : ℝ)) =
      fun ω => (fun i : Fin 3 => ‖((reciprocalLocalPolynomial f p).eval
        ((((i : ℕ) : ℂ) - 1) * y))⁻¹‖ ^ (2 : ℝ)) (ω p) := rfl
  refine (integral_coord_eq hnu heta hp hpS (fun i : Fin 3 => ‖((reciprocalLocalPolynomial f p).eval
        ((((i : ℕ) : ℂ) - 1) * y))⁻¹‖ ^ (2 : ℝ))).trans_le ?_
  simp only [hQ, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_sub, sub_self, zero_mul, mul_zero, sub_zero]
  norm_num
  obtain ⟨h0, h1⟩ := hnu p hp hpS
  have hA : (‖1 + ((normalizedHeckeCoeff f p : ℝ) : ℂ) * y + y ^ 2‖ ^ 2)⁻¹ +
      (‖1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * y + y ^ 2‖ ^ 2)⁻¹ ≤
      2 + 20 * ‖y‖ ^ 2 + 1000000 * ‖y‖ ^ 4 := by
    have := hmain
    rw [norm_inv, norm_inv, inv_pow, inv_pow,
      show (1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * -y + (-y) ^ 2) =
        1 + ((normalizedHeckeCoeff f p : ℝ) : ℂ) * y + y ^ 2 by ring] at this
    linarith
  have hy2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hy4 : 0 ≤ ‖y‖ ^ 4 := by positivity
  nlinarith

private theorem prod_inv_local_norm_ge (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime) (x : ℕ → ℂ) (hx : ∀ p ∈ H, ‖x p‖ ≤ 1) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) :
    (1 / 4 : ℝ) ^ H.card ≤
      ‖∏ p ∈ H, ((reciprocalLocalPolynomial f p).eval (x p * (p : ℂ) ^ (-s)))⁻¹‖ := by
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
  have hb := (local_eval_bounds hRP f (hH p hp) (norm_state_mul_cpow_le (hH p hp) (hx p hp) hs)).1
  have hb0 := (local_eval_bounds hRP f (hH p hp) (norm_state_mul_cpow_le (hH p hp) (hx p hp) hs)).2
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) hb

/-- In an allowed state the finite Euler prefix is bounded below. -/
theorem prefixEuler_norm_ge (hRP : RamanujanPetersson) (f : HolomorphicNewform) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) (ξ : ℕ → ℂ)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (x : ℝ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (1 / 4 : ℝ) ^ ((badPrimes f).card + (goodPrimePrefix (badPrimes f) x).card) ≤
      ‖prefixEuler f (badPrimes f) eta ξ x s‖ := by
  unfold prefixEuler finiteEuler fixedEulerFactor finiteGoodEuler
  rw [norm_mul, pow_add]
  have hSp : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h1 := prod_inv_local_norm_ge hRP f (badPrimes f) hSp eta (fun p hp => by
    rcases heta p hp with h | h | h <;> rw [h] <;> simp) hs
  have h2 := prod_inv_local_norm_ge hRP f (goodPrimePrefix (badPrimes f) x)
    (fun p hp => (Finset.mem_filter.mp hp).2.1) ξ (fun p _ => hξ p) hs
  exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)

/-- The finite tail bound behind the auxiliary outside-prime norm. -/
theorem exists_modelNorm_prefixEuler_div_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D θ δ t : ℝ), 1 < D → 0 < δ → 3 ≤ D ^ θ → 1 ≤ δ * logScale D →
      ∀ nu : ℕ → ℝ, ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
      ∀ T : ℕ, D ^ θ ≤ T →
        modelNorm nu (badPrimes f) eta hnu heta 2
            (fun ξ => prefixEuler f (badPrimes f) eta ξ T
                ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) /
              prefixEuler f (badPrimes f) eta ξ (D ^ θ)
                ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) ≤
          K * (1 + (δ * logScale D * θ)⁻¹) ^ (5 : ℕ) := by
  classical
  obtain ⟨CT, hCT⟩ := exists_tsum_prime_rpow_le
  set ζ₂ := ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)
  have hζs : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp (5 * CT + 250000 * ζ₂), Real.exp_pos _,
    fun D θ δ t hD hδ h3 hj nu hnu T hT => ?_⟩
  set S := badPrimes f
  set s : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = 1 / 2 + δ / 2 := by
    simp [s]
  have hs : 1 / 2 ≤ s.re := by rw [hsre]; linarith
  set Z := D ^ θ
  have hL : 0 < logScale D := Real.log_pos hD
  have hθ : 0 < θ := by
    by_contra hθ
    push Not at hθ
    have : D ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD.le hθ
    linarith
  set HT := goodPrimePrefix S (T : ℝ)
  set HZ := goodPrimePrefix S Z
  have hsub : HZ ⊆ HT := by
    intro p hp
    simp only [HZ, HT, goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor hT)⟩, hp.2⟩
  set W := HT \ HZ
  have hW : ∀ p ∈ W, p.Prime ∧ p ∉ S ∧ Z < (p : ℝ) := by
    intro p hp
    obtain ⟨hpT, hpZ⟩ := Finset.mem_sdiff.mp hp
    simp only [HT, HZ, goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc] at hpT hpZ
    refine ⟨hpT.2.1, hpT.2.2, ?_⟩
    have : ⌊Z⌋₊ < p := by
      by_contra h; push Not at h; exact hpZ ⟨⟨hpT.1.1, h⟩, hpT.2⟩
    have hZ0 : 0 ≤ Z := by linarith
    exact (Nat.lt_floor_add_one Z).trans_le (by exact_mod_cast this)
  set g : ℕ → (ℕ → ℂ) → ℂ := fun p ξ =>
    ((reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s)))⁻¹ with hgdef
  -- identification on allowed states
  have hid : ∀ ω : ℕ → Fin 3,
      prefixEuler f S eta (decodePrimeState ω) T s / prefixEuler f S eta (decodePrimeState ω) Z s =
        ∏ p ∈ W, g p (decodePrimeState ω) := by
    intro ω
    have hne := prefixEuler_norm_ge hRP f eta heta (decodePrimeState ω)
      (norm_decodePrimeState_le_one ω) Z hs
    have hne0 : prefixEuler f S eta (decodePrimeState ω) Z s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hne
      have : (0 : ℝ) < (1 / 4) ^ ((badPrimes f).card + (goodPrimePrefix (badPrimes f) Z).card) :=
        by positivity
      linarith
    rw [div_eq_iff hne0]
    simp only [prefixEuler, finiteEuler, finiteGoodEuler, hgdef] at hne0 ⊢
    rw [← Finset.prod_sdiff hsub]
    ring
  rw [modelNorm_congr_decode (B := fun ξ => ∏ p ∈ W, g p ξ) hid]
  have hgdep : ∀ p, DependsOnFin {p} (g p) := fun p ξ ξ' hξ => by
    simp only [hgdef, hξ p (Finset.mem_singleton_self p)]
  rw [modelNorm_prod_single W g hgdep 2]
  -- the local bounds
  set a : ℕ → ℝ := fun p => (p : ℝ) ^ (-1 - δ)
  have hloc : ∀ p ∈ W, modelNorm nu S eta hnu heta 2 (g p) ≤
      Real.exp (5 * a p + 250000 * (p : ℝ) ^ (-2 : ℝ)) := by
    intro p hp
    obtain ⟨hpp, hpS, hpZ⟩ := hW p hp
    have hm := local_inv_moment_le hRP f hnu heta hpp hpS hs
    have hy2 : ‖(p : ℂ) ^ (-s)‖ ^ 2 = a p := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re, hsre, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      simp only [a]; congr 1; push_cast; ring
    have hy4 : ‖(p : ℂ) ^ (-s)‖ ^ 4 ≤ (p : ℝ) ^ (-2 : ℝ) := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      rw [show ‖(p : ℂ) ^ (-s)‖ ^ 4 = (‖(p : ℂ) ^ (-s)‖ ^ 2) ^ 2 by ring, hy2]
      simp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
    rw [modelNorm_def]
    have hI0 : 0 ≤ ∫ ω, ‖g p (decodePrimeState ω)‖ ^ (2 : ℝ)
        ∂(primeModelMeasure nu S eta hnu heta) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hI : ∫ ω, ‖g p (decodePrimeState ω)‖ ^ (2 : ℝ) ∂(primeModelMeasure nu S eta hnu heta) ≤
        Real.exp (10 * a p + 500000 * (p : ℝ) ^ (-2 : ℝ)) := by
      refine hm.trans ?_
      rw [hy2]
      have := Real.add_one_le_exp (10 * a p + 500000 * (p : ℝ) ^ (-2 : ℝ))
      nlinarith
    calc (∫ ω, ‖g p (decodePrimeState ω)‖ ^ (2 : ℝ) ∂(primeModelMeasure nu S eta hnu heta)) ^
          (1 / (2 : ℝ))
        ≤ (Real.exp (10 * a p + 500000 * (p : ℝ) ^ (-2 : ℝ))) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow hI0 hI (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have hprod : ∏ p ∈ W, modelNorm nu S eta hnu heta 2 (g p) ≤
      Real.exp (5 * ∑ p ∈ W, a p + 250000 * ∑ p ∈ W, (p : ℝ) ^ (-2 : ℝ)) := by
    calc ∏ p ∈ W, modelNorm nu S eta hnu heta 2 (g p)
        ≤ ∏ p ∈ W, Real.exp (5 * a p + 250000 * (p : ℝ) ^ (-2 : ℝ)) :=
          Finset.prod_le_prod₀ (fun p _ => modelNorm_nonneg _ _) hloc
      _ = _ := by rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  -- the prime sums
  obtain ⟨hsumm, hbound⟩ := hCT D (δ * logScale D) θ hD hj hθ h3
  have hexp : -1 - δ * logScale D / logScale D = -1 - δ := by field_simp
  rw [hexp] at hsumm hbound
  have hasum : ∑ p ∈ W, a p ≤ Real.log (1 + (δ * logScale D * θ)⁻¹) + CT := by
    have hW' : ∀ p ∈ W, p.Prime ∧ D ^ θ < (p : ℝ) := fun p hp => ⟨(hW p hp).1, (hW p hp).2.2⟩
    calc ∑ p ∈ W, a p
        = ∑ q ∈ W.subtype (fun p : ℕ => p.Prime ∧ D ^ θ < (p : ℝ)), ((q : ℕ) : ℝ) ^ (-1 - δ) :=
          (Finset.sum_subtype_of_mem (f := a) hW').symm
      _ ≤ ∑' q : {p : ℕ // p.Prime ∧ D ^ θ < (p : ℝ)}, ((q : ℕ) : ℝ) ^ (-1 - δ) :=
          hsumm.sum_le_tsum _ (fun q _ => by positivity)
      _ ≤ _ := hbound
  have hbsum : ∑ p ∈ W, (p : ℝ) ^ (-2 : ℝ) ≤ ζ₂ := hζs.sum_le_tsum _ (fun n _ => by positivity)
  have hx0 : 0 < 1 + (δ * logScale D * θ)⁻¹ := by
    have : 0 ≤ (δ * logScale D * θ)⁻¹ := by positivity
    linarith
  have hpow : Real.exp (5 * Real.log (1 + (δ * logScale D * θ)⁻¹)) =
      (1 + (δ * logScale D * θ)⁻¹) ^ (5 : ℕ) := by
    rw [show (5 : ℝ) * Real.log (1 + (δ * logScale D * θ)⁻¹) =
      ((5 : ℕ) : ℝ) * Real.log (1 + (δ * logScale D * θ)⁻¹) by norm_num, Real.exp_nat_mul,
      Real.exp_log hx0]
  calc ∏ p ∈ W, modelNorm nu S eta hnu heta 2 (g p)
      ≤ Real.exp (5 * ∑ p ∈ W, a p + 250000 * ∑ p ∈ W, (p : ℝ) ^ (-2 : ℝ)) := hprod
    _ ≤ Real.exp (5 * (Real.log (1 + (δ * logScale D * θ)⁻¹) + CT) + 250000 * ζ₂) := by
        gcongr
    _ = Real.exp (5 * CT + 250000 * ζ₂) * Real.exp (5 * Real.log (1 + (δ * logScale D * θ)⁻¹)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = _ := by rw [hpow]

/-! ### The random multiplicative function -/

/-- The state of `ω` with its prescribed coordinates at `S`. -/
def fixedState (S : Finset ℕ) (eta : ℕ → ℂ) (ω : ℕ → Fin 3) : ℕ → ℂ :=
  fun p => if p ∈ S then eta p else decodePrimeState ω p

/-- The prescribed state takes values of norm at most `1`. -/
theorem fixedState_norm_le {S : Finset ℕ} {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (ω : ℕ → Fin 3) (p : ℕ) :
    ‖fixedState S eta ω p‖ ≤ 1 := by
  unfold fixedState
  split_ifs with h
  · rcases heta p h with h' | h' | h' <;> rw [h'] <;> simp
  · exact norm_decodePrimeState_le_one ω p

private theorem fixedState_im {S : Finset ℕ} {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (ω : ℕ → Fin 3) (p : ℕ) :
    (fixedState S eta ω p).im = 0 := by
  unfold fixedState
  split_ifs with h
  · rcases heta p h with h' | h' | h' <;> rw [h'] <;> simp
  · unfold decodePrimeState; simp

private theorem multiplicativeState_prod (ξ : ℕ → ℂ) {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, x i ≠ 0) :
    multiplicativeState ξ (∏ i ∈ s, x i) = ∏ i ∈ s, multiplicativeState ξ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiplicativeState]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      multiplicativeState_mul ξ (hx a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

/-- `ω ↦ ξ_ω(n)` is measurable. -/
theorem measurable_fixedState_mult (S : Finset ℕ) (eta : ℕ → ℂ) (n : ℕ) :
    Measurable (fun ω => multiplicativeState (fixedState S eta ω) n) := by
  unfold multiplicativeState Finsupp.prod
  refine Finset.measurable_prod _ fun p _ => Measurable.pow_const ?_ _
  unfold fixedState
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply p).comp measurable_decodePrimeState

/-- Almost surely the decoded state agrees with the prescribed state at `S`. -/
theorem ae_decode_eq_fixedState {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta), decodePrimeState ω = fixedState S eta ω := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  have hall : ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta), ∀ p ∈ S,
      ω p = encodePrimeState (eta p) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have hmap : (primeModelMeasure nu S eta hnu heta).map (fun ω => ω p) =
        Measure.dirac (encodePrimeState (eta p)) := by
      unfold primeModelMeasure
      rw [Measure.infinitePi_map_eval]
      simp [primeModelCoordinate, hp]
    rw [ae_iff]
    have hset : {ω : ℕ → Fin 3 | ¬ ω p = encodePrimeState (eta p)} =
        (fun ω : ℕ → Fin 3 => ω p) ⁻¹' {encodePrimeState (eta p)}ᶜ := by
      ext ω; simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply p)
      (measurableSet_singleton _).compl, hmap]
    simp
  filter_upwards [hall] with ω hω
  funext p
  unfold fixedState
  split_ifs with hp
  · unfold decodePrimeState
    rw [hω p hp]
    unfold encodePrimeState
    rcases heta p hp with h | h | h <;> rw [h] <;> norm_num
  · rfl

/-- The coordinate flip at a good prime `q` preserves the model measure. -/
private theorem integral_flip {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {q : ℕ} (hq : q.Prime) (hqS : q ∉ S)
    (F : (ℕ → Fin 3) → ℂ) (hF : Measurable F) :
    ∫ ω, F (fun i => if i = q then ![2, 1, 0] (ω i) else ω i)
        ∂(primeModelMeasure nu S eta hnu heta) =
      ∫ ω, F ω ∂(primeModelMeasure nu S eta hnu heta) := by
  classical
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  set φ : ℕ → Fin 3 → Fin 3 := fun i => if i = q then ![2, 1, 0] else id
  have hφ : ∀ i, Measurable (φ i) := fun i => measurable_of_finite _
  have hmap : (primeModelMeasure nu S eta hnu heta).map (fun ω i => φ i (ω i)) =
      primeModelMeasure nu S eta hnu heta := by
    unfold primeModelMeasure
    rw [Measure.infinitePi_map_pi _ hφ]
    congr 1
    funext i
    by_cases hi : i = q
    · subst hi
      have hcoord : primeModelCoordinate nu S eta i = primeStateMeasure nu i := by
        simp [primeModelCoordinate, hqS, hq]
      simp only [φ, ite_true]
      rw [hcoord]
      simp only [primeStateMeasure, Fin.sum_univ_three]
      have hm : Measurable (![2, 1, 0] : Fin 3 → Fin 3) := measurable_of_finite _
      rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac,
        Measure.map_dirac]
      all_goals try exact hm.aemeasurable
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      simp only [primeStateLaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      abel
    · simp only [φ, ite_eq_right hi, Measure.map_id]
  have hΦ : Measurable (fun ω : ℕ → Fin 3 => fun i => φ i (ω i)) :=
    measurable_pi_iff.mpr fun i => (hφ i).comp (measurable_pi_apply i)
  calc ∫ ω, F (fun i => if i = q then ![2, 1, 0] (ω i) else ω i)
        ∂(primeModelMeasure nu S eta hnu heta)
      = ∫ ω, F ((fun ω : ℕ → Fin 3 => fun i => φ i (ω i)) ω)
          ∂(primeModelMeasure nu S eta hnu heta) := by
        congr 1; funext ω; congr 1; funext i; simp only [φ]; split_ifs <;> rfl
    _ = ∫ ω, F ω ∂((primeModelMeasure nu S eta hnu heta).map
          (fun ω : ℕ → Fin 3 => fun i => φ i (ω i))) :=
        (integral_map hΦ.aemeasurable (hF.aestronglyMeasurable)).symm
    _ = _ := by rw [hmap]

/-- A state value with an odd exponent at a good prime has expectation zero. -/
private theorem integral_mult_eq_zero {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {k : ℕ} {q : ℕ} (hq : q.Prime) (hqS : q ∉ S)
    (hodd : Odd (k.factorization q)) :
    ∫ ω, multiplicativeState (fixedState S eta ω) k ∂(primeModelMeasure nu S eta hnu heta) = 0 := by
  classical
  set Φ : (ℕ → Fin 3) → (ℕ → Fin 3) := fun ω i => if i = q then ![2, 1, 0] (ω i) else ω i
  have hstate : ∀ ω, fixedState S eta (Φ ω) = Function.update (fixedState S eta ω) q
      (-fixedState S eta ω q) := by
    intro ω
    funext p
    by_cases hp : p = q
    · subst hp
      simp only [Function.update_self, fixedState, ite_eq_right hqS, Φ, ite_true, decodePrimeState]
      generalize ω p = i
      fin_cases i <;> norm_num
    · simp only [Function.update_of_ne hp, fixedState, Φ, decodePrimeState, ite_eq_right hp]
  have hflip : ∀ ω, multiplicativeState (fixedState S eta (Φ ω)) k =
      -multiplicativeState (fixedState S eta ω) k := by
    intro ω
    rw [hstate]
    have hk : q ∈ k.factorization.support := by
      rw [Finsupp.mem_support_iff]; intro h; rw [h] at hodd; exact absurd hodd (by decide)
    simp only [multiplicativeState, Finsupp.prod]
    rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
    have hrest : ∏ p ∈ k.factorization.support.erase q,
        Function.update (fixedState S eta ω) q (-fixedState S eta ω q) p ^ k.factorization p =
        ∏ p ∈ k.factorization.support.erase q, fixedState S eta ω p ^ k.factorization p :=
      Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [hrest, Function.update_self, neg_pow, hodd.neg_one_pow]
    ring
  have h := integral_flip hnu heta hq hqS (fun ω => multiplicativeState (fixedState S eta ω) k)
    (measurable_fixedState_mult S eta k)
  simp only [Φ] at hflip
  simp only [hflip, integral_neg] at h
  have : (2 : ℂ) * ∫ ω, multiplicativeState (fixedState S eta ω) k
      ∂(primeModelMeasure nu S eta hnu heta) = 0 := by
    linear_combination -h
  simpa using this

/-- All exponents at the good primes are even. -/
def EvenAt (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ p, p.Prime → p ∉ S → Even (k.factorization p)

open scoped ComplexConjugate Classical in
/-- The moment bound for a random Dirichlet polynomial: only products of indices with even
exponents at every good prime contribute. -/
theorem integral_norm_sum_pow_le {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (A : Finset ℕ) (hA : ∀ n ∈ A, n ≠ 0)
    (b : ℕ → ℂ) (m : ℕ) :
    ∫ ω, ‖∑ n ∈ A, b n * multiplicativeState (fixedState S eta ω) n‖ ^ (2 * m)
        ∂(primeModelMeasure nu S eta hnu heta) ≤
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∑ y ∈ Fintype.piFinset (fun _ : Fin m => A),
        (if EvenAt S ((∏ i, x i) * ∏ j, y j) then (∏ i, ‖b (x i)‖) * ∏ j, ‖b (y j)‖ else 0) := by
  classical
  set μ := primeModelMeasure nu S eta hnu heta
  set χ : (ℕ → Fin 3) → ℕ → ℂ := fun ω n => multiplicativeState (fixedState S eta ω) n with hχ
  have hχre : ∀ ω n, conj (χ ω n) = χ ω n := by
    intro ω n
    have him : (χ ω n).im = 0 := by
      simp only [hχ, multiplicativeState, Finsupp.prod]
      induction n.factorization.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Complex.mul_im, ih]
        have : ((fixedState S eta ω a) ^ (n.factorization a)).im = 0 := by
          have h0 := fixedState_im heta ω a
          have : fixedState S eta ω a = ((fixedState S eta ω a).re : ℂ) :=
            Complex.ext rfl (by simp [h0])
          rw [this, ← Complex.ofReal_pow]; exact Complex.ofReal_im _
        rw [this]; simp
    exact Complex.conj_eq_iff_im.mpr him
  have hχn : ∀ ω n, ‖χ ω n‖ ≤ 1 := fun ω n =>
    norm_multiplicativeState_le_one (fixedState_norm_le heta ω) n
  have hχm : ∀ n, Measurable (fun ω => χ ω n) := fun n => measurable_fixedState_mult S eta n
  set P := Fintype.piFinset (fun _ : Fin m => A)
  set c : (Fin m → ℕ) → (Fin m → ℕ) → ℂ := fun x y => (∏ i, b (x i)) * ∏ j, conj (b (y j))
  set k : (Fin m → ℕ) → (Fin m → ℕ) → ℕ := fun x y => (∏ i, x i) * ∏ j, y j
  have hPne : ∀ x ∈ P, ∀ i, x i ≠ 0 := fun x hx i => hA _ (Fintype.mem_piFinset.mp hx i)
  have hpow : ∀ (d : ℕ → ℂ) ω, (∑ n ∈ A, d n * χ ω n) ^ m =
      ∑ x ∈ P, (∏ i, d (x i)) * χ ω (∏ i, x i) := by
    intro d ω
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (multiplicativeState_prod _ _ _ fun i _ => hPne x hx i).symm
  have hpt : ∀ ω, ‖∑ n ∈ A, b n * χ ω n‖ ^ (2 * m) =
      (∑ x ∈ P, ∑ y ∈ P, c x y * χ ω (k x y)).re := by
    intro ω
    set X := ∑ n ∈ A, b n * χ ω n
    have hconj : conj X = ∑ n ∈ A, conj (b n) * χ ω n := by
      simp only [X, map_sum, map_mul, hχre]
    have hXX : X * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hm : (X * conj X) ^ m = ∑ x ∈ P, ∑ y ∈ P, c x y * χ ω (k x y) := by
      rw [mul_pow, hconj, hpow b ω, hpow (fun n => conj (b n)) ω, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      simp only [c, k]
      have h : χ ω ((∏ i, x i) * ∏ j, y j) = χ ω (∏ i, x i) * χ ω (∏ j, y j) :=
        multiplicativeState_mul _ (Finset.prod_ne_zero_iff.mpr fun i _ => hPne x hx i)
          (Finset.prod_ne_zero_iff.mpr fun i _ => hPne y hy i)
      rw [h]
      ring
    rw [← hm, hXX, ← Complex.ofReal_pow, Complex.ofReal_re, ← pow_mul]
  have hint : ∀ x y, Integrable (fun ω => c x y * χ ω (k x y)) μ := by
    intro x y
    refine Integrable.of_bound ((measurable_const.mul (hχm _)).aestronglyMeasurable) ‖c x y‖
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hχn ω _)
  calc ∫ ω, ‖∑ n ∈ A, b n * χ ω n‖ ^ (2 * m) ∂μ
      = ∫ ω, (∑ x ∈ P, ∑ y ∈ P, c x y * χ ω (k x y)).re ∂μ := by simp only [hpt]
    _ = (∫ ω, ∑ x ∈ P, ∑ y ∈ P, c x y * χ ω (k x y) ∂μ).re := by
        have hI : Integrable (fun ω => ∑ x ∈ P, ∑ y ∈ P, c x y * χ ω (k x y)) μ :=
          integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y
        have := Complex.reCLM.integral_comp_comm hI
        simpa using this
    _ = (∑ x ∈ P, ∑ y ∈ P, c x y * ∫ ω, χ ω (k x y) ∂μ).re := by
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_finsetSum _ fun y _ => hint x y]
        exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
    _ ≤ ‖∑ x ∈ P, ∑ y ∈ P, c x y * ∫ ω, χ ω (k x y) ∂μ‖ := Complex.re_le_norm _
    _ ≤ ∑ x ∈ P, ∑ y ∈ P, ‖c x y * ∫ ω, χ ω (k x y) ∂μ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul]
        have hcn : ‖c x y‖ = (∏ i, ‖b (x i)‖) * ∏ j, ‖b (y j)‖ := by
          simp only [c, norm_mul, norm_prod, Complex.norm_conj]
        split_ifs with hev
        · rw [hcn]
          refine mul_le_of_le_one_right (by positivity) ?_
          have h1 := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
            (Filter.Eventually.of_forall fun ω => hχn ω (k x y))
          simpa using h1
        · simp only [EvenAt, not_forall] at hev
          obtain ⟨q, hq, hqS, hodd⟩ := hev
          rw [Nat.not_even_iff_odd] at hodd
          rw [integral_mult_eq_zero hnu heta hq hqS hodd, norm_zero, mul_zero]

open scoped Classical in
/-- The majorant of the moment bound. -/
noncomputable def momentMajorant (S : Finset ℕ) (K : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  if EvenAt S k then ((k.divisors.card : ℕ) : ℝ) ^ K * (k : ℝ) ^ (-σ) else 0

/-- The majorant of the moment bound is nonnegative. -/
theorem momentMajorant_nonneg (S : Finset ℕ) (K : ℕ) (σ : ℝ) (k : ℕ) :
    0 ≤ momentMajorant S K σ k := by
  unfold momentMajorant; split_ifs <;> positivity

private theorem natCast_prod_rpow {ι : Type*} (s : Finset ι) (x : ι → ℕ) (σ : ℝ) :
    (((∏ i ∈ s, x i : ℕ) : ℝ)) ^ σ = ∏ i ∈ s, ((x i : ℝ)) ^ σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

private theorem card_divisors_le_of_dvd {d k : ℕ} (h : d ∣ k) (hk : k ≠ 0) :
    d.divisors.card ≤ k.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hk h)

open scoped Classical in
/-- The tuple sum of the moment bound is dominated by the majorant over the products. -/
theorem tuple_sum_le_majorant (S : Finset ℕ) (A : Finset ℕ) (hA : ∀ n ∈ A, n ≠ 0)
    (b : ℕ → ℂ) {σ : ℝ} (hb : ∀ n ∈ A, ‖b n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ)) (m : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∑ y ∈ Fintype.piFinset (fun _ : Fin m => A),
        (if EvenAt S ((∏ i, x i) * ∏ j, y j) then (∏ i, ‖b (x i)‖) * ∏ j, ‖b (y j)‖ else 0) ≤
      ∑ k ∈ ((Fintype.piFinset (fun _ : Fin m => A)) ×ˢ (Fintype.piFinset (fun _ : Fin m =>
          A))).image
          (fun z => (∏ i, z.1 i) * ∏ j, z.2 j), momentMajorant S (4 * m) σ k := by
  set P := Fintype.piFinset (fun _ : Fin m => A)
  set kk : (Fin m → ℕ) × (Fin m → ℕ) → ℕ := fun z => (∏ i, z.1 i) * ∏ j, z.2 j
  set F : (Fin m → ℕ) × (Fin m → ℕ) → ℝ := fun z =>
    if EvenAt S (kk z) then (∏ i, ‖b (z.1 i)‖) * ∏ j, ‖b (z.2 j)‖ else 0
  have hsum : ∑ x ∈ P, ∑ y ∈ P, (if EvenAt S ((∏ i, x i) * ∏ j, y j) then
      (∏ i, ‖b (x i)‖) * ∏ j, ‖b (y j)‖ else 0) = ∑ z ∈ P ×ˢ P, F z := by
    rw [Finset.sum_product]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := kk) (t := (P ×ˢ P).image kk)
    (fun z hz => Finset.mem_image_of_mem kk hz)]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hk
  set k := kk z₀
  have hPne : ∀ x ∈ P, ∀ i, x i ≠ 0 := fun x hx i => hA _ (Fintype.mem_piFinset.mp hx i)
  have hk0 : k ≠ 0 := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz₀
    exact Nat.mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hPne _ h1 i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hPne _ h2 i)
  by_cases hev : EvenAt S k
  · have hterm : ∀ z ∈ (P ×ˢ P).filter (fun z => kk z = k),
        F z ≤ ((k.divisors.card : ℝ)) ^ (2 * m) * (k : ℝ) ^ (-σ) := by
      intro z hz
      obtain ⟨hzP, hzk⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzP
      simp only [F, hzk, ite_eq_left hev]
      have hdvd1 : ∀ i, z.1 i ∣ k := fun i => by
        rw [← hzk]; exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      have hdvd2 : ∀ j, z.2 j ∣ k := fun j => by
        rw [← hzk]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      have hb1 : ∀ i, ‖b (z.1 i)‖ ≤ (k.divisors.card : ℝ) * ((z.1 i : ℕ) : ℝ) ^ (-σ) := by
        intro i
        refine (hb _ (Fintype.mem_piFinset.mp h1 i)).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_divisors_le_of_dvd (hdvd1 i) hk0)
          (by positivity)
      have hb2 : ∀ j, ‖b (z.2 j)‖ ≤ (k.divisors.card : ℝ) * ((z.2 j : ℕ) : ℝ) ^ (-σ) := by
        intro j
        refine (hb _ (Fintype.mem_piFinset.mp h2 j)).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_divisors_le_of_dvd (hdvd2 j) hk0)
          (by positivity)
      calc (∏ i, ‖b (z.1 i)‖) * ∏ j, ‖b (z.2 j)‖
          ≤ (∏ i, (k.divisors.card : ℝ) * ((z.1 i : ℕ) : ℝ) ^ (-σ)) *
              ∏ j, (k.divisors.card : ℝ) * ((z.2 j : ℕ) : ℝ) ^ (-σ) :=
            mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hb1 i)
              (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hb2 j)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => by
                positivity)
        _ = ((k.divisors.card : ℝ)) ^ (2 * m) * (k : ℝ) ^ (-σ) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            rw [← hzk]
            simp only [kk]
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              natCast_prod_rpow, natCast_prod_rpow]
            ring
    have hcard : ((P ×ˢ P).filter (fun z => kk z = k)).card ≤ k.divisors.card ^ (2 * m) := by
      have hsub : (P ×ˢ P).filter (fun z => kk z = k) ⊆
          (Fintype.piFinset (fun _ : Fin m => k.divisors)) ×ˢ
            (Fintype.piFinset (fun _ : Fin m => k.divisors)) := by
        intro z hz
        obtain ⟨hzP, hzk⟩ := Finset.mem_filter.mp hz
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzP
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
          Fintype.mem_piFinset.mpr fun j => ?_⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hk0⟩
          rw [← hzk]; exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · refine Nat.mem_divisors.mpr ⟨?_, hk0⟩
          rw [← hzk]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
      simp only [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    calc ∑ z ∈ (P ×ˢ P).filter (fun z => kk z = k), F z
        ≤ ∑ z ∈ (P ×ˢ P).filter (fun z => kk z = k),
            ((k.divisors.card : ℝ)) ^ (2 * m) * (k : ℝ) ^ (-σ) := Finset.sum_le_sum hterm
      _ = ((P ×ˢ P).filter (fun z => kk z = k)).card *
            (((k.divisors.card : ℝ)) ^ (2 * m) * (k : ℝ) ^ (-σ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k.divisors.card : ℝ)) ^ (2 * m) *
            (((k.divisors.card : ℝ)) ^ (2 * m) * (k : ℝ) ^ (-σ)) := by
          gcongr
          exact_mod_cast hcard
      _ = momentMajorant S (4 * m) σ k := by
          simp only [momentMajorant, ite_eq_left hev]
          ring
  · have : ∀ z ∈ (P ×ˢ P).filter (fun z => kk z = k), F z = 0 := by
      intro z hz
      simp only [F, (Finset.mem_filter.mp hz).2, ite_eq_right hev]
    rw [Finset.sum_eq_zero this]
    exact momentMajorant_nonneg _ _ _ _

/-- For coprime `m, n`, `mn` has even exponents at the good primes iff `m` and `n` have. -/
theorem evenAt_mul {S : Finset ℕ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : EvenAt S (m * n) ↔ EvenAt S m ∧ EvenAt S n := by
  have hsplit : ∀ p, p.Prime → m.factorization p = 0 ∨ n.factorization p = 0 := by
    intro p hp
    by_contra h
    push Not at h
    have h1 : p ∣ m := Nat.dvd_of_factorization_pos h.1
    have h2 : p ∣ n := Nat.dvd_of_factorization_pos h.2
    exact hp.one_lt.ne' (Nat.dvd_one.mp (hmn ▸ Nat.dvd_gcd h1 h2))
  unfold EvenAt
  simp only [Nat.factorization_mul hm hn, Finsupp.add_apply]
  constructor
  · intro h
    refine ⟨fun p hp hpS => ?_, fun p hp hpS => ?_⟩
    · rcases hsplit p hp with h0 | h0
      · rw [h0]; exact ⟨0, rfl⟩
      · have := h p hp hpS; rwa [h0, add_zero] at this
    · rcases hsplit p hp with h0 | h0
      · have := h p hp hpS; rwa [h0, zero_add] at this
      · rw [h0]; exact ⟨0, rfl⟩
  · rintro ⟨h1, h2⟩ p hp hpS
    exact (h1 p hp hpS).add (h2 p hp hpS)

/-- The majorant vanishes at `0` for `σ ≠ 0`. -/
theorem momentMajorant_zero (S : Finset ℕ) (K : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    momentMajorant S K σ 0 = 0 := by
  unfold momentMajorant
  split_ifs
  · rw [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hσ), mul_zero]
  · rfl


end AnalyticRankExpDecay

end
