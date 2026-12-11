module

public import AnalyticRankExpDecay.PrimeModel.Defs

import AnalyticRankExpDecay.Analysis.Complex.Elementary
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Satake parameters and the local Euler logarithm

For a newform `g` and a prime `p`, the local roots `α = satakeAlpha g p`, `β = satakeBeta g p`
satisfy `α + β = λ_g(p)` and `α β = 1_{p ∤ q_g}`, so `Q_{g,p}(x) = (1 - α x)(1 - β x)` and the power
sums `α^h + β^h` are real. The local Euler logarithm `localEulerLogSeries g p z s`, the series
`∑_{h ≥ 1} (α^h + β^h) (z p^{-s})^h / h`, converges to `-log(1 - α w) - log(1 - β w)`
(`w = z p^{-s}`) when `|α w|, |β w| < 1`, its exponential is `Q_{g,p}(w)⁻¹`, and it is real for
real `z`, `s`. Deligne's bound (`RamanujanPetersson.norm_satake_le_one`) gives these hypotheses for
every `|w| < 1`. The file ends with elementary facts on bad primes and the Hecke relation at `p²`.

## Main results

* `reciprocalLocalPolynomial_eval_eq_satake`: `Q_{g,p}(x) = (1 - α x)(1 - β x)`.
* `hasSum_localEulerLogSeries`, `exp_localEulerLogSeries`: the local Euler logarithm and its
  exponential.
* `exp_localEulerLogSeries_state`: under Deligne's bound,
  `exp (log_E L_p(σ, η)) = Q_{g,p}(η p^{-σ})⁻¹` for `η ∈ {-1, 0, 1}`, `σ > 0`.
* `abs_normalizedHeckeCoeff_prime_le_two`: `|λ_f(p)| ≤ 2`.
* `normalizedHeckeCoeff_prime_sq`: `λ_f(p²) = λ_f(p)² - 1_{p ∤ q_f}`.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Complex

/-! ### Satake sum and product -/

section Algebra

variable (g : HolomorphicNewform) (p : ℕ)

/-- `α_g(p) + β_g(p) = λ_g(p)`. -/
theorem satakeAlpha_add_satakeBeta_eq :
    satakeAlpha g p + satakeBeta g p = ((normalizedHeckeCoeff g p : ℝ) : ℂ) := by
  unfold satakeAlpha satakeBeta
  ring

/-- `α_g(p) β_g(p) = 1_{p ∤ q_g}`. -/
theorem satakeAlpha_mul_satakeBeta_eq :
    satakeAlpha g p * satakeBeta g p = if p ∣ level g then 0 else 1 := by
  set L : ℂ := ((normalizedHeckeCoeff g p : ℝ) : ℂ)
  set e : ℂ := if p ∣ level g then 0 else 1
  set S : ℂ := (L ^ 2 - 4 * e) ^ (1 / 2 : ℂ) with hSdef
  have hS : S ^ 2 = L ^ 2 - 4 * e := by
    rw [hSdef, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ (by norm_num)
  have hα : satakeAlpha g p = (L + S) / 2 := rfl
  have hβ : satakeBeta g p = (L - S) / 2 := rfl
  rw [hα, hβ]
  linear_combination -hS / 4

/-- `Q_{g,p}(x) = 1 - λ_g(p) x + 1_{p ∤ q_g} x²`. -/
theorem reciprocalLocalPolynomial_eval_expand (x : ℂ) :
    (reciprocalLocalPolynomial g p).eval x =
      1 - ((normalizedHeckeCoeff g p : ℝ) : ℂ) * x + (if p ∣ level g then 0 else 1) * x ^ 2 := by
  by_cases h : p ∣ level g <;> simp [reciprocalLocalPolynomial, h]

/-- `Q_{g,p}(x) = (1 - α_g(p) x)(1 - β_g(p) x)`, for every `p`. -/
theorem reciprocalLocalPolynomial_eval_eq_satake (x : ℂ) :
    (reciprocalLocalPolynomial g p).eval x =
      (1 - satakeAlpha g p * x) * (1 - satakeBeta g p * x) := by
  rw [reciprocalLocalPolynomial_eval_expand, ← satakeAlpha_add_satakeBeta_eq,
    ← satakeAlpha_mul_satakeBeta_eq]
  ring

/-- The Satake power sums `α_g(p)^h + β_g(p)^h` are real. -/
theorem satake_powerSum_im (h : ℕ) : (satakeAlpha g p ^ h + satakeBeta g p ^ h).im = 0 := by
  induction h using Nat.twoStepInduction with
  | zero => simp
  | one => simp [satakeAlpha_add_satakeBeta_eq]
  | more n h0 h1 =>
    have key : satakeAlpha g p ^ (n + 2) + satakeBeta g p ^ (n + 2) =
        (satakeAlpha g p + satakeBeta g p) *
            (satakeAlpha g p ^ (n + 1) + satakeBeta g p ^ (n + 1)) -
          satakeAlpha g p * satakeBeta g p * (satakeAlpha g p ^ n + satakeBeta g p ^ n) := by
      ring
    rw [key, satakeAlpha_add_satakeBeta_eq, satakeAlpha_mul_satakeBeta_eq]
    split_ifs <;> simp [Complex.mul_im, h0, h1]

/-- The Satake power sums as real numbers. -/
theorem satake_powerSum_ofReal_re (h : ℕ) :
    (((satakeAlpha g p ^ h + satakeBeta g p ^ h).re : ℝ) : ℂ) =
      satakeAlpha g p ^ h + satakeBeta g p ^ h :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (satake_powerSum_im g p h).symm)

end Algebra

/-! ### The local Euler logarithm -/

section EulerLog

variable (g : HolomorphicNewform) (p : ℕ)

/-- The `h`-th term of `localEulerLogSeries` in terms of `w = z p^{-s}`. -/
theorem localEulerLogSeries_term_eq (z s : ℂ) (h : ℕ) :
    (satakeAlpha g p ^ (h + 1) + satakeBeta g p ^ (h + 1)) * z ^ (h + 1) *
        (p : ℂ) ^ (-(((h : ℂ) + 1) * s)) / ((h : ℂ) + 1) =
      (satakeAlpha g p * (z * (p : ℂ) ^ (-s))) ^ (h + 1) / ((h + 1 : ℕ) : ℂ) +
        (satakeBeta g p * (z * (p : ℂ) ^ (-s))) ^ (h + 1) / ((h + 1 : ℕ) : ℂ) := by
  have hexp : -(((h : ℂ) + 1) * s) = ((h + 1 : ℕ) : ℂ) * (-s) := by push_cast; ring
  rw [hexp, Complex.cpow_nat_mul]
  push_cast
  ring

/-- `∑_{h ≥ 1} u^h / h = -log (1 - u)` for `|u| < 1`, indexed from `0`. -/
theorem hasSum_pow_succ_div_neg_log {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun h : ℕ => u ^ (h + 1) / ((h + 1 : ℕ) : ℂ)) (-Complex.log (1 - u)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hu)
  simpa using h

/-- The local Euler logarithm series converges to `-log(1 - α w) - log(1 - β w)`,
`w = z p^{-s}`, when `|α w| < 1` and `|β w| < 1`. -/
theorem hasSum_localEulerLogSeries {z s : ℂ}
    (hα : ‖satakeAlpha g p * (z * (p : ℂ) ^ (-s))‖ < 1)
    (hβ : ‖satakeBeta g p * (z * (p : ℂ) ^ (-s))‖ < 1) :
    HasSum (fun h : ℕ => (satakeAlpha g p ^ (h + 1) + satakeBeta g p ^ (h + 1)) * z ^ (h + 1) *
        (p : ℂ) ^ (-(((h : ℂ) + 1) * s)) / ((h : ℂ) + 1))
      (-Complex.log (1 - satakeAlpha g p * (z * (p : ℂ) ^ (-s))) +
        -Complex.log (1 - satakeBeta g p * (z * (p : ℂ) ^ (-s)))) := by
  simp only [localEulerLogSeries_term_eq]
  exact (hasSum_pow_succ_div_neg_log hα).add (hasSum_pow_succ_div_neg_log hβ)

/-- The value of the local Euler logarithm series. -/
theorem localEulerLogSeries_eq {z s : ℂ}
    (hα : ‖satakeAlpha g p * (z * (p : ℂ) ^ (-s))‖ < 1)
    (hβ : ‖satakeBeta g p * (z * (p : ℂ) ^ (-s))‖ < 1) :
    localEulerLogSeries g p z s =
      -Complex.log (1 - satakeAlpha g p * (z * (p : ℂ) ^ (-s))) +
        -Complex.log (1 - satakeBeta g p * (z * (p : ℂ) ^ (-s))) :=
  (hasSum_localEulerLogSeries g p hα hβ).tsum_eq

/-- `exp (log_E L_p(s, z)) = Q_{g,p}(z p^{-s})⁻¹` when `|α w|, |β w| < 1`. -/
theorem exp_localEulerLogSeries {z s : ℂ}
    (hα : ‖satakeAlpha g p * (z * (p : ℂ) ^ (-s))‖ < 1)
    (hβ : ‖satakeBeta g p * (z * (p : ℂ) ^ (-s))‖ < 1) :
    Complex.exp (localEulerLogSeries g p z s) =
      ((reciprocalLocalPolynomial g p).eval (z * (p : ℂ) ^ (-s)))⁻¹ := by
  rw [localEulerLogSeries_eq g p hα hβ, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hα),
    Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hβ),
    reciprocalLocalPolynomial_eval_eq_satake, mul_inv]

/-- For real `z = x` and real `s = σ` the local Euler logarithm series is real (no convergence
hypothesis is needed: a divergent `tsum` is `0`). -/
theorem localEulerLogSeries_im (x σ : ℝ) :
    (localEulerLogSeries g p (x : ℂ) (σ : ℂ)).im = 0 := by
  unfold localEulerLogSeries
  have hterm : ∀ h : ℕ,
      ((satakeAlpha g p ^ (h + 1) + satakeBeta g p ^ (h + 1)) * (x : ℂ) ^ (h + 1) *
      (p : ℂ) ^ (-(((h : ℂ) + 1) * (σ : ℂ))) / ((h : ℂ) + 1)).im = 0 := by
    intro h
    have hcp : (p : ℂ) ^ (-(((h : ℂ) + 1) * (σ : ℂ))) =
        (((p : ℝ) ^ (-(((h : ℝ) + 1) * σ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]
      push_cast
      rfl
    rw [hcp, ← satake_powerSum_ofReal_re g p (h + 1)]
    have : ((h : ℂ) + 1) = (((h : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.ofReal_im]
  by_cases hs : Summable (fun h : ℕ => (satakeAlpha g p ^ (h + 1) + satakeBeta g p ^ (h + 1)) *
      (x : ℂ) ^ (h + 1) * (p : ℂ) ^ (-(((h : ℂ) + 1) * (σ : ℂ))) / ((h : ℂ) + 1))
  · rw [Complex.im_tsum hs]
    simp [hterm]
  · rw [tsum_eq_zero_of_not_summable hs, Complex.zero_im]

end EulerLog

/-! ### Consequences of Deligne's bound -/

section Deligne

variable (hRP : RamanujanPetersson) (g : HolomorphicNewform) {p : ℕ}

include hRP in
/-- Under Deligne's bound, `|α_g(p) w| < 1` for `|w| < 1`. -/
theorem norm_satakeAlpha_mul_lt_one (hp : p.Prime) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖satakeAlpha g p * w‖ < 1 := by
  rw [norm_mul]
  calc ‖satakeAlpha g p‖ * ‖w‖ ≤ 1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hRP.norm_satake_le_one g p hp).1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hw

include hRP in
/-- Under Deligne's bound, `|β_g(p) w| < 1` for `|w| < 1`. -/
theorem norm_satakeBeta_mul_lt_one (hp : p.Prime) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖satakeBeta g p * w‖ < 1 := by
  rw [norm_mul]
  calc ‖satakeBeta g p‖ * ‖w‖ ≤ 1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hRP.norm_satake_le_one g p hp).2 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hw

/-- For a prime `p`, `η ∈ {-1, 0, 1}` and `σ > 0`, `|η p^{-σ}| < 1`. -/
theorem norm_state_mul_cpow_neg_lt_one (hp : p.Prime) {η : ℂ} (hη : η ∈ ({-1, 0, 1} : Set ℂ))
    {σ : ℝ} (hσ : 0 < σ) : ‖η * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
  have hη1 : ‖η‖ ≤ 1 := by rcases hη with rfl | rfl | rfl <;> simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hcp : ‖(p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  rw [norm_mul]
  calc ‖η‖ * ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 * ‖(p : ℂ) ^ (-(σ : ℂ))‖ :=
        mul_le_mul_of_nonneg_right hη1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hcp

include hRP in
/-- Under Deligne's bound, for a prime `p`, `η ∈ {-1, 0, 1}` and `σ > 0`,
`exp (log_E L_p(σ, η)) = Q_{g,p}(η p^{-σ})⁻¹`. -/
theorem exp_localEulerLogSeries_state (hp : p.Prime) {η : ℂ} (hη : η ∈ ({-1, 0, 1} : Set ℂ))
    {σ : ℝ} (hσ : 0 < σ) :
    Complex.exp (localEulerLogSeries g p η (σ : ℂ)) =
      ((reciprocalLocalPolynomial g p).eval (η * (p : ℂ) ^ (-(σ : ℂ))))⁻¹ :=
  exp_localEulerLogSeries g p
    (norm_satakeAlpha_mul_lt_one hRP g hp (norm_state_mul_cpow_neg_lt_one hp hη hσ))
    (norm_satakeBeta_mul_lt_one hRP g hp (norm_state_mul_cpow_neg_lt_one hp hη hσ))

end Deligne

/-! ### Hecke eigenvalues at primes -/

/-- Deligne: `|λ_f(p)| ≤ 2` for a prime `p`. -/
theorem abs_normalizedHeckeCoeff_prime_le_two (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) : |normalizedHeckeCoeff f p| ≤ 2 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ ≤ 2 := by
    rw [← satakeAlpha_add_satakeBeta_eq]
    exact le_trans (norm_add_le _ _) (by linarith)
  simpa [Complex.norm_real] using this

/-- The Hecke recurrence at `p²`: `λ_f(p²) = λ_f(p)² - 𝟙_{p ∤ q_f}`. -/
theorem normalizedHeckeCoeff_prime_sq (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) :
    (normalizedHeckeCoeff f (p ^ 2) : ℝ) =
      (normalizedHeckeCoeff f p) ^ 2 - (if p ∣ level f then 0 else 1) := by
  classical
  apply Complex.ofReal_inj.mp
  have hrec := ofReal_normalizedHeckeCoeff_prime_mul f hp (Nat.succ_le_of_lt hp.pos)
  have h1 : ((normalizedHeckeCoeff f 1 : ℝ) : ℂ) = 1 := by
    exact_mod_cast normalizedHeckeCoeff_one f
  have hstep : (((if p ∣ level f then 0 else 1 : ℂ))) *
        (if p ∣ p then ((normalizedHeckeCoeff f (p / p) : ℝ) : ℂ) else 0) =
        ((if p ∣ level f then 0 else 1 : ℝ) : ℂ) := by
    by_cases hdiv : p ∣ level f
    · rw [ite_eq_left hdiv]
      simp [hdiv]
    · rw [ite_eq_right hdiv]
      have hppd : p ∣ p := dvd_refl p
      rw [ite_eq_left hppd]
      simp [h1, hdiv, Nat.div_self hp.pos]
  have hrec' : ((normalizedHeckeCoeff f (p ^ 2) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ((normalizedHeckeCoeff f p : ℝ) : ℂ) -
        ((if p ∣ level f then 0 else 1 : ℝ) : ℂ) := by
    calc
      ((normalizedHeckeCoeff f (p ^ 2) : ℝ) : ℂ)
          = ((normalizedHeckeCoeff f (p * p) : ℝ) : ℂ) := by simp [pow_two]
      _ = ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ((normalizedHeckeCoeff f p : ℝ) : ℂ) -
              (((if p ∣ level f then 0 else 1 : ℂ))) *
                (if p ∣ p then ((normalizedHeckeCoeff f (p / p) : ℝ) : ℂ) else 0) := hrec
      _ = ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ((normalizedHeckeCoeff f p : ℝ) : ℂ) -
              ((if p ∣ level f then 0 else 1 : ℝ) : ℂ) := by
        rw [hstep]
  calc
    ((normalizedHeckeCoeff f (p ^ 2) : ℝ) : ℂ)
        = ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ((normalizedHeckeCoeff f p : ℝ) : ℂ) -
            ((if p ∣ level f then 0 else 1 : ℝ) : ℂ) := hrec'
    _ = (((normalizedHeckeCoeff f p : ℝ) ^ 2 - (if p ∣ level f then 0 else 1) : ℝ) : ℂ) := by
          simp [pow_two]

end AnalyticRankExpDecay
