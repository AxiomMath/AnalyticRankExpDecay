module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import AnalyticRankExpDecay.Detector.PositiveHalfMellin
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The positive-half derivative integral on the matching parity

For a native primitive twist `Δ` with root number `ε_Δ = (-1)^m`, the positive-half derivative
integral `𝒟_{Δ,m} = ∫_1^∞ (log v / c_Δ)^m B_Δ(v) dv / v` is `(Λ*_{f,Δ})^{(m)}(0) / (2 c_Δ^m)`:
differentiating the positive-half Mellin identity
`Λ*_{f,Δ}(z) = ∫_1^∞ (v^z + ε_Δ v^{-z}) B_Δ(v) dv / v` `m` times under the integral sign at `z = 0`
gives `∫_1^∞ (log v)^m (1 + ε_Δ (-1)^m) B_Δ(v) dv / v`, and the parity condition makes the factor
`2`. Consequently `𝒟_{Δ,m} = 0` when the analytic rank of the twist exceeds `m`, since `Λ*_{f,Δ}`
then vanishes to order `> m` at the centre.

## Main results

* `positiveDerivativeIntegral_eq_iteratedDeriv`: `𝒟_{Δ,m} = (Λ*_{f,Δ})^{(m)}(0) / (2 c_Δ^m)`.
* `positiveDerivativeIntegral_eq_zero`: `𝒟_{Δ,m} = 0` when the analytic rank exceeds `m`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the positive-half integral on the
  matching parity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

section PairIntegral

/-- The `j`-th `z`-derivative of the integrand `(v^z + ε v^{-z}) B(v) / v`. -/
private noncomputable def pairIntegrand (B : ℝ → ℂ) (ε : ℂ) (j : ℕ) (z : ℂ) (v : ℝ) : ℂ :=
  ((Real.log v : ℝ) : ℂ) ^ j * ((v : ℂ) ^ z + ε * (-1) ^ j * (v : ℂ) ^ (-z)) * (B v / v)

/-- `r log v · v^{r/2} ≤ |v^r ± v^{-r}|` for `v ≥ 1`, `r ≥ 0`. -/
private lemma mul_log_mul_rpow_le_norm {v r : ℝ} (hv : 1 ≤ v) (hr : 0 ≤ r) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    r * Real.log v * v ^ (r / 2) ≤ ‖(v : ℂ) ^ ((r : ℝ) : ℂ) + ε * (v : ℂ) ^ (-((r : ℝ) : ℂ))‖ := by
  have hv0 : 0 < v := by linarith
  set y := r * Real.log v with hy
  have hy0 : 0 ≤ y := mul_nonneg hr (Real.log_nonneg hv)
  have e1 : (v : ℂ) ^ ((r : ℝ) : ℂ) = ((Real.exp y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hv0.le, Real.rpow_def_of_pos hv0, hy, mul_comm]
  have e2 : (v : ℂ) ^ (-((r : ℝ) : ℂ)) = ((Real.exp (-y) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hv0.le, Real.rpow_def_of_pos hv0, hy]
    congr 2; ring
  have e3 : v ^ (r / 2) = Real.exp (y / 2) := by
    rw [Real.rpow_def_of_pos hv0, hy]; congr 1; ring
  have key : y * Real.exp (y / 2) ≤ Real.exp y - Real.exp (-y) := by
    have h1 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by linarith)
    rw [Real.sinh_eq] at h1
    have h2 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 0 < Real.exp (-(y / 2)) := Real.exp_pos _
    have h5 : 0 < Real.exp (y / 2) := Real.exp_pos _
    rw [h2, h3]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) - y)
      h5.le, mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp (y / 2) - Real.exp (-(y / 2))) h4.le]
  rw [e1, e2, e3]
  rcases hε with rfl | rfl
  · rw [one_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have := Real.exp_pos (-y)
    linarith
  · rw [neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, ← sub_eq_add_neg]
    exact key.trans (le_abs_self _)

variable {B : ℝ → ℂ} {ε : ℂ}

private lemma pair_measurable_aux (ε : ℂ) (j : ℕ) (z : ℂ) :
    Measurable (fun v : ℝ => ((Real.log v : ℝ) : ℂ) ^ j *
      ((v : ℂ) ^ z + ε * (-1) ^ j * (v : ℂ) ^ (-z))) := by
  fun_prop

/-- The density `B(v)/v` is a.e.-measurable on `(1, ∞)`. -/
private lemma aestronglyMeasurable_density (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * B v) / (v : ℂ)) (Ioi 1)) :
    AEStronglyMeasurable (fun v => B v / (v : ℂ)) (volume.restrict (Ioi 1)) := by
  have hP : Measurable (fun v : ℝ =>
      (v : ℂ) ^ (((2 : ℝ) : ℂ)) + ε * (v : ℂ) ^ (-(((2 : ℝ) : ℂ)))) := by fun_prop
  refine (((hint ((2 : ℝ) : ℂ)).aestronglyMeasurable.aemeasurable.div
    hP.aemeasurable).aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv1 : (1 : ℝ) < v := hv
  have hne : (v : ℂ) ^ (((2 : ℝ) : ℂ)) + ε * (v : ℂ) ^ (-(((2 : ℝ) : ℂ))) ≠ 0 := by
    intro h0
    have := mul_log_mul_rpow_le_norm hv1.le (by norm_num : (0 : ℝ) ≤ 2) hε
    rw [h0, norm_zero] at this
    have : 0 < 2 * Real.log v * v ^ ((2 : ℝ) / 2) :=
      mul_pos (mul_pos two_pos (Real.log_pos hv1)) (Real.rpow_pos_of_pos (by linarith) _)
    linarith
  simp only [Pi.div_apply]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hne]

/-- `L^k v^R |B(v)/v|` is integrable on `(1, ∞)` for `k ≥ 1`, `R ≥ 0`. -/
private lemma integrableOn_log_pow_rpow (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * B v) / (v : ℂ)) (Ioi 1))
    {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun v : ℝ => Real.log v ^ k * v ^ R * ‖B v / (v : ℂ)‖) (Ioi 1) := by
  set r : ℝ := 2 * R + 2 with hr
  have hr0 : 0 < r := by positivity
  have hF := (hint ((r : ℝ) : ℂ)).norm.const_mul ((k - 1).factorial / r)
  refine hF.mono' ?_ ?_
  · exact ((Real.measurable_log.pow_const k).mul
      (measurable_id.pow_const R)).aestronglyMeasurable.mul
      (aestronglyMeasurable_density hε hint).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : (1 : ℝ) < v := hv
    have hv0 : 0 < v := by linarith
    have hL : 0 ≤ Real.log v := Real.log_nonneg hv1.le
    have hkey := mul_log_mul_rpow_le_norm hv1.le hr0.le hε
    have hhalf : v ^ (r / 2) = v ^ R * v := by
      rw [show r / 2 = R + 1 by rw [hr]; ring, Real.rpow_add_one hv0.ne']
    have hpow : Real.log v ^ (k - 1) ≤ (k - 1).factorial * v := by
      have := Real.pow_div_factorial_le_exp _ hL (k - 1)
      rw [Real.exp_log hv0, div_le_iff₀ (by positivity)] at this
      linarith
    have hsplit : Real.log v ^ k = Real.log v * Real.log v ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hvR : 0 ≤ v ^ R := (Real.rpow_pos_of_pos hv0 R).le
    have hmain : Real.log v ^ k * v ^ R ≤
        (k - 1).factorial / r * ‖(v : ℂ) ^ ((r : ℝ) : ℂ) + ε * (v : ℂ) ^ (-((r : ℝ) : ℂ))‖ := by
      rw [hhalf] at hkey
      calc Real.log v ^ k * v ^ R ≤ Real.log v * ((k - 1).factorial * v) * v ^ R := by
            rw [hsplit]; gcongr
        _ = (k - 1).factorial / r * (r * Real.log v * (v ^ R * v)) := by
            field_simp
        _ ≤ _ := by gcongr
    rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hL k),
      Real.norm_of_nonneg hvR, mul_div_assoc, norm_mul]
    calc Real.log v ^ k * v ^ R * ‖B v / (v : ℂ)‖ ≤
        (k - 1).factorial / r * ‖(v : ℂ) ^ ((r : ℝ) : ℂ) + ε * (v : ℂ) ^ (-((r : ℝ) : ℂ))‖ *
          ‖B v / (v : ℂ)‖ := by gcongr
      _ = _ := by ring

/-- Pointwise bound on the `i`-th integrand for `‖z‖ ≤ R`. -/
private lemma norm_pairIntegrand_le (hε : ε = 1 ∨ ε = -1) (i : ℕ) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) {v : ℝ} (hv : 1 ≤ v) :
    ‖pairIntegrand B ε i z v‖ ≤ 2 * (Real.log v ^ i * v ^ R * ‖B v / (v : ℂ)‖) := by
  have hv0 : 0 < v := by linarith
  have hL : 0 ≤ Real.log v := Real.log_nonneg hv
  have hεn : ‖ε * (-1 : ℂ) ^ i‖ = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have h1 : ‖(v : ℂ) ^ z‖ ≤ v ^ R := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    exact Real.rpow_le_rpow_of_exponent_le hv hre.2
  have h2 : ‖(v : ℂ) ^ (-z)‖ ≤ v ^ R := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hv (by linarith)
  have h3 : ‖(v : ℂ) ^ z + ε * (-1) ^ i * (v : ℂ) ^ (-z)‖ ≤ 2 * v ^ R := by
    calc _ ≤ ‖(v : ℂ) ^ z‖ + ‖ε * (-1) ^ i * (v : ℂ) ^ (-z)‖ := norm_add_le _ _
      _ = ‖(v : ℂ) ^ z‖ + ‖(v : ℂ) ^ (-z)‖ := by rw [norm_mul, hεn, one_mul]
      _ ≤ 2 * v ^ R := by linarith
  unfold pairIntegrand
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL]
  calc Real.log v ^ i * ‖(v : ℂ) ^ z + ε * (-1) ^ i * (v : ℂ) ^ (-z)‖ * ‖B v / (v : ℂ)‖ ≤
      Real.log v ^ i * (2 * v ^ R) * ‖B v / (v : ℂ)‖ := by gcongr
    _ = _ := by ring

private lemma integrable_pairIntegrand (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * B v) / (v : ℂ)) (Ioi 1))
    (i : ℕ) (z : ℂ) : IntegrableOn (pairIntegrand B ε i z) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine (hint z).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [pairIntegrand, pow_zero, one_mul, mul_one]
    ring
  · refine ((integrableOn_log_pow_rpow hε hint hi (norm_nonneg z)).const_mul 2).mono' ?_ ?_
    · exact (pair_measurable_aux ε i z).aestronglyMeasurable.mul
        (aestronglyMeasurable_density hε hint)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact norm_pairIntegrand_le hε i le_rfl (le_of_lt hv)

private lemma hasDerivAt_pairIntegral (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * B v) / (v : ℂ)) (Ioi 1))
    (j : ℕ) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ v in Ioi 1, pairIntegrand B ε j z v)
      (∫ v in Ioi 1, pairIntegrand B ε (j + 1) z₀ v) z₀ := by
  have hmeas := aestronglyMeasurable_density hε hint
  have meas : ∀ i z, AEStronglyMeasurable (pairIntegrand B ε i z) (volume.restrict (Ioi 1)) :=
    fun i z => (pair_measurable_aux ε i z).aestronglyMeasurable.mul hmeas
  have hbound := integrableOn_log_pow_rpow hε hint (k := j + 1) (by omega)
    (by positivity : (0 : ℝ) ≤ ‖z₀‖ + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun v => 2 * (Real.log v ^ (j + 1) * v ^ (‖z₀‖ + 1) * ‖B v / (v : ℂ)‖))
    (Metric.ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall fun z => meas j z)
    (integrable_pairIntegrand hε hint j z₀) (meas (j + 1) z₀) ?_ (hbound.const_mul 2) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z hz
    refine norm_pairIntegrand_le hε (j + 1) ?_ (le_of_lt hv)
    have := mem_ball_iff_norm.mp hz
    have := norm_le_norm_add_norm_sub' z z₀
    linarith [norm_sub_rev z z₀]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z _
    have hv1 : (1 : ℝ) < v := hv
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (by linarith : v ≠ 0)
    have h1 : HasDerivAt (fun z : ℂ => (v : ℂ) ^ z) ((v : ℂ) ^ z * Complex.log v * 1) z :=
      (hasDerivAt_id z).const_cpow (Or.inl hv0)
    have h2 : HasDerivAt (fun z : ℂ => (v : ℂ) ^ (-z)) ((v : ℂ) ^ (-z) * Complex.log v * (-1)) z :=
      (hasDerivAt_neg z).const_cpow (Or.inl hv0)
    have h3 := ((h1.add (h2.const_mul (ε * (-1) ^ j))).const_mul
      (((Real.log v : ℝ) : ℂ) ^ j)).mul_const (B v / v)
    refine h3.congr_deriv ?_
    rw [← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ v)]
    simp only [pairIntegrand]
    ring

private lemma iteratedDeriv_pairIntegral (hε : ε = 1 ∨ ε = -1)
    (hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * B v) / (v : ℂ)) (Ioi 1))
    (j : ℕ) :
    iteratedDeriv j (fun z => ∫ v in Ioi 1, pairIntegrand B ε 0 z v) =
      fun z => ∫ v in Ioi 1, pairIntegrand B ε j z v := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact (hasDerivAt_pairIntegral hε hint j z).deriv


end PairIntegral

/-- Let `Δ` lie in a native component `𝒞_{f,s₀,r₀}` (`s₀ ∈ {±1}`, `(r₀, Q_f) = 1`,
`s₀ r₀ ≡ 1 mod 4`), let `m ∈ ℕ` and suppose the root number is `ε_Δ = (-1)^m`. Then
`𝒟_{Δ,m} = (Λ*_{f,Δ})^{(m)}(0) / (2 c_Δ^m)`, with `Λ*_{f,Δ}` the completed L-function of the
primitive twist (a function of one complex variable, differentiated `m` times at `0`). -/
theorem positiveDerivativeIntegral_eq_iteratedDeriv (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (s₀ r₀ : ℤ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hr₀ : IsCoprime r₀ (classModulus f : ℤ)) (h4 : s₀ * r₀ ≡ 1 [ZMOD 4])
    (Δ : ℤ) (hΔ : Δ ∈ localClass f s₀ r₀) (m : ℕ)
    (hε : primitiveRootNumber f Δ = (-1 : ℂ) ^ m) :
    positiveDerivativeIntegral f Δ m =
      iteratedDeriv m (primitiveCentralCompletion f Δ) 0 /
        (2 * ((nativeTwistLog f Δ : ℝ) : ℂ) ^ m) := by
  have hεpm : primitiveRootNumber f Δ = 1 ∨ primitiveRootNumber f Δ = -1 := by
    rw [hε]
    rcases neg_one_pow_eq_or ℂ m with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hint : ∀ z : ℂ, IntegrableOn
      (fun v : ℝ => (((v : ℂ) ^ z + primitiveRootNumber f Δ * (v : ℂ) ^ (-z)) *
        heatSum f Δ v) / (v : ℂ)) (Ioi 1) :=
    fun z => (completion_eq_integral_heatSum hRP f hs₀ hr₀ h4 hΔ z).1
  have hΛ : primitiveCentralCompletion f Δ =
      fun z => ∫ v in Ioi 1, pairIntegrand (heatSum f Δ) (primitiveRootNumber f Δ) 0 z v := by
    funext z
    rw [(completion_eq_integral_heatSum hRP f hs₀ hr₀ h4 hΔ z).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [pairIntegrand, pow_zero, one_mul, mul_one]
    ring
  rw [hΛ, iteratedDeriv_pairIntegral hεpm hint m]
  have hpt : ∀ v : ℝ, pairIntegrand (heatSum f Δ) (primitiveRootNumber f Δ) m 0 v =
      2 * (((Real.log v : ℝ) : ℂ) ^ m * (heatSum f Δ v / v)) := by
    intro v
    simp only [pairIntegrand, neg_zero, Complex.cpow_zero]
    rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    ring
  simp only [hpt]
  rw [integral_const_mul]
  unfold positiveDerivativeIntegral
  by_cases hc : ((nativeTwistLog f Δ : ℝ) : ℂ) ^ m = 0
  · have hm : m ≠ 0 := by
      rintro rfl
      simp at hc
    have hc0 : nativeTwistLog f Δ = 0 := by
      exact_mod_cast (pow_eq_zero_iff hm).mp hc
    rw [hc, mul_zero, div_zero]
    simp [hc0, zero_pow hm]
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hc), ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    push_cast
    rw [div_pow]
    field_simp

/-- The nonvanishing analytic gamma/conductor factor of the completed function. -/
private lemma analyticAt_completionFactor (f : HolomorphicNewform) (Δ : ℤ) :
    AnalyticAt ℂ (fun z : ℂ =>
      (((Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
        (Complex.Gamma ((weight f : ℂ) / 2 + z) / Complex.Gamma ((weight f : ℂ) / 2))) 0 := by
  have hc : (0 : ℝ) < Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) := by
    apply div_pos _ (by positivity)
    apply Real.sqrt_pos.mpr
    exact_mod_cast (primitiveTwist f Δ).one_le_q
  have h1 : AnalyticAt ℂ (fun z : ℂ =>
      (((Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z)) 0 := by
    apply analyticAt_const.cpow analyticAt_id
    exact Complex.ofReal_mem_slitPlane.mpr hc
  have hk : (0 : ℝ) < (weight f : ℝ) / 2 := by
    have : 2 ≤ weight f := f.two_le_k
    have : (2 : ℝ) ≤ weight f := by exact_mod_cast this
    linarith
  have hG : AnalyticAt ℂ Complex.Gamma ((weight f : ℂ) / 2 + 0) := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    apply DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re})
    · intro s hs
      apply (Complex.differentiableAt_Gamma s _).differentiableWithinAt
      intro m hm
      have := hs
      simp only [Set.mem_ofPred_eq, hm, Complex.neg_re, Complex.natCast_re] at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · apply hopen.mem_nhds
      simp only [add_zero, Set.mem_ofPred_eq]
      have : ((weight f : ℂ) / 2).re = (weight f : ℝ) / 2 := by
        simp
      rw [this]; exact hk
  have h2 : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((weight f : ℂ) / 2 + z)) 0 :=
    hG.comp (analyticAt_const.add analyticAt_id)
  exact h1.mul (h2.div_const)

/-- Let `Δ` lie in a native coprime class `𝒞_{f,s,a}` (`s = ±1`, `a` a unit modulo `Q_f`,
`s a ≡ 1 (mod 4)`), let `m ∈ ℕ`, and suppose the root number is `ε_Δ = (-1)^m` and the analytic
rank satisfies `r_{f,Δ} > m`. Then the positive-half derivative integral `𝒟_{Δ,m}` vanishes. -/
theorem positiveDerivativeIntegral_eq_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s a : ℤ} (hs : s = -1 ∨ s = 1) (ha : IsCoprime a (classModulus f : ℤ))
    (hsa : s * a ≡ 1 [ZMOD 4]) {Δ : ℤ} (hΔ : Δ ∈ localClass f s a) (m : ℕ)
    (hε : primitiveRootNumber f Δ = (-1 : ℂ) ^ m) (hr : m < analyticRank f Δ) :
    positiveDerivativeIntegral f Δ m = 0 := by
  have hfund : IsFundamental Δ := (localClass_fundamental_odd_coprime f hs ha hsa hΔ).1
  have hs' : s = 1 ∨ s = -1 := hs.symm
  rw [positiveDerivativeIntegral_eq_iteratedDeriv hRP f s a hs' ha hsa Δ hΔ m hε]
  suffices hzero : iteratedDeriv m (primitiveCentralCompletion f Δ) 0 = 0 by
    rw [hzero, zero_div]
  set L := twistL f Δ with hL
  set r := analyticRank f Δ with hr_def
  have hr0 : r ≠ 0 := by omega
  -- the order of `L` at `1/2` is the finite number `r`
  have hord : analyticOrderAt L (1 / 2 : ℂ) = r := by
    have htop : analyticOrderAt L (1 / 2 : ℂ) ≠ ⊤ := by
      intro h
      apply hr0
      rw [hr_def, analyticRank, analyticOrderNatAt, ← hL, h]
      rfl
    rw [← Nat.cast_analyticOrderNatAt htop]
    rfl
  have hLan : AnalyticAt ℂ L (1 / 2 : ℂ) := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at hord
    exact hr0 (by exact_mod_cast hord.symm)
  obtain ⟨g, hg, -, hgeq⟩ := hLan.analyticOrderAt_eq_natCast.mp hord
  set A : ℂ → ℂ := fun z : ℂ =>
      (((Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z) *
        (Complex.Gamma ((weight f : ℂ) / 2 + z) / Complex.Gamma ((weight f : ℂ) / 2)) with hA
  have hAan : AnalyticAt ℂ A 0 := analyticAt_completionFactor f Δ
  set H : ℂ → ℂ := fun z => A z * g (1 / 2 + z) with hH
  have hHan : AnalyticAt ℂ H 0 := by
    apply hAan.mul
    have : AnalyticAt ℂ g (1 / 2 + 0) := by simpa using hg
    exact this.comp (analyticAt_const.add analyticAt_id)
  -- the completed function agrees near `0` with `z ^ r • H z`
  have hev : primitiveCentralCompletion f Δ =ᶠ[nhds 0] fun z => (z - 0) ^ r • H z := by
    have hre : ∀ᶠ z in nhds (0 : ℂ), 0 < ((weight f : ℂ) / 2 + z).re := by
      have hcont : Continuous fun z : ℂ => ((weight f : ℂ) / 2 + z).re := by fun_prop
      apply continuousAt_const.eventually_lt hcont.continuousAt
      have h2 : 2 ≤ weight f := f.two_le_k
      simp
      omega
    have htend : Filter.Tendsto (fun z : ℂ => 1 / 2 + z) (nhds 0) (nhds (1 / 2)) := by
      have h := (tendsto_const_nhds.add Filter.tendsto_id :
        Filter.Tendsto (fun z : ℂ => (1 / 2 : ℂ) + z) (nhds 0) (nhds ((1 / 2 : ℂ) + 0)))
      rw [add_zero] at h
      exact h
    filter_upwards [hre, htend.eventually hgeq] with z hz hzL
    rw [primitiveCentralCompletion_eq_gamma_mul_twistL f hz]
    change _ = (z - 0) ^ r • (A z * g (1 / 2 + z))
    rw [← hL, hzL]
    simp only [add_sub_cancel_left, sub_zero, smul_eq_mul, hA]
    ring
  have hΛan : AnalyticAt ℂ (primitiveCentralCompletion f Δ) 0 :=
    ((analyticAt_id.sub analyticAt_const).pow r |>.smul hHan).congr hev.symm
  have hle : (r : ℕ∞) ≤ analyticOrderAt (primitiveCentralCompletion f Δ) 0 :=
    (natCast_le_analyticOrderAt hΛan).mpr ⟨H, hHan, hev⟩
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛan).mp hle m hr

end AnalyticRankExpDecay
