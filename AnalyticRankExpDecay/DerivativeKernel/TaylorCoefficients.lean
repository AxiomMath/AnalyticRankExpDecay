module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.Detector.TaylorCoefficients
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Taylor coefficients with parameter derivatives

The detector Taylor coefficients `q_h(j, d)` are the Taylor coefficients at `u = 0` of the
generating function `exp (j ℬ_ker(u) + d 𝒞_ker(u))`. Cauchy's integral formula on a circle of
radius `ℛ_ρ = √ρ` expresses them as circle integrals (`AnalyticRankExpDecay.Detector.TaylorCoefficients`);
differentiating under the integral sign shows that they are smooth in the displacement `d` and
gives Cauchy estimates for all their `d`-derivatives. The literal polynomial `P_{ρ,j,c}` is then
expanded into monomials.

## Main results

* `contDiff_detectorTaylorCoeff`: `q_h(j, ·)` is smooth.
* `norm_iteratedDeriv_detectorTaylorCoeff_le`:
  `|∂_d^b q_h(j,d)| ≤ ℛ_ρ^{b-h} e^{ρ j / 2 + M ℛ_ρ}` for `|d| ≤ M`.
* `detectorPolynomial_eq_sum`: the monomial expansion of `P_{ρ,j,c}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.2 (coefficient growth and
  averaging derivatives).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Metric MeasureTheory Filter

open scoped Topology Interval Real

noncomputable section

/-- Uniform modulus bound on the disk of radius one half. -/
private theorem derivativeGenerator_norm_le (j : ℕ) (d : ℂ) {u : ℂ}
    (hu : ‖u‖ ≤ 1 / 2) :
    ‖derivativeGenerator j d u‖ ≤ Real.exp ((j : ℝ) * ‖u‖ ^ 2 / 2 + ‖d‖ * ‖u‖) := by
  rw [derivativeGenerator, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖(j : ℂ) * quadraticCorrection u + d * rootCorrection u‖ := Complex.re_le_norm _
    _ ≤ ‖(j : ℂ) * quadraticCorrection u‖ + ‖d * rootCorrection u‖ := norm_add_le _ _
    _ = (j : ℝ) * ‖quadraticCorrection u‖ + ‖d‖ * ‖rootCorrection u‖ := by
      simp only [norm_mul, Complex.norm_natCast]
    _ ≤ (j : ℝ) * (‖u‖ ^ 2 / 2) + ‖d‖ * ‖u‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_quadraticCorrection_le hu) (by positivity))
        (mul_le_mul_of_nonneg_left (rootCorrection_norm_le) (norm_nonneg d))
    _ = _ := by ring

/-- The permitted circle is smaller than one half. -/
private lemma coefficientRadius_le_half {ρ : ℝ} (hρ : ρ ≤ orderFraction) :
    coefficientRadius ρ ≤ 1 / 2 := by
  rw [coefficientRadius, Real.sqrt_le_iff]
  constructor
  · positivity
  · norm_num [orderFraction] at hρ
    nlinarith

/-- All parameter derivatives of a compact-interval exponential transform. -/
private theorem interval_exp_iteratedDeriv (a b : ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (n : ℕ) (d : ℂ) :
    iteratedDeriv n (fun d => ∫ t in a..b, f t * Complex.exp (d * g t)) d =
      ∫ t in a..b, f t * g t ^ n * Complex.exp (d * g t) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun d => ∫ t in a..b,
      f t * Complex.exp (d * g t)) = (fun d => ∫ t in a..b, f t * g t ^ n * Complex.exp (d * g t))
      from funext ih]
    rw [(hasDerivAt_intervalIntegral_mul_cexp a b (fun t => f t * g t ^ n) g (hf.mul (hg.pow n)) hg
        d).deriv]
    congr 1
    funext t
    rw [pow_succ]
    ring

/-- Parameter derivatives of a circle exponential transform, using only continuity on its circle. -/
private theorem circle_exp_iteratedDeriv (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (sphere c R)) (hg : ContinuousOn g (sphere c R)) (n : ℕ) (d : ℂ) :
    iteratedDeriv n (fun d => ∮ z in C(c, R), f z * Complex.exp (d * g z)) d =
      ∮ z in C(c, R), f z * g z ^ n * Complex.exp (d * g z) := by
  have hf' : Continuous (fun t => deriv (circleMap c R) t * f (circleMap c R t)) := by
    apply Continuous.mul
    · change Continuous (fun t : ℝ => deriv (circleMap c R) t)
      simp only [deriv_circleMap]
      fun_prop
    · exact hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR)
  have hg' : Continuous (fun t => g (circleMap c R t)) :=
    hg.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR)
  simpa only [circleIntegral, smul_eq_mul, mul_assoc] using
    interval_exp_iteratedDeriv 0 (2 * Real.pi)
      (fun t => deriv (circleMap c R) t * f (circleMap c R t))
      (fun t => g (circleMap c R t)) hf' hg' n d

/-- Each Taylor coefficient `q_h(j, ·)` is a smooth function of the displacement. -/
theorem contDiff_detectorTaylorCoeff (j h : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (detectorTaylorCoeff j h) :=
  (differentiable_detectorTaylorCoeff j h).contDiff

/-- Cauchy's coefficient formula can be differentiated any number of times in the displacement. -/
private theorem detectorTaylorCoeff_parameter_circle (j h b : ℕ) (d : ℂ) {R : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1 / 2) :
    iteratedDeriv b (detectorTaylorCoeff j h) d = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, R), (1 / z ^ (h + 1)) * rootCorrection z ^ b * derivativeGenerator j d z := by
  have hp (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : 0 < (1 + z).re := by
    apply one_add_re_pos_of_norm_le_half
    exact (by simpa only [mem_sphere, dist_zero_right] using hz : ‖z‖ = R).le.trans hR'
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : z ≠ 0 := by
    have he : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    exact norm_pos_iff.mp (he.symm ▸ hR)
  have hg : ContinuousOn rootCorrection (sphere (0 : ℂ) R) := by
    intro z hz
    exact (hasDerivAt_rootCorrection (hp z hz)).continuousAt.continuousWithinAt
  have hq : ContinuousOn (fun z => Complex.exp ((j : ℂ) * quadraticCorrection z))
      (sphere (0 : ℂ) R) := by
    intro z hz
    exact (((hasDerivAt_quadraticCorrection (hp z hz)).const_mul
        (j : ℂ)).cexp).continuousAt.continuousWithinAt
  have hf : ContinuousOn (fun z => (1 / z ^ (h + 1)) *
      Complex.exp ((j : ℂ) * quadraticCorrection z))
      (sphere (0 : ℂ) R) :=
    (continuousOn_const.div (continuousOn_id.pow (h + 1))
        (fun z hz => pow_ne_zero _ (hn z hz))).mul hq
  have heq : detectorTaylorCoeff j h = fun d => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, R), ((1 / z ^ (h + 1)) * Complex.exp ((j : ℂ) * quadraticCorrection z)) *
        Complex.exp (d * rootCorrection z) := by
    funext d
    rw [detectorTaylorCoeff_eq_circleIntegral j h d hR hR']
    congr 1
    congr 1
    funext z
    simp only [derivativeGenerator, Complex.exp_add]
    ring
  rw [heq, iteratedDeriv_const_mul_field, circle_exp_iteratedDeriv (0 : ℂ) hR.le _ _ hf hg]
  congr 1
  congr 1
  funext z
  simp only [derivativeGenerator, Complex.exp_add]
  ring

/-- The sharp Cauchy estimate, retaining the gain from every displacement derivative. -/
private theorem detectorTaylorCoeff_parameter_norm (j h b : ℕ) {d : ℂ} {M R : ℝ}
    (hd : ‖d‖ ≤ M) (hR : 0 < R) (hR' : R ≤ 1 / 2) :
    ‖iteratedDeriv b (detectorTaylorCoeff j h) d‖ ≤
      (R ^ b / R ^ h) * Real.exp ((j : ℝ) * R ^ 2 / 2 + M * R) := by
  rw [detectorTaylorCoeff_parameter_circle j h b d hR hR']
  have hb : ∀ z ∈ sphere (0 : ℂ) R,
      ‖(1 / z ^ (h + 1)) * rootCorrection z ^ b * derivativeGenerator j d z‖ ≤
        (R ^ b / R ^ (h + 1)) * Real.exp ((j : ℝ) * R ^ 2 / 2 + M * R) := by
    intro z hz
    have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    have he : ‖derivativeGenerator j d z‖ ≤ Real.exp ((j : ℝ) * R ^ 2 / 2 + M * R) := by
      apply (derivativeGenerator_norm_le j d (hn.le.trans hR')).trans
      rw [hn]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd hR.le])
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_pow, hn]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((rootCorrection_norm_le).trans hn.le) b)
      (by positivity)) he (norm_nonneg _) (by positivity)).trans_eq
    ring
  have he := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hb
  simp only [smul_eq_mul] at he
  convert! he using 1
  rw [pow_succ]
  field_simp
  rw [pow_succ]

/-- Cauchy's estimate for the Taylor coefficients and all their displacement derivatives:
`|∂_d^b q_h(j,d)| ≤ ℛ_ρ^{b-h} e^{ρ j / 2 + M ℛ_ρ}` for `|d| ≤ M`. -/
private theorem detector_taylor_cauchy {ρ M : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ orderFraction)
    (j h b : ℕ) {d : ℂ} (hd : ‖d‖ ≤ M) :
    ‖iteratedDeriv b (detectorTaylorCoeff j h) d‖ ≤
      coefficientRadius ρ ^ ((b : ℤ) - (h : ℤ)) *
          Real.exp (ρ * (j : ℝ) / 2 + M * coefficientRadius ρ) := by
  have hR : 0 < coefficientRadius ρ := Real.sqrt_pos.mpr hρ
  have hh := detectorTaylorCoeff_parameter_norm j h b hd hR (coefficientRadius_le_half hρ')
  rw [show coefficientRadius ρ ^ 2 = ρ from Real.sq_sqrt hρ.le] at hh
  simpa only [zpow_sub₀ hR.ne', zpow_natCast, mul_comm ρ (j : ℝ)] using hh

/-- For `|d| ≤ M`, `b, h ∈ ℕ` and `0 < ρ ≤ ϱ`,
`|∂_d^b q_h(j,d)| ≤ ℛ_ρ^{b-h} e^{ρ j / 2 + M ℛ_ρ}`, where `ℛ_ρ = √ρ` and the exponent `b - h`
is an integer (it may be negative). The derivative is the complex `b`-th derivative in `d`. -/
theorem norm_iteratedDeriv_detectorTaylorCoeff_le (j b h : ℕ) {M ρ : ℝ} (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction) {d : ℂ} (hd : ‖d‖ ≤ M) :
    ‖iteratedDeriv b (fun d' : ℂ => detectorTaylorCoeff j h d') d‖ ≤
      coefficientRadius ρ ^ ((b : ℤ) - (h : ℤ)) *
        Real.exp (ρ * (j : ℝ) / 2 + M * coefficientRadius ρ) := by
  simpa using detector_taylor_cauchy hρ hρϱ j h b hd

/-- For every complex `s` (and every `ρ`, `j`, `D`, `c`),
`P_{ρ,j,c}(s) = ∑_{a=0}^{H_ρ(j)} b_a(j, δ c - j) s^{j+2a}`, where `δ = j / L` is the model
shift. -/
theorem detectorPolynomial_eq_sum (ρ D : ℝ) (j : ℕ) (c s : ℂ) :
    detectorPolynomial ρ D j c s =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * c - (j : ℂ)) *
          s ^ (j + 2 * a) := by
  unfold detectorPolynomial
  exact parameterDetectorPolynomial_eq_sum ρ j (((modelShift D j : ℝ) : ℂ) * c - (j : ℂ)) s

end

end AnalyticRankExpDecay

end
