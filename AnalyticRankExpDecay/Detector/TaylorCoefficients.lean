module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Holomorphy of the detector Taylor coefficients in the displacement

The detector Taylor coefficient `q_h(j, d) = (∂_u^h e^{j Q(u) + d R(u)})(0) / h!`
(`detectorTaylorCoeff`) is an entire function of the displacement `d`. By Cauchy's formula on a
circle of radius `R ≤ 1/2` it is `(2πi)⁻¹ ∮ z^{-h-1} e^{j Q(z)} e^{d R(z)} dz`, and an exponential
transform over a circle may be differentiated in its parameter under the integral sign. Hence the
monomial coefficients `b_a(j, d)` (`detectorMonomialCoeff`), finite combinations of the `q_h`, are
entire in `d` as well, and smooth as functions of a real displacement.

## Main results

* `detectorTaylorCoeff_eq_circleIntegral`: Cauchy's integral formula for `q_h(j, d)`.
* `differentiable_detectorTaylorCoeff`: `d ↦ q_h(j, d)` is entire.
* `detectorTaylorCoeff_real_contDiff`: `d ↦ q_h(j, d)` is smooth on the real line.
* `detectorMonomialCoeff_differentiable`, `detectorMonomialCoeff_contDiff`: the same for the
  monomial coefficients `b_a(j, d)`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.1–11.2 (the Taylor coefficients
  `q_h(j, d)` and the monomial coefficients `b_a`).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Metric MeasureTheory Filter

open scoped Interval


/-- The disk of radius one half stays inside the positive-real-part half-plane. -/
theorem one_add_re_pos_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : 0 < (1 + u).re := by
  have hh := Complex.abs_re_le_norm u
  have hn := neg_abs_le u.re
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem hasDerivAt_rootCorrection {u : ℂ} (hu : 0 < (1 + u).re) :
    HasDerivAt rootCorrection ((1 + u) ^ (1 / 2 : ℂ) / (2 * (1 + u))) u := by
  have hz : 1 + u ∈ Complex.slitPlane := Or.inl hu
  have hn : 1 + u ≠ 0 := by intro h; simp [h] at hu
  have hd := (((hasDerivAt_id u).const_add 1).cpow_const (c := (1 / 2 : ℂ)) hz).sub_const 1
  unfold rootCorrection
  convert hd using 1
  · funext x; rfl
  simp only [id_eq, mul_one]
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem hasDerivAt_quadraticCorrection {u : ℂ} (hu : 0 < (1 + u).re) :
    HasDerivAt quadraticCorrection (rootCorrection u / (2 * (1 + u))) u := by
  have hz : 1 + u ∈ Complex.slitPlane := Or.inl hu
  have hd := (hasDerivAt_rootCorrection hu).sub
    ((HasDerivAt.clog ((hasDerivAt_id u).const_add 1) hz).div_const 2)
  unfold quadraticCorrection
  convert hd using 1
  · funext x; simp only [Pi.sub_apply, id]
  · unfold rootCorrection
    simp only [id]
    have h1 : (1 + u) ≠ 0 := fun h => by simp [h] at hu
    field_simp
    ring_nf
    rfl

theorem hasDerivAt_derivativeGenerator (j : ℕ) (d : ℂ) {u : ℂ} (hu : 0 < (1 + u).re) :
    HasDerivAt (derivativeGenerator j d)
      (((j : ℂ) * (rootCorrection u / (2 * (1 + u))) +
        d * ((1 + u) ^ (1 / 2 : ℂ) / (2 * (1 + u)))) * derivativeGenerator j d u) u := by
  have := (((hasDerivAt_quadraticCorrection hu).const_mul (j : ℂ)).add
      ((hasDerivAt_rootCorrection hu).const_mul d)).cexp
  unfold derivativeGenerator
  convert this using 1
  simp only [Pi.add_apply]
  ring

/-- Differentiation of an exponential transform over a compact real interval. -/
theorem hasDerivAt_intervalIntegral_mul_cexp (a b : ℝ) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (d : ℂ) :
    HasDerivAt (fun d => ∫ t in a..b, f t * Complex.exp (d * g t))
      (∫ t in a..b, f t * g t * Complex.exp (d * g t)) d := by
  obtain ⟨A, hA⟩ :=
    (isCompact_uIcc : IsCompact (uIcc a b)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, hB⟩ :=
    (isCompact_uIcc : IsCompact (uIcc a b)).exists_bound_of_continuousOn hg.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg (f a)).trans (hA a left_mem_uIcc)
  have hB0 : 0 ≤ B := (norm_nonneg (g a)).trans (hB a left_mem_uIcc)
  let F : ℂ → ℝ → ℂ := fun x t => f t * Complex.exp (x * g t)
  let F' : ℂ → ℝ → ℂ := fun x t => f t * g t * Complex.exp (x * g t)
  have hF (x : ℂ) : Continuous (F x) := by dsimp [F]; fun_prop
  have hF' (x : ℂ) : Continuous (F' x) := by dsimp [F']; fun_prop
  have hbnd : ∀ t ∈ Ι a b, ∀ x ∈ ball d 1, ‖F' x t‖ ≤ A * B * Real.exp ((‖d‖ + 1) * B) := by
    intro t ht x hx
    have ht' := uIoc_subset_uIcc ht
    have hx' : ‖x‖ ≤ ‖d‖ + 1 := by
      have hr : ‖x - d‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx
      have hh' := norm_add_le (x - d) d
      rw [sub_add_cancel] at hh'
      linarith
    dsimp [F']
    rw [norm_mul, norm_mul, Complex.norm_exp]
    apply mul_le_mul (mul_le_mul (hA t ht') (hB t ht') (norm_nonneg _) hA0) _
      (Real.exp_pos _).le (mul_nonneg hA0 hB0)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_mul hx' (hB t ht') (norm_nonneg _) (by positivity))
  have hd : ∀ t ∈ Ι a b, ∀ x ∈ ball d 1, HasDerivAt (fun x => F x t) (F' x t) x := by
    intro t ht x hx
    have := ((hasDerivAt_id x).mul_const (g t)).cexp.const_mul (f t)
    convert this using 1
    · rfl
    change f t * g t * Complex.exp (x * g t) = _
    simp only [id]
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds d (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF d).intervalIntegrable a b) (hF' d).aestronglyMeasurable
    (Eventually.of_forall hbnd) (continuous_const.intervalIntegrable a b)
    (Eventually.of_forall hd)).2

/-- First derivative of a circle exponential transform. -/
theorem hasDerivAt_circleIntegral_mul_cexp (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (f g : ℂ → ℂ)
    (hf : ContinuousOn f (sphere c R)) (hg : ContinuousOn g (sphere c R)) (d : ℂ) :
    HasDerivAt (fun d => ∮ z in C(c, R), f z * Complex.exp (d * g z))
      (∮ z in C(c, R), f z * g z * Complex.exp (d * g z)) d := by
  have hf' : Continuous (fun t => deriv (circleMap c R) t * f (circleMap c R t)) := by
    apply Continuous.mul
    · change Continuous (fun t : ℝ => deriv (circleMap c R) t)
      simp only [deriv_circleMap]
      fun_prop
    · exact hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR)
  have hg' : Continuous (fun t => g (circleMap c R t)) :=
    hg.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR)
  simpa only [circleIntegral, smul_eq_mul, mul_assoc] using
    hasDerivAt_intervalIntegral_mul_cexp 0 (2 * Real.pi)
      (fun t => deriv (circleMap c R) t * f (circleMap c R t))
      (fun t => g (circleMap c R t)) hf' hg' d

/-- Cauchy's integral formula for the detector Taylor coefficient. -/
theorem detectorTaylorCoeff_eq_circleIntegral (j h : ℕ) (d : ℂ) {R : ℝ} (hR : 0 < R)
    (hR' : R ≤ 1 / 2) :
    detectorTaylorCoeff j h d = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, R), (1 / z ^ (h + 1)) * derivativeGenerator j d z := by
  have hc : DifferentiableOn ℂ (derivativeGenerator j d) (closedBall (0 : ℂ) R) := by
    intro z hz
    apply (hasDerivAt_derivativeGenerator j d _).differentiableAt.differentiableWithinAt
    exact one_add_re_pos_of_norm_le_half
      ((by simpa only [mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans hR')
  have he := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hR h hc
  simp only [sub_zero, smul_eq_mul] at he
  rw [he, detectorTaylorCoeff]
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

/-- The Taylor coefficients are entire functions of the displacement. -/
theorem differentiable_detectorTaylorCoeff (j h : ℕ) :
    Differentiable ℂ (detectorTaylorCoeff j h) := by
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR' : R ≤ 1 / 2 := le_rfl
  have hp (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : 0 < (1 + z).re := by
    apply one_add_re_pos_of_norm_le_half
    exact (by simpa only [mem_sphere, dist_zero_right] using hz : ‖z‖ = R).le.trans hR'
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : z ≠ 0 := by
    have he : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    exact norm_pos_iff.mp (he.symm ▸ hR)
  have hg : ContinuousOn rootCorrection (sphere (0 : ℂ) R) := fun z hz =>
    (hasDerivAt_rootCorrection (hp z hz)).continuousAt.continuousWithinAt
  have hq : ContinuousOn (fun z => Complex.exp ((j : ℂ) * quadraticCorrection z))
      (sphere (0 : ℂ) R) := fun z hz =>
    (((hasDerivAt_quadraticCorrection (hp z hz)).const_mul (j : ℂ)).cexp).continuousAt
      |>.continuousWithinAt
  have hf : ContinuousOn
      (fun z => (1 / z ^ (h + 1)) * Complex.exp ((j : ℂ) * quadraticCorrection z))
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
  rw [heq]
  intro d
  exact ((hasDerivAt_circleIntegral_mul_cexp (0 : ℂ) hR.le _ _ hf hg d).const_mul
    _).differentiableAt

/-- `d ↦ q_h(j, d)` is smooth on the real line. -/
theorem detectorTaylorCoeff_real_contDiff (j h : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun d : ℝ => detectorTaylorCoeff j h (d : ℂ)) :=
  ((differentiable_detectorTaylorCoeff j h).contDiff.restrict_scalars ℝ).comp
    Complex.ofRealCLM.contDiff

/-- The monomial coefficient `b_a(j, d)` is an entire function of the displacement `d`. -/
theorem detectorMonomialCoeff_differentiable (ρ : ℝ) (j a : ℕ) :
    Differentiable ℂ (fun d : ℂ => detectorMonomialCoeff ρ j a d) := by
  unfold detectorMonomialCoeff
  have h : ∀ h ∈ Finset.Icc a (degreeCutoff ρ j), Differentiable ℂ
      (fun d : ℂ => (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * detectorTaylorCoeff j h d) :=
    fun h _ => (differentiable_detectorTaylorCoeff j h).const_mul _
  simpa using Differentiable.fun_sum h

/-- The monomial coefficient `b_a(j, d)` is smooth in the displacement `d`, as a function of the
real and imaginary parts. -/
theorem detectorMonomialCoeff_contDiff (ρ : ℝ) (j a : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun d : ℂ => detectorMonomialCoeff ρ j a d) :=
  ((detectorMonomialCoeff_differentiable ρ j a).contDiff
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).restrict_scalars ℝ

end AnalyticRankExpDecay
