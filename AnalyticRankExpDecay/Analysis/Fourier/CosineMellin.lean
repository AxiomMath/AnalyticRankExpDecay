module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinInversion
import Aesop.Main

/-!
# The cosine Mellin representation of a band-limited even Schwartz function

For an even real Schwartz function `f` whose Fourier transform `ℱf(y) = ∫ f(t) e^{-2πity} dt`
vanishes for `|y| > 1/16`, and for `0 < c < 1` and `x ≠ 0`,
`ℱf(x) = (1/2π) ∫ A(c + iτ) |x|^{-(c+iτ)} dτ` with `A(s) = 2 (2π)^{-s} 𝔐f(1 - s) Γ(s) cos(πs/2)`.
This is the Mellin–Barnes form of the Li majorant used in the smoothed Li moments.

The proof evaluates the Gamma integral with a complex scaling parameter (by analytic continuation
in the parameter), applies Fubini to the damped Mellin transform of a Fourier transform, removes
the damping on both sides by dominated convergence, evaluates the result for even `f`, shows that
the Mellin transform of a `C²` function vanishing beyond a point is integrable on vertical lines
(two integrations by parts), and concludes with Mathlib's Mellin inversion `mellinInv_mellin_eq`.

## Main results

* `integral_cpow_mul_cexp`: `∫_0^∞ y^{s-1} e^{-ry} dy = (1/r)^s Γ(s)` for `Re s, Re r > 0`.
* `damped_mellin_fourier`: Fubini for the damped Mellin transform of a Fourier transform.
* `mellin_fourier_even`: the Mellin transform of the Fourier transform of an even function.
* `mellin_verticalIntegrable`: vertical integrability of the Mellin transform of a `C²` function
  vanishing beyond a point.
* `cosine_mellin_generic`: the cosine Mellin representation.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

open scoped FourierTransform

namespace AnalyticRankExpDecay.CosineMellin

theorem norm_cpow_mul_cexp (s r : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (s - 1) * Complex.exp (-(r * y))‖ = y ^ (s.re - 1) * Real.exp (-(r.re * y)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  simp

theorem integrableOn_rpow_mul_exp (a b : ℝ) (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ a * Real.exp (-(b * y))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha one_pos hb
  simpa [Real.rpow_one, neg_mul] using this

theorem integrableOn_cpow_mul_cexp (s r : ℂ) (hs : 0 < s.re) (hr : 0 < r.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * Complex.exp (-(r * y))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp (s.re - 1) r.re (by linarith) hr).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioi
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_cpow_mul_cexp s r hy]

/-- The Gamma integral with a complex scaling parameter. -/
theorem integral_cpow_mul_cexp (s r : ℂ) (hs : 0 < s.re) (hr : 0 < r.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Complex.exp (-(r * y)) =
      (1 / r) ^ s * Complex.Gamma s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := Complex.isOpen_re_gt 0
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let f : ℂ → ℂ := fun r => ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Complex.exp (-(r * y))
  let g : ℂ → ℂ := fun r => (1 / r) ^ s * Complex.Gamma s
  have hslit : ∀ z ∈ U, 1 / z ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    rw [one_div, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr (fun h => by simp [U, h] at hz))
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    have hz0 : z ≠ 0 := fun h => by simp [U, h] at hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul ?_ (differentiableAt_const _)
    exact ((differentiableAt_const _).div differentiableAt_id hz0).cpow (differentiableAt_const _)
      (hslit z hz)
  have hf : AnalyticOnNhd ℂ f U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    refine DifferentiableAt.differentiableWithinAt ?_
    have hz : 0 < z.re := hz
    have hball : Metric.ball z (z.re / 2) ∈ 𝓝 z := Metric.ball_mem_nhds _ (by linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun r y => (y : ℂ) ^ (s - 1) * Complex.exp (-(r * y)))
      (F' := fun r y => (y : ℂ) ^ (s - 1) * (-(y : ℂ) * Complex.exp (-(r * y))))
      (bound := fun y => y ^ s.re * Real.exp (-(z.re / 2 * y))) hball ?_ ?_ ?_ ?_ ?_
        ?_).2.differentiableAt
    · refine Eventually.of_forall fun r => ?_
      refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioi
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ (by fun_prop)
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hy)
    · exact integrableOn_cpow_mul_cexp s z hs hz
    · refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioi
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul ?_ (by fun_prop)
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy r hr
      have hy' : (0 : ℝ) < y := hy
      have hre : z.re / 2 ≤ r.re := by
        have := Metric.mem_ball.mp hr
        have h2 : |r.re - z.re| ≤ ‖r - z‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        rw [dist_eq_norm] at this
        linarith [abs_lt.mp (lt_of_le_of_lt h2 this)]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy', Complex.norm_exp, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy']
      have he : Real.exp (-(r * (y : ℂ))).re ≤ Real.exp (-(z.re / 2 * y)) := by
        apply Real.exp_le_exp.mpr
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, neg_le_neg_iff]
        nlinarith
      have hpow : y ^ (s - 1).re * y = y ^ s.re := by
        rw [Complex.sub_re, Complex.one_re, Real.rpow_sub hy', Real.rpow_one]
        field_simp
      calc y ^ (s - 1).re * (y * Real.exp (-(r * (y : ℂ))).re)
          = (y ^ (s - 1).re * y) * Real.exp (-(r * (y : ℂ))).re := by ring
        _ ≤ (y ^ (s - 1).re * y) * Real.exp (-(z.re / 2 * y)) := by
          gcongr
        _ = y ^ s.re * Real.exp (-(z.re / 2 * y)) := by rw [hpow]
    · exact integrableOn_rpow_mul_exp s.re (z.re / 2) (by linarith) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy r hr
      have h1 : HasDerivAt (fun r : ℂ => -(r * (y : ℂ))) (-(y : ℂ)) r := by
        have := ((hasDerivAt_id r).mul_const (y : ℂ)).neg
        simp only [id, one_mul] at this
        exact this
      have := (h1.cexp).const_mul ((y : ℂ) ^ (s - 1))
      convert this using 1
      ring
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_one]
        exact ne_of_gt hσ
    refine hmap.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hx0
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 hfreq hr

/-- Fubini for the damped Mellin transform of a Fourier transform. -/
theorem damped_mellin_fourier (F : ℝ → ℂ) (hF : Integrable F) (s : ℂ) (hs : 0 < s.re) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) *
        ((∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))) *
          Complex.exp (-((ε : ℂ) * y))) =
      ∫ t : ℝ, F t *
        ((1 / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s) := by
  have inner : ∀ y : ℝ, (y : ℂ) ^ (s - 1) *
      ((∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))) *
        Complex.exp (-((ε : ℂ) * y))) =
      ∫ t : ℝ, F t * ((y : ℂ) ^ (s - 1) *
        Complex.exp (-(((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t) * y))) := by
    intro y
    rw [← integral_mul_const, ← integral_const_mul]
    congr 1 with t
    have : Complex.exp (-(((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t) * y)) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))) *
          Complex.exp (-((ε : ℂ) * y)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [this]; ring
  simp_rw [inner]
  have hint : Integrable (Function.uncurry fun (y : ℝ) (t : ℝ) => F t * ((y : ℂ) ^ (s - 1) *
      Complex.exp (-(((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t) * y))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hg : Integrable (fun y : ℝ => ((y ^ (s.re - 1) * Real.exp (-(ε * y)) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_rpow_mul_exp (s.re - 1) ε (by linarith) hε).ofReal
    refine (hg.mul_prod hF).norm.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact hF.1.comp_snd
      · exact (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.1 : ℂ) ^ (s - 1) *
          Complex.exp
            (-(((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * z.2) * z.1)))).aestronglyMeasurable
    · have hmem : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
          z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact Eventually.of_forall fun t => ⟨hy, trivial⟩
      filter_upwards [hmem] with z hz
      have hy : (0 : ℝ) < z.1 := hz.1
      obtain ⟨y, t⟩ := z
      change ‖F t * ((y : ℂ) ^ (s - 1) *
        Complex.exp (-(((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t) * y)))‖ ≤ _
      rw [norm_mul, norm_cpow_mul_cexp s _ hy]
      have : ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t).re = ε := by simp
      have hy' : (0 : ℝ) < y := hy
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy'.le _) (Real.exp_pos _).le)]
      apply le_of_eq; ring
  rw [integral_integral_swap hint]
  congr 1 with t
  rw [integral_const_mul]
  congr 1
  have hr : 0 < ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t).re := by simpa using hε
  exact integral_cpow_mul_cexp s _ hs hr

/-- Removing the damping on the Mellin side. -/
theorem tendsto_damped_mellin (φ : ℝ → ℂ) (s : ℂ)
    (hφ : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * φ y) (Ioi 0)) :
    Tendsto (fun ε : ℝ =>
        ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (φ y * Complex.exp (-((ε : ℂ) * y))))
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * φ y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖(y : ℂ) ^ (s - 1) * φ y‖)
    ?_ ?_ hφ.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have : (fun y : ℝ => (y : ℂ) ^ (s - 1) * (φ y * Complex.exp (-((ε : ℂ) * y)))) =
        fun y : ℝ => ((y : ℂ) ^ (s - 1) * φ y) * Complex.exp (-((ε : ℂ) * y)) := by
      funext y; ring
    rw [this]
    exact hφ.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (-((ε : ℂ) * y))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hε' : (0 : ℝ) < ε := hε
    have hy' : (0 : ℝ) < y := hy
    rw [← mul_assoc, norm_mul (_ * _), Complex.norm_exp]
    have : (-((ε : ℂ) * y)).re = -(ε * y) := by simp
    rw [this]
    have : Real.exp (-(ε * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [norm_nonneg ((y : ℂ) ^ (s - 1) * φ y)]
  · refine Eventually.of_forall fun y => ?_
    have : Tendsto (fun ε : ℝ => Complex.exp (-((ε : ℂ) * y))) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun ε : ℝ => Complex.exp (-((ε : ℂ) * y)) := by fun_prop
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    simpa using (this.const_mul (φ y)).const_mul ((y : ℂ) ^ (s - 1))

theorem norm_one_div_cpow_le (s : ℂ) (hs : 0 < s.re) {ε t : ℝ} (ht : t ≠ 0) :
    ‖(1 / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t)) ^ s‖ ≤
      (2 * Real.pi * |t|) ^ (-s.re) * Real.exp (Real.pi * |s.im|) := by
  set w : ℂ := (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t
  have hwim : w.im = 2 * Real.pi * t := by simp [w]
  have hwim0 : w.im ≠ 0 := by
    rw [hwim]; exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
  have hw0 : w ≠ 0 := fun h => hwim0 (by rw [h]; simp)
  have hpos : 0 < 2 * Real.pi * |t| := by positivity
  have hnorm : 2 * Real.pi * |t| ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hwim, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
    exact this
  rw [Complex.norm_cpow_of_ne_zero (one_div_ne_zero hw0), div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · rw [norm_div, norm_one, one_div, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos hpos hnorm (by linarith)
  · apply Real.exp_le_exp.mpr
    have h1 := Complex.abs_arg_le_pi (1 / w)
    have h2 : -((1 / w).arg * s.im) ≤ |(1 / w).arg| * |s.im| := by
      rw [← abs_mul]; exact neg_le_abs _
    nlinarith [abs_nonneg s.im]

/-- Removing the damping on the Fourier side. -/
theorem tendsto_damped_fourier (F : ℝ → ℂ) (s : ℂ) (hs : 0 < s.re)
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun t : ℝ => ‖F t‖ * |t| ^ (-s.re))) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, F t *
        ((1 / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, F t *
        ((1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖F t‖ * |t| ^ (-s.re) * ((2 * Real.pi) ^ (-s.re) * Real.exp (Real.pi * |s.im|) *
      ‖Complex.Gamma s‖)) ?_ ?_ (hF.mul_const _) ?_
  · refine Eventually.of_forall fun ε => ?_
    refine hFm.mul ?_
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [Measure.ae_ne volume 0] with t ht
    rw [norm_mul, norm_mul]
    have h := norm_one_div_cpow_le s hs (ε := ε) ht
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at h
    have hF0 := norm_nonneg (F t)
    have hG0 := norm_nonneg (Complex.Gamma s)
    calc ‖F t‖ * (‖(1 / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t)) ^ s‖ * ‖Complex.Gamma s‖)
        ≤ ‖F t‖ * (((2 * Real.pi) ^ (-s.re) * |t| ^ (-s.re) * Real.exp (Real.pi * |s.im|)) *
          ‖Complex.Gamma s‖) := by gcongr
      _ = _ := by ring
  · filter_upwards [Measure.ae_ne volume 0] with t ht
    refine Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    have hslit : 1 / (2 * (Real.pi : ℂ) * Complex.I * t) ∈ Complex.slitPlane := by
      refine Or.inr ?_
      have : 1 / (2 * (Real.pi : ℂ) * Complex.I * t) =
          ((-(1 / (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I := by
        have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
        rw [div_eq_iff (by simp [hπ, ht', Complex.I_ne_zero])]
        push_cast
        field_simp
        ring_nf
        rw [Complex.I_sq]; ring
      rw [this]; simp [Real.pi_ne_zero, ht]
    have hc : ContinuousAt
        (fun ε : ℝ => (1 / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t)) ^ s) 0 := by
      refine ContinuousAt.cpow ?_ continuousAt_const (by simpa using hslit)
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp [Real.pi_ne_zero, ht]
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this

theorem ofReal_inv_cpow {a : ℝ} (ha : 0 < a) (s : ℂ) : ((a⁻¹ : ℝ) : ℂ) ^ s = (a : ℂ) ^ (-s) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg ha.le]
  exact Real.pi_pos.ne

theorem one_div_two_pi_I_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I * ((σ * u : ℝ) : ℂ))) ^ s =
      (2 * (Real.pi : ℂ)) ^ (-s) * (u : ℂ) ^ (-s) *
        Complex.exp (-(σ * (Real.pi / 2) : ℝ) * Complex.I * s) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr : 0 < (2 * Real.pi * u)⁻¹ := by positivity
  have heq : 1 / (2 * (Real.pi : ℂ) * Complex.I * ((σ * u : ℝ) : ℂ)) =
      (((2 * Real.pi * u)⁻¹ : ℝ) : ℂ) * (-(σ : ℂ) * Complex.I) := by
    have hπ' : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hσ' : (σ : ℂ) ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
    rw [div_eq_iff (by simp [hπ', hu', Complex.I_ne_zero, hσ0])]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq, hσ']; ring
  have hlog : Complex.log (-(σ : ℂ) * Complex.I) = -(σ * (Real.pi / 2) : ℝ) * Complex.I := by
    rcases hσ with h | h
    · subst h; simp only [Complex.ofReal_one, neg_mul, one_mul, Complex.log_neg_I]; push_cast; ring
    · subst h; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, Complex.log_I]
      push_cast; ring
  have hne : -(σ : ℂ) * Complex.I ≠ 0 := by
    rcases hσ with h | h <;> simp [h, Complex.I_ne_zero]
  rw [heq, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hne),
    Complex.log_ofReal_mul hr hne, hlog, add_mul, Complex.exp_add,
    Complex.ofReal_log hr.le, ← Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'),
    ofReal_inv_cpow (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hπ.le hu.le]
  push_cast
  ring_nf

/-- The Fourier side at zero damping, for even `F`. -/
theorem fourier_side_eval (F : ℝ → ℂ) (hFe : ∀ t, F (-t) = F t) (s : ℂ)
    (hint : Integrable (fun t : ℝ => F t *
      ((1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s))) :
    ∫ t : ℝ, F t * ((1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * (∫ t in Ioi (0 : ℝ), F t * (t : ℂ) ^ (-s)) *
        Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) := by
  set g : ℝ → ℂ := fun t => F t * ((1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s)
  have hsplit : ∫ t, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hneg : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g (-t) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  rw [hsplit, hneg, ← integral_add (hint.comp_neg.integrableOn) hint.integrableOn]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), g (-u) + g u =
      (F u * (u : ℂ) ^ (-s)) * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2)) := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have h1 : (1 / (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))) ^ s =
        (2 * (Real.pi : ℂ)) ^ (-s) * (u : ℂ) ^ (-s) *
          Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I) := by
      have := one_div_two_pi_I_cpow hu' s 1 (Or.inl rfl)
      simp only [one_mul] at this
      rw [this]; congr 2; push_cast; ring
    have h2 : (1 / (2 * (Real.pi : ℂ) * Complex.I * (-(u : ℂ)))) ^ s =
        (2 * (Real.pi : ℂ)) ^ (-s) * (u : ℂ) ^ (-s) *
          Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) := by
      have := one_div_two_pi_I_cpow hu' s (-1) (Or.inr rfl)
      simp only [neg_one_mul, Complex.ofReal_neg] at this
      rw [this]; congr 2; push_cast; ring
    simp only [g, hFe]
    push_cast
    rw [h1, h2, Complex.cos]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const]
  ring

/-- The Mellin transform of the Fourier transform of an even function. -/
theorem mellin_fourier_even (F : ℝ → ℂ) (hF : Integrable F) (hFe : ∀ t, F (-t) = F t) (s : ℂ)
    (hs : 0 < s.re) (hFw : Integrable (fun t : ℝ => ‖F t‖ * |t| ^ (-s.re)))
    (hφ : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) *
      ∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) *
        ∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * (∫ t in Ioi (0 : ℝ), F t * (t : ℂ) ^ (-s)) *
        Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) := by
  have hint : Integrable (fun t : ℝ => F t *
      ((1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s * Complex.Gamma s)) := by
    refine (hFw.mul_const ((2 * Real.pi) ^ (-s.re) * Real.exp (Real.pi * |s.im|) *
      ‖Complex.Gamma s‖)).mono' ?_ ?_
    · exact hF.1.mul (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [Measure.ae_ne volume 0] with t ht
      have h := norm_one_div_cpow_le s hs (ε := 0) ht
      simp only [Complex.ofReal_zero, zero_add] at h
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at h
      rw [norm_mul, norm_mul]
      have hF0 := norm_nonneg (F t)
      have hG0 := norm_nonneg (Complex.Gamma s)
      calc ‖F t‖ * (‖(1 / (2 * (Real.pi : ℂ) * Complex.I * t)) ^ s‖ * ‖Complex.Gamma s‖)
          ≤ ‖F t‖ * (((2 * Real.pi) ^ (-s.re) * |t| ^ (-s.re) * Real.exp (Real.pi * |s.im|)) *
            ‖Complex.Gamma s‖) := by gcongr
        _ = _ := by ring
  rw [← fourier_side_eval F hFe s hint]
  refine tendsto_nhds_unique ?_ (tendsto_damped_fourier F s hs hF.1 hFw)
  have hlim := tendsto_damped_mellin
    (fun y : ℝ => ∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))))
    s hφ
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have := damped_mellin_fourier F hF s hs (ε := ε) hε
  rw [← this]

/-- Integrability of `g y * y ^ w` on `(0, ∞)` for continuous `g` vanishing beyond `b`. -/
theorem integrableOn_mul_cpow_of_vanish (g : ℝ → ℂ) (hg : Continuous g) {b : ℝ}
    (hsupp : ∀ y, b < y → g y = 0) (w : ℂ) (hw : -1 < w.re) :
    IntegrableOn (fun y : ℝ => g y * (y : ℂ) ^ w) (Ioi 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    hg.continuousOn
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 b ∪ Ioi b := by
    intro y hy
    by_cases h : y ≤ b
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr (lt_of_not_ge h)
  refine IntegrableOn.mono_set ?_ hsub
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun y : ℝ => M * y ^ w.re) (Ioc 0 b) :=
      ((intervalIntegral.intervalIntegrable_rpow' hw).1).const_mul M
    refine hi.mono' ?_ ?_
    · exact (hg.measurable.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
      exact mul_le_mul_of_nonneg_right (hM y ⟨hy.1.le, hy.2⟩) (Real.rpow_nonneg hy.1.le _)
  · refine (integrableOn_zero (s := Ioi b) (μ := volume)).congr_fun (fun y hy => ?_)
      measurableSet_Ioi
    simp [hsupp y hy]

theorem tendsto_cpow_zero (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ w) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y : ℝ => y ^ w.re) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 w.re (Or.inr hw.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hw.ne'] using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]

/-- One integration by parts in the Mellin integral. -/
theorem mellin_ibp (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) {b : ℝ}
    (hsupp : ∀ y, b < y → g y = 0) (w : ℂ) (hw : 0 < w.re) :
    ∫ y in Ioi (0 : ℝ), g y * (y : ℂ) ^ (w - 1) =
      -(1 / w) * ∫ y in Ioi (0 : ℝ), deriv g y * (y : ℂ) ^ w := by
  obtain ⟨hgd, hgc⟩ := contDiff_one_iff_deriv.mp hg
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hdsupp : ∀ y, b < y → deriv g y = 0 := by
    intro y hy
    have : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using hsupp z hz
    rw [this.deriv_eq]; simp
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := g) (v := fun y : ℝ => (y : ℂ) ^ w / w) (u' := deriv g)
    (v' := fun y : ℝ => (y : ℂ) ^ (w - 1))
    (fun x _ => (hgd x).hasDerivAt) ?_ ?_ ?_ ?_ ?_
  · rw [key]
    have : ∫ y in Ioi (0 : ℝ), deriv g y * ((y : ℂ) ^ w / w) =
        (1 / w) * ∫ y in Ioi (0 : ℝ), deriv g y * (y : ℂ) ^ w := by
      rw [← integral_const_mul]; congr 1 with y; field_simp
    rw [this]; ring
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have := (hasDerivAt_ofReal_cpow_const hx0 hw0).div_const w
    convert this using 1
    field_simp
  · exact integrableOn_mul_cpow_of_vanish g hgd.continuous hsupp (w - 1) (by simp; linarith)
  · have := integrableOn_mul_cpow_of_vanish (deriv g) hgc hdsupp w (by linarith)
    refine IntegrableOn.congr_fun (this.mul_const (1 / w)) (fun y _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; field_simp
  · have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hgd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ((tendsto_cpow_zero w hw).div_const w)
    have := h1.mul h2
    simp only [zero_div, mul_zero] at this
    exact this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop b] with y hy
    simp [hsupp y hy]

theorem deriv_vanish (g : ℝ → ℂ) {b : ℝ} (hsupp : ∀ y, b < y → g y = 0) :
    ∀ y, b < y → deriv g y = 0 := by
  intro y hy
  have : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using hsupp z hz
  rw [this.deriv_eq]; simp

theorem mellin_continuous_line (ψ : ℝ → ℂ) (hψ : Continuous ψ) {b : ℝ}
    (hsupp : ∀ y, b < y → ψ y = 0) (c : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ => mellin ψ ((c : ℂ) + t * Complex.I)) := by
  have hd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (mellin ψ) s := by
    intro s hs
    refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
      (hψ.locallyIntegrable.locallyIntegrableOn _) ?_ (by linarith) ?_ hs
    · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop b] with y hy
      simp [hsupp y hy]
    · have h1 : ψ =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
        ((hψ.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      refine h1.congr' EventuallyEq.rfl ?_
      exact Eventually.of_forall fun x => by simp
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine ContinuousAt.comp (g := mellin ψ) ?_ (by fun_prop)
  exact (hd _ (by simpa using hc)).continuousAt

/-- Vertical integrability of the Mellin transform of a `C²` function vanishing beyond `b`. -/
theorem mellin_verticalIntegrable (ψ : ℝ → ℂ) (hψ : ContDiff ℝ 2 ψ) {b : ℝ}
    (hsupp : ∀ y, b < y → ψ y = 0) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (mellin ψ) c volume := by
  have h2 : ContDiff ℝ (1 + 1) ψ := hψ
  obtain ⟨hd, -, h1⟩ := contDiff_succ_iff_deriv.mp h2
  have hd2 : Continuous (deriv (deriv ψ)) := (contDiff_one_iff_deriv.mp h1).2
  have hs1 := deriv_vanish ψ hsupp
  have hs2 := deriv_vanish (deriv ψ) hs1
  set K : ℝ := ∫ y in Ioi (0 : ℝ), ‖deriv (deriv ψ) y‖ * y ^ (c + 1)
  have hform : ∀ s : ℂ, s.re = c → mellin ψ s =
      (1 / s) * (1 / (s + 1)) * ∫ y in Ioi (0 : ℝ), deriv (deriv ψ) y * (y : ℂ) ^ (s + 1) := by
    intro s hs
    have hs0 : 0 < s.re := by rw [hs]; exact hc
    rw [mellin]
    have e0 : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) • ψ y =
        ∫ y in Ioi (0 : ℝ), ψ y * (y : ℂ) ^ (s - 1) := by
      congr 1 with y; rw [smul_eq_mul, mul_comm]
    rw [e0, mellin_ibp ψ (hψ.of_le (by norm_num)) hsupp s hs0]
    have e1 : ∫ y in Ioi (0 : ℝ), deriv ψ y * (y : ℂ) ^ s =
        ∫ y in Ioi (0 : ℝ), deriv ψ y * (y : ℂ) ^ ((s + 1) - 1) := by
      congr 1 with y; ring_nf
    rw [e1, mellin_ibp (deriv ψ) h1 hs1 (s + 1) (by simp; linarith)]
    ring
  have hbound : ∀ t : ℝ, ‖mellin ψ ((c : ℂ) + t * Complex.I)‖ ≤
      K * (1 + 1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
    intro t
    set s : ℂ := (c : ℂ) + t * Complex.I
    have hre : s.re = c := by simp [s]
    have him : s.im = t := by simp [s]
    rw [hform s hre, norm_mul, norm_mul]
    have hJ : ‖∫ y in Ioi (0 : ℝ), deriv (deriv ψ) y * (y : ℂ) ^ (s + 1)‖ ≤ K := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      simp only [norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp [hre]
    have hK : 0 ≤ K := setIntegral_nonneg measurableSet_Ioi (fun y hy =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hy) _))
    have hns : c ^ 2 + t ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; nlinarith
    have hns1 : ‖s‖ ≤ ‖s + 1‖ := by
      have a1 : ‖s‖ ^ 2 = c ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
      have a2 : ‖s + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hre, him]; ring
      have : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by rw [a1, a2]; nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hspos : 0 < ‖s‖ := by
      have : 0 < c ^ 2 + t ^ 2 := by positivity
      have h3 := lt_of_lt_of_le this hns
      rcases (norm_nonneg s).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h3; simp at h3
    rw [norm_div, norm_div, norm_one]
    have hct : 0 < c ^ 2 + t ^ 2 := by positivity
    calc 1 / ‖s‖ * (1 / ‖s + 1‖) * ‖∫ y in Ioi (0 : ℝ), deriv (deriv ψ) y * (y : ℂ) ^ (s + 1)‖
        ≤ 1 / ‖s‖ * (1 / ‖s‖) * K := by
          gcongr
      _ = K / ‖s‖ ^ 2 := by ring
      _ ≤ K / (c ^ 2 + t ^ 2) := by gcongr
      _ ≤ K * (1 + 1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc]
          gcongr
          rw [inv_le_iff_one_le_mul₀' hct, ← mul_assoc]
          have hc2 : 0 < c ^ 2 := by positivity
          field_simp
          nlinarith [sq_nonneg t, sq_nonneg c]
  rw [Complex.VerticalIntegrable]
  refine (integrable_inv_one_add_sq.const_mul (K * (1 + 1 / c ^ 2))).mono' ?_ ?_
  · exact (mellin_continuous_line ψ hψ.continuous hsupp c hc).aestronglyMeasurable
  · exact Eventually.of_forall hbound

/-- An even function integrable on `(0, ∞)` is integrable. -/
theorem integrable_of_even_of_integrableOn {h : ℝ → ℝ} (he : ∀ t, h (-t) = h t)
    (hi : IntegrableOn h (Ioi 0)) : Integrable h := by
  have h1 : IntegrableOn h (Iio 0) := by
    have := IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) (by simpa using hi)
    refine this.congr_fun (fun t _ => he t) measurableSet_Iio
  have h2 : IntegrableOn h (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hi
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact h1.union h2

/-- The complexification of a real Schwartz function. -/
noncomputable def complexify (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.mk (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp (f.smooth ⊤)) (by
    intro k n
    obtain ⟨C, hC⟩ := f.decay k n
    refine ⟨C, fun x => ?_⟩
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (f := f) (x := x)
      ((f.smooth ⊤).contDiffAt) (i := n) (by exact_mod_cast le_top)
    have e : (fun x => (f x : ℂ)) = ⇑Complex.ofRealLI ∘ ⇑f := rfl
    rw [e, this]
    exact hC.2 x)

theorem complexify_apply (f : SchwartzMap ℝ ℝ) (x : ℝ) : complexify f x = (f x : ℂ) := rfl

theorem weighted_integrable (f : SchwartzMap ℝ ℝ) (he : ∀ t, f (-t) = f t) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : Integrable (fun t : ℝ => ‖((f t : ℝ) : ℂ)‖ * |t| ^ (-c)) := by
  obtain ⟨C0, -, hC0⟩ := f.decay 0 0
  have hb : ∀ t, |f t| ≤ C0 := by
    intro t; have := hC0 t; simpa [norm_iteratedFDeriv_zero] using this
  refine integrable_of_even_of_integrableOn (fun t => by simp [he t, abs_neg]) ?_
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := by
    intro y hy
    by_cases h : y ≤ 1
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr (lt_of_not_ge h)
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · have hi : IntegrableOn (fun y : ℝ => C0 * y ^ (-c)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul C0
    refine hi.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by
        have := f.continuous.measurable; fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy.1]
      exact mul_le_mul_of_nonneg_right (hb y) (Real.rpow_nonneg hy.1.le _)
  · refine (f.integrable (μ := volume)).norm.integrableOn.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by
        have := f.continuous.measurable; fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) < y := hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_real,
        abs_of_pos (by linarith : (0:ℝ) < y)]
      have : y ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
      nlinarith [norm_nonneg (f y)]

/-- **The cosine Mellin representation**, for an even real Schwartz function whose Fourier
transform vanishes beyond `1/16`. -/
theorem cosine_mellin_generic (f : SchwartzMap ℝ ℝ) (he : ∀ t, f (-t) = f t)
    (hvan : ∀ y : ℝ, 1 / 16 < |y| →
      (∫ t : ℝ, ((f t : ℝ) : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))))
        = 0)
    (x c : ℝ) (hx : x ≠ 0) (hc0 : 0 < c) (hc1 : c < 1) :
    (∫ t : ℝ, ((f t : ℝ) : ℂ) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ)))) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
        (2 * ((2 * Real.pi : ℂ) ^ (-((c : ℂ) + τ * Complex.I))) *
          (∫ y in Ioi (0 : ℝ), ((f y : ℝ) : ℂ) * (y : ℂ) ^ ((1 - ((c : ℂ) + τ * Complex.I)) - 1)) *
          Complex.Gamma ((c : ℂ) + τ * Complex.I) *
          Complex.cos ((Real.pi : ℂ) * ((c : ℂ) + τ * Complex.I) / 2)) *
        ((|x| : ℝ) : ℂ) ^ (-((c : ℂ) + τ * Complex.I)) := by
  set F : ℝ → ℂ := fun t => ((f t : ℝ) : ℂ)
  set φ : ℝ → ℂ := fun y =>
    ∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))
  have hφeq : φ = ⇑(𝓕 (complexify f) : SchwartzMap ℝ ℂ) := by
    funext y
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    simp only [φ, F]
    congr 1 with t
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, complexify_apply, mul_comm]
    congr 2
    push_cast; ring
  have hφ2 : ContDiff ℝ 2 φ := by rw [hφeq]; exact (𝓕 (complexify f) : SchwartzMap ℝ ℂ).smooth 2
  have hφc : Continuous φ := hφ2.continuous
  have hφv : ∀ y, 1 / 16 < y → φ y = 0 := fun y hy => hvan y (by rwa [abs_of_pos (by linarith)])
  have hFi : Integrable F := (f.integrable (μ := volume)).ofReal
  have hFe : ∀ t, F (-t) = F t := fun t => by simp [F, he t]
  have hφint : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * φ y) (Ioi 0) := by
    intro s hs
    refine (integrableOn_mul_cpow_of_vanish φ hφc hφv (s - 1)
      (by simp; linarith)).congr_fun (fun y _ => mul_comm _ _) measurableSet_Ioi
  have hmellin : ∀ τ : ℝ, mellin φ ((c : ℂ) + τ * Complex.I) =
      2 * ((2 * Real.pi : ℂ) ^ (-((c : ℂ) + τ * Complex.I))) *
          (∫ y in Ioi (0 : ℝ), F y * (y : ℂ) ^ ((1 - ((c : ℂ) + τ * Complex.I)) - 1)) *
          Complex.Gamma ((c : ℂ) + τ * Complex.I) *
          Complex.cos ((Real.pi : ℂ) * ((c : ℂ) + τ * Complex.I) / 2) := by
    intro τ
    set s : ℂ := (c : ℂ) + τ * Complex.I
    have hre : s.re = c := by simp [s]
    have hs0 : 0 < s.re := by rw [hre]; exact hc0
    rw [mellin]
    simp_rw [smul_eq_mul]
    rw [mellin_fourier_even F hFi hFe s hs0 (by rw [hre]; exact weighted_integrable f he hc0 hc1)
      (hφint s hs0)]
    have : ∫ y in Ioi (0 : ℝ), F y * (y : ℂ) ^ ((1 - s) - 1) =
        ∫ y in Ioi (0 : ℝ), F y * (y : ℂ) ^ (-s) := by
      congr 1 with y; ring_nf
    rw [this]
  have hax : 0 < |x| := abs_pos.mpr hx
  have hinv := mellinInv_mellin_eq c φ hax
    (by
      have := hφint (c : ℂ) (by simpa using hc0)
      refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
      simp [smul_eq_mul])
    (mellin_verticalIntegrable φ hφ2 hφv c hc0) hφc.continuousAt
  have hφabs : φ x = φ |x| := by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [abs_of_neg h]
      simp only [φ]
      rw [← integral_neg_eq_self]
      congr 1 with t
      rw [hFe]
      congr 2
      push_cast; ring
    · rw [abs_of_pos h]
  change φ x = _
  rw [hφabs, ← hinv, mellinInv]
  simp_rw [hmellin]
  rw [Complex.real_smul]
  push_cast
  congr 1
  congr 1 with τ
  rw [smul_eq_mul, mul_comm]


end AnalyticRankExpDecay.CosineMellin

end
