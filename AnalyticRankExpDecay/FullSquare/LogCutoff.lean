module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness

/-!
# Mellin inversion of the logarithmic cutoff

We prove the inversion formula
`logCutoff (log n / log X) = (1 / 2π) ∫_ℝ 𝒦_X(a + i t) n^{-a - i t} dt` for `a > 0`, where
`𝒦_X(w) = F(w log X) / w` is the cutoff kernel and `F` the cutoff transform.

The function `h(u) = e^{au} ψ_log(u / log X)` is integrable with integrable Fourier transform:
one integration by parts, using `ψ_log' = -ρ₀`, gives `ĥ(t) = 𝒦_X(a - it)`, and the decay of
the cutoff transform makes it integrable. Fourier inversion at `u = log n`, the change of
variables `t ↦ -t` and multiplication by `n^{-a}` give the formula.

## Main results

* `cutoffDensity_transform_integral`: `∫_ℝ ρ₀(u) e^{uw} du = F(w)`.
* `cutoffTransform_continuous`: the cutoff transform is continuous.
* `logCutoff_eq_integral_cutoffKernel`: the inversion formula.
-/

@[expose] public section

open scoped Real FourierTransform

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ## The weighted cutoff and its Fourier transform -/

private noncomputable def weightedLogCutoff (w : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (w * (u : ℂ)) * (logCutoff u : ℂ)

private theorem weightedLogCutoff_continuous (w : ℂ) : Continuous (weightedLogCutoff w) :=
  ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
    (Complex.continuous_ofReal.comp logCutoff_continuous)

private theorem weightedLogCutoff_norm_le (w : ℂ) (u : ℝ) :
    ‖weightedLogCutoff w u‖ ≤ Real.exp (w.re * u) := by
  rw [weightedLogCutoff, norm_mul, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (logCutoff_nonneg u)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (logCutoff_le_one u)

private theorem weightedLogCutoff_integrable {w : ℂ} (hw : 0 < w.re) :
    Integrable (weightedLogCutoff w) := by
  have hs : Function.support (weightedLogCutoff w) ⊆ Iic 1 := by
    intro u hu
    by_contra hn
    exact hu (by simp [weightedLogCutoff, logCutoff_eq_zero_of_one_le (le_of_lt (not_le.mp hn))])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (integrableOn_exp_mul_Iic hw 1).mono'
    (weightedLogCutoff_continuous w).aestronglyMeasurable
    (Filter.Eventually.of_forall (weightedLogCutoff_norm_le w))

theorem cutoffDensity_transform_integrable (w : ℂ) :
    Integrable (fun u : ℝ => (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * w)) := by
  have hs : Function.support (fun u : ℝ => (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * w))
      ⊆ Icc (1 / 2) 1 := by
    intro u hu
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · exact hu (by simp [cutoffDensity_eq_bump, logCutoffBump_zero_left hn.le])
    · exact hu (by simp [cutoffDensity_eq_bump, logCutoffBump_zero_right hn.le])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (Continuous.integrableOn_Icc
    ((Complex.continuous_ofReal.comp cutoffDensity_contDiff.continuous).mul
      ((Complex.continuous_ofReal.mul_const w).cexp)))

theorem cutoffDensity_transform_integral (w : ℂ) :
    (∫ u : ℝ, (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * w)) = cutoffTransform w := by
  rw [cutoffTransform, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
  rcases hu with hu | hu
  · simp [cutoffDensity_eq_bump, logCutoffBump_zero_left hu]
  · simp [cutoffDensity_eq_bump, logCutoffBump_zero_right hu.le]

private theorem weightedLogCutoff_hasDerivAt (w : ℂ) (u : ℝ) :
    HasDerivAt (weightedLogCutoff w)
      (w * weightedLogCutoff w u - (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * w)) u := by
  convert! (((hasDerivAt_id u).ofReal_comp.const_mul w).cexp).mul
    ((logCutoff_hasDerivAt u).ofReal_comp) using 1
  simp [weightedLogCutoff, cutoffDensity_eq_bump, mul_comm]
  ring

private theorem weightedLogCutoff_integral {w : ℂ} (hw : 0 < w.re) :
    (∫ u : ℝ, weightedLogCutoff w u) = cutoffTransform w / w := by
  have hi := weightedLogCutoff_integrable hw
  have hd := cutoffDensity_transform_integrable w
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (weightedLogCutoff_hasDerivAt w) ((hi.const_mul w).sub hd) hi
  rw [integral_sub (hi.const_mul w) hd, integral_const_mul,
    cutoffDensity_transform_integral] at hz
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  apply (eq_div_iff hw0).mpr
  linear_combination hz

private theorem weightedLogCutoff_fourierTransform {a : ℝ} (ha : 0 < a) (t : ℝ) :
    fourierTransform (weightedLogCutoff (a : ℂ)) t =
      cutoffTransform ((a : ℂ) - Complex.I * (t : ℂ)) / ((a : ℂ) - Complex.I * (t : ℂ)) := by
  rw [← weightedLogCutoff_integral (w := (a : ℂ) - Complex.I * (t : ℂ)) (by simpa using ha)]
  unfold fourierTransform
  apply integral_congr_ae
  filter_upwards [] with u
  dsimp [weightedLogCutoff]
  rw [mul_comm _ (logCutoff u : ℂ), mul_assoc, ← Complex.exp_add]
  rw [mul_comm (logCutoff u : ℂ)]
  congr 2
  ring

theorem cutoffDensity_continuous : Continuous cutoffDensity := by
  have he : cutoffDensity = fun u => logCutoffBump u / (∫ v in (1 / 2 : ℝ)..1, logCutoffBump v) :=
    funext cutoffDensity_eq_bump
  rw [he]
  exact logCutoffBump_continuous.div_const _

theorem cutoffTransform_continuous : Continuous cutoffTransform := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (a₀ := (1 / 2 : ℝ)) (b₀ := 1) ?hc
  · -- the joint continuity of `(z, u) ↦ ρ₀(u) e^{u z}`
    exact ((Complex.continuous_ofReal.comp cutoffDensity_continuous).comp continuous_snd).mul
      (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).cexp)

private theorem fourierTransform_wL_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fourierTransform (weightedLogCutoff (a : ℂ))) := by
  have he : fourierTransform (weightedLogCutoff (a : ℂ)) = fun t : ℝ =>
      cutoffTransform ((a : ℂ) - Complex.I * (t : ℂ)) / ((a : ℂ) - Complex.I * (t : ℂ)) := by
    funext t
    exact weightedLogCutoff_fourierTransform ha t
  rw [he]
  refine Continuous.div ?_ ?_ ?_
  · exact cutoffTransform_continuous.comp (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_id)))
  · exact continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_id))
  · intro t
    have hw : (a : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      intro hz
      have hr := congrArg Complex.re hz
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Complex.zero_re] at hr
      exact ha.ne' (by linarith)
    exact hw

private theorem weightedLogCutoff_fourierTransform_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖fourierTransform (weightedLogCutoff (a : ℂ)) t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, hbound⟩ := cutoffTransform_decay 2
  have hC : 0 ≤ C := by
    have hb2 := hbound (2 : ℂ)
    have hpos : 0 < Real.exp (max (2 / 2) 2) * ((1 + ‖(2 : ℂ)‖) ^ 2)⁻¹ := by
      positivity
    have hmul : 0 ≤ C * (Real.exp (max (2 / 2) 2) * ((1 + ‖(2 : ℂ)‖) ^ 2)⁻¹) := by
      calc
        0 ≤ ‖cutoffTransform (2 : ℂ)‖ := norm_nonneg _
        _ ≤ C * Real.exp (max (2 / 2) 2) * ((1 + ‖(2 : ℂ)‖) ^ 2)⁻¹ := by
          simpa [zpow_neg, zpow_ofNat] using hb2
        _ = C * (Real.exp (max (2 / 2) 2) * ((1 + ‖(2 : ℂ)‖) ^ 2)⁻¹) := by ring
    exact nonneg_of_mul_nonneg_left (by simpa [mul_assoc] using hmul) hpos
  refine ⟨C * Real.exp a / a + 1, by positivity, fun t => ?_⟩
  let w : ℂ := (a : ℂ) - Complex.I * (t : ℂ)
  have hre : w.re = a := by simp [w]
  have him : w.im = -t := by simp [w]
  have haN : a ≤ ‖w‖ := by simpa [hre, abs_of_pos ha] using Complex.abs_re_le_norm w
  have htN : |t| ≤ ‖w‖ := by simpa [him] using Complex.abs_im_le_norm w
  have hsq : 1 + t ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    have ht2 : t ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_abs t, norm_nonneg w, abs_nonneg t]
    nlinarith [norm_nonneg w]
  rw [weightedLogCutoff_fourierTransform ha, norm_div]
  change ‖cutoffTransform w‖ / ‖w‖ ≤ _
  have hb : ‖cutoffTransform w‖ ≤ C * Real.exp a / (1 + ‖w‖) ^ 2 := by
    have hb0 : ‖cutoffTransform w‖ ≤ C * Real.exp a * ((1 + ‖w‖) ^ 2)⁻¹ := by
      have hmax : max (w.re / 2) w.re = a := by rw [hre]; exact max_eq_right (by linarith)
      calc
        ‖cutoffTransform w‖ ≤ C * Real.exp (max (w.re / 2) w.re) * (1 + ‖w‖) ^ (-(2 : ℤ)) :=
          hbound w
        _ = C * Real.exp a * (1 + ‖w‖) ^ (-(2 : ℤ)) := by rw [hmax]
        _ = C * Real.exp a * ((1 + ‖w‖) ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    simpa [div_eq_mul_inv] using hb0
  calc
    _ ≤ (C * Real.exp a / (1 + ‖w‖) ^ 2) / a :=
      div_le_div₀ (div_nonneg (mul_nonneg hC (Real.exp_pos _).le) (sq_nonneg _)) hb ha haN
    _ ≤ (C * Real.exp a / (1 + t ^ 2)) / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = (C * Real.exp a / a) * (1 + t ^ 2)⁻¹ := by ring
    _ ≤ (C * Real.exp a / a + 1) * (1 + t ^ 2)⁻¹ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem weightedLogCutoff_fourierTransform_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fourierTransform (weightedLogCutoff (a : ℂ))) := by
  obtain ⟨C, _, hC⟩ := weightedLogCutoff_fourierTransform_bound ha
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (fourierTransform_wL_continuous ha).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-! ## Fourier inversion of the logarithmic cutoff -/

private theorem logCutoff_inversion {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (logCutoff x : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      cutoffTransform ((a : ℂ) + Complex.I * (t : ℂ)) / ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (x : ℂ)) := by
  have hi := fourier_inversion (weightedLogCutoff (a : ℂ))
    (weightedLogCutoff_continuous _) (weightedLogCutoff_integrable (by simpa using ha))
    (weightedLogCutoff_fourierTransform_integrable ha) x
  calc
    (logCutoff x : ℂ) = Complex.exp (-(a : ℂ) * (x : ℂ)) * weightedLogCutoff (a : ℂ) x := by
      rw [weightedLogCutoff, ← mul_assoc, ← Complex.exp_add]
      simp
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-(a : ℂ) * (x : ℂ)) *
        (fourierTransform (weightedLogCutoff (a : ℂ)) t *
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by
      rw [hi, integral_const_mul]
      ring
    _ = _ := by
      congr 1
      rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [weightedLogCutoff_fourierTransform ha]
      simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring

private theorem logCutoff_scaled_inversion {X : ℝ} (hX : 1 < X) {a : ℝ} (ha : 0 < a)
    (u : ℝ) :
    (logCutoff (u / Real.log X) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      cutoffKernel X ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ)) := by
  let L : ℝ := Real.log X
  have hL : 0 < L := Real.log_pos hX
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  let H : ℝ → ℂ := fun t =>
    cutoffTransform (((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) /
      (((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-(((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) * ((u / L : ℝ) : ℂ))
  have hi : (logCutoff (u / L) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, H t :=
    logCutoff_inversion (mul_pos ha hL) _
  have he (t : ℝ) : cutoffKernel X ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ)) = (L : ℂ) * H (L * t) := by
    have hw : (a : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
      intro hz
      have hr := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Complex.zero_re] at hr
      exact ha.ne' (by linarith)
    have hz : ((a * L : ℝ) : ℂ) + Complex.I * ((L * t : ℝ) : ℂ) =
        ((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ) := by
      push_cast
      ring
    have hu : (-(((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ))) * ((u / L : ℝ) : ℂ) =
        -((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ) := by
      push_cast
      field_simp
    dsimp [H, cutoffKernel]
    rw [hz, hu]
    change _ = (L : ℂ) * (cutoffTransform (((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ)) /
      (((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ)) * _)
    field_simp
    rfl
  rw [show u / Real.log X = u / L from rfl, hi]
  congr 1
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hL), Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- Cutoff inversion: for `X > 1`, real `a > 0` and a natural number `n ≥ 1`,
`ψ_log(log n / log X) = (1 / (2π)) ∫_ℝ 𝒦_X(a + i t) n^{-a - i t} dt`,
where the power `n^{-a-it}` is the complex power of `(n : ℂ)`. -/
theorem logCutoff_eq_integral_cutoffKernel {X a : ℝ} (hX : 1 < X) (ha : 0 < a) {n : ℕ}
    (hn : 1 ≤ n) :
    ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
          (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have h0 := logCutoff_scaled_inversion hX ha (u := Real.log n)
  calc
    ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, cutoffKernel X ((a : ℂ) + Complex.I * (t : ℂ)) *
          Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * ((Real.log n : ℝ) : ℂ)) := h0
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
          (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← one_div (2 * (Real.pi : ℂ))]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      congr 1
      · congr 1
        ring
      · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_zero_of_lt hn))]
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hnR.le]
        congr 1
        ring

end AnalyticRankExpDecay

end
