/-
Copyright (c) 2026 The Tau Ceti contributors; Bastiaan J Braams (`IntegralComplexRate`).
Released under Apache 2.0 license.
-/
/- This file is adapted from TauCetiProject/TauCeti
(`TauCeti/Analysis/SpecialFunctions/Gamma/Fourier.lean` and
`TauCeti/Analysis/SpecialFunctions/Gamma/IntegralComplexRate.lean`, commit f98bd9c3,
Apache License 2.0). -/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Fourier inversion of inverse powers `(a + 2πiω)^{-s}`

For `1 < Re s` and `0 < Re a`, the one-sided Gamma kernel `t ↦ 1_{t > 0} t^{s-1} e^{-at}` has
Fourier transform `Γ(s) (a + 2πiω)^{-s}`, which is integrable in `ω`; Fourier inversion gives
`∫ 𝐞(ωα) (a + 2πiω)^{-s} dω = 1_{α > 0} α^{s-1} e^{-aα} / Γ(s)`.

## Main results

* `fourier_indicator_Ioi_cpow_mul_exp_neg_mul`: the Fourier transform of the one-sided kernel.
* `integrable_add_two_pi_I_mul_cpow_neg`: `ω ↦ (a + 2πiω)^{-s}` is integrable for `1 < Re s`.
* `fourierInv_add_two_pi_I_mul_cpow_neg`: Laplace's inversion integral for `1/Γ`.
-/

@[expose] public section

open Complex MeasureTheory Real Set

open scoped FourierTransform

namespace AnalyticRankExpDecay.Fourier

/-- For `Re s > 1` and any `a : ℂ`, the one-sided Gamma kernel
`t ↦ 1_{(0, ∞)}(t) t^{s-1} e^{-at}` is continuous on `ℝ`. -/
theorem continuous_indicator_Ioi_cpow_mul_exp_neg_mul {s a : ℂ} (hs : 1 < s.re) :
    Continuous
      ((Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))) := by
  have hsub : 0 < (s - 1).re := by rw [sub_re, one_re]; linarith
  have hsub_ne : s - 1 ≠ 0 := fun h ↦ by rw [h] at hsub; simp at hsub
  have heq : ((Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))) =
      fun t : ℝ ↦ ((max t 0 : ℝ) : ℂ) ^ (s - 1) * cexp (-(a * t)) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [indicator_of_mem ht, max_eq_left (mem_Ioi.mp ht).le]
    · simp [indicator_of_notMem ht, max_eq_right (not_lt.mp ht), zero_cpow hsub_ne]
  rw [heq]
  exact ((continuous_ofReal_cpow_const hsub).comp (continuous_id.max continuous_const)).mul
    (by fun_prop)

private theorem add_two_pi_I_mul_ne_zero {a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    a + 2 * Real.pi * Complex.I * ω ≠ 0 :=
  fun h0 ↦ ha (by simpa using congrArg Complex.re h0)

/-- The Fourier transform of the one-sided Gamma kernel `1_{(0, ∞)}(t) * t ^ (s - 1) * exp (-a t)`
at `ω : ℝ` is `Γ(s) * (a + 2πiω) ^ (-s)` for `0 < s.re` and `0 < a.re`. -/
theorem fourier_indicator_Ioi_cpow_mul_exp_neg_mul {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re)
    (ω : ℝ) :
    FourierTransform.fourier
        ((Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))) ω =
      Complex.Gamma s * (a + 2 * Real.pi * Complex.I * ω) ^ (-s) := by
  rw [Real.fourier_eq]
  have hre : 0 < (a + 2 * Real.pi * Complex.I * ω).re := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using ha
  have hrewrite :
      (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t ω) •
          (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * cexp (-(a * u))) t) =
        (Ioi (0 : ℝ)).indicator
          (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-((a + 2 * Real.pi * Complex.I * ω) * t))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply,
        RCLike.inner_apply', conj_trivial, smul_eq_mul]
      rw [← mul_left_comm ((t : ℂ) ^ (s - 1)) (cexp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem ht]
  rw [hrewrite, integral_indicator measurableSet_Ioi]
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs hre

private theorem norm_add_two_pi_I_mul_eq {a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    ‖a + 2 * Real.pi * Complex.I * ω‖ =
      |a.re| * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have ha_pos : 0 < |a.re| := abs_pos.mpr ha
  have hre : (a + 2 * Real.pi * Complex.I * ω).re = a.re := by simp
  have him : (a + 2 * Real.pi * Complex.I * ω).im = a.im + 2 * Real.pi * ω := by simp
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hpow : ((1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      1 + ((2 * Real.pi / |a.re|) * ω + a.im / |a.re|) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.norm_eq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, hpow, ← sq, ← sq_abs a.re]
  field_simp [ha_pos.ne']
  ring

private theorem norm_add_two_pi_I_mul_cpow_neg_le {s a : ℂ} (ha : a.re ≠ 0) (ω : ℝ) :
    ‖(a + 2 * Real.pi * Complex.I * ω) ^ (-s)‖ ≤
      |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
  have ha_pos : 0 < |a.re| := abs_pos.mpr ha
  let z : ℂ := a + 2 * Real.pi * Complex.I * ω
  have hnorm_cpow : ‖z ^ (-s)‖ = ‖z‖ ^ (-s.re) * Real.exp (z.arg * s.im) := by
    rw [Complex.norm_cpow_of_ne_zero (add_two_pi_I_mul_ne_zero ha ω), div_eq_mul_inv,
      ← Real.exp_neg, Complex.neg_re, Complex.neg_im, mul_neg, neg_neg]
  have harg : z.arg * s.im ≤ |s.im| * Real.pi := by
    calc z.arg * s.im ≤ |z.arg * s.im| := le_abs_self _
      _ = |z.arg| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
      _ = |s.im| * Real.pi := mul_comm _ _
  have hnorm_rpow : ‖z‖ ^ (-s.re) =
      |a.re| ^ (-s.re) * (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
    rw [norm_add_two_pi_I_mul_eq ha ω, Real.mul_rpow ha_pos.le (by positivity),
      ← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]
  calc ‖z ^ (-s)‖
      = ‖z‖ ^ (-s.re) * Real.exp (z.arg * s.im) := hnorm_cpow
    _ ≤ ‖z‖ ^ (-s.re) * Real.exp (|s.im| * Real.pi) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = |a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi) *
          (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2) := by
        rw [hnorm_rpow]; ring

/-- For `1 < s.re` and `a.re ≠ 0`, the function `ω ↦ (a + 2πiω) ^ (-s)` is integrable on `ℝ`. -/
theorem integrable_add_two_pi_I_mul_cpow_neg {s a : ℂ} (hs : 1 < s.re) (ha : a.re ≠ 0) :
    Integrable (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) volume := by
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) volume :=
    ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).measurable.pow_const
      (-s)).aestronglyMeasurable
  have hdom_base : Integrable (fun u : ℝ ↦ (1 + ‖u‖ ^ 2) ^ (-s.re / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hs)
  have hscale : (2 * Real.pi / |a.re| : ℝ) ≠ 0 :=
    div_ne_zero (by positivity) (abs_ne_zero.mpr ha)
  have hdom : Integrable (fun ω : ℝ ↦
      (|a.re| ^ (-s.re) * Real.exp (|s.im| * Real.pi)) *
        (1 + ‖(2 * Real.pi / |a.re|) * ω + a.im / |a.re|‖ ^ 2) ^ (-s.re / 2)) volume :=
    (hdom_base.comp_add_right (a.im / |a.re|)).comp_mul_left' hscale |>.const_mul _
  exact hdom.mono' hmeas (Filter.Eventually.of_forall (norm_add_two_pi_I_mul_cpow_neg_le ha))

/-- **Laplace's `1 / Γ` Fourier inversion integral**: for `1 < s.re` and `0 < a.re`, the inverse
Fourier transform of `ω ↦ (a + 2πiω) ^ (-s)` recovers the one-sided Gamma density
`1_{(0, ∞)}(α) * α ^ (s - 1) * exp (-(a * α)) / Γ(s)` at every `α : ℝ`. -/
theorem fourierInv_add_two_pi_I_mul_cpow_neg {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) (α : ℝ) :
    FourierTransformInv.fourierInv (fun ω : ℝ ↦ (a + 2 * Real.pi * Complex.I * ω) ^ (-s)) α =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t)) / Complex.Gamma s) α := by
  let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * cexp (-(a * t))
  have hs0 : 0 < s.re := by linarith
  have hγ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hf_int : Integrable f volume :=
    (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hs0 ha).integrable_indicator measurableSet_Ioi
  have hf_fourier : FourierTransform.fourier f =
      fun ω : ℝ ↦ Complex.Gamma s * (a + 2 * Real.pi * Complex.I * ω) ^ (-s) :=
    funext (fourier_indicator_Ioi_cpow_mul_exp_neg_mul hs0 ha)
  have hf_fourier_int : Integrable (FourierTransform.fourier f) volume := by
    rw [hf_fourier]
    exact (integrable_add_two_pi_I_mul_cpow_neg hs ha.ne').const_mul _
  have hf_cont : Continuous f := continuous_indicator_Ioi_cpow_mul_exp_neg_mul hs
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hf_fourier_int) α
  rw [hf_fourier, Real.fourierInv_eq] at hinv
  rw [Real.fourierInv_eq]
  simp_rw [← mul_smul_comm] at hinv
  rw [integral_const_mul] at hinv
  have hres : ∫ ω : ℝ, Real.fourierChar (inner ℝ ω α) •
        (a + 2 * Real.pi * Complex.I * ω) ^ (-s) = f α / Complex.Gamma s :=
    eq_div_of_mul_eq hγ (by rw [mul_comm]; exact hinv)
  rw [hres]
  by_cases hα : α ∈ Ioi (0 : ℝ)
  · simp [f, indicator_of_mem hα]
  · simp [f, indicator_of_notMem hα]


end AnalyticRankExpDecay.Fourier

end
