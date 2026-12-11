module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.DerivativeKernel.FourierErrorL1
import AnalyticRankExpDecay.DerivativeKernel.FourierErrorWeighted
import AnalyticRankExpDecay.DerivativeKernel.GammaDetectorContinuity
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.Lemma

/-!
# The exact coefficient identity for the polynomial profile

The polynomial profile `W^P` is the gamma-convolved detector evaluated at the logarithmic
variable. Writing the gamma detector as its main term `G_f(D,j) e^{-t}` plus the renormalized
error, and recovering the error from its Fourier transform by Fourier inversion, gives an exact
identity for the profile in terms of the literal complex powers `n^{-δ}` and
`n^{-δ/2 + i δ u}`. The continuity and integrability facts needed for the inversion are in
`GammaDetectorContinuity`.

## Main results

* `polynomialProfile_eq_gammaNormalizer_add_integral`: the exact coefficient identity for the
  polynomial profile.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.6 (Fourier inversion and the exact
  coefficient identity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped ENNReal Topology

open MeasureTheory Filter Set Real

/-! ### The exact polynomial profile equals the gamma detector -/

/-- The coefficient identity at the algebraic level: `W^P_{v,j}(c, n) = F_Γ(δ log n)`, where the
polynomial parameter satisfies `d = δc - j` and `γ = c_- / c` by definition. -/
private lemma polynomialProfile_eq_gammaDetector {ρ D κ c cmin v n : ℝ} {j : ℕ}
    (hκ : 0 < κ) (hc : 0 < c) (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n)
    (hδ : modelShift D j ≠ 0) :
    polynomialProfile ρ D κ c cmin v n j = gammaDetector
      (preGammaDetector ρ j (modelShift D j * c - j) (cmin / c) v) κ (modelShift D j)
      (modelShift D j * Real.log n) := by
  rw [polynomialProfile, ite_eq_left ⟨hκ, hc, hcmin, hv, hn⟩, gammaDetector]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hlog : Real.log (Real.exp c * x / n) = c + Real.log x - Real.log n := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) hx).ne' hn.ne',
      Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hx), Real.log_exp]
  have hA : (j : ℝ) + (modelShift D j * c - j) = modelShift D j * c := by ring
  have hAne : (j : ℝ) + (modelShift D j * c - j) ≠ 0 := by
    rw [hA]
    exact mul_ne_zero hδ (ne_of_gt hc)
  have hs : 1 - (modelShift D j * Real.log n - modelShift D j * Real.log x) /
      ((j : ℝ) + (modelShift D j * c - j)) = (c + Real.log x - Real.log n) / c := by
    rw [hA]
    field_simp [ne_of_gt hc, hδ]
    ring
  unfold preGammaDetector detectorPolynomial
  dsimp only
  rw [hlog]
  congr 1
  · congr 1
    rw [hs]
    field_simp [ne_of_gt hc, ne_of_gt hcmin, ne_of_gt hv, hδ]
  · congr 1
    · push_cast
      ring
    · have hs' := congrArg (fun r : ℝ => (r : ℂ)) hs
      push_cast at hs'
      simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one] using hs'.symm

/-! ### Recovering the gamma detector from the renormalized error -/

/-- Undo the left cutoff and exponential renormalization on the right half-line: for `t ≥ -1`,
`F t = G e^{-t} + e^{-t/2} h_err(t)`. -/
private lemma detectorError_recover {F : ℝ → ℂ} {G t : ℝ} (ht : -1 ≤ t) :
    F t = (G : ℂ) * Complex.exp (-(t : ℂ)) + Complex.exp (-(t : ℂ) / 2) * detectorError F G t := by
  have hn : (negativeCutoff t : ℂ) = 1 := by
    rw [Complex.ofReal_eq_one, DerivativeKernel.negativeCutoff_one ht]
  have he : Complex.exp (-(t : ℂ) / 2) * (Real.exp (t / 2) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    push_cast
    ring
  have hneg : (Real.exp (-t) : ℂ) = Complex.exp (-(t : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [detectorError, hn, one_mul, ← mul_assoc, he, one_mul, hneg]
  ring

/-- The exponential factor after the logarithmic substitution is the usual complex power:
`exp(-(δ log n)/2 + i u δ log n) = n^{-δ/2 + iδu}`. -/
private lemma exp_log_frequency_eq_cpow {n : ℝ} (hn : 0 < n) (δ u : ℝ) :
    Complex.exp (-((δ * Real.log n : ℝ) : ℂ) / 2 + Complex.I * (u : ℂ) *
        ((δ * Real.log n : ℝ) : ℂ)) =
      (n : ℂ) ^ (-(δ : ℂ) / 2 + Complex.I * (δ : ℂ) * (u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_log hn.le]
  congr 1
  push_cast
  ring

/-- The decaying factor `G e^{-t}` with `t = δ log n` is the complex power `G n^{-δ}`. -/
private lemma exp_neg_mul_log_eq_cpow {n : ℝ} (hn : 0 < n) (δ : ℝ) :
    Complex.exp (-((δ * Real.log n : ℝ) : ℂ)) = (n : ℂ) ^ (-(δ : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_log hn.le]
  congr 1
  push_cast
  ring

/-- Pointwise Fourier inversion for our convention, at a point of continuity of `h`. -/
private lemma fourierTransform_inversion {h : ℝ → ℂ} {x : ℝ}
    (hc : ContinuousAt h x) (hh : Integrable h) (hhat : Integrable (fourierTransform h)) :
    h x = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, fourierTransform h t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  -- Mathlib's Fourier transform of `h` is integrable, because it is `fourierTransform h` up to a
  -- dilation of the argument.
  have hfF : Integrable (FourierTransform.fourier h) := by
    have h1 : Integrable (fun s : ℝ => fourierTransform h (2 * Real.pi * s)) := by
      rw [MeasureTheory.integrable_comp_mul_left_iff (fun s : ℝ => fourierTransform h s)
        (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact hhat
    simpa [fourierTransform_mul_two_pi] using h1
  have hinv : FourierTransformInv.fourierInv (FourierTransform.fourier h) x = h x := by
    exact hh.fourierInv_fourier_eq hfF hc
  calc
    h x = FourierTransformInv.fourierInv (FourierTransform.fourier h) x := hinv.symm
    _ = ∫ s : ℝ,
          Complex.exp (↑(2 * Real.pi * (s * x)) * Complex.I) •
            (FourierTransform.fourier h s) := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards with s
      rw [Circle.smul_def, fourierChar_inner_mul]
    _ = ∫ s : ℝ, fourierTransform h (2 * Real.pi * s) *
          Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) * (x : ℂ)) := by
      apply integral_congr_ae
      filter_upwards with s
      rw [← fourierTransform_mul_two_pi]
      simp only [smul_eq_mul, mul_comm]
      congr 1
      congr 1
      norm_num [Complex.ofReal_mul]
      ring
    _ = ((2 * Real.pi : ℝ)⁻¹ : Real) • ∫ t : ℝ,
          fourierTransform h t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      rw [MeasureTheory.Measure.integral_comp_mul_left (fun t : ℝ =>
        fourierTransform h t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (2 * Real.pi)]
      rw [abs_of_nonneg]
      positivity
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
          fourierTransform h t * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      rw [two_pi_inv_smul]

/-! ### The two-term expansion of the gamma detector -/

/-- The gamma detector has the two-term expansion at `t ≥ -1`:
`F_Γ(t) = G e^{-t} + e^{-t/2} h_err(t)` with `h_err` inverted through its Fourier transform, for `D`
above a joint threshold. -/
private lemma gammaDetector_two_term (f : HolomorphicNewform) (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ orderFraction) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af → ∀ t : ℝ, -1 ≤ t →
        gammaDetector
          (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
          (halfWeight f) (modelShift D j) t =
          ((gammaNormalizer f D j : ℝ) : ℂ) * Complex.exp (-(t : ℂ)) +
            (2 * (Real.pi : ℂ))⁻¹ *
              ∫ u : ℝ,
                fourierTransform
                    (detectorError
                      (gammaDetector
                        (preGammaDetector ρ j (conductorDisplacement f D j y)
                          (cutoffScaleRatio f D a₀ y) v)
                        (halfWeight f) (modelShift D j))
                      (gammaNormalizer f D j)) u *
                  Complex.exp (-(t : ℂ) / 2 + Complex.I * (u : ℂ) * (t : ℂ)) := by
  classical
  obtain ⟨D1, hL1⟩ :=
      exists_integral_norm_iteratedDeriv_detectorError_le f ae a₀ a₁ af hae h0 h01 h1
  obtain ⟨D2, hwf⟩ :=
      exists_integral_norm_iteratedDeriv_fourier_detectorError_le f ae a₀ a₁ af hae h0 h01 h1
  obtain ⟨D3, hcont⟩ := gammaDetector_continuousAt f ae a₀ a₁ af hae h0 ρ
  refine ⟨max D1 (max D2 D3), ?_⟩
  intro D hD j hj hjL v hv hv' y hy hyf t ht
  have hD1le : D1 ≤ D := by
    exact le_trans (le_max_left D1 (max D2 D3)) hD
  have hD2le : D2 ≤ D := by
    exact le_trans (le_trans (le_max_left D2 D3) (le_max_right D1 (max D2 D3))) hD
  have hD3le : D3 ≤ D := by
    exact le_trans (le_trans (le_max_right D2 D3) (le_max_right D1 (max D2 D3))) hD
  -- the normalized error at the fixed parameters
  let hErr : ℝ → ℂ := fun s => detectorError
      (gammaDetector (preGammaDetector ρ j (conductorDisplacement f D j y)
          (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j)) (gammaNormalizer f D j) s
  -- (1) integrability of hErr: from the L1-bound and measurability
  have hL1' := hL1 ρ hρ hρ' 0 0 (by norm_num : 0 ≤ 32) (by norm_num : 0 ≤ 67)
  obtain ⟨C1, hC1pos, hC1⟩ := hL1'
  have hL1int : Integrable (fun s : ℝ => ‖hErr s‖) := by
    simpa [hErr, iteratedDeriv_zero] using (hC1 D j v y hD1le hj hjL hv hv' ⟨hy, hyf⟩).1
  have hFΓ : AEStronglyMeasurable (fun t : ℝ =>
      gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j) t) := by
    let F : ℝ × ℝ → ℂ := fun p => (Set.Ioi (0 : ℝ)).indicator
        (fun xz : ℝ => preGammaDetector ρ j (conductorDisplacement f D j y)
            (cutoffScaleRatio f D a₀ y) v
          (p.1 - modelShift D j * Real.log xz)) p.2
    have heq' : (fun t : ℝ => gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j) t) =
        (fun t : ℝ => ∫ x : ℝ, F (t, x) ∂(gammaMeasure (halfWeight f))) := by
      funext t
      dsimp [F]
      unfold gammaDetector
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [heq']
    have harg : Measurable (fun p : ℝ × ℝ => (p.1 - modelShift D j * Real.log p.2 : ℝ)) := by
      exact measurable_fst.sub (measurable_const.mul (measurable_snd.log))
    have hcut : Measurable detectorCutoff := by
      unfold detectorCutoff
      exact (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.measurable
    have hcutm : Measurable (fun r : ℝ =>
        ((detectorCutoff (2 * (1 - r / ((j : ℝ) + conductorDisplacement f D j y)) /
            (v * cutoffScaleRatio f D a₀ y) - 1) : ℝ) : ℂ)) := by
      refine (Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.measurable.comp ?_
      refine hcut.comp ?_
      have hlin : Continuous (fun r : ℝ =>
          (1 - r / ((j : ℝ) + conductorDisplacement f D j y) : ℝ)) :=
        continuous_const.sub (continuous_id.div_const ((j : ℝ) + conductorDisplacement f D j y))
      exact (((continuous_const.mul hlin).div_const (v * cutoffScaleRatio f D a₀ y)).sub
          continuous_const).measurable
    have hpolym : Measurable (fun r : ℝ => parameterDetectorPolynomial ρ j
        ((conductorDisplacement f D j y : ℝ) : ℂ)
        (((1 - r / ((j : ℝ) + conductorDisplacement f D j y) : ℝ)) : ℂ)) := by
      refine (continuous_parameterPolynomial ρ j
          ((conductorDisplacement f D j y) : ℂ)).measurable.comp ?_
      exact ((Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
        (continuous_const.sub (continuous_id.div_const
            ((j : ℝ) + conductorDisplacement f D j y)))).measurable
    have hpre : Measurable (fun r : ℝ => preGammaDetector ρ j (conductorDisplacement f D j y)
        (cutoffScaleRatio f D a₀ y) v r) := by
      unfold preGammaDetector
      exact hcutm.mul hpolym
    have hval : Measurable (fun p : ℝ × ℝ => preGammaDetector ρ j (conductorDisplacement f D j y)
        (cutoffScaleRatio f D a₀ y) v (p.1 - modelShift D j * Real.log p.2)) :=
      hpre.comp harg
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := by
      simpa using (measurableSet_lt measurable_const measurable_snd : MeasurableSet
          {p : ℝ × ℝ | (0 : ℝ) < Prod.snd p})
    have hjoint : AEStronglyMeasurable (Function.uncurry (fun t : ℝ => fun x : ℝ => F (t, x)))
        (MeasureTheory.volume.prod (gammaMeasure (halfWeight f))) := by
      -- F (t, x) = if 0 < x then preGammaDetector ... else 0
      have hFm : Measurable (Function.uncurry (fun t : ℝ => fun x : ℝ => F (t, x))) := by
        dsimp [F]
        refine Measurable.ite hset ?_ (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℂ))
        simpa using hval
      exact hFm.aestronglyMeasurable
    have hSFin : MeasureTheory.SFinite (gammaMeasure (halfWeight f)) := by
      have hκ : 0 < halfWeight f := by
        have : 1 ≤ halfWeight f := one_le_halfWeight f
        linarith
      rw [gammaMeasure_eq_withDensity]
      infer_instance
    have sfin : MeasureTheory.SFinite (gammaMeasure (halfWeight f)) := hSFin
    have hres := hjoint.integral_prod_right' (μ := MeasureTheory.volume)
      (ν := gammaMeasure (halfWeight f))
    simpa using hres
  have hErrAes : AEStronglyMeasurable hErr := by
    have hc₁ : Continuous (fun s : ℝ => (negativeCutoff s : ℂ)) := by
      refine (Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp ?_
      exact (((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).comp
          (contDiff_id.add contDiff_const)).continuous)
    have hc₂ : Continuous (fun s : ℝ => (Real.exp (s / 2) : ℂ)) :=
      (Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
        ((Real.continuous_exp : Continuous Real.exp).comp (continuous_id.div_const 2))
    have hc₃ : Continuous (fun s : ℝ => (((gammaNormalizer f D j) : ℂ) *
        (Real.exp (-s) : ℂ) : ℂ)) :=
      continuous_const.mul ((Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
        (Real.continuous_exp.comp continuous_id.neg))
    dsimp [hErr]
    refine ((hc₁.aestronglyMeasurable.mul hc₂.aestronglyMeasurable).mul ?_)
    exact hFΓ.sub hc₃.aestronglyMeasurable
  have hErrInt : Integrable hErr := by
    refine hL1int.mono' hErrAes ?_
    filter_upwards [] with s
    exact le_rfl
  -- (2) integrability of the Fourier transform
  have hwf' := hwf ρ hρ hρ' 0 (by norm_num : 0 ≤ 32)
  obtain ⟨C2, hC2pos, hC2⟩ := hwf'
  have hwt : Integrable (fun u : ℝ => ‖fourierTransform hErr u‖ * (1 + |u|) ^ 64) := by
    simpa [hErr, iteratedDeriv_zero] using (hC2 D j v y hD2le hj hjL hv hv' ⟨hy, hyf⟩).1
  have htrInt : Integrable (fourierTransform hErr) := by
    refine hwt.mono' (continuous_fourierTransform _).aestronglyMeasurable ?_
    filter_upwards [] with u
    have h₁ : (1 : ℝ) ≤ (1 + |u|) ^ 64 := by
      have h₁₀ : (1 : ℝ) ≤ 1 + |u| := by nlinarith [abs_nonneg u]
      have hp : (1 + |u|) ^ (0 : ℕ) ≤ (1 + |u|) ^ 64 :=
        pow_le_pow_right₀ h₁₀ (by norm_num : (0 : ℕ) ≤ 64)
      simpa using hp
    exact le_mul_of_one_le_right (norm_nonneg _) h₁
  -- (3) continuity of hErr at t
  have hFcat : ContinuousAt
      (fun s : ℝ => gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j) s) t :=
    hcont D hD3le j hj hjL v hv hv' y hy hyf t
  have hErrCat : ContinuousAt hErr t := by
    have hc₁ : ContinuousAt (fun s : ℝ => (negativeCutoff s : ℂ)) t := by
      have hc : Continuous (fun s : ℝ => (negativeCutoff s : ℂ)) := by
        refine (Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp ?_
        exact (((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).comp
            (contDiff_id.add contDiff_const)).continuous)
      exact hc.continuousAt
    have hc₂ : ContinuousAt (fun s : ℝ => (Real.exp (s / 2) : ℂ)) t := by
      have hc : Continuous (fun s : ℝ => (Real.exp (s / 2) : ℂ)) :=
        (Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
          ((Real.continuous_exp : Continuous Real.exp).comp (continuous_id.div_const 2))
      exact hc.continuousAt
    have hc₃ : ContinuousAt (fun s : ℝ =>
        (((gammaNormalizer f D j) : ℂ) * (Real.exp (-s) : ℂ) : ℂ)) t := by
      have hc : Continuous (fun s : ℝ =>
          (((gammaNormalizer f D j) : ℂ) * (Real.exp (-s) : ℂ) : ℂ)) :=
        continuous_const.mul ((Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
          (Real.continuous_exp.comp continuous_id.neg))
      exact hc.continuousAt
    dsimp [hErr]
    refine ((hc₁.mul hc₂).mul ?_)
    exact hFcat.sub hc₃
  -- (4) the two-term formula
  have hrec := detectorError_recover (F := gammaDetector
      (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
      (halfWeight f) (modelShift D j)) (G := gammaNormalizer f D j) ht
  have h₂ : gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j) t =
      ((gammaNormalizer f D j : ℝ) : ℂ) * Complex.exp (-(t : ℂ)) +
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ u : ℝ, fourierTransform hErr u *
              Complex.exp (-(t : ℂ) / 2 + Complex.I * (u : ℂ) * (t : ℂ)) := by
    have hinv := fourierTransform_inversion (h := hErr) (x := t) hErrCat hErrInt htrInt
    have hsub : Complex.exp (-(t : ℂ) / 2) * hErr t =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ u : ℝ, fourierTransform hErr u *
              Complex.exp (-(t : ℂ) / 2 + Complex.I * (u : ℂ) * (t : ℂ)) := by
      let S : ℂ := ∫ u : ℝ, fourierTransform hErr u * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))
      have hinv' : hErr t = (2 * (Real.pi : ℂ))⁻¹ * S := by
        simpa [S] using hinv
      rw [hinv']
      -- exp(-t/2)·((2π)⁻¹·S) = (2π)⁻¹·(exp(-t/2)·S)
      have hswap : Complex.exp (-(t : ℂ) / 2) * ((2 * (Real.pi : ℂ))⁻¹ * S) =
          (2 * (Real.pi : ℂ))⁻¹ * (Complex.exp (-(t : ℂ) / 2) * S) := by
        ring
      rw [hswap]
      -- push exp(-t/2) and (2π)⁻¹ into the integrals
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      -- both sides are ∫ over pointwise-equal integrands
      apply integral_congr_ae
      filter_upwards [] with u
      rw [show Complex.exp (-(t : ℂ) / 2) *
          (fourierTransform hErr u * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))) =
              (Complex.exp (-(t : ℂ) / 2) * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ))) *
                  fourierTransform hErr u by ring]
      rw [show Complex.exp (-(t : ℂ) / 2) * Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) =
              Complex.exp (-(t : ℂ) / 2 + Complex.I * (u : ℂ) * (t : ℂ)) by
        rw [← Complex.exp_add]]
      ring
    -- F t = G e^{-t} + exp(-t/2)·hErr t  and reduce the second term
    rw [hrec, hsub]
  exact h₂

/-! ### The exact coefficient identity -/

/-- The exact coefficient identity for the polynomial profile, with the literal complex powers. -/
theorem polynomialProfile_eq_gammaNormalizer_add_integral (f : HolomorphicNewform) (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae)
    (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, y ∈ Set.Icc ae af → ∀ n : ℕ, 1 ≤ n →
        polynomialProfile ρ D (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) v
            (n : ℝ) j =
          ((gammaNormalizer f D j : ℝ) : ℂ) * (n : ℂ) ^ (-((modelShift D j : ℝ) : ℂ)) +
            (2 * (Real.pi : ℂ))⁻¹ *
              ∫ u : ℝ,
                fourierTransform
                    (detectorError
                      (gammaDetector
                        (preGammaDetector ρ j (conductorDisplacement f D j y)
                          (cutoffScaleRatio f D a₀ y) v)
                        (halfWeight f) (modelShift D j))
                      (gammaNormalizer f D j)) u *
                  (n : ℂ) ^ (-((modelShift D j : ℝ) : ℂ) / 2 +
                    Complex.I * ((modelShift D j : ℝ) : ℂ) * (u : ℂ)) := by
  intro ρ hρ hρ'
  obtain ⟨D0, hb⟩ := gammaDetector_two_term f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f ρ hρ hρ'
  obtain ⟨Dc, hDcgt, hDc⟩ := exists_logConductor_pos f hae
  refine ⟨max D0 Dc, ?_⟩
  intro D hD j hj hjL v hv hv' y hy n hn
  have hD0le : D0 ≤ D := by
    exact le_trans (le_max_left D0 Dc) hD
  have hDcle : Dc ≤ D := by
    exact le_trans (le_max_right D0 Dc) hD
  have hord : (1 : ℕ) ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    omega
  have hjp : 0 < j := le_trans (by exact_mod_cast hord) hj
  have hDgt1 : (1 : ℝ) < D := by
    have : 1 < Dc := hDcgt
    nlinarith
  have hLs : 0 < logScale D := Real.log_pos hDgt1
  have hδ : 0 < modelShift D j := div_pos (by exact_mod_cast hjp) hLs
  have hδne : modelShift D j ≠ 0 := ne_of_gt hδ
  have hcy : 0 < logConductor f D y := hDc D hDcle y hy.1
  have hc₀ : 0 < logConductor f D a₀ := hDc D hDcle a₀ (by linarith : ae ≤ a₀)
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have ht : -1 ≤ modelShift D j * Real.log (n : ℝ) := by
    nlinarith [mul_nonneg hδ.le hln]
  have hn' : 0 < (n : ℝ) := by
    exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have heq : polynomialProfile ρ D (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) v
      (n : ℝ) j =
      gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
        (halfWeight f) (modelShift D j) (modelShift D j * Real.log (n : ℝ)) := by
    simpa [conductorDisplacement, cutoffScaleRatio, lowerLogScale] using
      polynomialProfile_eq_gammaDetector (κ := halfWeight f) (c := logConductor f D y)
        (cmin := lowerLogScale f D a₀) (n := (n : ℝ))
        (lt_of_lt_of_le zero_lt_one (one_le_halfWeight f)) hcy hc₀ hv hn' hδne
  rw [heq]
  rw [hb D hD0le j hj hjL v hv hv' y hy.1 hy.2 (modelShift D j * Real.log (n : ℝ)) ht]
  congr 1
  · -- G e^{-t} = G n^{-δ}
    rw [exp_neg_mul_log_eq_cpow hn']
    simp
  · -- the inverse frequency factors
    apply congrArg (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z)
    apply integral_congr_ae
    filter_upwards [] with u
    rw [exp_log_frequency_eq_cpow hn']
    rfl

end AnalyticRankExpDecay

end
