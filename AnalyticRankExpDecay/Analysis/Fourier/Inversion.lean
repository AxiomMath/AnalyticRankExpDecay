module

public import Mathlib.Analysis.Fourier.FourierTransform

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Lemma

/-!
# Fourier inversion for the transform `ĥ(t) = ∫ h(x) e^{-itx} dx`

The transform `ĥ(t) = ∫ h(x) e^{-itx} dx` of `AnalyticRankExpDecay.fourierTransform` is Mathlib's
`𝓕h(s) = ∫ h(x) e^{-2πisx} dx` at `t = 2πs`; Mathlib's inversion theorem then gives the inversion
formula with the factor `(2π)⁻¹`.

## Main results

* `fourierTransform_mul_two_pi`: `ĥ(2πs) = 𝓕h(s)`.
* `fourier_inversion`: for continuous integrable `h` with integrable `ĥ`,
  `h(x) = (2π)⁻¹ ∫ ĥ(t) e^{itx} dt`.
-/

@[expose] public section

open scoped Real

namespace AnalyticRankExpDecay

/-- The inner product on the real line is ordinary multiplication (up to commutation). -/
lemma real_inner_eq_mul (a b : Real) : inner ℝ a b = a * b := by
  simp
  ring

/-- The Fourier transform of `h` at the point `2π s` (in the convention with `2π` inside the
exponential) is Mathlib's Fourier transform `𝓕 h s`. Indeed, our `fourierTransform` uses the
convention `ĥ(t) = ∫ h(x) e^{-itx} dx`, while `FourierTransform.fourier` on `ℝ` uses
`∫ h(v) e^{-2πivs} dv`. -/
lemma fourierTransform_mul_two_pi (h : Real → Complex) (s : Real) :
    fourierTransform h (2 * Real.pi * s) = FourierTransform.fourier h s := by
  unfold fourierTransform
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul, mul_comm]
  congr 1
  congr 1
  norm_num [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- The character `e^{2πi⟨·, _⟩}` on the real line, evaluated at the inner product `⟨s, x⟩ = s·x`,
is the phase `e^{2πisx}` appearing in the inverse Fourier transform. -/
lemma fourierChar_inner_mul (s x : Real) :
    ↑(Real.fourierChar (inner ℝ s x)) = Complex.exp (↑(2 * Real.pi * (s * x)) * Complex.I) := by
  rw [Real.fourierChar_apply]
  congr 1
  rw [real_inner_eq_mul]

/-- Multiplication by the real scalar `(2π)⁻¹` coincides with multiplication by the complex
number `(2π)⁻¹`. -/
lemma two_pi_inv_smul (z : Complex) :
    ((2 * Real.pi : Real)⁻¹ : Real) • z = (2 * (Real.pi : Complex))⁻¹ * z := by
  norm_num [Complex.ofReal_mul]

/-- **Fourier inversion**: if `h` is continuous and both `h` and `ĥ` are integrable, then
`h x = (2π)⁻¹ ∫ ĥ(t) e^{itx} dt`. -/
theorem fourier_inversion (h : Real → Complex) (hc : Continuous h)
    (hi : MeasureTheory.Integrable h) (hf : MeasureTheory.Integrable (fourierTransform h))
    (x : Real) :
    h x = ((2 * (Real.pi : Complex))⁻¹) *
      ∫ t : Real, fourierTransform h t *
        Complex.exp (Complex.I * (t : Complex) * (x : Complex)) := by
  -- Mathlib's Fourier transform of `h` is integrable, because it is `fourierTransform h` up to a
  -- dilation of the argument.
  have hfF : MeasureTheory.Integrable (FourierTransform.fourier h) := by
    have h1 : MeasureTheory.Integrable (fun s : Real ↦ fourierTransform h (2 * Real.pi * s)) := by
      rw [MeasureTheory.integrable_comp_mul_left_iff (fun s : Real ↦ fourierTransform h s)
        (by positivity : (2 * Real.pi : Real) ≠ 0)]
      exact hf
    simpa [fourierTransform_mul_two_pi] using h1
  -- Fourier inversion in Mathlib's convention: `𝓕⁻ (𝓕 h) = h`.
  have hinv : FourierTransformInv.fourierInv (FourierTransform.fourier h) x = h x := by
    exact congrFun (Continuous.fourierInv_fourier_eq hc hi hfF) x
  calc
    h x = FourierTransformInv.fourierInv (FourierTransform.fourier h) x := hinv.symm
    _ = ∫ s : Real, Complex.exp (↑(2 * Real.pi * (s * x)) * Complex.I) •
          (FourierTransform.fourier h s) := by
      rw [Real.fourierInv_eq]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with s
      rw [Circle.smul_def, fourierChar_inner_mul]
    _ = ∫ s : Real, fourierTransform h (2 * Real.pi * s) *
          Complex.exp (Complex.I * ((2 * Real.pi * s : Real) : Complex) * (x : Complex)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with s
      rw [← fourierTransform_mul_two_pi]
      simp only [smul_eq_mul, mul_comm]
      congr 1
      congr 1
      norm_num [Complex.ofReal_mul]
      ring
    _ = ((2 * Real.pi : Real)⁻¹ : Real) • ∫ t : Real,
          fourierTransform h t * Complex.exp (Complex.I * (t : Complex) * (x : Complex)) := by
      rw [MeasureTheory.Measure.integral_comp_mul_left (fun t : Real ↦
        fourierTransform h t * Complex.exp (Complex.I * (t : Complex) * (x : Complex)))
        (2 * Real.pi)]
      rw [abs_of_nonneg]
      positivity
    _ = (2 * (Real.pi : Complex))⁻¹ * ∫ t : Real,
          fourierTransform h t * Complex.exp (Complex.I * (t : Complex) * (x : Complex)) := by
      rw [two_pi_inv_smul]


end AnalyticRankExpDecay

end
