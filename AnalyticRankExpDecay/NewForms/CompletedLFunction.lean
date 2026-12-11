module

public import Mathlib.NumberTheory.ModularForms.LFunction

public import AnalyticRankExpDecay.NewForms.Basic

import AnalyticRankExpDecay.Analysis.Mellin.Decay

/-!
# The imaginary-axis integral of a newform is its completed `L`-function

For a holomorphic newform `h` and every `w : ℂ`, `∫_ℝ h(i e^t) e^{w t} dt = Λ(h, w)`, where
`Λ = CuspForm.Λ` is Mathlib's completed `L`-function, which is entire. The proof writes the Mellin
transform as an integral over `ℝ` through `x = e^t` (`Mellin.mellin_eq_logarithmic_integral`).
This identity is used both for the entireness of the primitive twists and for the root-number
formula.

## Main results

* `integral_impExp_eq_Λ`: `∫_ℝ h(i e^t) e^{w t} dt = Λ(h, w)`.
* `differentiable_integral_impExp`: the integral is an entire function of `w`.
-/

@[expose] public section

open MeasureTheory

namespace AnalyticRankExpDecay

/-- The level of a newform is nonzero (used as a local instance, for the arithmeticity of
`Γ₀(q)`). -/
theorem newform_neZero_q (h : HolomorphicNewform) : NeZero h.q :=
  ⟨by have := h.one_le_q; omega⟩

attribute [local instance] newform_neZero_q

/-- `∫_ℝ h(i e^t) e^{w t} dt = Λ(h, w)` for every `w`. -/
theorem integral_impExp_eq_Λ (h : HolomorphicNewform) (w : ℂ) :
    (∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (w * (t : ℂ))) =
      ModularForm.Λ (HolomorphicNewform.k_pos h) h.f w := by
  rw [CuspForm.Λ_eq_mellin, Mellin.mellin_eq_logarithmic_integral]
  congr 1
  funext t
  congr 2
  have him : 0 < (Complex.I * ((Real.exp t : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp [Real.exp_pos]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  rfl

/-- The imaginary-axis integral of a newform is an entire function of `w`. -/
theorem differentiable_integral_impExp (h : HolomorphicNewform) :
    Differentiable ℂ (fun w : ℂ =>
      ∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (w * (t : ℂ))) := by
  have : (fun w : ℂ =>
      ∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (w * (t : ℂ))) =
      ModularForm.Λ (HolomorphicNewform.k_pos h) h.f := by
    funext w; exact integral_impExp_eq_Λ h w
  rw [this]
  exact CuspForm.differentiable_Λ _ _


end AnalyticRankExpDecay

end
