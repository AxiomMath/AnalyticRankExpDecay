module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.NewForms.CompletedLFunction

/-!
# The primitive twists are entire

We prove that `L(·, g ⊗ χ_d)` and the completed primitive twist `Λ*_{g,d}` are entire. Both are, up
to entire factors, the completed `L`-function `Λ` of the newform `(g ⊗ χ_d)^new`, which is entire by
Mathlib (`CuspForm.differentiable_Λ`), through the identity `∫_ℝ h(i e^t) e^{w t} dt = Λ(h, w)`
(`integral_impExp_eq_Λ`). Neither proof needs `d` to be fundamental.

## Main results

* `unitaryL_differentiable`: the unitary `L`-function of a newform is entire.
* `differentiable_twistL`, `differentiable_primitiveCentralCompletion`: both are entire.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

private theorem differentiable_two_pi_cpow (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => (2 * Real.pi : ℂ) ^ f z) := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro z
  exact (hf z).const_cpow (Or.inl h2π)

/-- The unitary `L`-function of a newform is entire. -/
theorem unitaryL_differentiable (h : HolomorphicNewform) : Differentiable ℂ (unitaryL h) := by
  have hw : Differentiable ℂ (fun s : ℂ => s + (((weight h : ℂ) - 1) / 2)) :=
    differentiable_id.add_const _
  have hΓ : Differentiable ℂ (fun s : ℂ => (Complex.Gamma (s + (((weight h : ℂ) - 1) / 2)))⁻¹) := by
    have := Complex.differentiable_one_div_Gamma.comp hw
    simpa [Function.comp_def, one_div] using this
  have hI := (differentiable_integral_impExp h).comp hw
  have hp := differentiable_two_pi_cpow _ hw
  have : unitaryL h = fun s =>
      (2 * Real.pi : ℂ) ^ (s + (((weight h : ℂ) - 1) / 2)) *
        (Complex.Gamma (s + (((weight h : ℂ) - 1) / 2)))⁻¹ *
        ∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) *
          Complex.exp ((s + (((weight h : ℂ) - 1) / 2)) * (t : ℂ)) := by
    funext s
    simp only [unitaryL, div_eq_mul_inv]
  rw [this]
  exact (hp.mul hΓ).mul hI

/-- The primitive twist `L`-function `L(·, g ⊗ χ_d)` is entire (Iwaniec–Kowalski, Chapter 5). -/
theorem differentiable_twistL (g : HolomorphicNewform) (d : ℤ) : Differentiable ℂ (twistL g d) :=
  unitaryL_differentiable (primitiveTwist g d)

/-- The completed primitive twist `Λ*_{g,Δ}` is entire (Iwaniec–Kowalski, Chapter 5). -/
theorem differentiable_primitiveCentralCompletion (g : HolomorphicNewform) (Δ : ℤ) :
    Differentiable ℂ (primitiveCentralCompletion g Δ) := by
  set h := primitiveTwist g Δ
  have hq : ((level h : ℕ) : ℂ) ≠ 0 := by
    have := h.one_le_q
    exact_mod_cast (show level h ≠ 0 by simp only [level]; omega)
  have hw : Differentiable ℂ (fun z : ℂ => (weight g : ℂ) / 2 + z) :=
    differentiable_const _ |>.add differentiable_id
  have hI := (differentiable_integral_impExp h).comp hw
  have hpow : Differentiable ℂ (fun z : ℂ => ((level h : ℕ) : ℂ) ^ (z / 2)) := fun z =>
    ((differentiable_id.div_const 2) z).const_cpow (Or.inl hq)
  have : primitiveCentralCompletion g Δ = fun z =>
      (((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)) *
        (((level h : ℕ) : ℂ) ^ (z / 2)) *
        ∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) *
          Complex.exp (((weight g : ℂ) / 2 + z) * (t : ℂ)) := by
    funext z; rfl
  rw [this]
  exact ((differentiable_const _).mul hpow).mul hI

end AnalyticRankExpDecay
