module

public import Mathlib.NumberTheory.ModularForms.LFunction

public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

public import AnalyticRankExpDecay.NewForms.Basic
public import AnalyticRankExpDecay.NewForms.Gamma1

import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.Sign

import AnalyticRankExpDecay.NewForms.CompletedLFunction
import AnalyticRankExpDecay.Twists.Discriminants

/-!
# The functional equation of the completed primitive twist

We prove the functional equation of the completed primitive twist: for every `z`,
`Λ*_{g,Δ}(z) = ε_{g,Δ} Λ*_{g,Δ}(-z)` with `ε_{g,Δ} = Λ*_{g,Δ}(1) / Λ*_{g,Δ}(-1)`.

Write `h = primitiveTwist g Δ`, `q = q_h`, `k = k_h = k_g` and `Λ = ModularForm.Λ h` (Mathlib's
completed `L`-function, `Λ(w) = ∫₀^∞ h(iy) y^{w-1} dy`). By `integral_impExp_eq_Λ`,
`Λ*(z) = C · q^{z/2} · Λ(k/2 + z)` with `C = (2π)^{k/2} / Γ(k/2)`.

* **The functional equation.** TauCeti's `Newform.frickeCompletedL_sub_eq` for the trivial-
  nebentypus newform `toNewform h` (`Λ_q(k - s) = σ Λ_q(s)`, `Λ_q(s) = q^{s/2} Λ(s)`,
  `σ = i^k ε_q(h) ∈ {±1}`) at `s = k/2 - z` gives `Λ*(z) = σ Λ*(-z)`.
* **The sign is `ε_{g,Δ}`.** It remains to see `Λ*(1) ≠ 0`, i.e. `Λ(k/2 + 1) ≠ 0`. The coefficient
  Dirichlet series of `h` converges absolutely on `Re s > (k+1)/2` (TauCeti's mean-square bound
  `CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`) and does not vanish there
  (`Newform.LSeries_ne_zero_of_lt_re`, Euler product). It is `L(h, s)` on `Re s > k/2 + 1` and, by
  analytic continuation, on the whole half-plane of absolute convergence, which contains
  `k/2 + 1`. So `L(h, k/2+1) ≠ 0`, and `Λ = Γ_ℂ L / 2` there. Then
  `ε_{g,Δ} = Λ*(1) / (σ Λ*(1)) = σ`.

The proof does not use `IsFundamental Δ`.

## Main results

* `Λ_functional_equation`: Hecke's functional equation `q^{(k-s)/2} Λ(k - s) = σ q^{s/2} Λ(s)`.
* `primitiveCentralCompletion_eq_frickeSignC_mul`: `Λ*(z) = σ Λ*(-z)`.
* `primitiveCentralCompletion_one_ne_zero`: `Λ*_{g,Δ}(1) ≠ 0`.
* `primitiveRootNumber_eq_frickeSignC`, `primitiveCentralCompletion_eq_primitiveRootNumber_mul`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open UpperHalfPlane

/-- Mathlib's completed `L`-function only depends on the function: restricting to `Γ₁(q)` does
not change it. -/
theorem Λ_toNewform (h : HolomorphicNewform) :
    ModularForm.Λ (HolomorphicNewform.k_pos h) (toNewform h).toCuspForm =
      ModularForm.Λ (HolomorphicNewform.k_pos h) h.f := by
  rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  rfl

/-- The sign `i^k ε_q(h)` of the Fricke functional equation of `h`. -/
noncomputable def frickeSignC (h : HolomorphicNewform) : ℂ :=
  Complex.I ^ (h.k : ℤ) * (toNewform h).frickeSign (toNewform_χ h)

theorem frickeSignC_eq_one_or_neg_one (h : HolomorphicNewform) :
    frickeSignC h = 1 ∨ frickeSignC h = -1 :=
  (toNewform h).I_zpow_mul_frickeSign_eq_one_or_neg_one (toNewform_χ h)

/-- **Hecke's functional equation** for `h`, with Mathlib's `Λ`:
`q^{(k-s)/2} Λ(k - s) = σ q^{s/2} Λ(s)`. -/
theorem Λ_functional_equation (h : HolomorphicNewform) (s : ℂ) :
    (h.q : ℂ) ^ (((h.k : ℂ) - s) / 2) * ModularForm.Λ (HolomorphicNewform.k_pos h) h.f
        ((h.k : ℂ) - s) =
      frickeSignC h * ((h.q : ℂ) ^ (s / 2) * ModularForm.Λ (HolomorphicNewform.k_pos h) h.f s) := by
  have hfe := (toNewform h).frickeCompletedL_sub_eq (toNewform_χ h) s
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ (HolomorphicNewform.k_pos h),
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ (HolomorphicNewform.k_pos h), Λ_toNewform] at hfe
  have e : ∀ x, (((h.q.toPNat x : ℕ+) : ℕ) : ℂ) = (h.q : ℂ) := fun _ => rfl
  simp only [e] at hfe
  simpa [frickeSignC, mul_assoc] using hfe

/-- `q^{(k/2 + w)/2} = q^{k/4} q^{w/2}`. -/
private theorem cpow_half_add {q : ℕ} (hq : q ≠ 0) (k w : ℂ) :
    (q : ℂ) ^ ((k / 2 + w) / 2) = (q : ℂ) ^ (k / 4) * (q : ℂ) ^ (w / 2) := by
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hq)]
  congr 1
  ring

/-- The completed primitive twist in terms of Mathlib's `Λ` of `h = primitiveTwist g Δ`. -/
theorem primitiveCentralCompletion_eq_Λ (g : HolomorphicNewform) (Δ : ℤ) (z : ℂ) :
    primitiveCentralCompletion g Δ z =
      ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2) / Complex.Gamma ((weight g : ℂ) / 2)) *
        ((primitiveTwist g Δ).q : ℂ) ^ (z / 2) *
        ModularForm.Λ (HolomorphicNewform.k_pos (primitiveTwist g Δ)) (primitiveTwist g Δ).f
          ((weight g : ℂ) / 2 + z) := by
  rw [primitiveCentralCompletion, integral_impExp_eq_Λ]
  rfl

theorem weight_cast_eq (g : HolomorphicNewform) (Δ : ℤ) :
    (weight g : ℂ) = ((primitiveTwist g Δ).k : ℂ) := by
  rw [k_primitiveTwist]; rfl

/-- **The functional equation with the Fricke sign**: `Λ*(z) = σ Λ*(-z)`. -/
theorem primitiveCentralCompletion_eq_frickeSignC_mul (g : HolomorphicNewform) (Δ : ℤ) (z : ℂ) :
    primitiveCentralCompletion g Δ z =
      frickeSignC (primitiveTwist g Δ) * primitiveCentralCompletion g Δ (-z) := by
  set h := primitiveTwist g Δ
  have hq : h.q ≠ 0 := NeZero.ne h.q
  have hfe := Λ_functional_equation h ((h.k : ℂ) / 2 - z)
  rw [show (h.k : ℂ) - ((h.k : ℂ) / 2 - z) = (h.k : ℂ) / 2 + z by ring,
    show (h.k : ℂ) / 2 - z = (h.k : ℂ) / 2 + -z by ring, cpow_half_add hq, cpow_half_add hq]
    at hfe
  have hq4 : (h.q : ℂ) ^ ((h.k : ℂ) / 4) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h0 => hq (Nat.cast_eq_zero.mp h0.1)
  have hfe' : (h.q : ℂ) ^ (z / 2) * ModularForm.Λ (HolomorphicNewform.k_pos h) h.f
      ((h.k : ℂ) / 2 + z) =
      frickeSignC h * ((h.q : ℂ) ^ (-z / 2) *
        ModularForm.Λ (HolomorphicNewform.k_pos h) h.f ((h.k : ℂ) / 2 + -z)) := by
    apply mul_left_cancel₀ hq4
    linear_combination hfe
  rw [primitiveCentralCompletion_eq_Λ, primitiveCentralCompletion_eq_Λ, weight_cast_eq g Δ]
  linear_combination
    ((2 * Real.pi : ℂ) ^ ((h.k : ℂ) / 2) / Complex.Gamma ((h.k : ℂ) / 2)) * hfe'

/-! ### Nonvanishing at the edge `k/2 + 1` -/

/-- `L(h, k/2 + 1) ≠ 0`: the Dirichlet series of `h` converges absolutely and does not vanish on
`Re s > (k+1)/2`, and agrees with Mathlib's entire `L` there. -/
theorem L_ne_zero_at_weight_div_two_add_one (h : HolomorphicNewform) :
    ModularForm.L (HolomorphicNewform.k_pos h) (toNewform h).toCuspForm ((h.k : ℂ) / 2 + 1) ≠
        0 := by
  set F := (toNewform h).toCuspForm
  set hk := HolomorphicNewform.k_pos h
  set s₀ : ℂ := (h.k : ℂ) / 2 + 1
  have hre : s₀.re = (h.k : ℝ) / 2 + 1 := by simp [s₀]
  have hk1 : ((((h.k : ℤ) : ℝ) + 1) / 2 : ℝ) < s₀.re := by
    rw [hre]; push_cast; linarith
  have hLS := (toNewform h).LSeries_ne_zero_of_lt_re hk1
  -- the entire extension of the coefficient series is `width^{-s} L(s)`, with width `1`
  obtain ⟨E, hE, hEa⟩ := (CuspForm.hasEntireExtension_qExpansion_coeff F).exists_extension
  have habs := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le F
  have hEq := CuspForm.eq_strictWidthInfty_cpow_mul_L F hk hE fun {s} hs => hEa (by
    refine habs.trans_lt ?_
    exact_mod_cast (show (((h.k : ℤ) : ℝ) + 1) / 2 < s.re by push_cast at hs ⊢; linarith))
  have hval := hEa (s := s₀) (habs.trans_lt (by exact_mod_cast hk1))
  rw [hEq] at hval
  intro hL0
  have hval' : LSeries (fun n ↦ (qExpansion 1 ⇑F).coeff n) s₀ = 0 := by
    have := hval.symm
    simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, hL0, mul_zero] at this
    exact this
  exact hLS hval'

/-- `Λ(h, k/2 + 1) ≠ 0`. -/
theorem Λ_ne_zero_at_edge (h : HolomorphicNewform) :
    ModularForm.Λ (HolomorphicNewform.k_pos h) h.f ((h.k : ℂ) / 2 + 1) ≠ 0 := by
  have hL := L_ne_zero_at_weight_div_two_add_one h
  have hs : (h.k : ℂ) / 2 + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [show (0 : ℝ) ≤ h.k from Nat.cast_nonneg _]
  rw [ModularForm.L_apply_of_ne_zero _ _ hs, Λ_toNewform] at hL
  exact left_ne_zero_of_mul hL

/-- `Λ*_{g,Δ}(1) ≠ 0`. -/
theorem primitiveCentralCompletion_one_ne_zero (g : HolomorphicNewform) (Δ : ℤ) :
    primitiveCentralCompletion g Δ 1 ≠ 0 := by
  rw [primitiveCentralCompletion_eq_Λ, weight_cast_eq g Δ]
  have hk : (0 : ℝ) < ((primitiveTwist g Δ).k : ℝ) / 2 := by
    have := (primitiveTwist g Δ).two_le_k; positivity
  refine mul_ne_zero (mul_ne_zero (div_ne_zero ?_ ?_) ?_) (Λ_ne_zero_at_edge _)
  · rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => by simp [Real.pi_ne_zero] at h0
  · exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hk)
  · rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => NeZero.ne (primitiveTwist g Δ).q (Nat.cast_eq_zero.mp h0.1)

/-- The root number is the Fricke sign `σ` of the primitive twist. -/
theorem primitiveRootNumber_eq_frickeSignC (g : HolomorphicNewform) (Δ : ℤ) :
    primitiveRootNumber g Δ = frickeSignC (primitiveTwist g Δ) := by
  have h1 := primitiveCentralCompletion_eq_frickeSignC_mul g Δ 1
  have h0 := primitiveCentralCompletion_one_ne_zero g Δ
  rw [primitiveRootNumber]
  rcases frickeSignC_eq_one_or_neg_one (primitiveTwist g Δ) with hs | hs
  · rw [hs, one_mul] at h1
    rw [hs, ← h1, div_self h0]
  · rw [hs, neg_one_mul] at h1
    rw [hs, show primitiveCentralCompletion g Δ (-1) = -primitiveCentralCompletion g Δ 1 by
      rw [h1, neg_neg], div_neg, div_self h0]

/-- **The functional equation of the completed primitive twist** (Iwaniec–Kowalski, Chapter 5):
`Λ*_{g,Δ}(z) = ε_{g,Δ} Λ*_{g,Δ}(-z)`. -/
theorem primitiveCentralCompletion_eq_primitiveRootNumber_mul (g : HolomorphicNewform) (Δ : ℤ)
    (z : ℂ) :
    primitiveCentralCompletion g Δ z =
      primitiveRootNumber g Δ * primitiveCentralCompletion g Δ (-z) := by
  rw [primitiveRootNumber_eq_frickeSignC]
  exact primitiveCentralCompletion_eq_frickeSignC_mul g Δ z

end AnalyticRankExpDecay
