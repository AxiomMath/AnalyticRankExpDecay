module

public import AnalyticRankExpDecay.NewForms.CompletedLFunction

import Mathlib.NumberTheory.LSeries.Injectivity

import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation

/-!
# The primitive root number is a sign

Applying the functional equation `Λ*(z) = ε Λ*(-z)`
(`primitiveCentralCompletion_eq_primitiveRootNumber_mul`) at `z = 1` and `z = -1` gives
`Λ*(1) = ε² Λ*(1)`, so `ε² = 1` as soon as `Λ*(1) ≠ 0`. If `Λ*(1) = 0` then `ε = Λ*(1)/Λ*(-1) = 0`
and the functional equation forces `Λ*_{g,Δ} ≡ 0`. This is impossible: `Λ*_{g,Δ}` is a nonzero
multiple of a translate of the completed `L`-function `Λ` of `(g ⊗ χ_Δ)^new`, and for large real
`s`, `Λ(s)` is `Γℂ(s)/2` times the Dirichlet series `∑ aₙ n^{-s}`, which tends to `a₁ = 1`
(Mathlib's `LSeries.tendsto_atTop`).

## Main results

* `exists_Λ_ne_zero`: the completed `L`-function of a newform is not identically zero.
* `primitiveRootNumber_eq_one_or_eq_neg_one`: `ε_{g,Δ} ∈ {1, -1}`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

attribute [local instance] newform_neZero_q

/-- The completed `L`-function of a newform is not identically zero. -/
theorem exists_Λ_ne_zero (h : HolomorphicNewform) :
    ∃ w : ℂ, ModularForm.Λ (HolomorphicNewform.k_pos h) h.f w ≠ 0 := by
  by_contra hall
  push Not at hall
  set a : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 (h.f : UpperHalfPlane → ℂ)).coeff n
    with ha_def
  have hO : a =O[atTop] fun n : ℕ => (n : ℝ) ^ ((h.k : ℝ) / 2) := by
    have := CuspFormClass.qExpansion_isBigO h.f
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma0] using this
  have hk : (2 : ℝ) ≤ h.k := by exact_mod_cast h.two_le_k
  have habs : LSeries.abscissaOfAbsConv a < ⊤ := by
    have hsum : LSeriesSummable a (((h.k : ℝ) / 2 + 2 : ℝ) : ℂ) := by
      refine LSeriesSummable_of_isBigO_rpow (x := (h.k : ℝ) / 2 + 1) ?_ ?_
      · simp
      · simpa using hO
    exact lt_of_le_of_lt hsum.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have hlim := LSeries.tendsto_atTop habs
  have ha1 : a 1 = 1 := h.normalized
  rw [ha1] at hlim
  have hev : (fun x : ℝ => LSeries a x) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop ((h.k : ℝ) / 2 + 1)] with x hx
    have hx0 : (x : ℂ) ≠ 0 := by
      have : (0 : ℝ) < x := by linarith
      exact_mod_cast this.ne'
    have hs := CuspForm.hasSum_L (HolomorphicNewform.k_pos h) h.f (s := (x : ℂ)) (by simpa using hx)
    simp only [CongruenceSubgroup.strictWidthInfty_Gamma0, Complex.ofReal_one,
      Complex.one_cpow, one_mul] at hs
    rw [ModularForm.L_apply_of_ne_zero _ _ hx0, hall, zero_mul] at hs
    rw [LSeries, ← hs.tsum_eq]
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero, Complex.zero_cpow hx0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  exact one_ne_zero this

/-- `Λ*_{g,Δ}` is not identically zero. -/
theorem primitiveCentralCompletion_exists_ne_zero (g : HolomorphicNewform) (Δ : ℤ) :
    ∃ z : ℂ, primitiveCentralCompletion g Δ z ≠ 0 := by
  set h := primitiveTwist g Δ
  obtain ⟨w, hw⟩ := exists_Λ_ne_zero h
  refine ⟨w - (weight g : ℂ) / 2, ?_⟩
  have hq : ((level h : ℕ) : ℂ) ≠ 0 := by
    have := h.one_le_q
    exact_mod_cast (show level h ≠ 0 by simp only [level]; omega)
  have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hΓ : Complex.Gamma ((weight g : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    have := g.two_le_k
    simp [weight]
    omega
  have hI := integral_impExp_eq_Λ h w
  simp only [primitiveCentralCompletion]
  rw [show (weight g : ℂ) / 2 + (w - (weight g : ℂ) / 2) = w by ring]
  change _ * _ * (∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (w * (t : ℂ))) ≠ 0
  rw [hI]
  refine mul_ne_zero (mul_ne_zero (div_ne_zero ?_ hΓ) ?_) hw
  · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      have := g.two_le_k
      intro h0
      have := congrArg Complex.re h0
      simp [weight] at this
      omega)).mpr h2π
  · rw [Ne, Complex.cpow_eq_zero_iff]
    tauto

/-- The primitive root number is a sign (Iwaniec–Kowalski, Chapter 5):
`ε_{g,Δ} ∈ {1, -1}`, from the functional equation. -/
theorem primitiveRootNumber_eq_one_or_eq_neg_one (g : HolomorphicNewform) (Δ : ℤ) :
    primitiveRootNumber g Δ = 1 ∨ primitiveRootNumber g Δ = -1 := by
  have hFE := primitiveCentralCompletion_eq_primitiveRootNumber_mul g Δ
  set L := primitiveCentralCompletion g Δ with hL
  set ε := primitiveRootNumber g Δ with hε
  by_cases h1 : L 1 = 0
  · exfalso
    have hε0 : ε = 0 := by
      rw [hε, primitiveRootNumber, ← hL, h1, zero_div]
    obtain ⟨z, hz⟩ := primitiveCentralCompletion_exists_ne_zero g Δ
    apply hz
    rw [← hL, hFE z, hε0, zero_mul]
  · have ha := hFE 1
    have hb := hFE (-1)
    rw [neg_neg] at hb
    have hsq : (ε - 1) * (ε + 1) * L 1 = 0 := by
      linear_combination (-1 : ℂ) * ha - ε * hb
    rcases mul_eq_zero.mp hsq with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; linear_combination h
    · exact absurd h h1

end AnalyticRankExpDecay
