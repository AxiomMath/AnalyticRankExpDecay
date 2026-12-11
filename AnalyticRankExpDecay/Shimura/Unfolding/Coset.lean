/- This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0). -/
module

public import AnalyticRankExpDecay.Shimura.Defs
public import AnalyticRankExpDecay.Shimura.Unfolding.Strip

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# The bottom rows `eisPairs N` as the cosets `Γ_∞ \ Γ₀(N)`

For `N ≥ 2`, `(c, d) ↦ Γ_∞ γ_{(c,d)}`, with `γ_{(c,d)} ∈ Γ₀(N)` any matrix with bottom row
`(c, d)` (`liftRow`), is a bijection from `eisPairs N` (`N ∣ c`, `d > 0`, `gcd(c, d) = 1`) onto
`±Γ_∞ \ ±Γ₀(N)`, presented as the left cosets of `pslGammaInfty` in `pslGamma0 N` through
`γ ↦ γ⁻¹`. A function invariant under the integer translations can then be evaluated on each coset.

## Main results

* `rowCoset_bijective`: the bijection above.
* `pslGammaInfty_smul`, `apply_liftRow_smul_eq_coset`: `Γ_∞`-invariant functions on cosets.
-/

@[expose] public section

open Complex CongruenceSubgroup MeasureTheory Set Subgroup

open UpperHalfPlane hiding I

open scoped MatrixGroups Pointwise

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Unfolding

variable {N : ℕ}

/-- A matrix of `SL₂(ℤ)` with bottom row `p`. -/
def liftRow (p : eisPairs N) : SL(2, ℤ) :=
  (p.2.2.2.exists_SL2_row 1).choose

@[simp] theorem liftRow_one_zero (p : eisPairs N) : liftRow p 1 0 = p.1.1 :=
  (p.2.2.2.exists_SL2_row 1).choose_spec.1

@[simp] theorem liftRow_one_one (p : eisPairs N) : liftRow p 1 1 = p.1.2 :=
  (p.2.2.2.exists_SL2_row 1).choose_spec.2

theorem liftRow_mem (p : eisPairs N) : liftRow p ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd, liftRow_one_zero]
  exact p.2.1

/-- The coset of `p`. -/
def rowCoset (N : ℕ) (p : eisPairs N) : pslGamma0 N ⧸ pslGammaInfty.subgroupOf (pslGamma0 N) :=
  QuotientGroup.mk ⟨((liftRow p : SL(2, ℤ)) : PSL(2, ℤ))⁻¹,
    (pslGamma0 N).inv_mem ⟨liftRow p, liftRow_mem p, rfl⟩⟩

theorem rowCoset_bijective (hN : 2 ≤ N) : Function.Bijective (rowCoset N) := by
  constructor
  · intro p₁ p₂ h
    rw [rowCoset, rowCoset, QuotientGroup.eq] at h
    have hmem : ((liftRow p₁ : SL(2, ℤ)) : PSL(2, ℤ)) *
        ((liftRow p₂ : SL(2, ℤ)) : PSL(2, ℤ))⁻¹ ∈ pslGammaInfty := by
      simpa [Subgroup.mem_subgroupOf] using h
    rw [pslMk_mul_inv_mem_pslGammaInfty_iff] at hmem
    simp only [liftRow_one_zero, liftRow_one_one] at hmem
    rcases hmem with ⟨h10, h11⟩ | ⟨_, h11⟩
    · exact Subtype.ext (Prod.ext h10 h11)
    · have h1 := p₁.2.2.1
      have h2 := p₂.2.2.1
      omega
  · intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ, hγ, hg⟩ := g.2
      let δ : SL(2, ℤ) := γ⁻¹
      have hδ : δ ∈ Gamma0 N := (Gamma0 N).inv_mem hγ
      have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
      have hcN : (N : ℤ) ∣ δ 1 0 := mem_Gamma0_iff_dvd.mp hδ
      have hcop : IsCoprime (δ 1 0) (δ 1 1) := ⟨-(δ 0 1), δ 0 0, by linear_combination hdet⟩
      have hd0 : δ 1 1 ≠ 0 := by
        intro hd
        rw [hd, mul_zero, zero_sub] at hdet
        have hu : IsUnit (δ 1 0) :=
          isUnit_iff_exists_inv'.mpr ⟨-(δ 0 1), by linear_combination hdet⟩
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] at hcN
        · have := Int.le_of_dvd one_pos hcN; omega
        · have := Int.le_of_dvd one_pos (dvd_neg.mpr hcN); omega
      have hγ_inv : (QuotientGroup.mk γ : PSL(2, ℤ)) = ((δ : SL(2, ℤ)) : PSL(2, ℤ))⁻¹ :=
        congrArg (QuotientGroup.mk ·) (inv_inv γ).symm
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · let p : eisPairs N := ⟨(-(δ 1 0), -(δ 1 1)),
          dvd_neg.mpr hcN, by simp only; omega, hcop.neg_left.neg_right⟩
        refine ⟨p, QuotientGroup.eq.mpr ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, ← hg,
          QuotientGroup.mk'_apply, hγ_inv, pslMk_mul_inv_mem_pslGammaInfty_iff]
        right
        simp [p]
      · let p : eisPairs N := ⟨(δ 1 0, δ 1 1), hcN, hpos, hcop⟩
        refine ⟨p, QuotientGroup.eq.mpr ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, ← hg,
          QuotientGroup.mk'_apply, hγ_inv, pslMk_mul_inv_mem_pslGammaInfty_iff]
        left
        simp [p]

/-- A function invariant under the integer translations is invariant under `pslGammaInfty`. -/
theorem pslGammaInfty_smul {F : ℍ → ℂ} (hF : ∀ (n : ℤ) (w : ℍ), F ((n : ℝ) +ᵥ w) = F w)
    (h : pslGammaInfty) (w : ℍ) : F ((h : PSL(2, ℤ)) • w) = F w := by
  obtain ⟨n, hn⟩ := mem_pslGammaInfty_iff.mp h.2
  have hqn : (ModularGroup.T : PSL(2, ℤ)) ^ n = ((ModularGroup.T ^ n : SL(2, ℤ)) : PSL(2, ℤ)) :=
    (map_zpow (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ModularGroup.T n).symm
  rw [hn, hqn, UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul]
  exact hF n w

theorem apply_liftRow_smul_eq_coset {F : ℍ → ℂ}
    (hF : ∀ (n : ℤ) (w : ℍ), F ((n : ℝ) +ᵥ w) = F w) (p : eisPairs N) (z : ℍ) :
    F (liftRow p • z) = F (((rowCoset N p).out : PSL(2, ℤ))⁻¹ • z) := by
  let q := rowCoset N p
  have hmem : ((liftRow p : SL(2, ℤ)) : PSL(2, ℤ)) * (q.out : PSL(2, ℤ)) ∈ pslGammaInfty := by
    have hq := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hq' := (pslGammaInfty.subgroupOf (pslGamma0 N)).inv_mem hq
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      _root_.mul_inv_rev, inv_inv, inv_inv] at hq'
    exact hq'
  let h : pslGammaInfty :=
    ⟨((liftRow p : SL(2, ℤ)) : PSL(2, ℤ)) * (q.out : PSL(2, ℤ)), hmem⟩
  have heq : ((liftRow p : SL(2, ℤ)) : PSL(2, ℤ)) =
      (h : PSL(2, ℤ)) * (q.out : PSL(2, ℤ))⁻¹ := by
    simp [h]
  rw [← UpperHalfPlane.pslMk_smul (liftRow p) z, heq, mul_smul]
  exact pslGammaInfty_smul hF h _


end AnalyticRankExpDecay.Shimura.Unfolding

end

end
