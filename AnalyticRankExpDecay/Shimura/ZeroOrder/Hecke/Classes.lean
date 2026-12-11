module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Coeff

import TauCeti.Data.ZMod.Units

/-!
# The cusp classes of `Γ(q)`

The cusps of `Γ(q)` are the classes `finiteQuotGammaN q ⧸ finiteHInftyGammaN q`; `cuspClass g σ` is
the class of `σ ∈ SL₂(ℤ)`. Two matrices have the same class iff `σ' = ± γ σ T^j` with `γ ∈ Γ(q)`.
Consequently the norms `‖slashCoeff g σ n‖` and the denominator `cuspDen g σ = gcd((σ⁻¹)₁₀, q)` are
functions of the class, which is what makes the grouped series `cuspRS` well defined in terms of
coefficients.

## Main definitions

* `cuspClass`: the cusp class of `σ`.
* `cuspDen`: the denominator `gcd((σ⁻¹)₁₀, q)` used to group the cusps.

## Main results

* `exists_of_cuspClass_eq`: equal classes differ by `± Γ(q)` on the left and `T^j` on the right.
* `norm_slashCoeff_eq_of_cuspClass_eq`, `cuspDen_eq_of_cuspClass_eq`: `‖slashCoeff g σ n‖` and
  `cuspDen g σ` are class functions.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open AnalyticRankExpDecay.Shimura.RankinSelberg
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- The cusp class of `σ`. -/
def cuspClass (g : HolomorphicNewform) (σ : SL(2, ℤ)) : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN
    g.q :=
  QuotientGroup.mk (finiteQuotGammaNHom g.q (QuotientGroup.mk σ))

/-- The representative `cuspRepSL2 r` has class `r`. -/
theorem cuspClass_cuspRepSL2 (g : HolomorphicNewform)
    (r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :
    cuspClass g (cuspRepSL2 r) = r := by
  rw [cuspClass, cuspRepSL2_mk, QuotientGroup.out_eq']

/-- Matrices congruent modulo `q` have the same cusp class. -/
theorem cuspClass_eq_of_reductionHom_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : reductionHom g σ = reductionHom g σ') :
    cuspClass g σ = cuspClass g σ' := by
  have hγ : σ' * σ⁻¹ ∈ CongruenceSubgroup.Gamma g.q := by
    rw [CongruenceSubgroup.Gamma, MonoidHom.mem_ker]
    change reductionHom g (σ' * σ⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hφ : finiteQuotGammaNHom g.q (QuotientGroup.mk σ) =
      finiteQuotGammaNHom g.q (QuotientGroup.mk σ') := by
    rw [finiteQuotGammaNHom, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine Subgroup.mem_map.mpr ⟨σ⁻¹ * σ', ?_, ?_⟩
    · have := (CongruenceSubgroup.Gamma_normal g.q).conj_mem _ hγ σ⁻¹
      simpa [mul_assoc] using this
    · simp [QuotientGroup.mk_inv, QuotientGroup.mk_mul]
  rw [cuspClass, cuspClass, hφ]

/-- Matrices with the same cusp class differ by `± γ` on the left, `γ ∈ Γ(q)`, and `T^j` on the
right. -/
theorem exists_of_cuspClass_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : cuspClass g σ = cuspClass g σ') :
    ∃ γ ∈ CongruenceSubgroup.Gamma g.q, ∃ j : ℤ,
      σ' = γ * σ * ModularGroup.T ^ j ∨ σ' = -(γ * σ * ModularGroup.T ^ j) := by
  rw [cuspClass, cuspClass, QuotientGroup.eq] at h
  obtain ⟨t, ht, hφt⟩ := Subgroup.mem_map.mp h
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  rw [← map_inv, ← map_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_zpow, finiteQuotGammaNHom, QuotientGroup.mk'_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq] at hφt
  obtain ⟨γ, hγ, hγmk⟩ := Subgroup.mem_map.mp hφt
  rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    QuotientGroup.eq] at hγmk
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hγmk with hz | hz
  · -- `γ = T^{-j} σ⁻¹ σ'`
    have hσ' : σ' = σ * ModularGroup.T ^ j * γ := by
      have := hz; rw [inv_mul_eq_one] at this
      rw [this]; group
    refine ⟨(σ * ModularGroup.T ^ j) * γ * (σ * ModularGroup.T ^ j)⁻¹,
      (CongruenceSubgroup.Gamma_normal g.q).conj_mem _ hγ _, j, Or.inl ?_⟩
    rw [hσ']; group
  · have hσ' : σ' = -(σ * ModularGroup.T ^ j * γ) := by
      have h1 : σ' = σ * ModularGroup.T ^ j * (γ * -1) := by
        rw [← hz]; group
      rw [h1, mul_neg_one, mul_neg]
    refine ⟨(σ * ModularGroup.T ^ j) * γ * (σ * ModularGroup.T ^ j)⁻¹,
      (CongruenceSubgroup.Gamma_normal g.q).conj_mem _ hγ _, j, Or.inr ?_⟩
    rw [hσ']; congr 1; group

theorem reductionHom_Gamma_mul (g : HolomorphicNewform) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma g.q) (σ : SL(2, ℤ)) : reductionHom g (γ * σ) = reductionHom g
        σ := by
  have : reductionHom g γ = 1 := hγ
  rw [map_mul, this, one_mul]

/-- `‖slashCoeff g σ n‖` depends only on the cusp class of `σ`. -/
theorem norm_slashCoeff_eq_of_cuspClass_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : cuspClass g σ = cuspClass g σ')
    (n : ℕ) : ‖slashCoeff g σ' n‖ = ‖slashCoeff g σ n‖ := by
  obtain ⟨γ, hγ, j, hσ | hσ⟩ := exists_of_cuspClass_eq g h
  · rw [hσ, mul_assoc, slashCoeff_eq_of_reductionHom_eq g (reductionHom_Gamma_mul g hγ _),
      norm_slashCoeff_mul_T_zpow]
  · rw [hσ, slashCoeff_neg, mul_assoc, slashCoeff_eq_of_reductionHom_eq g
      (reductionHom_Gamma_mul g hγ _), norm_slashCoeff_mul_T_zpow]

/-- The denominator of the cusp `σ⁻¹`-convention used by `cuspRS`. -/
def cuspDen (g : HolomorphicNewform) (σ : SL(2, ℤ)) : ℕ := Nat.gcd ((σ⁻¹) 1 0).natAbs g.q

theorem gcd_natAbs_eq_gcd_val (q : ℕ) [NeZero q] (x : ℤ) :
    Nat.gcd x.natAbs q = Nat.gcd ((x : ZMod q).val) q := by
  have h1 : (Nat.gcd ((x : ZMod q).val) q : ℤ) = Int.gcd (x % q) q := by
    rw [Int.gcd, ← ZMod.val_intCast x]
    simp
  have h2 : (Nat.gcd x.natAbs q : ℤ) = Int.gcd x q := by
    rw [Int.gcd]; simp
  have := Int.gcd_emod x q
  exact_mod_cast (h2.trans (by rw [← this])).trans h1.symm

theorem cuspDen_eq_of_cast (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : ((σ⁻¹ 1 0 : ℤ) : ZMod g.q) = ((σ'⁻¹ 1 0 : ℤ) : ZMod g.q) ∨
      ((σ⁻¹ 1 0 : ℤ) : ZMod g.q) = -((σ'⁻¹ 1 0 : ℤ) : ZMod g.q)) :
    cuspDen g σ = cuspDen g σ' := by
  rw [cuspDen, cuspDen, gcd_natAbs_eq_gcd_val g.q (σ⁻¹ 1 0),
    gcd_natAbs_eq_gcd_val g.q (σ'⁻¹ 1 0)]
  rcases h with h | h
  · rw [h]
  · rw [h, ← Int.cast_neg, ← gcd_natAbs_eq_gcd_val, ← gcd_natAbs_eq_gcd_val, Int.natAbs_neg]

theorem T_zpow_mul_apply_one_zero (j : ℤ) (M : SL(2, ℤ)) :
    (ModularGroup.T ^ j * M) 1 0 = M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cast_mul_Gamma_inv_apply (g : HolomorphicNewform) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma g.q) (M : SL(2, ℤ)) :
    (((M * γ⁻¹) 1 0 : ℤ) : ZMod g.q) = ((M 1 0 : ℤ) : ZMod g.q) := by
  have hγ' := (CongruenceSubgroup.Gamma_mem.mp ((CongruenceSubgroup.Gamma g.q).inv_mem hγ))
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  rw [hγ'.1, hγ'.2.2.1]
  ring

/-- The denominator `cuspDen g σ` depends only on the cusp class of `σ`. -/
theorem cuspDen_eq_of_cuspClass_eq (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)}
    (h : cuspClass g σ = cuspClass g σ') :
    cuspDen g σ' = cuspDen g σ := by
  obtain ⟨γ, hγ, j, hσ | hσ⟩ := exists_of_cuspClass_eq g h
  · apply cuspDen_eq_of_cast
    left
    have hinv : σ'⁻¹ = ModularGroup.T ^ (-j) * (σ⁻¹ * γ⁻¹) := by rw [hσ]; group
    rw [hinv, T_zpow_mul_apply_one_zero, cast_mul_Gamma_inv_apply g hγ]
  · apply cuspDen_eq_of_cast
    right
    have hinv : σ'⁻¹ = -(ModularGroup.T ^ (-j) * (σ⁻¹ * γ⁻¹)) := by
      rw [hσ]
      apply inv_eq_of_mul_eq_one_right
      rw [neg_mul_neg]; group
    rw [hinv, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, T_zpow_mul_apply_one_zero]
    push_cast
    rw [cast_mul_Gamma_inv_apply g hγ]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
