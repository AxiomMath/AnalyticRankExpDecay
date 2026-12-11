module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Classes
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Slash

import AnalyticRankExpDecay.Twists.AtkinLi.NewformCoefficients

/-!
# Multiplicativity of the cusp coefficients away from `q`

Iterating the Hecke relation at a cusp, `A x (ℓ^j m) = a(ℓ^j) A (conjD (u⁻¹)^j x) m` for a prime
`ℓ ∤ q m`. The automorphism `conjD w` of `SL₂(ℤ/q)` induces a permutation `cuspPerm w` of the
cusp classes of `Γ(q)` that preserves the denominator `cuspDen`, so it permutes each group of cusps
summed in `cuspRS`.

## Main definitions

* `cuspPerm`: the permutation of the cusp classes induced by `conjD w`.

## Main results

* `slashCoeffMod_prime_pow_mul`: `A x (ℓ^j m) = a(ℓ^j) A (conjD (u⁻¹)^j x) m` for `ℓ ∤ q m`.
* `cuspPerm_cuspClass`, `cuspPerm_cuspPerm`: `cuspPerm w` acts on classes by `conjD w`, with inverse
  `cuspPerm w⁻¹`.
* `cuspDen_cuspPerm`: `cuspPerm w` preserves the denominator.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

theorem aCoef_one (g : HolomorphicNewform) : aCoef g 1 = 1 := g.normalized

theorem aCoef_prime_pow_succ_succ (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓq : ¬ ℓ ∣ g.q) (j : ℕ) :
    aCoef g (ℓ ^ (j + 2)) = aCoef g ℓ * aCoef g (ℓ ^ (j + 1)) -
      (ℓ : ℂ) ^ (g.k - 1) * aCoef g (ℓ ^ j) := by
  have h := coeff_prime_mul_of_not_dvd_level g hℓ hℓq (ℓ ^ (j + 1))
  simp only [seqV, dvd_pow_self ℓ (Nat.succ_ne_zero j), ite_true] at h
  rw [show ℓ ^ (j + 1) / ℓ = ℓ ^ j by rw [pow_succ, Nat.mul_div_cancel _ hℓ.pos]] at h
  rw [aCoef, show ℓ ^ (j + 2) = ℓ * ℓ ^ (j + 1) by ring, h]
  rfl

/-- Iterated Hecke relation at a cusp: `A x (ℓ^j m) = a(ℓ^j) A (conjD (u⁻¹)^j x) m`. -/
theorem slashCoeffMod_prime_pow_mul (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓq : ¬ ℓ ∣ g.q)
    (j : ℕ) : ∀ (x : SL(2, ZMod g.q)) (m : ℕ), ¬ ℓ ∣ m →
      slashCoeffMod g x (ℓ ^ j * m) = aCoef g (ℓ ^ j) *
        slashCoeffMod g (conjD ((unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq))⁻¹ ^ j) x)
            m := by
  set u := unitOf g ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hℓq)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x m hm
    rcases j with _ | _ | j
    · simp [aCoef_one, conjD_one]
    · have h := slashCoeffMod_hecke g hℓ hℓq (conjD u⁻¹ x) m
      rw [ite_eq_right hm, mul_zero, add_zero, conjD_conjD, mul_inv_cancel, conjD_one] at h
      rw [pow_one, pow_one, mul_comm ℓ m, mul_comm m ℓ, ← h]
    · have h := slashCoeffMod_hecke g hℓ hℓq (conjD u⁻¹ x) (ℓ ^ (j + 1) * m)
      rw [conjD_conjD, mul_inv_cancel, conjD_one, ite_eq_left (dvd_mul_of_dvd_left
        (dvd_pow_self ℓ (Nat.succ_ne_zero j)) m)] at h
      have h1 := ih (j + 1) (by omega) (conjD u⁻¹ x) m hm
      have h2 := ih j (by omega) (conjD u⁻¹ (conjD u⁻¹ x)) m hm
      rw [show ℓ ^ (j + 1) * m / ℓ = ℓ ^ j * m by
        rw [pow_succ, mul_assoc, mul_comm ℓ, ← mul_assoc,
          Nat.mul_div_cancel _ hℓ.pos]] at h
      rw [h1, h2, conjD_conjD, conjD_conjD, conjD_conjD] at h
      rw [show ℓ ^ (j + 1 + 1) * m = ℓ * (ℓ ^ (j + 1) * m) by ring,
        aCoef_prime_pow_succ_succ g hℓ hℓq j]
      have e1 : u⁻¹ ^ (j + 1) * u⁻¹ = u⁻¹ ^ (j + 1 + 1) := (pow_succ _ _).symm
      have e2 : u⁻¹ ^ j * u⁻¹ * u⁻¹ = u⁻¹ ^ (j + 1 + 1) := by
        rw [← pow_succ, ← pow_succ]
      rw [e1, e2] at h
      linear_combination -h

/-! ### Classes -/

theorem cuspClass_mul_T_zpow (g : HolomorphicNewform) (σ : SL(2, ℤ)) (j : ℤ) :
    cuspClass g (σ * ModularGroup.T ^ j) = cuspClass g σ := by
  rw [cuspClass, cuspClass, eq_comm, QuotientGroup.eq]
  refine Subgroup.mem_map.mpr ⟨(QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) ^ j,
    Subgroup.zpow_mem_zpowers _ _, ?_⟩
  rw [← map_inv, ← map_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_zpow]
  congr 2
  group

theorem cuspClass_neg (g : HolomorphicNewform) (σ : SL(2, ℤ)) : cuspClass g (-σ) = cuspClass g
    σ := by
  have h : (QuotientGroup.mk (-σ) : PSL(2, ℤ)) = QuotientGroup.mk σ := by
    rw [QuotientGroup.eq]
    have hinv : (-σ)⁻¹ = -σ⁻¹ := by
      apply inv_eq_of_mul_eq_one_right; rw [neg_mul_neg, mul_inv_cancel]
    exact Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
      (Or.inr (by rw [hinv, neg_mul, inv_mul_cancel]))
  rw [cuspClass, cuspClass, h]

theorem reductionHom_neg (g : HolomorphicNewform) (σ : SL(2, ℤ)) : reductionHom g (-σ) =
    -reductionHom g σ := by
  ext i j
  change (((-σ : SL(2, ℤ)) i j : ℤ) : ZMod g.q) = -(((σ i j : ℤ) : ZMod g.q))
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]

theorem cuspClass_eq_of_reductionHom_eq_mul (g : HolomorphicNewform) {σ σ' : SL(2, ℤ)} {j : ℤ}
    (h : reductionHom g σ' = reductionHom g σ * reductionHom g (ModularGroup.T ^ j) ∨
      reductionHom g σ' = -(reductionHom g σ * reductionHom g (ModularGroup.T ^ j))) : cuspClass g
          σ' = cuspClass g σ := by
  rcases h with h | h
  · rw [← map_mul] at h
    rw [cuspClass_eq_of_reductionHom_eq g h, cuspClass_mul_T_zpow]
  · rw [← map_mul, ← reductionHom_neg] at h
    rw [cuspClass_eq_of_reductionHom_eq g h, cuspClass_neg, cuspClass_mul_T_zpow]

/-- The permutation of the cusp classes induced by `conjD w`. -/
def cuspPerm (g : HolomorphicNewform) (w : (ZMod g.q)ˣ)
    (r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :
    finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q :=
  cuspClass g (lift g (conjD w (reductionHom g (cuspRepSL2 r))))

/-- `cuspPerm w` acts on the class of `σ` through `conjD w`. -/
theorem cuspPerm_cuspClass (g : HolomorphicNewform) (w : (ZMod g.q)ˣ) (σ : SL(2, ℤ)) :
    cuspPerm g w (cuspClass g σ) = cuspClass g (lift g (conjD w (reductionHom g σ))) := by
  have hc : cuspClass g σ = cuspClass g (cuspRepSL2 (cuspClass g σ)) :=
      (cuspClass_cuspRepSL2 g _).symm
  obtain ⟨γ, hγ, j, hσ' | hσ'⟩ := exists_of_cuspClass_eq g hc
  · obtain ⟨j', hj'⟩ := conjD_T_zpow g w j
    apply cuspClass_eq_of_reductionHom_eq_mul g (j := j')
    left
    rw [reductionHom_lift, reductionHom_lift, hσ', mul_assoc, reductionHom_Gamma_mul g hγ, map_mul,
        conjD_mul, hj']
  · obtain ⟨j', hj'⟩ := conjD_T_zpow g w j
    apply cuspClass_eq_of_reductionHom_eq_mul g (j := j')
    right
    rw [reductionHom_lift, reductionHom_lift, hσ', reductionHom_neg, mul_assoc,
        reductionHom_Gamma_mul g hγ, map_mul, conjD_neg,
      conjD_mul, hj']

/-- `cuspPerm w⁻¹` inverts `cuspPerm w`. -/
theorem cuspPerm_cuspPerm (g : HolomorphicNewform) (w : (ZMod g.q)ˣ)
    (r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :
    cuspPerm g w⁻¹ (cuspPerm g w r) = r := by
  rw [show cuspPerm g w r = cuspClass g (lift g (conjD w (reductionHom g (cuspRepSL2 r)))) from rfl,
    cuspPerm_cuspClass, reductionHom_lift, conjD_conjD, inv_mul_cancel, conjD_one]
  rw [cuspClass_eq_of_reductionHom_eq g (reductionHom_lift g _), cuspClass_cuspRepSL2]

theorem cuspDen_eq_gcd_val (g : HolomorphicNewform) (σ : SL(2, ℤ)) :
    cuspDen g σ = Nat.gcd ((reductionHom g σ) 1 0).val g.q := by
  rw [cuspDen, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.natAbs_neg]
  rw [gcd_natAbs_eq_gcd_val]
  rfl

theorem gcd_val_mul_unit (q : ℕ) [NeZero q] (y : ZMod q) (w : (ZMod q)ˣ) :
    Nat.gcd (y * w).val q = Nat.gcd y.val q := by
  have hW : Nat.Coprime (w : ZMod q).val q := ZMod.val_coe_unit_coprime w
  have h1 := gcd_natAbs_eq_gcd_val q ((y.val : ℤ) * ((w : ZMod q).val : ℤ))
  have h2 : (((y.val : ℤ) * ((w : ZMod q).val : ℤ) : ℤ) : ZMod q) = y * w := by
    push_cast; simp
  rw [h2, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.Coprime.gcd_mul_right_cancel _ hW] at h1
  exact h1.symm

/-- `cuspPerm w` preserves the denominator of a cusp class. -/
theorem cuspDen_cuspPerm (g : HolomorphicNewform) (w : (ZMod g.q)ˣ)
    (r : finiteQuotGammaN g.q ⧸ finiteHInftyGammaN g.q) :
    cuspDen g (cuspRepSL2 (cuspPerm g w r)) = cuspDen g (cuspRepSL2 r) := by
  have h := cuspDen_eq_of_cuspClass_eq g (cuspClass_cuspRepSL2 g (cuspPerm g w r)).symm
  unfold cuspPerm at h ⊢
  rw [h, cuspDen_eq_gcd_val, cuspDen_eq_gcd_val, reductionHom_lift, conjD_apply]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  exact gcd_val_mul_unit g.q _ w

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
