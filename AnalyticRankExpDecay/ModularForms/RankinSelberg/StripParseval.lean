/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/Iwasawa/KatoCohortAssembly/GammaRayDecomp.lean`.
-/

module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.RayDecomposition

import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.ModularForms.Bounds

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.MellinTransform
import TauCeti.NumberTheory.ModularForms.WithCenter
import Mathlib.Tactic.Lemma

/-!
# Slashed `Γ(N)` cusp forms and strip Parseval integrals

The combinatorics and the Parseval integral behind the `Γ(N)` unfolding of
`RankinSelberg/ThetaUnfolding.lean`. Nonzero lattice vectors `(m, n) ∈ ℤ² \ {0}` correspond to rays
`(sign, gcd, coset of PSL₂(ℤ)/H_∞)` (`pslRayEquiv`), and `PSL₂(ℤ)/H_∞` splits as the finite set of
cusp classes of `PSL₂(ℤ)/Γ̄(N)` times `Γ̄(N)/H_{∞,N}` (`pslHInftyDecompEquiv`), in such a way that
the divisibility filter of a ray only depends on its cusp class (`ray_dvd_iff_cuspRep`). Slashing a
`Γ₁(N)` cusp form by `σ ∈ SL₂(ℤ)` gives a `Γ(N)` cusp form (`gammaSlashCusp`), and for such a form
`g` the integral of `|g(z)|² y^{σ+k}` over the strip `0 < Re z < N` is
`N (4π/N)^{-(σ+k-1)} Γ(σ+k-1) ∑ ‖a_n(g)‖² n^{-(σ+k-1)}` (`stripN_lintegral_normSq_im_rpow`).

## Main results

* `PSLRay`, `pslRayEquiv`: the ray parametrization of `ℤ² \ {0}`.
* `finiteQuotGammaN`, `finiteHInftyGammaN`, `finite_finiteQuotGammaN`, `cuspRepSL2`,
  `pslHInftyDecompEquiv`, `ray_dvd_iff_cuspRep`, `decomp_inv_im_eq`.
* `gammaSlashCusp`, `LSeriesSummable_norm_sq_gamma_cusp`.
* `lintegral_ofReal_rpow_mul_exp_neg`: `∫₀^∞ t^{a-1} e^{-rt} dt = r^{-a} Γ(a)` in `ℝ≥0∞`.
* `stripN_lintegral_normSq_im_rpow`: the strip Parseval identity.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

open ModularForm

open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace AnalyticRankExpDecay.ThetaRankinSelberg

/-! ### Rays and the finite cusp decomposition -/

private lemma sl2_quotient_hInfty_eq_iff {γ₁ γ₂ : SL(2, ℤ)} :
    (QuotientGroup.mk (QuotientGroup.mk γ₁ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ hInftyPSL) =
      QuotientGroup.mk (QuotientGroup.mk γ₂ : PSL(2, ℤ)) ↔
    (γ₁⁻¹ 1 0 = γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = γ₂⁻¹ 1 1) ∨
      (γ₁⁻¹ 1 0 = -γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = -γ₂⁻¹ 1 1) := by
  rw [QuotientGroup.eq, hInftyPSL, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hval : (QuotientGroup.mk (γ₁⁻¹ * γ₂) : PSL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hn]
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
      (QuotientGroup.eq.mp hval) with h1 | hneg
    · have h3 : ModularGroup.T ^ n = γ₁⁻¹ * γ₂ := (eq_of_inv_mul_eq_one h1).symm
      have heq : γ₂⁻¹ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = ModularGroup.T ^ (-n) * γ₁⁻¹ := by rw [← h3, zpow_neg]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      exact Or.inl ⟨((congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans hrow.1).symm,
        ((congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans hrow.2).symm⟩
    · have h3 : -(γ₁⁻¹ * γ₂) = ModularGroup.T ^ n := by
        have hmul := (congrArg (γ₁⁻¹ * γ₂ * ·) hneg).symm
        rwa [← mul_assoc, mul_inv_cancel, one_mul, sl2_mul_neg, mul_one] at hmul
      have h4 : (γ₁⁻¹ * γ₂)⁻¹ = -(ModularGroup.T ^ (-n)) := by
        have hinv := congrArg Inv.inv h3
        rw [sl2_neg_inv, ← zpow_neg] at hinv
        exact neg_eq_iff_eq_neg.mp hinv
      have heq : γ₂⁻¹ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by
        calc γ₂⁻¹ = (γ₁⁻¹ * γ₂)⁻¹ * γ₁⁻¹ := by group
          _ = -(ModularGroup.T ^ (-n) * γ₁⁻¹) := by rw [h4, sl2_neg_mul]
      have hrow := T_zpow_mul_row_one (-n) γ₁⁻¹
      have hc0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq).trans (congrArg Neg.neg hrow.1)
      have hd0 := (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) heq).trans (congrArg Neg.neg hrow.2)
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · have hMT := mul_eq_T_zpow_of_inv_row_eq hc hd
      refine ⟨(γ₁⁻¹ * γ₂) 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, ← hMT, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · let Y : SL(2, ℤ) := -γ₂
      have hY_inv : Y⁻¹ = -γ₂⁻¹ := sl2_neg_inv γ₂
      have hMT := mul_eq_T_zpow_of_inv_row_eq (X := γ₁⁻¹) (Z := Y)
        (hc.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) hY_inv.symm))
        (hd.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) hY_inv.symm))
      refine ⟨(γ₁⁻¹ * Y) 0 1, ?_⟩
      rw [← QuotientGroup.mk_zpow, ← hMT, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        show (QuotientGroup.mk Y : PSL(2, ℤ)) = QuotientGroup.mk γ₂ from mk_neg γ₂]

private def sl2Bezout (c₀ d₀ : ℤ) (hcop : Nat.Coprime c₀.natAbs d₀.natAbs) : SL(2, ℤ) := by
  have hgcd : (Int.gcd c₀ d₀ : ℤ) = 1 :=
    mod_cast (show Nat.gcd c₀.natAbs d₀.natAbs = 1 from hcop)
  refine ⟨Matrix.of ![![Int.gcdB c₀ d₀, -Int.gcdA c₀ d₀], ![c₀, d₀]], ?_⟩
  simp only [Matrix.det_fin_two_of]
  linear_combination (Int.gcd_eq_gcd_ab c₀ d₀).symm.trans hgcd

/-- Chosen $\mathrm{SL}_2(\mathbb{Z})$ representative of a coset in $\mathrm{PSL}_2(\mathbb{Z}) /
H_\infty$. -/
@[expose]
def pslCosetRepSL2 (x : PSL(2, ℤ) ⧸ hInftyPSL) : SL(2, ℤ) :=
  Quotient.out x.out

/-- Projection of `pslCosetRepSL2 x` recovers `x.out`. -/
theorem pslCosetRepSL2_mk (x : PSL(2, ℤ) ⧸ hInftyPSL) :
    (QuotientGroup.mk (pslCosetRepSL2 x) : PSL(2, ℤ)) = x.out :=
  QuotientGroup.out_eq' x.out

private lemma pslCosetRepSL2_inv_coprime (x : PSL(2, ℤ) ⧸ hInftyPSL) :
    let δ : SL(2, ℤ) := (pslCosetRepSL2 x)⁻¹
    Nat.Coprime (δ 1 0).natAbs (δ 1 1).natAbs ∧ ((δ 1 0, δ 1 1) ≠ (0, 0)) := by
  intro δ
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_), fun h0 ↦ ?_⟩
  · rw [← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 0 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hcomb := dvd_sub (dvd_mul_of_dvd_right hd2 (δ 0 0)) (dvd_mul_of_dvd_right hd1 (δ 0 1))
    rwa [show δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 from hdet] at hcomb
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [h1, h2, mul_zero, mul_zero, sub_zero] at hdet
    omega

/-- Signed positive integer $\pm g$ indexed by a boolean sign bit. -/
@[expose]
def sgnInt (b : Bool) (g : ℕ) : ℤ := if b then (g : ℤ) else -(g : ℤ)

/-- Evaluation of `sgnInt` on `true`. -/
@[simp]
theorem sgnInt_true (g : ℕ) : sgnInt true g = (g : ℤ) := rfl

/-- Evaluation of `sgnInt` on `false`. -/
@[simp]
theorem sgnInt_false (g : ℕ) : sgnInt false g = -(g : ℤ) := rfl

lemma sgnInt_ne_zero (b : Bool) {g : ℕ} (hg : 0 < g) : sgnInt b g ≠ 0 := by
  cases b
  · exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hg.ne')
  · exact Int.natCast_ne_zero.mpr hg.ne'

lemma natAbs_sgnInt (b : Bool) (g : ℕ) : (sgnInt b g).natAbs = g := by
  cases b <;> simp

/-- Ray parameter structure for nonzero lattice vectors scaled by $M$ in the first coordinate. -/
@[ext]
structure PSLRay (M : ℕ) where
  /-- Sign bit distinguishing opposite primitive vectors. -/
  neg : Bool
  /-- Positive lattice greatest common divisor. -/
  gcdVal : PNat
  /-- Coset class in $\mathrm{PSL}_2(\mathbb{Z}) / H_\infty$. -/
  coset : PSL(2, ℤ) ⧸ hInftyPSL
  /-- Divisibility of the bottom-left entry by $M / \gcd(M, g)$. -/
  dvd_row : ((M / Nat.gcd M gcdVal.1 : ℕ) : ℤ) ∣ (pslCosetRepSL2 coset)⁻¹ 1 0

/-- Divisibility of `sgnInt b g * (δ 1 0)` by $M$ on `PSLRay M`. -/
theorem dvd_mul_row_of_ray {M : ℕ} (t : PSLRay M) :
    (M : ℤ) ∣ sgnInt t.neg t.gcdVal.1 * ((pslCosetRepSL2 t.coset)⁻¹ 1 0) := by
  have hM : (M : ℤ) = (Nat.gcd M t.gcdVal.1 : ℤ) * ((M / Nat.gcd M t.gcdVal.1 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left M t.gcdVal.1)).symm
  have hd1 : (Nat.gcd M t.gcdVal.1 : ℤ) ∣ sgnInt t.neg t.gcdVal.1 := by
    have hbase : (Nat.gcd M t.gcdVal.1 : ℤ) ∣ (t.gcdVal.1 : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right M t.gcdVal.1)
    cases t.neg
    · exact dvd_neg.mpr hbase
    · exact hbase
  rw [hM]
  exact mul_dvd_mul hd1 t.dvd_row

/-- Nonzero property of the ray map image. -/
theorem pslRayMap_ne_zero {M : ℕ} (t : PSLRay M) :
    (sgnInt t.neg t.gcdVal.1 * ((pslCosetRepSL2 t.coset)⁻¹ 1 0) / (M : ℤ),
      sgnInt t.neg t.gcdVal.1 * ((pslCosetRepSL2 t.coset)⁻¹ 1 1)) ≠ 0 := by
  let δ : SL(2, ℤ) := (pslCosetRepSL2 t.coset)⁻¹
  intro h0
  obtain ⟨h1, h2⟩ := Prod.mk.inj h0
  have hmul : sgnInt t.neg t.gcdVal.1 * (δ 1 0) = 0 := by
    have := Int.ediv_mul_cancel (dvd_mul_row_of_ray t)
    dsimp only [δ] at h1 ⊢
    rw [h1, zero_mul] at this
    exact this.symm
  have hs := sgnInt_ne_zero t.neg t.gcdVal.2
  exact (pslCosetRepSL2_inv_coprime t.coset).2 (Prod.ext
    ((mul_eq_zero.mp hmul).resolve_left hs) ((mul_eq_zero.mp h2).resolve_left hs))

/-- Map sending a ray parameter in `PSLRay M` to a nonzero pair in $\mathbb{Z}^2$. -/
@[expose]
def pslRayMap (M : ℕ) (t : PSLRay M) : {p : ℤ × ℤ // p ≠ 0} :=
  ⟨(sgnInt t.neg t.gcdVal.1 * ((pslCosetRepSL2 t.coset)⁻¹ 1 0) / (M : ℤ),
    sgnInt t.neg t.gcdVal.1 * ((pslCosetRepSL2 t.coset)⁻¹ 1 1)), pslRayMap_ne_zero t⟩

/-- Bijectivity of `pslRayMap M` for $M > 0$. -/
theorem pslRayMap_bijective (M : ℕ) (hM : 0 < M) : Function.Bijective (pslRayMap M) := by
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  refine ⟨?_, ?_⟩
  · rintro ⟨b₁, g₁, x₁, ht₁⟩ ⟨b₂, g₂, x₂, ht₂⟩ heq
    obtain ⟨hm_eq, hr_eq⟩ := Prod.mk.inj (Subtype.ext_iff.mp heq)
    let δ₁ : SL(2, ℤ) := (pslCosetRepSL2 x₁)⁻¹
    let δ₂ : SL(2, ℤ) := (pslCosetRepSL2 x₂)⁻¹
    have hmul₁ := Int.ediv_mul_cancel (dvd_mul_row_of_ray ⟨b₁, g₁, x₁, ht₁⟩)
    have hmul₂ := Int.ediv_mul_cancel (dvd_mul_row_of_ray ⟨b₂, g₂, x₂, ht₂⟩)
    have hm_eq' : sgnInt b₁ g₁.1 * δ₁ 1 0 / (M : ℤ) = sgnInt b₂ g₂.1 * δ₂ 1 0 / (M : ℤ) := hm_eq
    have hc_eq : sgnInt b₁ g₁.1 * δ₁ 1 0 = sgnInt b₂ g₂.1 * δ₂ 1 0 := by
      dsimp only [δ₁, δ₂] at hmul₁ hmul₂ hm_eq' ⊢
      rw [← hmul₁, ← hmul₂, hm_eq']
    obtain ⟨hcop₁, hne₁⟩ := pslCosetRepSL2_inv_coprime x₁
    obtain ⟨hcop₂, _⟩ := pslCosetRepSL2_inv_coprime x₂
    have hg_eq : g₁.1 = g₂.1 := by
      have hg₁ : Nat.gcd (sgnInt b₁ g₁.1 * δ₁ 1 0).natAbs (sgnInt b₁ g₁.1 * δ₁ 1 1).natAbs =
          g₁.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₁.gcd_eq_one,
          mul_one]
      have hg₂ : Nat.gcd (sgnInt b₂ g₂.1 * δ₂ 1 0).natAbs (sgnInt b₂ g₂.1 * δ₂ 1 1).natAbs =
          g₂.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₂.gcd_eq_one,
          mul_one]
      exact hg₁.symm.trans
        ((congrArg₂ (fun a b : ℤ ↦ Nat.gcd a.natAbs b.natAbs) hc_eq hr_eq).trans hg₂)
    have hg_sub : g₁ = g₂ := Subtype.ext hg_eq
    subst hg_sub
    have hs_ne := sgnInt_ne_zero b₁ g₁.2
    by_cases hb : b₁ = b₂
    · subst hb
      have hu_eq : δ₁ 1 0 = δ₂ 1 0 := mul_left_cancel₀ hs_ne hc_eq
      have hv_eq : δ₁ 1 1 = δ₂ 1 1 := mul_left_cancel₀ hs_ne hr_eq
      have hx_eq : x₁ = x₂ := by
        rw [← QuotientGroup.out_eq' x₁, ← QuotientGroup.out_eq' x₂, ← pslCosetRepSL2_mk x₁,
          ← pslCosetRepSL2_mk x₂]
        exact sl2_quotient_hInfty_eq_iff.mpr (Or.inl ⟨hu_eq, hv_eq⟩)
      subst hx_eq
      rfl
    · have hs_neg : sgnInt b₂ g₁.1 = -sgnInt b₁ g₁.1 := by
        cases b₁ <;> cases b₂ <;> simp_all
      change sgnInt b₁ g₁.1 * δ₁ 1 1 = sgnInt b₂ g₁.1 * δ₂ 1 1 at hr_eq
      rw [hs_neg, neg_mul] at hc_eq hr_eq
      have hu_neg : δ₁ 1 0 = -δ₂ 1 0 := mul_left_cancel₀ hs_ne (by linarith)
      have hv_neg : δ₁ 1 1 = -δ₂ 1 1 := mul_left_cancel₀ hs_ne (by linarith)
      have hx_eq : x₁ = x₂ := by
        rw [← QuotientGroup.out_eq' x₁, ← QuotientGroup.out_eq' x₂, ← pslCosetRepSL2_mk x₁,
          ← pslCosetRepSL2_mk x₂]
        exact sl2_quotient_hInfty_eq_iff.mpr (Or.inr ⟨hu_neg, hv_neg⟩)
      subst hx_eq
      have h10 : (pslCosetRepSL2 x₁)⁻¹ 1 0 = -(pslCosetRepSL2 x₁)⁻¹ 1 0 := hu_neg
      have h11 : (pslCosetRepSL2 x₁)⁻¹ 1 1 = -(pslCosetRepSL2 x₁)⁻¹ 1 1 := hv_neg
      exact False.elim (hne₁ (Prod.ext (by omega) (by omega)))
  · intro p
    let g : ℕ := Nat.gcd (p.1.1 * (M : ℤ)).natAbs p.1.2.natAbs
    have hg_pos : 0 < g := by
      by_cases hm : p.1.1 = 0
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr fun hr ↦ p.2 (Prod.ext hm hr))
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (mul_ne_zero hm hM0))
    let c₀ : ℤ := (p.1.1 * (M : ℤ)) / (g : ℤ)
    let d₀ : ℤ := p.1.2 / (g : ℤ)
    have hc_eq : (g : ℤ) * c₀ = p.1.1 * (M : ℤ) :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hd_eq : (g : ℤ) * d₀ = p.1.2 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop : Nat.Coprime c₀.natAbs d₀.natAbs := by
      have h1 : g * Nat.gcd c₀.natAbs d₀.natAbs = g := by
        rw [← Nat.gcd_mul_left,
          show g * c₀.natAbs = (p.1.1 * (M : ℤ)).natAbs by
            rw [← hc_eq, Int.natAbs_mul, Int.natAbs_natCast],
          show g * d₀.natAbs = p.1.2.natAbs by
            rw [← hd_eq, Int.natAbs_mul, Int.natAbs_natCast]]
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
    have hMg_dvd : ((M / Nat.gcd M g : ℕ) : ℤ) ∣ c₀ := by
      have hcop_Mg : Nat.Coprime (M / Nat.gcd M g) (g / Nat.gcd M g) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left g hM)
      have hdiv_nat : (M / Nat.gcd M g) ∣ (g / Nat.gcd M g) * c₀.natAbs := by
        have hnat : g * c₀.natAbs = p.1.1.natAbs * M := by
          have := congrArg Int.natAbs hc_eq
          simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
        have hd_pos : 0 < Nat.gcd M g := Nat.gcd_pos_of_pos_left g hM
        have hnat' : (g / Nat.gcd M g) * c₀.natAbs = p.1.1.natAbs * (M / Nat.gcd M g) := by
          apply Nat.eq_of_mul_eq_mul_left hd_pos
          calc Nat.gcd M g * ((g / Nat.gcd M g) * c₀.natAbs)
              = (Nat.gcd M g * (g / Nat.gcd M g)) * c₀.natAbs := by ring
            _ = g * c₀.natAbs := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right M g)]
            _ = p.1.1.natAbs * M := hnat
            _ = p.1.1.natAbs * (Nat.gcd M g * (M / Nat.gcd M g)) := by
                rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left M g)]
            _ = Nat.gcd M g * (p.1.1.natAbs * (M / Nat.gcd M g)) := by ring
        exact ⟨p.1.1.natAbs, by rw [hnat', mul_comm]⟩
      exact Int.natCast_dvd.mpr (hcop_Mg.dvd_of_dvd_mul_left hdiv_nat)
    let γ₀ : SL(2, ℤ) := sl2Bezout c₀ d₀ hcop
    let x : PSL(2, ℤ) ⧸ hInftyPSL := QuotientGroup.mk (QuotientGroup.mk γ₀⁻¹ : PSL(2, ℤ))
    have hrow := sl2_quotient_hInfty_eq_iff.mp (by
      rw [pslCosetRepSL2_mk x, QuotientGroup.out_eq' x] :
      (QuotientGroup.mk (QuotientGroup.mk γ₀⁻¹ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ hInftyPSL) =
        QuotientGroup.mk (QuotientGroup.mk (pslCosetRepSL2 x) : PSL(2, ℤ)))
    rw [inv_inv, show γ₀ 1 0 = c₀ from rfl, show γ₀ 1 1 = d₀ from rfl] at hrow
    rcases hrow with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · refine ⟨⟨true, ⟨g, hg_pos⟩, x, h10 ▸ hMg_dvd⟩, Subtype.ext ?_⟩
      change (sgnInt true g * ((pslCosetRepSL2 x)⁻¹ 1 0) / (M : ℤ),
        sgnInt true g * ((pslCosetRepSL2 x)⁻¹ 1 1)) = p.1
      rw [sgnInt_true, ← h10, hc_eq, Int.mul_ediv_cancel _ hM0, ← h11, hd_eq]
    · refine ⟨⟨false, ⟨g, hg_pos⟩, x, dvd_neg.mp (by rw [← h10]; exact hMg_dvd)⟩, Subtype.ext ?_⟩
      change (sgnInt false g * ((pslCosetRepSL2 x)⁻¹ 1 0) / (M : ℤ),
        sgnInt false g * ((pslCosetRepSL2 x)⁻¹ 1 1)) = p.1
      have h10' : (pslCosetRepSL2 x)⁻¹ 1 0 = -c₀ := by omega
      have h11' : (pslCosetRepSL2 x)⁻¹ 1 1 = -d₀ := by omega
      rw [sgnInt_false, h10', h11', neg_mul_neg, neg_mul_neg, hc_eq, Int.mul_ediv_cancel _ hM0,
        hd_eq]

/-- Bijection between `PSLRay M` and nonzero lattice pairs in $\mathbb{Z}^2 \setminus \{0\}$. -/
@[expose]
def pslRayEquiv (M : ℕ) (hM : 0 < M) : PSLRay M ≃ {p : ℤ × ℤ // p ≠ 0} :=
  Equiv.ofBijective (pslRayMap M) (pslRayMap_bijective M hM)

/-- Finite quotient group $\mathrm{PSL}_2(\mathbb{Z}) / \overline{\Gamma}(N)$. -/
abbrev finiteQuotGammaN (N : ℕ) := PSL(2, ℤ) ⧸ gammaNProj N

/-- Quotient homomorphism $\mathrm{PSL}_2(\mathbb{Z}) \to \mathrm{PSL}_2(\mathbb{Z}) /
\overline{\Gamma}(N)$. -/
@[expose]
def finiteQuotGammaNHom (N : ℕ) : PSL(2, ℤ) →* finiteQuotGammaN N :=
  QuotientGroup.mk' (gammaNProj N)

/-- Image of $H_\infty$ in the finite quotient $\mathrm{PSL}_2(\mathbb{Z}) /
\overline{\Gamma}(N)$. -/
@[expose]
def finiteHInftyGammaN (N : ℕ) : Subgroup (finiteQuotGammaN N) :=
  hInftyPSL.map (finiteQuotGammaNHom N)

/-- Finiteness of `finiteQuotGammaN N` for $N \ge 1$. -/
theorem finite_finiteQuotGammaN (N : ℕ) [NeZero N] : Finite (finiteQuotGammaN N) := by
  have : (CongruenceSubgroup.Gamma N).FiniteIndex := inferInstance
  have : ((CongruenceSubgroup.Gamma N).withCenter).FiniteIndex := inferInstance
  let f : (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter) → finiteQuotGammaN N := fun q ↦
    finiteQuotGammaNHom N (QuotientGroup.mk q.out)
  refine Finite.of_surjective f fun y ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (gammaNProj N) y
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℤ)) g
  refine ⟨QuotientGroup.mk γ, ?_⟩
  dsimp only [f, finiteQuotGammaNHom]
  have hmem : γ⁻¹ * (QuotientGroup.mk γ :
      SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter).out ∈
      (CongruenceSubgroup.Gamma N).withCenter := QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  obtain ⟨γ', hγ', hsign⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hmem
  symm
  refine QuotientGroup.eq.mpr (Subgroup.mem_map.mpr ⟨γ', hγ', ?_⟩)
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul]
  rcases hsign with h1 | hneg
  · rw [h1]
  · rw [hneg, mk_neg]

/-- Chosen $\mathrm{SL}_2(\mathbb{Z})$ cusp representative for a finite coset $r$. -/
@[expose]
def cuspRepSL2 {N : ℕ} (r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N) : SL(2, ℤ) :=
  Quotient.out (Quotient.out r.out)

/-- Projection of `cuspRepSL2 r` recovers `r.out`. -/
theorem cuspRepSL2_mk {N : ℕ} (r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N) :
    finiteQuotGammaNHom N (QuotientGroup.mk (cuspRepSL2 r)) = r.out := by
  dsimp only [cuspRepSL2, finiteQuotGammaNHom]
  change QuotientGroup.mk (QuotientGroup.mk (Quotient.out (Quotient.out r.out)) : PSL(2, ℤ)) =
    r.out
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq']

/-- Underlying map of the decomposition of $\mathrm{PSL}_2(\mathbb{Z}) / H_\infty$. -/
@[expose]
def pslHInftyDecompMap (N : ℕ)
    (rc : (finiteQuotGammaN N ⧸ finiteHInftyGammaN N) × (gammaNProj N ⧸ hInftyGammaN N)) :
    PSL(2, ℤ) ⧸ hInftyPSL :=
  QuotientGroup.mk ((QuotientGroup.mk (cuspRepSL2 rc.1) : PSL(2, ℤ)) * (rc.2.out : PSL(2, ℤ)))

/-- Bijectivity of `pslHInftyDecompMap N`. -/
theorem pslHInftyDecompMap_bijective (N : ℕ) : Function.Bijective (pslHInftyDecompMap N) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq
    have hmem : ((QuotientGroup.mk (cuspRepSL2 r₁) : PSL(2, ℤ)) * (c₁.out : PSL(2, ℤ)))⁻¹ *
        ((QuotientGroup.mk (cuspRepSL2 r₂) : PSL(2, ℤ)) * (c₂.out : PSL(2, ℤ))) ∈ hInftyPSL :=
      QuotientGroup.eq.mp heq
    have hq_mem : r₁.out⁻¹ * r₂.out ∈ finiteHInftyGammaN N := by
      have h1 := Subgroup.mem_map_of_mem (finiteQuotGammaNHom N) hmem
      simp only [map_mul, map_inv, cuspRepSL2_mk,
        show finiteQuotGammaNHom N (c₁.out : PSL(2, ℤ)) = 1 from
          (QuotientGroup.eq_one_iff _).mpr c₁.out.2,
        show finiteQuotGammaNHom N (c₂.out : PSL(2, ℤ)) = 1 from
          (QuotientGroup.eq_one_iff _).mpr c₂.out.2,
        mul_one] at h1
      exact h1
    have hr : r₁ = r₂ := by
      rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂]
      exact QuotientGroup.eq.mpr hq_mem
    subst hr
    have hc_mem : (c₁.out : PSL(2, ℤ))⁻¹ * (c₂.out : PSL(2, ℤ)) ∈ hInftyPSL := by
      simpa [mul_assoc] using hmem
    have hc : c₁ = c₂ := by
      rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂]
      refine QuotientGroup.eq.mpr ?_
      dsimp only [hInftyGammaN]
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      exact hc_mem
    exact Prod.ext rfl hc
  · intro x
    let g : PSL(2, ℤ) := x.out
    let r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N :=
      QuotientGroup.mk (finiteQuotGammaNHom N g)
    have hq : r.out⁻¹ * finiteQuotGammaNHom N g ∈ finiteHInftyGammaN N :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' r)
    obtain ⟨h, hh, hhq⟩ := Subgroup.mem_map.mp hq
    have hker : (QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ))⁻¹ * g * h⁻¹ ∈ gammaNProj N := by
      rw [← QuotientGroup.eq_one_iff]
      change finiteQuotGammaNHom N _ = 1
      rw [map_mul, map_mul, map_inv, map_inv, cuspRepSL2_mk, hhq, mul_inv_cancel]
    let γ : gammaNProj N := ⟨(QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ))⁻¹ * g * h⁻¹, hker⟩
    let c : gammaNProj N ⧸ hInftyGammaN N := QuotientGroup.mk γ
    refine ⟨(r, c), ?_⟩
    have hc_mem : (γ : PSL(2, ℤ))⁻¹ * (c.out : PSL(2, ℤ)) ∈ hInftyPSL := by
      have h1 := QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
      dsimp only [hInftyGammaN] at h1
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h1
      exact h1
    dsimp only [pslHInftyDecompMap]
    rw [← QuotientGroup.out_eq' x]
    refine QuotientGroup.eq.mpr ?_
    have hid : ((QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ)) * (c.out : PSL(2, ℤ)))⁻¹ * g =
        ((γ : PSL(2, ℤ))⁻¹ * (c.out : PSL(2, ℤ)))⁻¹ * h := by
      change ((QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ)) * (c.out : PSL(2, ℤ)))⁻¹ * g =
        (((QuotientGroup.mk (cuspRepSL2 r) : PSL(2, ℤ))⁻¹ * g * h⁻¹)⁻¹ * (c.out : PSL(2, ℤ)))⁻¹ * h
      group
    rw [hid]
    exact hInftyPSL.mul_mem (hInftyPSL.inv_mem hc_mem) hh

/-- Decomposition of $\mathrm{PSL}_2(\mathbb{Z}) / H_\infty$ into finite cusp classes times
$\overline{\Gamma}(N) / H_{\infty, N}$. -/
@[expose]
def pslHInftyDecompEquiv (N : ℕ) :
    (finiteQuotGammaN N ⧸ finiteHInftyGammaN N) × (gammaNProj N ⧸ hInftyGammaN N) ≃
      PSL(2, ℤ) ⧸ hInftyPSL :=
  Equiv.ofBijective (pslHInftyDecompMap N) (pslHInftyDecompMap_bijective N)

/-- The ray divisibility condition depends only on the finite cusp class `r`. -/
theorem ray_dvd_iff_cuspRep {N M : ℕ} (hMN : M ∣ N) (g : ℕ)
    (r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N) (c : gammaNProj N ⧸ hInftyGammaN N) :
    ((M / Nat.gcd M g : ℕ) : ℤ) ∣ (pslCosetRepSL2 (pslHInftyDecompEquiv N (r, c)))⁻¹ 1 0 ↔
      ((M / Nat.gcd M g : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 := by
  obtain ⟨γN, hγN, hγN_mk⟩ := Subgroup.mem_map.mp c.out.2
  rw [QuotientGroup.mk'_apply] at hγN_mk
  have hmk_eq :
      (QuotientGroup.mk (QuotientGroup.mk (pslCosetRepSL2 (pslHInftyDecompEquiv N (r, c))) :
        PSL(2, ℤ)) : PSL(2, ℤ) ⧸ hInftyPSL) =
      QuotientGroup.mk (QuotientGroup.mk (cuspRepSL2 r * γN) : PSL(2, ℤ)) := by
    rw [pslCosetRepSL2_mk, QuotientGroup.out_eq', QuotientGroup.mk_mul, hγN_mk]
    rfl
  have hrow := sl2_quotient_hInfty_eq_iff.mp hmk_eq
  have hmodN : ((cuspRepSL2 r * γN)⁻¹ 1 0 : ZMod N) = ((cuspRepSL2 r)⁻¹ 1 0 : ZMod N) := by
    rw [mul_inv_rev, sl2_mul_entry]
    obtain ⟨_, _, h10, h11⟩ := Gamma_mem.mp ((CongruenceSubgroup.Gamma N).inv_mem hγN)
    push_cast
    rw [h10, h11]
    ring
  have hdvd_M : ((M / Nat.gcd M g : ℕ) : ℤ) ∣ (N : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M g)).trans hMN)
  have hiff_N : ((M / Nat.gcd M g : ℕ) : ℤ) ∣ (cuspRepSL2 r * γN)⁻¹ 1 0 ↔
      ((M / Nat.gcd M g : ℕ) : ℤ) ∣ (cuspRepSL2 r)⁻¹ 1 0 := by
    have hsub : (N : ℤ) ∣ (cuspRepSL2 r * γN)⁻¹ 1 0 - (cuspRepSL2 r)⁻¹ 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmodN, sub_self]
    have hsub' := dvd_trans hdvd_M hsub
    exact ⟨fun h ↦ by simpa using dvd_sub h hsub', fun h ↦ by simpa using dvd_add h hsub'⟩
  rcases hrow with ⟨h10, _⟩ | ⟨h10, _⟩
  · rw [h10]; exact hiff_N
  · rw [h10, dvd_neg]; exact hiff_N

/-- Imaginary-part formula for the inverse of a decomposed coset representative. -/
theorem decomp_inv_im_eq {N : ℕ} (r : finiteQuotGammaN N ⧸ finiteHInftyGammaN N)
    (c : gammaNProj N ⧸ hInftyGammaN N) (w : ℍ) :
    (((pslHInftyDecompEquiv N (r, c)).out)⁻¹ • w).im =
      (((c.out : gammaNProj N)⁻¹ : PSL(2, ℤ)) • ((cuspRepSL2 r)⁻¹ • w)).im := by
  let x := pslHInftyDecompEquiv N (r, c)
  let σ : PSL(2, ℤ) := QuotientGroup.mk (cuspRepSL2 r)
  have hmem : (σ * (c.out : PSL(2, ℤ)))⁻¹ * x.out ∈ hInftyPSL :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hxinv : x.out⁻¹ = (QuotientGroup.mk (ModularGroup.T ^ (-m)) : PSL(2, ℤ)) *
      ((c.out : PSL(2, ℤ))⁻¹ * σ⁻¹) := by
    have h1 : x.out =
        (σ * (c.out : PSL(2, ℤ))) * (QuotientGroup.mk (ModularGroup.T ^ m) : PSL(2, ℤ)) := by
      rw [QuotientGroup.mk_zpow, hm]
      group
    rw [h1, mul_inv_rev, mul_inv_rev, ← QuotientGroup.mk_inv, ← zpow_neg]
  rw [hxinv, mul_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul,
    UpperHalfPlane.vadd_im, mul_smul, show σ⁻¹ • w = (cuspRepSL2 r)⁻¹ • w by
      dsimp only [σ]; rw [← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul]]

/-! ### Slashed cusp forms and the strip Parseval integral -/

/-- Slashing a $\Gamma_1(N)$ cusp form by $\sigma \in \mathrm{SL}_2(\mathbb{Z})$ produces a cusp
form for the normal subgroup $\Gamma(N)$. -/
@[expose]
def gammaSlashCusp {N : ℕ} {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (σ : SL(2, ℤ)) : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) k :=
  CuspForm.mcast rfl (CuspForm.translate (f.restrict (Subgroup.map_mono (Gamma_le_Gamma1 N)))
    (mapGL ℝ σ)) (Gamma_map_inv_conjAct_eq N σ).symm

/-- Pointwise evaluation of `gammaSlashCusp f σ`. -/
@[simp]
theorem coe_gammaSlashCusp {N : ℕ} {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (σ : SL(2, ℤ)) (z : ℍ) : (gammaSlashCusp f σ) z = (⇑f ∣[k] σ) z :=
  (CuspForm.mcast_apply rfl _ _ z).trans (congr_fun (CuspForm.coe_translate _ _) z)

/-- Absolute summability of the squared-norm period-$N$ $q$-expansion Dirichlet series of a
$\Gamma(N)$ cusp form on $\mathrm{Re}(w) > k$. -/
theorem LSeriesSummable_norm_sq_gamma_cusp {N : ℕ} [NeZero N] {k : ℕ}
    (g : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) (k : ℤ))
    {w : ℂ} (hw : (k : ℝ) < w.re) :
    LSeriesSummable (fun n : ℕ ↦ ((‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 : ℝ) : ℂ)) w := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le g
  rw [CongruenceSubgroup.strictWidthInfty_Gamma] at hC
  have hC_nn : 0 ≤ C := by
    have h1 := hC 1
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1
  have hbigO : (fun n : ℕ ↦
      ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion (N : ℝ) g).coeff m‖ ^ 2 : ℝ) : ℂ)‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (k : ℝ) := by
    refine IsBigO.of_bound (C * (2 : ℝ) ^ k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    have hnorm_sum : ∑ m ∈ Finset.Icc 1 n, ‖((‖(qExpansion (N : ℝ) g).coeff m‖ ^ 2 : ℝ) : ℂ)‖ =
        ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion (N : ℝ) g).coeff m‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hle1 : ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion (N : ℝ) g).coeff m‖ ^ 2 ≤
        C * ((n + 1 : ℕ) : ℝ) ^ k :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hC (n + 1))
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) from mod_cast hn]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k :=
      (pow_le_pow_left₀ (by positivity) h2n k).trans_eq (mul_pow 2 (n : ℝ) k)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), hnorm_sum,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_natCast]
    calc ∑ m ∈ Finset.Icc 1 n, ‖(qExpansion (N : ℝ) g).coeff m‖ ^ 2
        ≤ C * ((2 : ℝ) ^ k * (n : ℝ) ^ k) := hle1.trans (mul_le_mul_of_nonneg_left hpow hC_nn)
      _ = C * (2 : ℝ) ^ k * (n : ℝ) ^ k := by ring
  exact LSeriesSummable_of_sum_norm_bigO hbigO (Nat.cast_nonneg k) hw

/-- Positive Lebesgue integral $\int_0^\infty t^{a - 1} e^{-r t}\,dt = r^{-a}\Gamma(a)$ in
`ℝ≥0∞`. -/
theorem lintegral_ofReal_rpow_mul_exp_neg {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (TauCeti.mellinConvergent_exp_neg_mul hr (z := (a : ℂ)) (by simpa using ha)).norm
      (fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le]

@[expose] def mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

lemma continuous_mkReIm {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ mkReIm x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I
  fun_prop

/-- Strip-$N$ Parseval and Gamma integral for a $\Gamma(N)$ cusp form $g$ of weight $k$. -/
theorem stripN_lintegral_normSq_im_rpow {N : ℕ} [NeZero N] {k : ℕ}
    (g : CuspForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) (k : ℤ))
    {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ z in openStrip N,
        ENNReal.ofReal (Complex.normSq (g z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ENNReal.ofReal ((N : ℝ) * ((4 * Real.pi / (N : ℝ)) ^ (-(σ + (k : ℝ) - 1)) *
        Real.Gamma (σ + (k : ℝ) - 1) *
        ∑' n : ℕ, ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNper : (N : ℝ) ∈ ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictPeriods := by
    have h := ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [CongruenceSubgroup.strictWidthInfty_Gamma] at h
  have hcoeff0 := CuspFormClass.qExpansion_coeff_zero g hN_pos hNper
  let Spos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  let mkH : Spos → ℍ := fun p ↦ mkReIm p.1.1 p.2
  have hmkH_cont : Continuous mkH := by
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous fun p : Spos ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    fun_prop
  let Fprod : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if hp : p ∈ Spos then
    ENNReal.ofReal (‖g (mkH ⟨p, hp⟩)‖ ^ 2 * p.2 ^ (σ + (k : ℝ) - 2)) else 0
  have hFprod_meas : Measurable Fprod := by
    have hg_sub : Measurable fun p : {p : ℝ × ℝ | 0 < p.2} ↦
        ENNReal.ofReal (‖g (mkH p)‖ ^ 2 * p.1.2 ^ (σ + (k : ℝ) - 2)) := by
      have hy_cont : Continuous fun p : Spos ↦ p.1.2 :=
        continuous_snd.comp (continuous_subtype_val (p := fun q : ℝ × ℝ ↦ 0 < q.2))
      exact ENNReal.measurable_ofReal.comp ((((ModularFormClass.continuous g).comp
        hmkH_cont).norm.pow 2).mul (hy_cont.rpow_const fun p ↦ Or.inl p.2.ne')).measurable
    exact Measurable.dite hg_sub measurable_const
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
        continuous_snd).measurableSet
  have hdens_eq : ∀ z : ℍ,
      (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (z.im ^ (-2 : ℝ)) :=
    fun z ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg z.im_pos.le]
      norm_num
  have hmeas_dens :
      Measurable (fun z : ℍ ↦ (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    rw [funext hdens_eq]
    exact ENNReal.measurable_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero).measurable
  have hmeas_int :
      Measurable (fun z : ℍ ↦ ENNReal.ofReal (Complex.normSq (g z) * z.im ^ (σ + (k : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp (ModularFormClass.continuous g)).mul
        (UpperHalfPlane.continuous_im.rpow_const fun z ↦ Or.inl z.im_ne_zero)).measurable
  have hvol : ∫⁻ z in openStrip N,
        ENNReal.ofReal (Complex.normSq (g z) * z.im ^ (σ + (k : ℝ))) ∂(volume : Measure ℍ) =
      ∫⁻ p in Ioo (0 : ℝ) (N : ℝ) ×ˢ Ioi (0 : ℝ), Fprod p ∂(volume : Measure (ℝ × ℝ)) := by
    rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_dens
      hmeas_int (measurableSet_openStrip N)]
    let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe,
        by rw [UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap]⟩
    let Φ : ℂ → ℝ≥0∞ := fun z ↦ Fprod (Complex.measurableEquivRealProd z)
    have hpt : ∀ z : ℍ, (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (Complex.normSq (g z) * z.im ^ (σ + (k : ℝ))) = Φ (z : ℂ) := fun z ↦ by
      have hy : 0 < z.im := z.im_pos
      have hz_mem : (z.re, z.im) ∈ Spos := hy
      have hz_eq : mkH ⟨(z.re, z.im), hz_mem⟩ = z := UpperHalfPlane.ext (UpperHalfPlane.re_add_im z)
      rw [hdens_eq z, ← ENNReal.ofReal_mul (by positivity)]
      simp only [Φ, Fprod, Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, hz_mem, ↓reduceDIte, hz_eq, Complex.normSq_eq_norm_sq]
      congr 1
      rw [show z.im ^ (-2 : ℝ) * (‖g z‖ ^ 2 * z.im ^ (σ + (k : ℝ))) =
          ‖g z‖ ^ 2 * (z.im ^ (-2 : ℝ) * z.im ^ (σ + (k : ℝ))) by ring, ← Real.rpow_add hy]
      congr 2; ring
    trans ∫⁻ z in openStrip N, Φ (z : ℂ) ∂(volume.comap UpperHalfPlane.coe)
    · exact lintegral_congr hpt
    rw [hmp.setLIntegral_comp_emb UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
        Φ (openStrip N),
      Measure.restrict_restrict
        (UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
          (measurableSet_openStrip N)),
      Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
      show UpperHalfPlane.coe '' openStrip N =
        Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) (N : ℝ) ×ˢ Ioi (0 : ℝ)) from
        Set.ext fun z ↦ ⟨fun ⟨τ, hτ, hcoe⟩ ↦ hcoe ▸ ⟨hτ, τ.im_pos⟩,
          fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩]
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding Fprod _
  rw [hvol, Measure.volume_eq_prod, setLIntegral_prod_symm _ hFprod_meas.aemeasurable]
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) (N : ℝ), Fprod (x, y) =
      ENNReal.ofReal ((N : ℝ) * y ^ (σ + (k : ℝ) - 2)) * ∑' n : ℕ, ENNReal.ofReal
        (‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y / (N : ℝ)))) := by
    intro y (hy : 0 < y)
    have hcont_x : Continuous fun x : ℝ ↦ ‖g (mkReIm x hy)‖ ^ 2 :=
      ((ModularFormClass.continuous g).comp (continuous_mkReIm hy)).norm.pow 2
    have hcongr_x : ∀ x : ℝ, Fprod (x, y) =
        ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)) * ENNReal.ofReal (‖g (mkReIm x hy)‖ ^ 2) := by
      intro x
      have hmem : (x, y) ∈ Spos := hy
      simp only [Fprod, hmem, ↓reduceDIte, mkH]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    simp_rw [hcongr_x]
    rw [lintegral_const_mul (ENNReal.ofReal (y ^ (σ + (k : ℝ) - 2)))
      (f := fun x : ℝ ↦ ENNReal.ofReal (‖g (mkReIm x hy)‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hcont_x.measurable),
      setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_x.integrableOn_Ioc
        (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le hN_pos.le]
    have hparseval := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp (f := g)
      hN_pos (SlashInvariantFormClass.periodic_comp_ofComplex g hNper)
      (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) hy
    have hint_eq : (∫ x in (0 : ℝ)..(N : ℝ), ‖g (mkReIm x hy)‖ ^ 2) =
        (N : ℝ) * ∑' n : ℕ, ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y / (N : ℝ))) := by
      have h1 := congrArg ((N : ℝ) * ·) hparseval.tsum_eq
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h1
      exact h1.symm
    rw [hint_eq, ENNReal.ofReal_mul hN_pos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _), mul_comm (y ^ (σ + (k : ℝ) - 2)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hparseval.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hinner y hy]
  have hpull : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal ((N : ℝ) * y ^ (σ + (k : ℝ) - 2)) *
        (∑' n : ℕ, ENNReal.ofReal (‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 *
          Real.exp (-(4 * Real.pi * (n : ℝ) * y / (N : ℝ))))) =
      ∑' n : ℕ, ENNReal.ofReal ((N : ℝ) * ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) / (N : ℝ) * y)))) := by
    intro y (hy : 0 < y)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hpull y hy,
    lintegral_tsum fun n ↦ by fun_prop]
  have hsk_pos : 0 < σ + (k : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmode : ∀ n : ℕ, (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
      ((N : ℝ) * ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 *
        (y ^ (σ + (k : ℝ) - 2) * Real.exp (-(4 * Real.pi * (n : ℝ) / (N : ℝ) * y))))) =
      ENNReal.ofReal (((N : ℝ) * ((4 * Real.pi / (N : ℝ)) ^ (-(σ + (k : ℝ) - 1)) *
        Real.Gamma (σ + (k : ℝ) - 1))) *
        (‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)))) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h4piN : 0 < 4 * Real.pi / (N : ℝ) := by positivity
      have hr : 0 < 4 * Real.pi * (n : ℝ) / (N : ℝ) := by positivity
      simp_rw [show σ + (k : ℝ) - 2 = (σ + (k : ℝ) - 1) - 1 by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) * ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2)]
      rw [lintegral_const_mul _ (f := fun y : ℝ ↦ ENNReal.ofReal
          (y ^ ((σ + (k : ℝ) - 1) - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) / (N : ℝ) * y))))
          (by fun_prop),
        lintegral_ofReal_rpow_mul_exp_neg hsk_pos hr, ← ENNReal.ofReal_mul (by positivity),
        show 4 * Real.pi * (n : ℝ) / (N : ℝ) = (4 * Real.pi / (N : ℝ)) * (n : ℝ) by ring,
        Real.mul_rpow h4piN.le hn_pos.le]
      congr 1; ring
  rw [tsum_congr hmode]
  have hsum_ls : Summable fun n : ℕ ↦
      ‖(qExpansion (N : ℝ) g).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + (k : ℝ) - 1)) := by
    have hw : (k : ℝ) < ((σ + (k : ℝ) - 1 : ℝ) : ℂ).re := by simp only [ofReal_re]; linarith
    refine (LSeriesSummable_norm_sq_gamma_cusp g hw).norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hcoeff0]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_ls.mul_left _), tsum_mul_left]
  congr 1; ring

end AnalyticRankExpDecay.ThetaRankinSelberg

end

end
