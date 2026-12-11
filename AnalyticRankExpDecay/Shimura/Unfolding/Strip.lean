/- This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0). -/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.Tactic.TypeStar

/-!
# The vertical strip and the parabolic subgroup

The parabolic subgroup `Γ_∞ = ⟨T⟩` and its image in `PSL₂(ℤ)`, the vertical strip
`{0 < Re z ≤ 1}` as a fundamental domain of `Γ_∞`, the strip integral in the coordinates `(x, y)`
with the density `y⁻²`, and the criterion for two elements of `SL₂(ℤ)` to differ by an element of
`±Γ_∞`.

## Main definitions

* `gammaInfty`, `pslGammaInfty`, `pslGamma0`: the subgroups.

## Main results

* `isFundamentalDomain_verticalStrip_Ioc`: the strip is a fundamental domain of `pslGammaInfty`.
* `pslMk_mul_inv_mem_pslGammaInfty_iff`: two elements of `SL₂(ℤ)` differ by `±Γ_∞` iff their
  bottom rows agree up to sign.
* `integrableOn_verticalStrip_iff`, `setIntegral_verticalStrip_eq`: integrability and integrals
  over the strip in coordinates.
* `setIntegral_strip_prod_swap`: Fubini on the strip.
-/

@[expose] public section

open Complex CongruenceSubgroup Filter Function MeasureTheory Set Subgroup

open Matrix hiding one_zpow zpow_neg

open Matrix.SpecialLinearGroup

open UpperHalfPlane hiding I

open scoped MatrixGroups NNReal Pointwise Real Topology

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Unfolding

/-- `Γ_∞ = ⟨T⟩`. -/
def gammaInfty : Subgroup SL(2, ℤ) :=
  Subgroup.zpowers ModularGroup.T

/-- The image of `Γ_∞` in `PSL₂(ℤ)`. -/
def pslGammaInfty : Subgroup PSL(2, ℤ) :=
  gammaInfty.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

/-- The image of `Γ₀(N)` in `PSL₂(ℤ)`. -/
def pslGamma0 (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

theorem gammaInfty_le_gamma0 (N : ℕ) : gammaInfty ≤ Gamma0 N :=
  Subgroup.zpowers_le.mpr (by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [ModularGroup.coe_T])

theorem pslGammaInfty_le_pslGamma0 (N : ℕ) : pslGammaInfty ≤ pslGamma0 N :=
  Subgroup.map_mono (gammaInfty_le_gamma0 N)

theorem mem_pslGammaInfty_iff {g : PSL(2, ℤ)} :
    g ∈ pslGammaInfty ↔ ∃ n : ℤ, g = (ModularGroup.T ^ n : PSL(2, ℤ)) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨ModularGroup.T ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, rfl⟩

/-- The vertical strip `{z : ℍ | z.re ∈ Set.Ioc 0 1}` is a fundamental domain for the
image of `Γ_∞ = ⟨T⟩` in `PSL(2, ℤ)` acting on `ℍ`. -/
theorem isFundamentalDomain_verticalStrip_Ioc :
    MeasureTheory.IsFundamentalDomain pslGammaInfty
      {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  refine ⟨hS_meas.nullMeasurableSet, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    let n : ℤ := 1 - ⌈z.re⌉
    refine ⟨⟨QuotientGroup.mk' _ (ModularGroup.T ^ n),
      ⟨ModularGroup.T ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩, rfl⟩⟩, ?_⟩
    change ((QuotientGroup.mk (ModularGroup.T ^ n) : PSL(2, ℤ)) • z) ∈ S
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul]
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ioc, ← UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re]
    have hre : (z : ℂ).re = z.re := UpperHalfPlane.coe_re z
    have h1 : z.re ≤ (⌈z.re⌉ : ℝ) := Int.le_ceil z.re
    have h2 : (⌈z.re⌉ : ℝ) < z.re + 1 := Int.ceil_lt_add_one z.re
    constructor <;> · dsimp only [n]; push_cast; linarith [h1, h2, hre]
  · intro g₁ g₂ hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro w ⟨z₁, hz₁, hw₁⟩ ⟨z₂, hz₂, hw₂⟩
    obtain ⟨γ₁, hγ₁, hq₁⟩ := g₁.2
    obtain ⟨γ₂, hγ₂, hq₂⟩ := g₂.2
    obtain ⟨n₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ₁
    obtain ⟨n₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ₂
    have hn_ne : n₁ ≠ n₂ := by
      rintro rfl
      exact hne (Subtype.ext (hq₁.symm.trans hq₂))
    have hre1 : w.re = (n₁ : ℝ) + z₁.re := by
      have hw : w = (g₁ : PSL(2, ℤ)) • z₁ := hw₁.symm
      rw [hw, ← hq₁, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
      simp
    have hre2 : w.re = (n₂ : ℝ) + z₂.re := by
      have hw : w = (g₂ : PSL(2, ℤ)) • z₂ := hw₂.symm
      rw [hw, ← hq₂, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd]
      simp
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hz₁ hz₂
    have hdiff : ((n₁ - n₂ : ℤ) : ℝ) = z₂.re - z₁.re := by push_cast; linarith
    have hlt1 : ((n₁ - n₂ : ℤ) : ℝ) < 1 := by linarith [hz₁.1, hz₂.2]
    have hgt1 : (-1 : ℝ) < ((n₁ - n₂ : ℤ) : ℝ) := by linarith [hz₁.2, hz₂.1]
    have hlt1Z : n₁ - n₂ < 1 := by exact_mod_cast hlt1
    have hgt1Z : -1 < n₁ - n₂ := by exact_mod_cast hgt1
    omega

/-- Two elements of `SL₂(ℤ)` differ (on the left) by an element of `±Γ_∞` iff their bottom rows
agree up to sign. -/
theorem pslMk_mul_inv_mem_pslGammaInfty_iff (γ₁ γ₂ : SL(2, ℤ)) :
    (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ ∈ pslGammaInfty ↔
      ((γ₁ 1 0 = γ₂ 1 0 ∧ γ₁ 1 1 = γ₂ 1 1) ∨
        (γ₁ 1 0 = -γ₂ 1 0 ∧ γ₁ 1 1 = -γ₂ 1 1)) := by
  have hrow_eq : ∀ α β : SL(2, ℤ),
      (α 1 0 = β 1 0 ∧ α 1 1 = β 1 1) →
        ∃ n : ℤ, α * β⁻¹ = ModularGroup.T ^ n := fun α β ⟨h10, h11⟩ ↦ by
    have hβ := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one β
    have hd10 : (α * β⁻¹) 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h10, h11]; ring
    have hd11 : (α * β⁻¹) 1 1 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h10, h11]
      linear_combination hβ
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (α * β⁻¹)
    rw [hd10, hd11, mul_one, mul_zero, sub_zero] at hdet
    refine ⟨(α * β⁻¹) 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hdet, hd10, hd11]
  rw [mem_pslGammaInfty_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmk : (QuotientGroup.mk (γ₁ * γ₂⁻¹) : SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact hn
    have hmem : (γ₁ * γ₂⁻¹)⁻¹ * ModularGroup.T ^ n ∈ Subgroup.center SL(2, ℤ) :=
      QuotientGroup.eq.mp hmk
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hm1
    · have hprod : γ₁ = ModularGroup.T ^ n * γ₂ := by
        have hinv : γ₁ * γ₂⁻¹ = ModularGroup.T ^ n := inv_inj.mp (mul_eq_one_iff_eq_inv.mp h1)
        exact eq_mul_of_mul_inv_eq hinv
      left
      rw [hprod]
      simp
    · have hprod : γ₁ = -(ModularGroup.T ^ n * γ₂) := by
        have h1' : (γ₁ * γ₂⁻¹)⁻¹ * (-ModularGroup.T ^ n) = 1 := by
          rw [mul_neg, hm1, neg_neg]
        have hinv : γ₁ * γ₂⁻¹ = -ModularGroup.T ^ n := inv_inj.mp (mul_eq_one_iff_eq_inv.mp h1')
        have hmul := congrArg (· * γ₂) hinv
        simpa [mul_assoc, neg_mul] using hmul
      right
      rw [hprod]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
      norm_num
  · rintro (⟨h10, h11⟩ | ⟨h10, h11⟩)
    · obtain ⟨n, hn⟩ := hrow_eq γ₁ γ₂ ⟨h10, h11⟩
      exact ⟨n, by
        rw [show (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ =
          (QuotientGroup.mk (γ₁ * γ₂⁻¹) : PSL(2, ℤ)) from rfl, hn]; rfl⟩
    · obtain ⟨n, hn⟩ := hrow_eq (-γ₁) γ₂ ⟨by simp [h10], by simp [h11]⟩
      refine ⟨n, ?_⟩
      have hneg : γ₁ * γ₂⁻¹ = -(ModularGroup.T ^ n) := by
        have := congrArg Neg.neg hn
        simpa [neg_mul] using this
      rw [show (γ₁ : PSL(2, ℤ)) * (γ₂ : PSL(2, ℤ))⁻¹ =
        (QuotientGroup.mk (γ₁ * γ₂⁻¹) : PSL(2, ℤ)) from rfl, hneg]
      exact QuotientGroup.eq.mpr (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
        (Or.inr (by simp)))

theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Set.Ioi (0 : ℝ)) := by
  have hg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent ha
  have hcomp : IntegrableOn
      (fun t : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (r * t))
      (Set.Ioi (0 : ℝ)) :=
    ((hg.integrable_indicator measurableSet_Ioi).comp_mul_left' hr.ne').integrableOn
  refine IntegrableOn.congr_fun (hcomp.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have hrt : r * t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (mul_pos hr ht0)
  simp only [Set.indicator_of_mem hrt, Real.mul_rpow hr.le ht0.le]
  have hr0 : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (a - 1)).ne'
  field_simp [hr0]

theorem verticalStrip_coe_image :
    UpperHalfPlane.coe '' {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
  ext w
  simp only [Set.mem_image, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · rintro ⟨hw1, hw2⟩
    exact ⟨⟨w, hw2⟩, hw1, rfl⟩

/-- Integrability over the strip, in coordinates `(x, y)` with the density `y⁻²`. -/
theorem integrableOn_verticalStrip_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℍ → E) :
    IntegrableOn H {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1} volume ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          if hp : 0 < p.2 then ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) +
            (p.2 : ℂ) * I, by simpa using hp⟩
          else 0)
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  let w : ℍ → ℝ≥0 := fun z ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have hw_eq : w = fun z : ℍ ↦ Real.toNNReal ((1 / z.im) ^ 2) := by
    ext z; simp [w, sq_nonneg]
  have hw_meas : Measurable w := by
    rw [hw_eq]
    exact (continuous_real_toNNReal.comp
      ((continuous_const.div UpperHalfPlane.continuous_im
        fun z ↦ z.im_pos.ne').pow 2)).measurable
  have h1 : IntegrableOn H S volume ↔
      IntegrableOn (fun z : ℍ ↦ (w z : ℝ) • H z) S (volume.comap UpperHalfPlane.coe) := by
    rw [IntegrableOn, UpperHalfPlane.volume_def, MeasureTheory.restrict_withDensity hS_meas,
      MeasureTheory.integrable_withDensity_iff_integrable_coe_smul hw_meas]
    rfl
  let F_C : ℂ → E := fun z ↦
    if hz : 0 < z.im then ((z.im : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨z, hz⟩ else 0
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have h2 : IntegrableOn (fun z : ℍ ↦ (w z : ℝ) • H z) S (volume.comap UpperHalfPlane.coe) ↔
      IntegrableOn F_C (UpperHalfPlane.coe '' S) volume := by
    have hcomp : (F_C ∘ UpperHalfPlane.coe) = fun z : ℍ ↦ (w z : ℝ) • H z := by
      ext z
      dsimp only [Function.comp_apply, F_C, w]
      split_ifs with hz
      · congr 1
        simp [one_div]
      · exact absurd (UpperHalfPlane.coe_im z ▸ z.im_pos) hz
    have himg := hmp.integrableOn_image UpperHalfPlane.measurableEmbedding_coe (f := F_C) (s := S)
    rw [IntegrableOn, Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at himg
    rw [← hcomp]
    exact himg.symm
  have h3 : IntegrableOn F_C (UpperHalfPlane.coe '' S) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ F_C (Complex.measurableEquivRealProd.symm p))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
    rw [verticalStrip_coe_image]
    let G : ℝ × ℝ → E := fun p ↦ F_C (Complex.measurableEquivRealProd.symm p)
    have hcomp_G : G ∘ Complex.measurableEquivRealProd = F_C := by
      ext z
      simp [G]
    have heq := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding (f := G)
      (s := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))).symm
    rw [hcomp_G] at heq
    exact heq.symm
  have h4 : (fun p : ℝ × ℝ ↦ F_C (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ ↦
        if hp : 0 < p.2 then
          ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
        else 0 := by
    ext p
    have hcoe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hcoe]
    simp only [F_C, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [h1, h2, h3, h4]

/-- The strip integral, in coordinates `(x, y)` with the density `y⁻²`. -/
theorem setIntegral_verticalStrip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℍ → E) :
    (∫ z in {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}, H z ∂volume) =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
        (if hp : 0 < p.2 then ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) +
          (p.2 : ℂ) * I, by simpa using hp⟩
         else 0) ∂volume := by
  let S : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable
  let w : ℍ → ℝ≥0 := fun z ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2
  have hw_eq : w = fun z : ℍ ↦ Real.toNNReal ((1 / z.im) ^ 2) := by
    ext z; simp [w, sq_nonneg]
  have hw_meas : Measurable w := by
    rw [hw_eq]
    exact (continuous_real_toNNReal.comp
      ((continuous_const.div UpperHalfPlane.continuous_im
        fun z ↦ z.im_pos.ne').pow 2)).measurable
  rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul hw_meas H hS_meas]
  let F_C : ℂ → E := fun z ↦
    if hz : 0 < z.im then ((z.im : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨z, hz⟩ else 0
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hcomp : (fun z : ℍ ↦ F_C (z : ℂ)) = fun z : ℍ ↦ w z • H z := by
    ext z
    dsimp only [F_C, w]
    split_ifs with hz
    · congr 1
      simp [one_div]
    · exact absurd (UpperHalfPlane.coe_im z ▸ z.im_pos) hz
  have himg := hmp.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe F_C S
  rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at himg
  rw [← hcomp, ← himg, verticalStrip_coe_image]
  let G : ℝ × ℝ → E := fun p ↦ F_C (Complex.measurableEquivRealProd.symm p)
  have hprod_int : (∫ y in Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)), F_C y ∂volume) =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), G p ∂volume := by
    have hcomp_G : (fun y : ℂ ↦ G (Complex.measurableEquivRealProd y)) = F_C := by
      ext y
      simp [G]
    have hpre := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding G (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
    rw [hcomp_G] at hpre
    exact hpre
  rw [hprod_int]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioi)
    fun p _ ↦ ?_
  have hcoe : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp
  dsimp only [G]
  rw [hcoe]
  simp only [F_C, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

/-- The strip integrand in coordinates `(x, y)`, with the density `y⁻²`. -/
def stripFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℍ → E) (p : ℝ × ℝ) : E :=
  if hp : 0 < p.2 then ((p.2 : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(p.1 : ℂ) + (p.2 : ℂ) * I, by simpa using hp⟩
  else 0

theorem stripFn_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℍ → E)
    {x y : ℝ} (hy : 0 < y) :
    stripFn H (x, y) = ((y : ℝ)⁻¹ ^ 2 : ℝ) • H ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ := by
  simp [stripFn, hy]

/-- A continuous function on `ℍ` gives a measurable strip integrand. -/
theorem aestronglyMeasurable_stripFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℍ → E} (hH : Continuous H) :
    AEStronglyMeasurable (stripFn H) (volume.restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) := by
  have hcontOn : ContinuousOn (stripFn H) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
    intro p hp
    have hp2 : 0 < p.2 := hp.2
    let c : ℝ := p.2 / 2
    have hc0 : 0 < c := half_pos hp2
    have hcp : c < p.2 := half_lt_self hp2
    let φ : ℝ × ℝ → ℍ := fun q ↦
      ⟨(q.1 : ℂ) + ((max q.2 c : ℝ) : ℂ) * I, by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        exact lt_of_lt_of_le hc0 (le_max_right q.2 c)⟩
    have hcont_φ : Continuous φ := by
      refine continuous_induced_rng.mpr ?_
      change Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + ((max q.2 c : ℝ) : ℂ) * I
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp (continuous_snd.max continuous_const)).mul
          continuous_const)
    have hcontAt : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 : ℝ)⁻¹ ^ 2 : ℝ) • H (φ q)) p := by
      have hs1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℝ)⁻¹ ^ 2) p :=
        ((continuousAt_snd.inv₀ hp2.ne').pow 2)
      have hs2 : ContinuousAt (fun q : ℝ × ℝ ↦ H (φ q)) p := (hH.comp hcont_φ).continuousAt
      exact hs1.smul hs2
    have hev : stripFn H =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ ((q.2 : ℝ)⁻¹ ^ 2 : ℝ) • H (φ q) := by
      have hopen : IsOpen {q : ℝ × ℝ | c < q.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds hcp] with q hqc
      have hq2 : 0 < q.2 := hc0.trans hqc
      have hmax : max q.2 c = q.2 := max_eq_left hqc.le
      simp only [stripFn, hq2, ↓reduceDIte]
      have hsub : (⟨(q.1 : ℂ) + (q.2 : ℂ) * I, by simpa using hq2⟩ : ℍ) = φ q :=
        UpperHalfPlane.ext (by dsimp [φ]; rw [hmax])
      rw [hsub]
    exact (hcontAt.congr hev.symm).continuousWithinAt
  exact hcontOn.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)

/-- Fubini on the strip: integrate in `x` first. -/
theorem setIntegral_strip_prod_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : ℝ × ℝ → E)
    (hG : IntegrableOn G (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume) :
    (∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), G p ∂volume) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioc (0 : ℝ) 1, G (x, y) ∂volume ∂volume := by
  rw [IntegrableOn, Measure.volume_eq_prod] at hG
  have hint_swap : IntegrableOn (fun q : ℝ × ℝ ↦ G q.swap)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) := by
    have hmp := (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integrableOn_image
      MeasurableEquiv.prodComm.measurableEmbedding (f := fun q : ℝ × ℝ ↦ G q.swap)
      (s := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
    have himg : Prod.swap '' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) =
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 1 := by
      ext ⟨y, x⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, Prod.exists, Prod.swap,
        Prod.mk.injEq]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hby, hax⟩ ↦ ⟨hby ▸ hb, hax ▸ ha⟩,
        fun ⟨hy, hx⟩ ↦ ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩⟩
    rw [himg] at hmp
    exact hmp.mpr hG
  rw [Measure.volume_eq_prod,
    ← MeasureTheory.setIntegral_prod_swap (Set.Ioc (0 : ℝ) 1) (Set.Ioi (0 : ℝ)) G]
  exact MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ ↦ G q.swap) hint_swap


end AnalyticRankExpDecay.Shimura.Unfolding

end

end
