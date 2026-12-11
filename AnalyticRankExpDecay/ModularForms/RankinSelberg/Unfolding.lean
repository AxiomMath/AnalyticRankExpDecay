/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/EulerSystems/Kato/RankinSelbergNonvanishing.lean`.
-/

module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

public import AnalyticRankExpDecay.ModularForms.JacobiTheta.LatticeTheta
import Mathlib.Tactic.Lemma
import AnalyticRankExpDecay.ModularForms.RankinSelberg.StripParseval
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.NumberTheory.ModularForms.WithCenter
public import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup -- shake: keep

/-!
# The Möbius theta kernel and its unfolding over `Γ₀(N)`

The kernel of the Rankin–Selberg unfolding of `RankinSelberg/RegularizedPole.lean`. With
`natScaleH M w = M w`, the Möbius combination
`moebiusThetaKernel N t w = ∑_{d ∣ N} μ(d) (θ(d t; (N/d) w) - 1)` of scaled lattice theta functions
keeps exactly the lattice vectors `(m, n)` with `gcd(n, N) = 1`
(`moebiusThetaKernel_eq_tsum_coprime`), and half of it is a sum over the primitive vectors, i.e.
over `g` coprime to `N` and the cosets of `Γ̄₀(N)` modulo `⟨T⟩`
(`half_moebiusThetaKernel_eq_tsum_cosets`). Along the way the strip `0 < Re w < 1` is shown to be a
fundamental domain for `⟨T⟩` (`isFundamentalDomain_openUnitStrip`), and the translates of the open
fundamental domain by the inverse coset representatives of `Γ₀(N)` are disjoint; their union is
`gamma0Domain N`.

## Main results

* `natScaleH`, `G0Proj`, `HInftyProj`, `openUnitStrip`, `isFundamentalDomain_openUnitStrip`.
* `gamma0Domain`, `measurableSet_gamma0Domain`, `pairwise_disjoint_gamma0Domain_pieces`.
* `moebiusThetaKernel`, `moebiusThetaKernel_eq_tsum_coprime`,
  `half_moebiusThetaKernel_eq_tsum_cosets`.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

open scoped MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace ModularForm

open AnalyticRankExpDecay.ThetaRankinSelberg (eq_T_zpow_of_row_one latticeTheta_term_eq
  lintegral_ofReal_rpow_mul_exp_neg mkReIm mul_eq_T_zpow_of_inv_row_eq natAbs_sgnInt
  normSq_zmod_unit_char petersson_self_gamma0_smul sgnInt sgnInt_false sgnInt_ne_zero sgnInt_true
  sl2_mul_entry sl2_mul_neg sl2_neg_inv sl2_neg_mul T_zpow_mul_row_one)
open AnalyticRankExpDecay (sl2_inv_entries)

@[expose] def natScaleH (M : ℕ) (hM : 0 < M) (w : ℍ) : ℍ :=
  ⟨(M : ℂ) * (w : ℂ), by simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) w.im_pos⟩

private lemma natScaleH_im (M : ℕ) (hM : 0 < M) (w : ℍ) :
    (natScaleH M hM w).im = (M : ℝ) * w.im := by simp [natScaleH, ← UpperHalfPlane.coe_im]

private lemma natScaleH_coe (M : ℕ) (hM : 0 < M) (w : ℍ) :
    ((natScaleH M hM w : ℍ) : ℂ) = (M : ℂ) * (w : ℂ) := rfl

@[expose] def G0Proj (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

def mkG0Proj {N : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : G0Proj N :=
  ⟨QuotientGroup.mk γ, Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩⟩

@[expose] def translationG0Proj (N : ℕ) : G0Proj N :=
  mkG0Proj ModularGroup.T (by simp [Gamma0_mem, ModularGroup.coe_T])

@[expose] def HInftyProj (N : ℕ) : Subgroup (G0Proj N) := Subgroup.zpowers (translationG0Proj N)

lemma translationG0Proj_zpow_smul (N : ℕ) (n : ℤ) (w : ℍ) :
    ((((translationG0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) • w) = (n : ℝ) +ᵥ w := by
  have hcoe : (((translationG0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) =
      (QuotientGroup.mk (ModularGroup.T ^ n) : PSL(2, ℤ)) := by
    rw [Subgroup.coe_zpow, translationG0Proj, mkG0Proj, ← QuotientGroup.mk_zpow]
  rw [hcoe, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]

@[expose] def openUnitStrip : Set ℍ := {w : ℍ | 0 < w.re ∧ w.re < 1}

lemma measurableSet_openUnitStrip : MeasurableSet openUnitStrip :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const) |>.measurableSet

lemma isFundamentalDomain_openUnitStrip (N : ℕ) :
    IsFundamentalDomain (HInftyProj N) openUnitStrip (volume : Measure ℍ) := by
  refine ⟨measurableSet_openUnitStrip.nullMeasurableSet, ?_, ?_⟩
  · have hnull : (volume : Measure ℍ) (⋃ m : ℤ, {w : ℍ | w.re = (m : ℝ)}) = 0 :=
      measure_iUnion_null fun m ↦ TauCeti.UpperHalfPlane.volume_setOf_re_eq (m : ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    let n : ℤ := -Int.floor w.re
    refine ⟨⟨(translationG0Proj N) ^ n, Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
    change (((translationG0Proj N) ^ n : G0Proj N) : PSL(2, ℤ)) • w ∈ openUnitStrip
    rw [translationG0Proj_zpow_smul]
    have hlo : (Int.floor w.re : ℝ) < w.re := lt_of_le_of_ne (Int.floor_le w.re)
      (fun heq ↦ hw (Set.mem_iUnion.mpr ⟨Int.floor w.re, heq.symm⟩))
    have hhi : w.re < (Int.floor w.re : ℝ) + 1 := Int.lt_floor_add_one w.re
    simp only [openUnitStrip, Set.mem_ofPred_eq, UpperHalfPlane.vadd_re, n, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  · intro g₁ g₂ hne
    obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.mp g₁.2
    obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.mp g₂.2
    have hnne : n₁ ≠ n₂ := fun h ↦ hne (Subtype.ext (by rw [← hn₁, ← hn₂, h]))
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    obtain ⟨w₁, ⟨hw₁0, hw₁1⟩, rfl⟩ := hz₁
    obtain ⟨w₂, ⟨hw₂0, hw₂1⟩, heq⟩ := hz₂
    change (((g₂ : G0Proj N) : PSL(2, ℤ)) • w₂) = (((g₁ : G0Proj N) : PSL(2, ℤ)) • w₁) at heq
    rw [← hn₂, translationG0Proj_zpow_smul, ← hn₁, translationG0Proj_zpow_smul] at heq
    have hre := congrArg UpperHalfPlane.re heq
    simp only [UpperHalfPlane.vadd_re] at hre
    have hdiff : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := mod_cast Int.one_le_abs (sub_ne_zero.mpr hnne)
    linarith

@[expose] def gamma0Domain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ (Gamma0 N).withCenter, ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)

lemma measurableSet_gamma0Domain (N : ℕ) : MeasurableSet (gamma0Domain N) :=
  MeasurableSet.iUnion fun q ↦ (ModularGroup.isOpen_smul_fdo (q.out)⁻¹).measurableSet

lemma pairwise_disjoint_gamma0Domain_pieces (N : ℕ) :
    Pairwise fun q₁ q₂ : SL(2, ℤ) ⧸ (Gamma0 N).withCenter ↦
      Disjoint (((q₁.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ))
        (((q₂.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := by
  intro q₁ q₂ hne
  refine ModularGroup.disjoint_smul_fdo (fun h ↦ hne ?_) (fun h ↦ hne ?_)
  · rw [inv_inv] at h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, mul_inv_eq_one.mp h]
  · rw [inv_inv] at h
    have hq : q₁.out = -q₂.out := by
      calc q₁.out = q₁.out * (q₂.out)⁻¹ * q₂.out := by group
        _ = (-1 : SL(2, ℤ)) * q₂.out := by rw [h]
        _ = -q₂.out := by rw [sl2_neg_mul, one_mul]
    have hmem : (q₁.out)⁻¹ * q₂.out ∈ (Gamma0 N).withCenter := by
      rw [hq, sl2_neg_inv, sl2_neg_mul, inv_mul_cancel]
      exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨1, (Gamma0 N).one_mem, Or.inr rfl⟩
    exact (Quotient.out_eq q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq q₂))

lemma divPos {N d : ℕ} [NeZero N] (hd : d ∈ N.divisors) : 0 < N / d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)

@[expose] def moebiusThetaKernel (N : ℕ) [NeZero N] (t : ℝ) (w : ℍ) : ℝ :=
  ∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℝ) *
    (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) w) - 1)

private lemma latticeTheta_sub_one_eq_tsum_ite {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Real.latticeTheta α z - 1 = ∑' p : ℤ × ℤ, if p = 0 then 0
      else Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im) := by
  have hsum := (Real.summable_latticeTheta_term hα z).congr (latticeTheta_term_eq α z)
  let g : ℤ × ℤ → ℝ := fun p ↦ if p = 0 then 0
    else Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im)
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun _ ↦ ite_nonneg le_rfl (Real.exp_pos _).le) (fun p ↦ by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [g]
      · simp [g, hp]) hsum
  have hsplit : Real.latticeTheta α z = 1 + ∑' p : ℤ × ℤ, g p := by
    rw [Real.latticeTheta_def]
    simp_rw [latticeTheta_term_eq α z]
    have hcongr : (fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im)) =
      fun p : ℤ × ℤ ↦ (if p = 0 then (1 : ℝ) else 0) + g p := funext fun p ↦ by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [g]
      · simp [g, hp]
    rw [hcongr, (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℝ)).summable.tsum_add hg_sum, tsum_ite_eq]
  linarith

private lemma divisor_theta_sub_one_eq_tsum {N : ℕ} [NeZero N] {d : ℕ} (hd : d ∈ N.divisors)
    {t : ℝ} (ht : 0 < t) (w : ℍ) :
    Real.latticeTheta ((d : ℝ) * t) (natScaleH (N / d) (divPos hd) w) - 1 =
      ∑' p : ℤ × ℤ, if p = 0 then 0 else if (d : ℤ) ∣ p.2 then
        Real.exp (-Real.pi * t *
          Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im))
        else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hdZ_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
  rw [latticeTheta_sub_one_eq_tsum_ite (mul_pos (Nat.cast_pos.mpr hd_pos) ht) _]
  let emb : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1, (d : ℤ) * q.2)
  have hemb : Function.Injective emb := fun q₁ q₂ h ↦
    Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hdZ_ne (Prod.mk.inj h).2)
  let H : ℤ × ℤ → ℝ := fun p ↦ if p = 0 then 0 else if (d : ℤ) ∣ p.2 then
    Real.exp (-Real.pi * t *
      Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im)) else 0
  have hcomp : (fun q : ℤ × ℤ ↦ if q = 0 then 0
      else Real.exp (-Real.pi * ((d : ℝ) * t) *
        Complex.normSq ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) /
        (natScaleH (N / d) (divPos hd) w).im)) = H ∘ emb := funext fun q ↦ by
    simp only [Function.comp_apply, H]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [emb]
    · have he0 : emb q ≠ 0 := fun h0 ↦ hq <| Prod.ext (Prod.mk.inj h0).1
        ((mul_eq_zero.mp (Prod.mk.inj h0).2).resolve_left hdZ_ne)
      simp only [hq, he0, ↓reduceIte, emb, dvd_mul_right]
      congr 1
      have hNd_nat : N / d * d = N := Nat.div_mul_cancel hd_dvd
      have hNd_real : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := mod_cast hNd_nat
      have hNd_c : ((N / d : ℕ) : ℂ) * (d : ℂ) = (N : ℂ) := mod_cast hNd_nat
      have hlin : (d : ℂ) * ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) =
          (q.1 : ℂ) * (N : ℂ) * (w : ℂ) + (((d : ℤ) * q.2 : ℤ) : ℂ) := by
        rw [natScaleH_coe]
        push_cast
        linear_combination (q.1 : ℂ) * (w : ℂ) * hNd_c
      have hnsq : (d : ℝ) ^ 2 *
          Complex.normSq ((q.1 : ℂ) * (natScaleH (N / d) (divPos hd) w : ℂ) + (q.2 : ℂ)) =
          Complex.normSq ((q.1 : ℂ) * (N : ℂ) * (w : ℂ) + (((d : ℤ) * q.2 : ℤ) : ℂ)) := by
        simpa [Complex.normSq_mul, Complex.normSq_natCast, sq] using congrArg Complex.normSq hlin
      rw [natScaleH_im, ← hNd_real, ← hnsq]
      field_simp [Nat.cast_ne_zero.mpr hd_pos.ne', Nat.cast_ne_zero.mpr (divPos hd).ne',
        w.im_ne_zero]
  rw [hcomp]
  refine Function.Injective.tsum_eq hemb fun p hp ↦ ?_
  rw [Function.mem_support] at hp
  have hp0 : p ≠ 0 := fun h0 ↦ hp (by simp [H, h0])
  have hdvd2 : (d : ℤ) ∣ p.2 := by
    by_contra hnd
    exact hp (by simp [H, hp0, hnd])
  obtain ⟨n, hn⟩ := hdvd2
  exact ⟨(p.1, n), Prod.ext rfl hn.symm⟩

private lemma sum_divisors_moebius_dvd_int {N : ℕ} [NeZero N] (r : ℤ) :
    (∑ d ∈ N.divisors, if (d : ℤ) ∣ r then (ArithmeticFunction.moebius d : ℝ) else 0) =
      if Nat.Coprime r.natAbs N then 1 else 0 := by
  let g : ℕ := Nat.gcd r.natAbs N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r.natAbs (NeZero.pos N)
  have hsub : g.divisors ⊆ N.divisors :=
    Nat.divisors_subset_of_dvd (NeZero.ne N) (Nat.gcd_dvd_right r.natAbs N)
  have hsum_eq : (∑ d ∈ N.divisors, if (d : ℤ) ∣ r then (ArithmeticFunction.moebius d : ℝ) else 0) =
      ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [Int.natCast_dvd.mpr ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left r.natAbs N))]
    · intro d hd hnot
      simp [show ¬ (d : ℤ) ∣ r from fun hdr ↦ hnot (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hdr) (Nat.dvd_of_mem_divisors hd), hg_pos.ne'⟩)]
  rw [hsum_eq]
  have hmoeb : (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) = if g = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hcast := congrArg (Int.cast (R := ℝ)) hmoeb
  push_cast at hcast
  rw [hcast]

lemma moebiusThetaKernel_eq_tsum_coprime {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 < t) (w : ℍ) :
    moebiusThetaKernel N t w =
      ∑' p : {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N},
        Real.exp (-Real.pi * t *
          Complex.normSq ((p.1.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / ((N : ℝ) * w.im)) := by
  unfold moebiusThetaKernel
  let base : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-Real.pi * t *
    Complex.normSq ((p.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.2 : ℂ)) / ((N : ℝ) * w.im))
  have hbase_sum : Summable base :=
    (Real.summable_latticeTheta_term ht (natScaleH N (NeZero.pos N) w)).congr fun p ↦ by
      rw [latticeTheta_term_eq, natScaleH_coe, natScaleH_im, ← mul_assoc]
  have hd_sum : ∀ d ∈ N.divisors.attach, Summable fun p : ℤ × ℤ ↦
      (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (if p = 0 then 0 else if ((d : {x // x ∈ N.divisors}).1 : ℤ) ∣ p.2 then base p else 0) :=
    fun d _ ↦ Summable.mul_left _ (Summable.of_nonneg_of_le
      (fun _ ↦ ite_nonneg le_rfl (ite_nonneg (Real.exp_pos _).le le_rfl)) (fun p ↦ by
        rcases eq_or_ne p 0 with rfl | hp
        · simp [base]
        · by_cases hdvd : (d.1 : ℤ) ∣ p.2
          · simp [hp, hdvd]
          · simp [hp, hdvd, base, (Real.exp_pos _).le]) hbase_sum)
  have hrw : ∀ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius (d : {x // x ∈ N.divisors}).1 : ℝ) *
        (Real.latticeTheta ((d.1 : ℝ) * t) (natScaleH (N / d.1) (divPos d.2) w) - 1) =
      ∑' p : ℤ × ℤ, (ArithmeticFunction.moebius d.1 : ℝ) *
        (if p = 0 then 0 else if (d.1 : ℤ) ∣ p.2 then base p else 0) := fun d _ ↦ by
    rw [divisor_theta_sub_one_eq_tsum d.2 ht w, ← tsum_mul_left]
  rw [Finset.sum_congr rfl hrw, ← Summable.tsum_finsetSum hd_sum]
  refine (tsum_congr fun p ↦ ?_).trans
    (tsum_subtype {p : ℤ × ℤ | p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} base).symm
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [Finset.sum_attach N.divisors fun d ↦ (ArithmeticFunction.moebius d : ℝ) *
      (if p = 0 then 0 else if (d : ℤ) ∣ p.2 then base p else 0),
      show (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (if p = 0 then 0 else if (d : ℤ) ∣ p.2 then base p else 0)) =
        (∑ d ∈ N.divisors, if (d : ℤ) ∣ p.2 then (ArithmeticFunction.moebius d : ℝ) else 0) *
          base p by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hdvd : (d : ℤ) ∣ p.2
        · simp [hp0, hdvd]
        · simp [hp0, hdvd],
      sum_divisors_moebius_dvd_int p.2]
    simp [hp0]

private lemma quotient_HInftyProj_eq_iff_inv_row {N : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : γ₁ ∈ Gamma0 N) (hγ₂ : γ₂ ∈ Gamma0 N) :
    (QuotientGroup.mk (mkG0Proj γ₁ hγ₁) : G0Proj N ⧸ HInftyProj N) =
      QuotientGroup.mk (mkG0Proj γ₂ hγ₂) ↔
    (γ₁⁻¹ 1 0 = γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = γ₂⁻¹ 1 1) ∨
      (γ₁⁻¹ 1 0 = -γ₂⁻¹ 1 0 ∧ γ₁⁻¹ 1 1 = -γ₂⁻¹ 1 1) := by
  rw [QuotientGroup.eq, HInftyProj, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hval : (QuotientGroup.mk (γ₁⁻¹ * γ₂) : PSL(2, ℤ)) =
        QuotientGroup.mk (ModularGroup.T ^ n) := by
      have h1 := congrArg Subtype.val hn.symm
      rwa [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, translationG0Proj, mkG0Proj,
          mkG0Proj,
        mkG0Proj, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at h1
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
      refine ⟨(γ₁⁻¹ * γ₂) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, translationG0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    · let Y : SL(2, ℤ) := -γ₂
      have hY_inv : Y⁻¹ = -γ₂⁻¹ := sl2_neg_inv γ₂
      have hMT := mul_eq_T_zpow_of_inv_row_eq (X := γ₁⁻¹) (Z := Y)
        (hc.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 0) hY_inv.symm))
        (hd.trans (congrArg (fun M : SL(2, ℤ) ↦ M 1 1) hY_inv.symm))
      refine ⟨(γ₁⁻¹ * Y) 0 1, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, translationG0Proj, mkG0Proj, ← QuotientGroup.mk_zpow, ← hMT]
      simp [mkG0Proj, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        show (QuotientGroup.mk Y : PSL(2, ℤ)) = QuotientGroup.mk γ₂ from mk_neg γ₂]

private def sl2BezoutGamma0 {N : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rN : Nat.Coprime r.natAbs N) : SL(2, ℤ) := by
  let c₀ : ℤ := m * (N : ℤ)
  have hcop : Nat.Coprime c₀.natAbs r.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.Coprime.mul_left hcop_mr hcop_rN.symm
  have hgcd : (Int.gcd c₀ r : ℤ) = 1 := mod_cast (show Nat.gcd c₀.natAbs r.natAbs = 1 from hcop)
  refine ⟨Matrix.of ![![Int.gcdB c₀ r, -Int.gcdA c₀ r], ![c₀, r]], ?_⟩
  simp only [Matrix.det_fin_two_of]
  linear_combination (Int.gcd_eq_gcd_ab c₀ r).symm.trans hgcd

private lemma sl2BezoutGamma0_mem {N : ℕ} (m r : ℤ)
    (hcop_mr : Nat.Coprime m.natAbs r.natAbs) (hcop_rN : Nat.Coprime r.natAbs N) :
    sl2BezoutGamma0 m r hcop_mr hcop_rN ∈ Gamma0 N := by
  rw [Gamma0_mem]
  change ((m * (N : ℤ) : ℤ) : ZMod N) = 0
  simp

private def cosetRepSL2 {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) : SL(2, ℤ) :=
  Classical.choose (Subgroup.mem_map.mp (c.out : G0Proj N).2)

private lemma cosetRepSL2_mem {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) : cosetRepSL2 c ∈ Gamma0 N :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj N).2)).1

private lemma cosetRepSL2_mk_eq {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    (QuotientGroup.mk (cosetRepSL2 c) : PSL(2, ℤ)) = (c.out : G0Proj N) :=
  (Classical.choose_spec (Subgroup.mem_map.mp (c.out : G0Proj N).2)).2

private lemma quotient_mkG0Proj_cosetRepSL2 {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    (QuotientGroup.mk (mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c)) :
      G0Proj N ⧸ HInftyProj N) = c := by
  rw [show mkG0Proj (cosetRepSL2 c) (cosetRepSL2_mem c) = c.out from
    Subtype.ext (cosetRepSL2_mk_eq c)]
  exact QuotientGroup.out_eq' c

private lemma cosetRep_inv_coprime {N : ℕ} (c : G0Proj N ⧸ HInftyProj N) :
    let δ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    ((δ 1 0 / (N : ℤ)) * (N : ℤ) = δ 1 0) ∧
      Nat.Coprime (δ 1 0 / (N : ℤ)).natAbs (δ 1 1).natAbs ∧
      Nat.Coprime (δ 1 1).natAbs N ∧ ((δ 1 0 / (N : ℤ), δ 1 1) ≠ (0, 0)) := by
  intro δ
  have hδ : δ ∈ Gamma0 N := (Gamma0 N).inv_mem (cosetRepSL2_mem c)
  have huN : (δ 1 0 / (N : ℤ)) * (N : ℤ) = δ 1 0 :=
    Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ))
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one δ
  have hcop_prod : Nat.Coprime ((δ 1 0 / (N : ℤ)).natAbs * N) (δ 1 1).natAbs := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have heq_abs : (δ 1 0 / (N : ℤ)).natAbs * N = (δ 1 0).natAbs := by
      have h := congrArg Int.natAbs huN
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [heq_abs, ← Int.natCast_dvd_natCast]
    have hd1 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 0 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (Nat.gcd (δ 1 0).natAbs (δ 1 1).natAbs : ℤ) ∣ δ 1 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd_comb := dvd_sub (dvd_mul_of_dvd_right hd2 (δ 0 0)) (dvd_mul_of_dvd_right hd1 (δ 0 1))
    rwa [show δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 from hdet] at hd_comb
  refine ⟨huN, hcop_prod.coprime_dvd_left (dvd_mul_right _ _),
    (hcop_prod.coprime_dvd_left (dvd_mul_left _ _)).symm, fun h0 ↦ ?_⟩
  obtain ⟨hu0, hv0⟩ := Prod.mk.inj h0
  have hd10 : δ 1 0 = 0 := by rw [← huN, hu0, zero_mul]
  rw [hd10, hv0, mul_zero, mul_zero, sub_zero] at hdet
  omega

private def cosetRayMap (N : ℕ)
    (x : Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N)) :
    {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} := by
  let δ : SL(2, ℤ) := (cosetRepSL2 x.2.2)⁻¹
  obtain ⟨_, _, hcop_vN, huv_ne⟩ := cosetRep_inv_coprime x.2.2
  refine ⟨(sgnInt x.1 x.2.1.1 * (δ 1 0 / (N : ℤ)), sgnInt x.1 x.2.1.1 * (δ 1 1)),
    fun h0 ↦ ?_, ?_⟩
  · have h0' : (sgnInt x.1 x.2.1.1 * (δ 1 0 / (N : ℤ)), sgnInt x.1 x.2.1.1 * (δ 1 1)) = (0, 0) := h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0'
    have hs := sgnInt_ne_zero x.1 x.2.1.2.1
    exact huv_ne (Prod.ext ((mul_eq_zero.mp h1).resolve_left hs)
      ((mul_eq_zero.mp h2).resolve_left hs))
  · rw [Int.natAbs_mul, natAbs_sgnInt]
    exact Nat.Coprime.mul_left x.2.1.2.2 hcop_vN

private noncomputable def cosetRayEquiv (N : ℕ) [NeZero N] :
    Bool × {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N) ≃
      {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} := by
  refine Equiv.ofBijective (cosetRayMap N) ⟨?_, ?_⟩
  · rintro ⟨b₁, g₁, c₁⟩ ⟨b₂, g₂, c₂⟩ heq
    obtain ⟨hm_eq, hr_eq⟩ := Prod.mk.inj (Subtype.ext_iff.mp heq)
    let δ₁ : SL(2, ℤ) := (cosetRepSL2 c₁)⁻¹
    let δ₂ : SL(2, ℤ) := (cosetRepSL2 c₂)⁻¹
    obtain ⟨huN₁, hcop₁, _, huv_ne₁⟩ := cosetRep_inv_coprime c₁
    obtain ⟨huN₂, hcop₂, _, _⟩ := cosetRep_inv_coprime c₂
    have hg_eq : g₁.1 = g₂.1 := by
      have hg₁ : Nat.gcd (sgnInt b₁ g₁.1 * (δ₁ 1 0 / (N : ℤ))).natAbs
          (sgnInt b₁ g₁.1 * (δ₁ 1 1)).natAbs = g₁.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₁.gcd_eq_one,
          mul_one]
      have hg₂ : Nat.gcd (sgnInt b₂ g₂.1 * (δ₂ 1 0 / (N : ℤ))).natAbs
          (sgnInt b₂ g₂.1 * (δ₂ 1 1)).natAbs = g₂.1 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_sgnInt, Nat.gcd_mul_left, hcop₂.gcd_eq_one,
          mul_one]
      exact hg₁.symm.trans
        ((congrArg₂ (fun a b : ℤ ↦ Nat.gcd a.natAbs b.natAbs) hm_eq hr_eq).trans hg₂)
    have hg_sub : g₁ = g₂ := Subtype.ext hg_eq
    subst hg_sub
    have hs_ne := sgnInt_ne_zero b₁ g₁.2.1
    by_cases hb : b₁ = b₂
    · subst hb
      have hu_eq : δ₁ 1 0 / (N : ℤ) = δ₂ 1 0 / (N : ℤ) := mul_left_cancel₀ hs_ne hm_eq
      have hv_eq : δ₁ 1 1 = δ₂ 1 1 := mul_left_cancel₀ hs_ne hr_eq
      have hc10 : δ₁ 1 0 = δ₂ 1 0 := by rw [← huN₁, hu_eq, huN₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inl ⟨hc10, hv_eq⟩)
      subst hc_eq
      rfl
    · have hs_neg : sgnInt b₂ g₁.1 = -sgnInt b₁ g₁.1 := by
        cases b₁
        · cases b₂
          · exact False.elim (hb rfl)
          · simp
        · cases b₂
          · simp
          · exact False.elim (hb rfl)
      change sgnInt b₁ g₁.1 * (δ₁ 1 0 / (N : ℤ)) = sgnInt b₂ g₁.1 * (δ₂ 1 0 / (N : ℤ)) at hm_eq
      change sgnInt b₁ g₁.1 * (δ₁ 1 1) = sgnInt b₂ g₁.1 * (δ₂ 1 1) at hr_eq
      rw [hs_neg, neg_mul] at hm_eq hr_eq
      have hu_neg : δ₁ 1 0 / (N : ℤ) = -(δ₂ 1 0 / (N : ℤ)) := mul_left_cancel₀ hs_ne (by linarith)
      have hv_neg : δ₁ 1 1 = -(δ₂ 1 1) := mul_left_cancel₀ hs_ne (by linarith)
      have hc10 : δ₁ 1 0 = -(δ₂ 1 0) := by
        rw [← huN₁, hu_neg, neg_mul, huN₂]
      have hc_eq : c₁ = c₂ := by
        rw [← quotient_mkG0Proj_cosetRepSL2 c₁, ← quotient_mkG0Proj_cosetRepSL2 c₂]
        exact (quotient_HInftyProj_eq_iff_inv_row (cosetRepSL2_mem c₁) (cosetRepSL2_mem c₂)).mpr
          (Or.inr ⟨hc10, hv_neg⟩)
      subst hc_eq
      have hu0 : (cosetRepSL2 c₁)⁻¹ 1 0 / (N : ℤ) =
          -((cosetRepSL2 c₁)⁻¹ 1 0 / (N : ℤ)) := hu_neg
      have hv0 : (cosetRepSL2 c₁)⁻¹ 1 1 = -((cosetRepSL2 c₁)⁻¹ 1 1) := hv_neg
      exact False.elim (huv_ne₁ (Prod.ext (by omega) (by omega)))
  · intro p
    let g : ℕ := Nat.gcd p.1.1.natAbs p.1.2.natAbs
    have hg_pos : 0 < g := by
      by_cases hm : p.1.1 = 0
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr fun hr ↦ p.2.1 (Prod.ext hm hr))
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm)
    have hg_cop : Nat.Coprime g N := p.2.2.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    let m' : ℤ := p.1.1 / (g : ℤ)
    let r' : ℤ := p.1.2 / (g : ℤ)
    have hm_eq : (g : ℤ) * m' = p.1.1 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hr_eq : (g : ℤ) * r' = p.1.2 :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop_mr : Nat.Coprime m'.natAbs r'.natAbs := by
      have h1 : g * Nat.gcd m'.natAbs r'.natAbs = g := by
        rw [← Nat.gcd_mul_left,
          show g * m'.natAbs = p.1.1.natAbs by rw [← hm_eq, Int.natAbs_mul, Int.natAbs_natCast],
          show g * r'.natAbs = p.1.2.natAbs by rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]]
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
    have hcop_rN : Nat.Coprime r'.natAbs N := p.2.2.coprime_dvd_left <| by
      rw [← hr_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    let γ₀ : SL(2, ℤ) := sl2BezoutGamma0 m' r' hcop_mr hcop_rN
    have hγ₀_inv : γ₀⁻¹ ∈ Gamma0 N :=
      (Gamma0 N).inv_mem (sl2BezoutGamma0_mem m' r' hcop_mr hcop_rN)
    let c : G0Proj N ⧸ HInftyProj N := QuotientGroup.mk (mkG0Proj γ₀⁻¹ hγ₀_inv)
    have hrow := (quotient_HInftyProj_eq_iff_inv_row hγ₀_inv (cosetRepSL2_mem c)).mp
      (quotient_mkG0Proj_cosetRepSL2 c).symm
    rw [inv_inv, show γ₀ 1 0 = m' * (N : ℤ) from rfl, show γ₀ 1 1 = r' from rfl] at hrow
    have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
    rcases hrow with ⟨hc10, hc11⟩ | ⟨hc10, hc11⟩
    · refine ⟨(true, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_true]
      rw [show (cosetRepSL2 c)⁻¹ 1 0 / (N : ℤ) = m' by rw [← hc10, Int.mul_ediv_cancel _ hN0],
        ← hc11]
      exact Prod.ext hm_eq hr_eq
    · refine ⟨(false, ⟨g, hg_pos, hg_cop⟩, c), Subtype.ext ?_⟩
      dsimp only [cosetRayMap, sgnInt_false]
      have hu : (cosetRepSL2 c)⁻¹ 1 0 / (N : ℤ) = -m' := by
        rw [show (cosetRepSL2 c)⁻¹ 1 0 = (-m') * (N : ℤ) by linarith, Int.mul_ediv_cancel _ hN0]
      rw [hu, show (cosetRepSL2 c)⁻¹ 1 1 = -r' by linarith]
      exact Prod.ext (by linarith [hm_eq]) (by linarith [hr_eq])

lemma half_moebiusThetaKernel_eq_tsum_cosets {N : ℕ} [NeZero N] {t : ℝ} (ht : 0 < t)
    (w : ℍ) : ENNReal.ofReal ((2 : ℝ)⁻¹ * moebiusThetaKernel N t w) =
      ∑' g : {g : ℕ // 0 < g ∧ Nat.Coprime g N}, ∑' c : G0Proj N ⧸ HInftyProj N,
        ENNReal.ofReal (Real.exp (-Real.pi * (g.1 : ℝ) ^ 2 * t /
          ((N : ℝ) * ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im))) := by
  let term : {p : ℤ × ℤ // p ≠ 0 ∧ Nat.Coprime p.2.natAbs N} → ℝ := fun p ↦
    Real.exp (-Real.pi * t *
      Complex.normSq ((p.1.1 : ℂ) * (N : ℂ) * (w : ℂ) + (p.1.2 : ℂ)) / ((N : ℝ) * w.im))
  have hsum_term : Summable term :=
    ((Real.summable_latticeTheta_term ht (natScaleH N (NeZero.pos N) w)).comp_injective
      Subtype.val_injective).congr fun p ↦ by
        simp only [Function.comp_apply, term]
        rw [latticeTheta_term_eq, natScaleH_coe, natScaleH_im, ← mul_assoc]
  rw [moebiusThetaKernel_eq_tsum_coprime ht w,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_tsum_of_nonneg (fun p ↦ (Real.exp_pos _).le) hsum_term,
    ← (cosetRayEquiv N).tsum_eq, tsum_prod', tsum_bool]
  have hbool : ∀ (b : Bool) (gc : {g : ℕ // 0 < g ∧ Nat.Coprime g N} × (G0Proj N ⧸ HInftyProj N)),
      ENNReal.ofReal (term ((cosetRayEquiv N) (b, gc))) =
        ENNReal.ofReal (Real.exp (-Real.pi * (gc.1.1 : ℝ) ^ 2 * t /
          ((N : ℝ) * ((((gc.2.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im))) := by
    intro b ⟨g, c⟩
    let δ : SL(2, ℤ) := (cosetRepSL2 c)⁻¹
    obtain ⟨huN, _, _, _⟩ := cosetRep_inv_coprime c
    have hsgn_sq : Complex.normSq (sgnInt b g.1 : ℂ) = (g.1 : ℝ) ^ 2 := by
      cases b
      · simp [Complex.normSq_neg, Complex.normSq_natCast, sq]
      · simp [Complex.normSq_natCast, sq]
    have hden_eq : ((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) + ((δ 1 1 : ℤ) : ℂ) =
        denom δ w := by
      rw [show ((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) = ((δ 1 0 : ℤ) : ℂ) by exact_mod_cast huN]
      simp [denom]
    have hcout_inv : (((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) = QuotientGroup.mk δ := by
      rw [Subgroup.coe_inv, ← cosetRepSL2_mk_eq c, ← QuotientGroup.mk_inv]
    have hden_ne : Complex.normSq (denom δ w) ≠ 0 := by
      have him_pos : 0 < (δ • w).im := (δ • w).im_pos
      rw [ModularGroup.im_smul_eq_div_normSq] at him_pos
      exact fun h0 ↦ by simp [h0] at him_pos
    have hnsq : Complex.normSq (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
        ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) =
        (g.1 : ℝ) ^ 2 * (w.im / ((((c.out : G0Proj N)⁻¹ : G0Proj N) : PSL(2, ℤ)) • w).im) := by
      rw [show (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
          ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) = (sgnInt b g.1 : ℂ) *
            (((δ 1 0 / (N : ℤ) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) + ((δ 1 1 : ℤ) : ℂ)) by
          push_cast
          ring,
        Complex.normSq_mul, hsgn_sq, hden_eq, hcout_inv, UpperHalfPlane.pslMk_smul,
        ModularGroup.im_smul_eq_div_normSq]
      field_simp [hden_ne, w.im_ne_zero]
    change ENNReal.ofReal (Real.exp (-Real.pi * t *
      Complex.normSq (((sgnInt b g.1 * (δ 1 0 / (N : ℤ)) : ℤ) : ℂ) * (N : ℂ) * (w : ℂ) +
        ((sgnInt b g.1 * (δ 1 1) : ℤ) : ℂ)) / ((N : ℝ) * w.im))) = _
    rw [hnsq]
    congr 2
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), w.im_ne_zero, UpperHalfPlane.im_ne_zero _]
  rw [tsum_congr (hbool false), tsum_congr (hbool true), ← two_mul, ← mul_assoc]
  have h2cancel : ENNReal.ofReal (2 : ℝ)⁻¹ * (2 : ℝ≥0∞) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h2cancel, one_mul, tsum_prod']

end ModularForm

end

end
