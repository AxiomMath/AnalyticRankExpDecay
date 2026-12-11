/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/Iwasawa/KatoCohortAssembly/GammaRayDecomp.lean`.
-/

module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

public import AnalyticRankExpDecay.ModularForms.JacobiTheta.LatticeTheta

import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion
import TauCeti.NumberTheory.ModularForms.Petersson.Basic

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import Mathlib.Tactic.Lemma

/-!
# The normal subgroup `Γ(N)`, fundamental domains and the ray decomposition

Group-theoretic and lattice-theta preliminaries for unfolding Rankin–Selberg integrals over
`Γ(N)`. The scaled lattice theta function `θ(t; M w)` (`natScaleH`) is `Γ₀(N)`-invariant for
`M ∣ N`, and so is the Petersson density `|f(w)|² (Im w)^k` of a cusp form with character. The
image `Γ̄(N)` of `Γ(N)` in `PSL₂(ℤ)` is normal (`normal_gammaNProj`); the strip
`0 < Re z < N` is a fundamental domain for its stabilizer `⟨T^N⟩` of `∞`
(`isFundamentalDomain_openStrip`), and every translate of a fundamental domain for a normal
subgroup is again one (`isFundamentalDomain_smul_normal`).

## Main results

* `natScaleH`, `latticeTheta_sub_one_eq_tsum_ne_zero`, `latticeTheta_natScaleH_gamma0_smul`,
  `petersson_self_gamma0_smul`: the scaled theta function and the `Γ₀(N)`-invariance of the
  integrand.
* `hInftyPSL`, `gammaNProj`, `hInftyGammaN`, `openStrip`, `gammaDomain`.
* `isFundamentalDomain_openStrip`, `isFundamentalDomain_smul_normal`.
* `sl2_mul_entry`, `T_zpow_mul_row_one`, `eq_T_zpow_of_row_one`: `SL₂(ℤ)` matrix identities used
  throughout `RankinSelberg/*`.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

open ModularForm

open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace AnalyticRankExpDecay.ThetaRankinSelberg

/-! ### Scaled lattice theta functions and `SL₂(ℤ)` identities -/

/-- Positive integer scaling $w \mapsto M w$ on the upper half-plane. -/
@[expose]
def natScaleH (M : ℕ) (hM : 0 < M) (w : ℍ) : ℍ :=
  ⟨(M : ℂ) * (w : ℂ), by simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hM) w.im_pos⟩

/-- Imaginary part of `natScaleH M hM w`. -/
@[simp]
theorem natScaleH_im (M : ℕ) (hM : 0 < M) (w : ℍ) :
    (natScaleH M hM w).im = (M : ℝ) * w.im := by
  simp [natScaleH, ← UpperHalfPlane.coe_im]

/-- Complex coercion of `natScaleH M hM w`. -/
@[simp]
theorem natScaleH_coe (M : ℕ) (hM : 0 < M) (w : ℍ) :
    ((natScaleH M hM w : ℍ) : ℂ) = (M : ℂ) * (w : ℂ) :=
  rfl

/-- Rewriting a lattice-theta term via `Complex.normSq`. -/
theorem latticeTheta_term_eq (α : ℝ) (z : ℍ) (p : ℤ × ℤ) :
    Real.exp (-Real.pi * α * (‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 / z.im)) =
      Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im) := by
  rw [← Complex.normSq_eq_norm_sq, mul_div_assoc']

/-- Nonzero-vector sum representation of `Real.latticeTheta α z - 1`. -/
theorem latticeTheta_sub_one_eq_tsum_ne_zero {α : ℝ} (hα : 0 < α) (z : ℍ) :
    Real.latticeTheta α z - 1 = ∑' p : {p : ℤ × ℤ // p ≠ 0},
      Real.exp (-Real.pi * α *
        Complex.normSq ((p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)) / z.im) := by
  have hsum := (Real.summable_latticeTheta_term hα z).congr (latticeTheta_term_eq α z)
  let g : ℤ × ℤ → ℝ := fun p ↦ if p = 0 then 0
    else Real.exp (-Real.pi * α * Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im)
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun _ ↦ ite_nonneg le_rfl (Real.exp_pos _).le)
    (fun p ↦ by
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
  have hsub : ∑' p : ℤ × ℤ, g p = ∑' p : {p : ℤ × ℤ // p ≠ 0},
      Real.exp (-Real.pi * α * Complex.normSq ((p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)) / z.im) := by
    change _ = ∑' p : ↑{p : ℤ × ℤ | p ≠ 0}, _
    rw [tsum_subtype {p : ℤ × ℤ | p ≠ 0} (fun p ↦ Real.exp (-Real.pi * α *
      Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) / z.im))]
    exact tsum_congr fun p ↦ by
      rcases eq_or_ne p 0 with rfl | hp
      · simp [g]
      · simp [g, hp]
  linarith

lemma normSq_zmod_unit_char {N : ℕ} [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    Complex.normSq (χ u : ℂ) = 1 := by
  have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have hnp : ‖(χ u : ℂ)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]
  rw [Complex.normSq_eq_norm_sq,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnp, one_pow]

/-- $\Gamma_0(N)$-invariance of $|f(w)|^2 (\mathrm{Im}\, w)^k$ for
$f \in S_k(\Gamma_1(N), \chi)$. -/
theorem petersson_self_gamma0_smul {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) k χ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (w : ℍ) :
    Complex.normSq (f (γ • w)) * (γ • w).im ^ k = Complex.normSq (f w) * w.im ^ k := by
  let g : ↥(Gamma0 N) := ⟨γ, hγ⟩
  have hslash := (TauCeti.mem_cuspFormCharSpace_iff_nebentypus k χ f).mp hfχ g
  change ⇑f ∣[k] γ = _ at hslash
  have hpet := petersson_slash_SL k (⇑f) (⇑f) γ w
  rw [hslash, petersson_self_eq_ofReal, petersson_self_eq_ofReal] at hpet
  simpa [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
    normSq_zmod_unit_char χ ((Gamma0Map N).toHomUnits g)] using (Complex.ofReal_injective hpet).symm

/-- $\Gamma_0(N)$-invariance of `Real.latticeTheta t (natScaleH M hM w)` when $M \mid N$. -/
theorem latticeTheta_natScaleH_gamma0_smul {N M : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (t : ℝ) (w : ℍ) :
    Real.latticeTheta t (natScaleH M hM (γ • w)) = Real.latticeTheta t (natScaleH M hM w) := by
  have hcN : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hcM : (M : ℤ) ∣ γ 1 0 := dvd_trans (Int.natCast_dvd_natCast.mpr hMN) hcN
  have hMc : (M : ℤ) * (γ 1 0 / (M : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hcM
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  let γM : SL(2, ℤ) := ⟨Matrix.of ![![γ 0 0, (M : ℤ) * γ 0 1], ![γ 1 0 / (M : ℤ), γ 1 1]], by
    simp only [Matrix.det_fin_two_of]
    linear_combination hdet - γ 0 1 * hMc⟩
  have hsmul : natScaleH M hM (γ • w) = γM • natScaleH M hM w := by
    apply UpperHalfPlane.ext
    rw [natScaleH_coe, UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply, natScaleH_coe]
    have hMcC : (M : ℂ) * ((γ 1 0 / (M : ℤ) : ℤ) : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hMc
    have hnum : (M : ℂ) * ((γ 0 0 : ℂ) * (w : ℂ) + (γ 0 1 : ℂ)) =
        (γM 0 0 : ℂ) * ((M : ℂ) * (w : ℂ)) + (γM 0 1 : ℂ) := by
      simp only [γM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast]
      ring
    have hden : (γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ) =
        (γM 1 0 : ℂ) * ((M : ℂ) * (w : ℂ)) + (γM 1 1 : ℂ) := by
      simp only [γM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination -(w : ℂ) * hMcC
    change (M : ℂ) * (num γ w / denom γ w) = num γM (natScaleH M hM w) / denom γM (natScaleH M hM w)
    rw [← mul_div_assoc]
    have hEntry : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
        (((Matrix.SpecialLinearGroup.toGL (A.map (Int.castRingHom ℝ)) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ) = (A i j : ℂ) := fun A i j ↦ by
      simp [Matrix.SpecialLinearGroup.toGL]
    simp only [num, denom, natScaleH_coe, hEntry]
    rw [← hnum, ← hden]
  rw [hsmul, Real.latticeTheta_smul]

lemma sl2_neg_mul (A B : SL(2, ℤ)) : (-A) * B = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

lemma sl2_mul_neg (A B : SL(2, ℤ)) : A * (-B) = -(A * B) := Subtype.ext (Matrix.ext
  fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])

lemma sl2_neg_inv (A : SL(2, ℤ)) : (-A)⁻¹ = -A⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [sl2_neg_mul, sl2_mul_neg, neg_neg, mul_inv_cancel])

lemma sl2_mul_entry (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma T_zpow_mul_row_one (m : ℤ) (X : SL(2, ℤ)) :
    (ModularGroup.T ^ m * X) 1 0 = X 1 0 ∧ (ModularGroup.T ^ m * X) 1 1 = X 1 1 := by
  have h10 : (ModularGroup.T ^ m) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ m) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  rw [sl2_mul_entry, sl2_mul_entry, h10, h11]
  omega

lemma eq_T_zpow_of_row_one {M : SL(2, ℤ)} (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) :
    M = ModularGroup.T ^ (M 0 1) := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
  rw [h10, h11, mul_one, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hdet, h10, h11]

lemma mul_eq_T_zpow_of_inv_row_eq {X Z : SL(2, ℤ)}
    (hc : X 1 0 = Z⁻¹ 1 0) (hd : X 1 1 = Z⁻¹ 1 1) : X * Z = ModularGroup.T ^ ((X * Z) 0 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries Z⁻¹
  have hZ : Z = (Z⁻¹)⁻¹ := (inv_inv Z).symm
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one Z⁻¹
  refine eq_T_zpow_of_row_one ?_ ?_
  · rw [hZ, sl2_mul_entry, h00, h10, hc, hd]; ring
  · rw [hZ, sl2_mul_entry, h01, h11, hc, hd]; linear_combination hdet

/-! ### The normal subgroup `Γ̄(N)` and the strip fundamental domain -/

/-- Parabolic subgroup $H_\infty = \langle T \rangle \le \mathrm{PSL}_2(\mathbb{Z})$. -/
@[expose, expose]
def hInftyPSL : Subgroup PSL(2, ℤ) :=
  Subgroup.zpowers (QuotientGroup.mk ModularGroup.T : PSL(2, ℤ))

/-- Projective image $\overline{\Gamma}(N) \trianglelefteq \mathrm{PSL}_2(\mathbb{Z})$ of
$\Gamma(N)$. -/
@[expose, expose]
def gammaNProj (N : ℕ) : Subgroup PSL(2, ℤ) :=
  (CongruenceSubgroup.Gamma N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

/-- Normality of `gammaNProj N` in `PSL(2, ℤ)`. -/
instance normal_gammaNProj (N : ℕ) : (gammaNProj N).Normal :=
  Subgroup.Normal.map (Gamma_normal N) (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))
    (QuotientGroup.mk'_surjective _)

lemma mem_gamma_T_zpow (N : ℕ) (q : ℤ) :
    ModularGroup.T ^ ((N : ℤ) * q) ∈ CongruenceSubgroup.Gamma N := by
  rw [Gamma_mem]
  have h00 : (ModularGroup.T ^ ((N : ℤ) * q) : SL(2, ℤ)) 0 0 = 1 := by
    simp [ModularGroup.coe_T_zpow]
  have h01 : (ModularGroup.T ^ ((N : ℤ) * q) : SL(2, ℤ)) 0 1 = (N : ℤ) * q := by
    simp [ModularGroup.coe_T_zpow]
  have h10 : (ModularGroup.T ^ ((N : ℤ) * q) : SL(2, ℤ)) 1 0 = 0 := by
    simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ ((N : ℤ) * q) : SL(2, ℤ)) 1 1 = 1 := by
    simp [ModularGroup.coe_T_zpow]
  rw [h00, h01, h10, h11]
  simp

/-- Translation generator $T^N$ in `gammaNProj N`. -/
@[expose]
def tGammaNProj (N : ℕ) : gammaNProj N :=
  ⟨QuotientGroup.mk (ModularGroup.T ^ (N : ℤ)), Subgroup.mem_map.mpr
    ⟨ModularGroup.T ^ (N : ℤ), by simpa using mem_gamma_T_zpow N 1, rfl⟩⟩

/-- Parabolic subgroup $H_{\infty, N} = H_\infty \cap \overline{\Gamma}(N)$ inside
`gammaNProj N`. -/
@[expose, expose]
def hInftyGammaN (N : ℕ) : Subgroup (gammaNProj N) :=
  hInftyPSL.subgroupOf (gammaNProj N)

/-- Membership in `hInftyGammaN N` is exact membership in $\langle T^N \rangle$ for all
$N \ge 1$. -/
theorem mem_hInftyGammaN_iff {N : ℕ} (x : gammaNProj N) :
    x ∈ hInftyGammaN N ↔ x ∈ Subgroup.zpowers (tGammaNProj N) := by
  rw [hInftyGammaN, Subgroup.mem_subgroupOf, hInftyPSL, Subgroup.mem_zpowers_iff,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨γ, hγ, hγmk⟩ := Subgroup.mem_map.mp x.2
    have hmk : (QuotientGroup.mk (ModularGroup.T ^ m) : PSL(2, ℤ)) = QuotientGroup.mk γ := by
      rw [QuotientGroup.mk_zpow, hm]
      exact hγmk.symm
    have hdiv : (N : ℤ) ∣ m := by
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
        (QuotientGroup.eq.mp hmk) with h1 | hneg
      · have hγeq : γ = ModularGroup.T ^ m := (eq_of_inv_mul_eq_one h1).symm
        have h01 := (Gamma_mem.mp (hγeq ▸ hγ)).2.1
        have he : (ModularGroup.T ^ m : SL(2, ℤ)) 0 1 = m := by simp [ModularGroup.coe_T_zpow]
        rw [he] at h01
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd m N).mp h01
      · have hγeq : γ = -(ModularGroup.T ^ m) := by
          have hmul := (congrArg (ModularGroup.T ^ m * ·) hneg).symm
          rw [← mul_assoc, mul_inv_cancel, one_mul, sl2_mul_neg, mul_one] at hmul
          exact hmul.symm
        have h01 := (Gamma_mem.mp (hγeq ▸ hγ)).2.1
        have hneg01 : (-(ModularGroup.T ^ m) : SL(2, ℤ)) 0 1 = -m := by
          change -((ModularGroup.T ^ m : SL(2, ℤ)) 0 1) = -m
          simp [ModularGroup.coe_T_zpow]
        rw [hneg01] at h01
        exact dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-m) N).mp h01)
    obtain ⟨q, rfl⟩ := hdiv
    refine ⟨q, Subtype.ext ?_⟩
    rw [Subgroup.coe_zpow]
    change (QuotientGroup.mk (ModularGroup.T ^ (N : ℤ)) : PSL(2, ℤ)) ^ q = x.1
    rw [← QuotientGroup.mk_zpow, ← zpow_mul, QuotientGroup.mk_zpow, hm]
  · rintro ⟨q, rfl⟩
    refine ⟨(N : ℤ) * q, ?_⟩
    rw [Subgroup.coe_zpow]
    change (QuotientGroup.mk ModularGroup.T : PSL(2, ℤ)) ^ ((N : ℤ) * q) =
      (QuotientGroup.mk (ModularGroup.T ^ (N : ℤ)) : PSL(2, ℤ)) ^ q
    rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow, ← zpow_mul]

/-- Action of `(tGammaNProj N) ^ q` on $\mathbb{H}$ is horizontal translation by $N q$. -/
theorem tGammaNProj_zpow_smul (N : ℕ) (q : ℤ) (w : ℍ) :
    ((((tGammaNProj N) ^ q : gammaNProj N) : PSL(2, ℤ)) • w) = (((N : ℤ) * q : ℤ) : ℝ) +ᵥ w := by
  have hcoe : (((tGammaNProj N) ^ q : gammaNProj N) : PSL(2, ℤ)) =
      (QuotientGroup.mk (ModularGroup.T ^ ((N : ℤ) * q)) : PSL(2, ℤ)) := by
    rw [Subgroup.coe_zpow]
    change (QuotientGroup.mk (ModularGroup.T ^ (N : ℤ)) : PSL(2, ℤ)) ^ q = _
    rw [← QuotientGroup.mk_zpow, ← zpow_mul]
  rw [hcoe, ← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_mk,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, TauCeti.UpperHalfPlane.upperRightHom_smul]

/-- Open vertical strip $\{w \in \mathbb{H} : 0 < \mathrm{Re}(w) < N\}$. -/
@[expose, expose]
def openStrip (N : ℕ) : Set ℍ := {w : ℍ | 0 < w.re ∧ w.re < (N : ℝ)}

/-- Measurability of `openStrip N`. -/
theorem measurableSet_openStrip (N : ℕ) : MeasurableSet (openStrip N) :=
  ((isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const)).measurableSet

/-- `openStrip N` is a fundamental domain for `hInftyGammaN N` on $\mathbb{H}$. -/
theorem isFundamentalDomain_openStrip (N : ℕ) [NeZero N] :
    IsFundamentalDomain (hInftyGammaN N) (openStrip N) (volume : Measure ℍ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨(measurableSet_openStrip N).nullMeasurableSet, ?_, ?_⟩
  · have hnull : (volume : Measure ℍ) (⋃ m : ℤ, {w : ℍ | w.re = (N : ℝ) * (m : ℝ)}) = 0 :=
      measure_iUnion_null fun m ↦ TauCeti.UpperHalfPlane.volume_setOf_re_eq ((N : ℝ) * (m : ℝ))
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    let q : ℤ := -Int.floor (w.re / (N : ℝ))
    refine ⟨⟨(tGammaNProj N) ^ q, (mem_hInftyGammaN_iff _).mpr (Subgroup.zpow_mem_zpowers _ q)⟩, ?_⟩
    change (((tGammaNProj N) ^ q : gammaNProj N) : PSL(2, ℤ)) • w ∈ openStrip N
    rw [tGammaNProj_zpow_smul]
    have hfl_le : (Int.floor (w.re / (N : ℝ)) : ℝ) * (N : ℝ) ≤ w.re :=
      (le_div_iff₀ hN_pos).mp (Int.floor_le (w.re / (N : ℝ)))
    have hfl_lt : (Int.floor (w.re / (N : ℝ)) : ℝ) * (N : ℝ) < w.re :=
      lt_of_le_of_ne hfl_le fun heq ↦ hw (Set.mem_iUnion.mpr
        ⟨Int.floor (w.re / (N : ℝ)),
          show w.re = (N : ℝ) * (Int.floor (w.re / (N : ℝ)) : ℝ) by linarith⟩)
    have hhi : w.re < ((Int.floor (w.re / (N : ℝ)) : ℝ) + 1) * (N : ℝ) :=
      (div_lt_iff₀ hN_pos).mp (Int.lt_floor_add_one (w.re / (N : ℝ)))
    simp only [openStrip, Set.mem_ofPred_eq, UpperHalfPlane.vadd_re, q, Int.cast_mul,
      Int.cast_natCast, Int.cast_neg]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro g₁ g₂ hne
    obtain ⟨q₁, hq₁⟩ := Subgroup.mem_zpowers_iff.mp ((mem_hInftyGammaN_iff g₁.1).mp g₁.2)
    obtain ⟨q₂, hq₂⟩ := Subgroup.mem_zpowers_iff.mp ((mem_hInftyGammaN_iff g₂.1).mp g₂.2)
    have hqne : q₁ ≠ q₂ := fun h ↦ hne (Subtype.ext (by rw [← hq₁, ← hq₂, h]))
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    obtain ⟨w₁, ⟨hw₁0, hw₁N⟩, rfl⟩ := hz₁
    obtain ⟨w₂, ⟨hw₂0, hw₂N⟩, heq⟩ := hz₂
    change (((g₂ : gammaNProj N) : PSL(2, ℤ)) • w₂) =
      (((g₁ : gammaNProj N) : PSL(2, ℤ)) • w₁) at heq
    rw [← hq₂, tGammaNProj_zpow_smul, ← hq₁, tGammaNProj_zpow_smul] at heq
    have hre := congrArg UpperHalfPlane.re heq
    simp only [UpperHalfPlane.vadd_re, Int.cast_mul, Int.cast_natCast] at hre
    have hdiff : |(N : ℝ) * ((q₁ : ℝ) - (q₂ : ℝ))| < (N : ℝ) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : (1 : ℝ) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| :=
      mod_cast Int.one_le_abs (sub_ne_zero.mpr hqne)
    rw [abs_mul, abs_of_pos hN_pos] at hdiff
    nlinarith

/-- Open coset tiling fundamental domain for $\overline{\Gamma}(N)$. -/
@[expose]
def gammaDomain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter,
    ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)

/-- Unfolding identity for `gammaDomain`. -/
theorem gammaDomain_def (N : ℕ) :
    gammaDomain N =
      ⋃ q : SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma N).withCenter,
        ((q.out : SL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ) :=
  rfl

/-- Left translation of a fundamental domain for a normal subgroup of $\mathrm{PSL}_2(\mathbb{Z})$
remains a fundamental domain for that subgroup. -/
theorem isFundamentalDomain_smul_normal {Γ : Subgroup PSL(2, ℤ)} (hnorm : Γ.Normal)
    {D : Set ℍ} (hD : IsFundamentalDomain Γ D (volume : Measure ℍ)) (g : PSL(2, ℤ)) :
    IsFundamentalDomain Γ (g • D) (volume : Measure ℍ) := by
  refine ⟨hD.nullMeasurableSet.smul g, ?_, ?_⟩
  · have hcov := (measurePreserving_smul g⁻¹ (volume : Measure ℍ)).quasiMeasurePreserving.ae
      hD.ae_covers
    filter_upwards [hcov] with x hx
    obtain ⟨γ, hγ⟩ := hx
    refine ⟨⟨g * γ.1 * g⁻¹, hnorm.conj_mem γ.1 γ.2 g⟩, ?_⟩
    change (g * γ.1 * g⁻¹ : PSL(2, ℤ)) • x ∈ g • D
    rw [Set.mem_smul_set_iff_inv_smul_mem, mul_smul, mul_smul, inv_smul_smul]
    exact hγ
  · intro γ₁ γ₂ hne
    have hne' : (⟨g⁻¹ * γ₁.1 * g, hnorm.conj_mem' γ₁.1 γ₁.2 g⟩ : Γ) ≠
        ⟨g⁻¹ * γ₂.1 * g, hnorm.conj_mem' γ₂.1 γ₂.2 g⟩ := fun h ↦ hne (Subtype.ext <| by
      have hval : g⁻¹ * γ₁.1 * g = g⁻¹ * γ₂.1 * g := congrArg Subtype.val h
      exact mul_left_cancel (mul_right_cancel hval))
    have had := hD.aedisjoint hne'
    have hset : ∀ γ : Γ, γ • (g • D) =
        g • ((⟨g⁻¹ * γ.1 * g, hnorm.conj_mem' γ.1 γ.2 g⟩ : Γ) • D) := fun γ ↦ by
      change (γ.1 : PSL(2, ℤ)) • (g • D) = g • ((g⁻¹ * γ.1 * g) • D)
      rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel_left]
    change (volume : Measure ℍ) ((γ₁ • (g • D)) ∩ (γ₂ • (g • D))) = 0
    rw [hset γ₁, hset γ₂, ← Set.smul_set_inter, MeasureTheory.measure_smul]
    exact had

end AnalyticRankExpDecay.ThetaRankinSelberg

end

end
