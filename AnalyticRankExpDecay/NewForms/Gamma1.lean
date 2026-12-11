module

public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

public import AnalyticRankExpDecay.Basic

import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import Mathlib.Tactic.TypeStar

/-!
# Newforms of trivial nebentypus are TauCeti's newforms

Our `HolomorphicNewform` is a cusp form on `Γ₀(q)` that is Petersson-orthogonal to the dilations
`h(dτ)` of the cusp forms `h` of `Γ₀(M)`, `M` a proper divisor of `q`, and an eigenvector of every
`T_n` (`n ≥ 1`) through the coefficient formula `heckeCoeff`, with `a₁ = 1`. TauCeti's
`HeckeRing.GL2.Newform N k` is a cusp form on `Γ₁(N)` with a nebentypus, eigen for the Hecke
operators prime to `N`, Petersson-orthogonal to the level raises of the cusp forms of `Γ₁(M)`, with
`a₁ = 1`. For trivial nebentypus the two notions agree; this file proves it in both directions.

## Main definitions

* `toGamma1`: the restriction `S_k(Γ₀(q)) → S_k(Γ₁(q))`.
* `toNewform g`: the TauCeti newform of level `g.q`, weight `g.k` and trivial nebentypus underlying
  `g`, with the coefficients of `g.f` (`qExpansion_toNewform`).
* `ofNewform F hχ hk hke`: the `HolomorphicNewform` of a TauCeti newform `F` of trivial
  nebentypus and even weight `k ≥ 2`, with the same function (`coe_ofNewform_f`).

## Main results

* `petersson_eq_peterssonInnerCosets`: our Petersson product is TauCeti's on `Γ₀(q)`, and
  `peterssonInnerCosets_toGamma1`: restriction to `Γ₁(q)` multiplies it by the index.
* `isNewForm_iff`: `IsNewForm q k f ↔ toGamma1 f ∈ TauCeti.cuspFormsNew q k`.
* `qExpansion_coeff_heckeT_toGamma1`: TauCeti's `T_n` acts on `q`-expansions of
  trivial-nebentypus forms by `heckeCoeff`.
* `heckeCoeff_eq_mul_of_isHeckeEigenform`, `heckeT_toGamma1_eq_smul`: on a normalized eigenform
  the eigenvalue of `T_n` is `a_n`, and `T_n f = a_n f`.
* `isHeckeEigenform_gamma0Form`: a newform of trivial nebentypus is a Hecke eigenform in our
  sense.
* `holomorphicNewform_ext`: newforms with the same level, weight and function are equal.
-/

@[expose] public section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm ComplexConjugate

namespace AnalyticRankExpDecay

variable {q k : ℕ}

/-! ### Restriction to `Γ₁(q)` and the Petersson product -/

/-- The restriction of a cusp form on `Γ₀(q)` to `Γ₁(q)` (the same function). -/
noncomputable def toGamma1 (f : cuspSpace q k) : CuspForm ((Gamma1 q).map (mapGL ℝ)) (k : ℤ) :=
  CuspForm.restrict (Gamma1_map_le_Gamma0_map q) f

/-- `toGamma1 f` is the same function as `f`. -/
@[simp] theorem coe_toGamma1 (f : cuspSpace q k) : ⇑(toGamma1 f) = ⇑f := rfl

/-- A coset sum of a function of the coset representatives depends on the subgroup only. -/
theorem finsum_quotient_out_congr {G : Type*} [Group G] {H H' : Subgroup G} (h : H = H')
    (F : G → ℂ) : ∑ᶠ x : G ⧸ H, F (Quotient.out x) = ∑ᶠ x : G ⧸ H', F (Quotient.out x) := by
  subst h; rfl

/-- `-1 ∈ Γ₀(q)`, so adjoining the centre does not change `Γ₀(q)`. -/
theorem withCenter_Gamma0 (q : ℕ) : (Gamma0 q).withCenter = Gamma0 q :=
  le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 q).le_withCenter

/-- Our Petersson product on `S_k(Γ₀(q))` is TauCeti's coset Petersson product on `Γ₀(q)`. -/
theorem petersson_eq_peterssonInnerCosets [NeZero q] (f g : cuspSpace q k) :
    petersson q k f g = CuspForm.peterssonInnerCosets f g := by
  rw [CuspForm.peterssonInnerCosets_def, ← finsum_eq_sum_of_fintype]
  simp only [UpperHalfPlane.peterssonInner_def]
  exact finsum_quotient_out_congr (withCenter_Gamma0 q).symm
    (fun x => ∫ τ in ModularGroup.fd,
      UpperHalfPlane.petersson (k : ℤ) (⇑f ∣[(k : ℤ)] x⁻¹) (⇑g ∣[(k : ℤ)] x⁻¹) τ)

/-- Hermitian symmetry of our Petersson product. -/
theorem petersson_conj_symm [NeZero q] (f g : cuspSpace q k) :
    conj (petersson q k g f) = petersson q k f g := by
  rw [petersson_eq_peterssonInnerCosets, petersson_eq_peterssonInnerCosets,
    CuspForm.peterssonInnerCosets_conj_symm]

/-- The index `[Γ₀(q)·{±1} : Γ₁(q)·{±1}]` is nonzero. -/
theorem relIndex_Gamma1_Gamma0_ne_zero [NeZero q] :
    (Gamma1 q).withCenter.relIndex (Gamma0 q).withCenter ≠ 0 :=
  haveI := Subgroup.isFiniteRelIndex_of_finiteIndex (H := (Gamma1 q).withCenter)
    (K := (Gamma0 q).withCenter)
  Subgroup.relIndex_ne_zero

/-- Restricting to `Γ₁(q)` multiplies the Petersson product by the index. -/
theorem peterssonInnerCosets_toGamma1 [NeZero q] (f g : cuspSpace q k) :
    CuspForm.peterssonInnerCosets (toGamma1 f) (toGamma1 g) =
      ((Gamma1 q).withCenter.relIndex (Gamma0 q).withCenter : ℂ) * petersson q k f g := by
  rw [petersson_eq_peterssonInnerCosets]
  exact CuspForm.peterssonInnerCosets_restrict_restrict _ f g

/-- Orthogonality at level `Γ₁(q)` and at level `Γ₀(q)` agree. -/
theorem peterssonInnerCosets_toGamma1_eq_zero_iff [NeZero q] (f g : cuspSpace q k) :
    CuspForm.peterssonInnerCosets (toGamma1 f) (toGamma1 g) = 0 ↔ petersson q k f g = 0 := by
  rw [peterssonInnerCosets_toGamma1, mul_eq_zero, Nat.cast_eq_zero]
  simp [relIndex_Gamma1_Gamma0_ne_zero]

/-- The restriction of a `Γ₀(q)` form has trivial nebentypus. -/
theorem toGamma1_mem_cuspFormCharSpace_one [NeZero q] (f : cuspSpace q k) :
    toGamma1 f ∈ TauCeti.cuspFormCharSpace (k : ℤ) (1 : (ZMod q)ˣ →* ℂˣ) := by
  rw [TauCeti.mem_cuspFormCharSpace_one_iff]
  intro γ hγ
  exact SlashInvariantFormClass.slash_action_eq f γ hγ

/-- A cusp form on `Γ₁(q)` of trivial nebentypus is the restriction of a `Γ₀(q)` form. -/
theorem exists_toGamma1_eq_of_mem [NeZero q] {F : CuspForm ((Gamma1 q).map (mapGL ℝ)) (k : ℤ)}
    (hF : F ∈ TauCeti.cuspFormCharSpace (k : ℤ) (1 : (ZMod q)ˣ →* ℂˣ)) :
    ∃ f : cuspSpace q k, toGamma1 f = F := by
  rw [TauCeti.cuspFormCharSpace_one_eq_range] at hF
  obtain ⟨f, rfl⟩ := hF
  exact ⟨f, by rw [CuspForm.restrictₗ_apply]; rfl⟩

/-- Our dilation `τ ↦ h(dτ)` is TauCeti's level raise `V_d`. -/
theorem dilate_eq_levelRaise {M d : ℕ} [NeZero d] (hdM : d * M ∣ q) (h : cuspSpace M k) :
    dilate d ⇑h =
      ⇑(TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hdM)
        (toGamma1 h)) := by
  funext τ
  simp only [TauCeti.CuspForm.levelRaise_apply, dilate, NeZero.pos d, ↓reduceDIte, coe_toGamma1]
  congr 1
  ext
  simp [TauCeti.coe_scaleGL_smul]

/-- **Newness agrees.** A cusp form on `Γ₀(q)` is new in our sense exactly when its restriction
lies in TauCeti's new subspace `S_k(Γ₁(q))ⁿᵉʷ`. -/
theorem isNewForm_iff [NeZero q] (f : cuspSpace q k) :
    IsNewForm q k f ↔ toGamma1 f ∈ TauCeti.cuspFormsNew q (k : ℤ) := by
  constructor
  · intro hf
    rw [TauCeti.mem_cuspFormsNew_iff_of_mem_cuspFormCharSpace
      (toGamma1_mem_cuspFormCharSpace_one f)]
    let V : Submodule ℂ (CuspForm ((Gamma1 q).map (mapGL ℝ)) (k : ℤ)) :=
      { carrier := {G | CuspForm.peterssonInnerCosets G (toGamma1 f) = 0}
        add_mem' := fun {a b} ha hb => by
          simp_all [CuspForm.peterssonInnerCosets_add_left]
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          simp_all [CuspForm.peterssonInnerCosets_smul_left] }
    have hle : TauCeti.cuspFormsOld q (k : ℤ) ⊓ TauCeti.cuspFormCharSpace (k : ℤ) 1 ≤ V := by
      refine TauCeti.cuspFormsOld_inf_cuspFormCharSpace_le ?_
      intro M d _ hdM hMq ψ hψ g hg
      have hM0 : M ≠ 0 := by
        rintro rfl
        rw [mul_zero, zero_dvd_iff] at hdM
        exact NeZero.ne q hdM
      have : NeZero M := ⟨hM0⟩
      have hMq' : M ∣ q := (Dvd.intro_left d rfl).trans hdM
      have hψ1 : ψ = 1 := by
        ext u
        obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hMq' u
        have := congrArg (fun χ : (ZMod q)ˣ →* ℂˣ => (χ v : ℂ)) hψ
        simpa using this.symm
      subst hψ1
      obtain ⟨h, rfl⟩ := exists_toGamma1_eq_of_mem hg
      have hL := TauCeti.levelRaise_mem_cuspFormsOld_inf_cuspFormCharSpace hdM hMq
        (ψ := 1) (χ := 1) (by rw [MonoidHom.one_comp]) hg
      obtain ⟨G, hG⟩ := exists_toGamma1_eq_of_mem hL.2
      change CuspForm.peterssonInnerCosets _ (toGamma1 f) = 0
      rw [← hG, peterssonInnerCosets_toGamma1_eq_zero_iff, ← petersson_conj_symm]
      have hlt : M < q := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) hMq') hMq
      rw [hf M (Nat.pos_of_ne_zero hM0) hMq' hlt d (NeZero.pos d) 
        (Nat.dvd_div_of_mul_dvd (mul_comm d M ▸ hdM)) h G
        ((congrArg DFunLike.coe hG).trans (dilate_eq_levelRaise hdM h).symm), map_zero]
    exact TauCeti.CuspForm.mem_peterssonOrthogonal_iff.mpr fun G hG => hle hG
  · intro hf M hM hMq hMlt d hd hdq h G hG
    have : NeZero d := ⟨hd.ne'⟩
    have hdM : d * M ∣ q := by
      rw [mul_comm]; exact Nat.mul_dvd_of_dvd_div hMq hdq
    have hold := TauCeti.levelRaise_mem_cuspFormsOld hdM hMlt.ne (k : ℤ) (toGamma1 h)
    have hGL : toGamma1 G =
        TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hdM)
          (toGamma1 h) :=
      DFunLike.coe_injective (hG.trans (dilate_eq_levelRaise hdM h))
    rw [TauCeti.cuspFormsNew_def, TauCeti.CuspForm.mem_peterssonOrthogonal_iff] at hf
    have h0 := hf _ hold
    rw [← hGL, peterssonInnerCosets_toGamma1_eq_zero_iff] at h0
    rw [← petersson_conj_symm, h0, map_zero]

/-! ### Hecke operators -/

/-- The zero extension of the trivial character modulo `q` is the indicator of `(d, q) = 1`. -/
theorem ofUnitHom_one_apply_natCast (d : ℕ) :
    (MulChar.ofUnitHom (1 : (ZMod q)ˣ →* ℂˣ) : DirichletCharacter ℂ q) d =
      if Nat.Coprime d q then 1 else 0 := by
  split_ifs with hd
  · have hu : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime d q).mpr hd
    rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
    simp
  · exact MulChar.map_nonunit _ fun hu => hd ((ZMod.isUnit_iff_coprime d q).mp hu)

/-- TauCeti's divisor-sum formula for `T_n` at trivial nebentypus is our `heckeCoeff`. -/
theorem sum_divisors_ofUnitHom_one_eq_heckeCoeff (hk : 1 ≤ k) (a : ℕ → ℂ) (n m : ℕ) :
    ∑ d ∈ (Nat.gcd m n).divisors,
        (MulChar.ofUnitHom (1 : (ZMod q)ˣ →* ℂˣ) : DirichletCharacter ℂ q) d *
          (d : ℂ) ^ ((k : ℤ) - 1) * a (m * n / d ^ 2) =
      heckeCoeff q k n a m := by
  rw [heckeCoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hz : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [ofUnitHom_one_apply_natCast, hz, zpow_natCast]
  split_ifs <;> simp

/-- The first coefficient of `T_n f` is `a_n(f)`. -/
theorem heckeCoeff_one (a : ℕ → ℂ) (n : ℕ) : heckeCoeff q k n a 1 = a n := by
  simp [heckeCoeff, Finset.filter_singleton]

/-- The `m`-th coefficient of `T_n` applied to the restriction of a `Γ₀(q)` form is our
`heckeCoeff`. -/
theorem qExpansion_coeff_heckeT_toGamma1 [NeZero q] (hk : 1 ≤ k) (f : cuspSpace q k) {n : ℕ}
    (hn : n ≠ 0) (m : ℕ) :
    (qExpansion 1 (HeckeRing.GL2.heckeRingHomCuspCharSpace (k : ℤ) 1
        (HeckeRing.GL2.heckeTCompositeGamma0 q n)
        ⟨toGamma1 f, toGamma1_mem_cuspFormCharSpace_one f⟩ :
          CuspForm ((Gamma1 q).map (mapGL ℝ)) (k : ℤ))).coeff m =
      heckeCoeff q k n (fun j => (qExpansion 1 ⇑f).coeff j) m := by
  rw [HeckeRing.GL2.qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn,
    ← sum_divisors_ofUnitHom_one_eq_heckeCoeff hk]
  rfl

/-- The constant coefficient of a cusp form vanishes. -/
theorem qExpansion_coeff_zero_cuspSpace [NeZero q] (f : cuspSpace q k) :
    (qExpansion 1 ⇑f).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero (toGamma1 f) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map q)

/-- For a Hecke eigenform in our sense with `a(1) = 1`, the eigenvalue of `T_n` is `a(n)`. -/
theorem heckeCoeff_eq_mul_of_isHeckeEigenform {f : cuspSpace q k} (he : IsHeckeEigenform q k f)
    (h1 : (qExpansion 1 ⇑f).coeff 1 = 1) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    heckeCoeff q k n (fun j => (qExpansion 1 ⇑f).coeff j) m =
      (qExpansion 1 ⇑f).coeff n * (qExpansion 1 ⇑f).coeff m := by
  obtain ⟨lam, hlam⟩ := he n hn
  have hl : lam = (qExpansion 1 ⇑f).coeff n := by
    have := hlam 1 le_rfl
    rw [heckeCoeff_one, h1, mul_one] at this
    exact this.symm
  rw [hlam m hm, hl]

/-- Our eigenform condition gives TauCeti's eigenvector equation `T_n f = a(n) f` at every
`n ≥ 1`. -/
theorem heckeT_toGamma1_eq_smul [NeZero q] (hk : 1 ≤ k) {f : cuspSpace q k}
    (he : IsHeckeEigenform q k f) (h1 : (qExpansion 1 ⇑f).coeff 1 = 1) {n : ℕ} (hn : n ≠ 0) :
    HeckeRing.GL2.heckeRingHomCuspCharSpace (k : ℤ) 1 (HeckeRing.GL2.heckeTCompositeGamma0 q n)
        ⟨toGamma1 f, toGamma1_mem_cuspFormCharSpace_one f⟩ =
      (qExpansion 1 ⇑f).coeff n •
        (⟨toGamma1 f, toGamma1_mem_cuspFormCharSpace_one f⟩ :
          TauCeti.cuspFormCharSpace (k : ℤ) (1 : (ZMod q)ˣ →* ℂˣ)) := by
  apply Subtype.ext
  apply CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map q)
  ext m
  simp only
  rw [qExpansion_coeff_heckeT_toGamma1 hk f hn m, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map q),
    PowerSeries.coeff_smul, coe_toGamma1, smul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [qExpansion_coeff_zero_cuspSpace, mul_zero, heckeCoeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [zero_mul, Nat.zero_div, qExpansion_coeff_zero_cuspSpace, mul_zero]
  · exact heckeCoeff_eq_mul_of_isHeckeEigenform he h1 (Nat.one_le_iff_ne_zero.mpr hn) hm

/-! ### From a `HolomorphicNewform` to a TauCeti newform -/

/-- The level of a `HolomorphicNewform` is nonzero. -/
instance (g : HolomorphicNewform) : NeZero g.q := ⟨by have := g.one_le_q; omega⟩

/-- The TauCeti newform of level `Γ₁(q)`, weight `k` and trivial nebentypus underlying a
`HolomorphicNewform`: the restriction of `g.f` to `Γ₁(q)`. -/
noncomputable def toNewform (g : HolomorphicNewform) : HeckeRing.GL2.Newform g.q (g.k : ℤ) where
  toCuspForm := toGamma1 g.f
  χ := 1
  mem_charSpace := toGamma1_mem_cuspFormCharSpace_one g.f
  eigenvalue n _ := (qExpansion 1 ⇑g.f).coeff n
  isEigen n _ := heckeT_toGamma1_eq_smul (by have := g.two_le_k; omega) g.isEigen g.normalized
    n.ne_zero
  ne_zero h := by
    have h1 := g.normalized
    have h0 : ⇑g.f = 0 := by rw [← coe_toGamma1 g.f, h]; rfl
    rw [h0] at h1
    simp [UpperHalfPlane.qExpansion_zero] at h1
  isNew := (isNewForm_iff g.f).mp g.isNew
  isNorm := g.normalized

/-- The cusp form of `toNewform g` is the restriction of `g.f`. -/
@[simp] theorem toNewform_toCuspForm (g : HolomorphicNewform) :
    (toNewform g).toCuspForm = toGamma1 g.f := rfl

/-- The cusp form of `toNewform g` is the function `g.f`. -/
@[simp] theorem coe_toNewform (g : HolomorphicNewform) :
    ⇑(toNewform g).toCuspForm = ⇑g.f := rfl

/-- `toNewform g` has trivial nebentypus. -/
@[simp] theorem toNewform_χ (g : HolomorphicNewform) : (toNewform g).χ = 1 := rfl

/-- `toNewform g` has the `q`-expansion of `g`. -/
theorem qExpansion_toNewform (g : HolomorphicNewform) :
    qExpansion 1 ⇑(toNewform g).toCuspForm = qExpansion 1 ⇑g.f := rfl

/-! ### From a TauCeti newform of trivial nebentypus to a `HolomorphicNewform` -/

section OfNewform

variable {N : ℕ} [NeZero N]

/-- A newform of trivial nebentypus comes from a `Γ₀(N)` form. -/
theorem exists_toGamma1_eq_toCuspForm (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) :
    ∃ f : cuspSpace N k, toGamma1 f = F.toCuspForm :=
  exists_toGamma1_eq_of_mem (hχ ▸ F.mem_charSpace)

/-- The `Γ₀(N)` cusp form underlying a TauCeti newform of trivial nebentypus. -/
noncomputable def gamma0Form (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) :
    cuspSpace N k :=
  (exists_toGamma1_eq_toCuspForm F hχ).choose

/-- `gamma0Form F hχ` restricts to `F`. -/
@[simp] theorem toGamma1_gamma0Form (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) :
    toGamma1 (gamma0Form F hχ) = F.toCuspForm :=
  (exists_toGamma1_eq_toCuspForm F hχ).choose_spec

/-- `gamma0Form F hχ` is the function `F`. -/
@[simp] theorem coe_gamma0Form (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) :
    ⇑(gamma0Form F hχ) = ⇑F.toCuspForm := by
  rw [← coe_toGamma1, toGamma1_gamma0Form]

/-- A newform of trivial nebentypus is a Hecke eigenform in our sense (at all `n ≥ 1`). -/
theorem isHeckeEigenform_gamma0Form (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1)
    (hk : 1 ≤ k) : IsHeckeEigenform N k (gamma0Form F hχ) := by
  intro n hn
  refine ⟨(qExpansion 1 ⇑F.toCuspForm).coeff n, fun m hm => ?_⟩
  have hT := F.heckeRingHomCuspCharSpace_heckeTCompositeGamma0_eq_qExpansion_coeff_smul
    ⟨n, hn⟩
  have h := congrArg (fun x => (qExpansion 1
    ((x : TauCeti.cuspFormCharSpace (k : ℤ) F.χ) :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))).coeff m) hT
  rw [HeckeRing.GL2.qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0
    (by simpa using (Nat.one_le_iff_ne_zero.mp hn))] at h
  rw [Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul] at h
  simp only [hχ, PNat.mk_coe] at h
  rw [← sum_divisors_ofUnitHom_one_eq_heckeCoeff (q := N) hk, coe_gamma0Form]
  exact h

/-- The `HolomorphicNewform` underlying a TauCeti newform of trivial nebentypus and even weight
`k ≥ 2`. -/
noncomputable def ofNewform (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) (hk : 2 ≤ k)
    (hke : Even k) : HolomorphicNewform where
  q := N
  k := k
  f := gamma0Form F hχ
  one_le_q := NeZero.one_le
  two_le_k := hk
  even_k := hke
  isNew := (isNewForm_iff _).mpr (by rw [toGamma1_gamma0Form]; exact F.isNew)
  isEigen := isHeckeEigenform_gamma0Form F hχ (by omega)
  normalized := by rw [coe_gamma0Form]; exact F.isNorm

variable (F : HeckeRing.GL2.Newform N (k : ℤ)) (hχ : F.χ = 1) (hk : 2 ≤ k) (hke : Even k)

/-- The level of `ofNewform F` is that of `F`. -/
@[simp] theorem ofNewform_q : (ofNewform F hχ hk hke).q = N := rfl

/-- The weight of `ofNewform F` is that of `F`. -/
@[simp] theorem ofNewform_k : (ofNewform F hχ hk hke).k = k := rfl

/-- The form of `ofNewform F` is the function `F`. -/
@[simp] theorem coe_ofNewform_f : ⇑(ofNewform F hχ hk hke).f = ⇑F.toCuspForm :=
  coe_gamma0Form F hχ

/-- `ofNewform F` has the `q`-expansion of `F`. -/
theorem qExpansion_ofNewform :
    qExpansion 1 ⇑(ofNewform F hχ hk hke).f = qExpansion 1 ⇑F.toCuspForm := by
  rw [coe_ofNewform_f]


end OfNewform

/-- Two `HolomorphicNewform`s with the same level, weight and underlying function are equal. -/
theorem holomorphicNewform_ext {g h : HolomorphicNewform} (hq : g.q = h.q) (hk : g.k = h.k)
    (hf : ⇑g.f = ⇑h.f) : g = h := by
  obtain ⟨q, k, f, _, _, _, _, _, _⟩ := g
  obtain ⟨q', k', f', _, _, _, _, _, _⟩ := h
  subst hq hk
  have : f = f' := DFunLike.coe_injective hf
  subst this
  rfl


end AnalyticRankExpDecay

end
