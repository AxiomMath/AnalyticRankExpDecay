module

public import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import Mathlib.Data.FunLike.Fintype

import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

import AnalyticRankExpDecay.Twists.RootNumber.Depletion
import AnalyticRankExpDecay.Twists.RootNumber.FrickeTwist
import Mathlib.Tactic.TypeStar

/-!
# The level and the Fricke sign of a twist by a primitive real character

Let `F` be a newform of level `N` and trivial nebentypus, `ψ` a primitive real character modulo a
squarefree `D` prime to `N`, and `H` a newform of level `M` and trivial nebentypus with
`a_p(H) = ψ(p) a_p(F)` at all but finitely many primes. Then `M = N D²`, and the Fricke sign of
`H` is `ψ(-N)` times that of `F`.

The twist `G = F ⊗ ψ` at level `L = N D²` satisfies `𝒲_L G = ε_F ψ(-N) G` (`fricke_twistSum`).
A good eigenform with the eigenvalues of a newform lies in the span of its level raises (the
argument of TauCeti's `Newform.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul`,
with strong multiplicity one across levels). Twisting `H` back by `ψ` then gives `N ∣ M ∣ L` and
`a_m(H) = ψ(m) a_m(F)` for `m` prime to `D`, so `G` is the depletion of `H` at the primes of `D`,
an explicit combination `∑_{d ∣ L/M} e(d) V_d H` (`RootNumber.sum_coef_mul_eq`). The Fricke
operator sends `V_d H` to a multiple of `V_{(L/M)/d} H`; comparing the coefficients of the
linearly independent `V_d H` at `d = 1` and `d = p^{v_p(L/M)}` forces `e(p^v)² = p^{v k}`, which
the actual values contradict. So `L = M`, `G = H`, and the Fricke equation of `G` is that of `H`.

## Main results

* `mem_span_levelRaise_newform`: a good eigenform with the eigenvalues of a newform `f` lies in the
  span of the level raises `V_d f`.
* `coeff_eq_of_twist_back`: twisting back by `ψ`.
* `normalizedFrickeOperatorCusp_twist`: `𝒲_{N D²} (F ⊗ ψ) = ε_F ψ(-N) (F ⊗ ψ)`.
* `level_eq_and_frickeSign_eq`: `M = N D²` and `ε(H) = ε(F) ψ(-N)`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 7 (twisting automorphic forms).
-/

@[expose] public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti HeckeRing.GL2

namespace AnalyticRankExpDecay

variable {k : ℤ}

theorem mem_span_levelRaise_newform {L M : ℕ} [NeZero L] [NeZero M] (f : Newform M k)
    (hfχ : f.χ = 1) {F : CuspForm ((Gamma1 L).map (mapGL ℝ)) k}
    (hFχ : F ∈ cuspFormCharSpace k 1) {a : ∀ p : ℕ, p.Prime → Nat.Coprime p L → ℂ}
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p L),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = a p hp hpL • F)
    (S : Finset ℕ) (hS : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p L)
      (hpM : Nat.Coprime p M), p ∉ S → a p hp hpL = f.eigenvalue ⟨p, hp.pos⟩ hpM) :
    F ∈ Submodule.span ℂ {G | ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ L),
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G} := by
  set T := Submodule.span ℂ {G | ∃ (d : ℕ) (_ : NeZero d) (h : d * M ∣ L),
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f.toCuspForm = G}
  have hTχ : T ≤ cuspFormCharSpace k 1 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, _, hdM, rfl⟩
    have := CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hdM f.χ f.mem_charSpace
    rwa [hfχ, MonoidHom.one_comp] at this
  have hmem : F ∈ T ⊔ ⨆ (ψ : (ZMod L)ˣ →* ℂˣ) (_ : ψ ≠ 1), cuspFormCharSpace k ψ := by
    refine Submodule.span_le.mpr ?_ (Newform.mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul hF)
    rintro _ ⟨M', d, _, _, hdM, g, hg, rfl⟩
    have hM'L : M' ∣ L := dvd_of_mul_left_dvd hdM
    by_cases hgχ : g.χ.comp (ZMod.unitsMap hM'L) = 1
    · have hg1 : g.χ = 1 := (MonoidHom.cancel_right (ZMod.unitsMap_surjective hM'L)).mp
        (by rw [hgχ, MonoidHom.one_comp])
      obtain ⟨hMM, hcoe⟩ := Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq g f
        (by rw [hg1, hfχ, MonoidHom.one_comp, MonoidHom.one_comp]) (S := S ∪ L.primeFactors)
        fun p hp hpM' hpM hpS => by
          simp only [Finset.mem_union, Nat.mem_primeFactors, not_or, not_and] at hpS
          have hpL : Nat.Coprime p L :=
            (hp.coprime_iff_not_dvd).mpr fun h => hpS.2 hp h (NeZero.ne L)
          rw [← hS p hp hpL hpM hpS.1, ← hg p hp hpL]
      subst hMM
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨d, inferInstance, hdM, ?_⟩)
      rw [show f.toCuspForm = g.toCuspForm from DFunLike.coe_injective hcoe.symm]
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hgχ
        (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hdM g.χ g.mem_charSpace)))
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hmem
  have htχ : t ∈ cuspFormCharSpace k 1 := by
    have := Submodule.sub_mem _ hFχ (hTχ hs)
    rwa [add_sub_cancel_left] at this
  have ht0 : t = 0 :=
    (Submodule.disjoint_def.mp (iSupIndep_def.mp (iSupIndep_cuspFormCharSpace k) 1)) t htχ ht
  rw [ht0, add_zero]
  exact hs

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti HeckeRing.GL2

open scoped ModularForm

variable {k : ℤ}

/-- A nonzero good eigenvector of trivial nebentypus whose eigenvalues agree (outside a finite set)
with those of a newform `H` of trivial nebentypus has a level divisible by that of `H`. -/
theorem level_dvd_of_eigen {L M : ℕ} [NeZero L] [NeZero M]
    {G : CuspForm ((Gamma1 L).map (mapGL ℝ)) k} (hGχ : G ∈ cuspFormCharSpace k 1) (hG0 : G ≠ 0)
    {a : ∀ p : ℕ, p.Prime → Nat.Coprime p L → ℂ}
    (hG : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p L),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G = a p hp hpL • G)
    (H : Newform M k) (hHχ : H.χ = 1) (S : Finset ℕ)
    (hS : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p L) (hpM : Nat.Coprime p M), p ∉ S →
      a p hp hpL = H.eigenvalue ⟨p, hp.pos⟩ hpM) : M ∣ L := by
  obtain ⟨M', _, hM'L, g, hgχ, hg⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      hGχ hG0 hG
  have hg1 : g.χ = 1 := (MonoidHom.cancel_right (ZMod.unitsMap_surjective hM'L)).mp
    (by rw [hgχ, MonoidHom.one_comp])
  obtain ⟨hMM, -⟩ := Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq g H
    (by rw [hg1, hHχ, MonoidHom.one_comp, MonoidHom.one_comp]) (S := S ∪ L.primeFactors)
    fun p hp hpM' hpM hpS => by
      simp only [Finset.mem_union, Nat.mem_primeFactors, not_or, not_and] at hpS
      have hpL : Nat.Coprime p L :=
        (hp.coprime_iff_not_dvd).mpr fun h => hpS.2 hp h (NeZero.ne L)
      rw [← hS p hp hpL hpM hpS.1, ← hg p hp hpL]
  exact hMM ▸ hM'L

/-- The twist of a trivial-nebentypus form by a real character has trivial nebentypus. -/
theorem twist_mem_cuspFormCharSpace_one {N D L : ℕ} [NeZero D] {ψ : DirichletCharacter ℂ D}
    (hψr : ψ⁻¹ = ψ) (hNL : N * D ∣ L) (hDL : D * D ∣ L)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k 1) :
    CuspForm.twist ψ hNL hDL f ∈ cuspFormCharSpace k 1 := by
  have h := CuspForm.twist_mem_cuspFormCharSpace ψ hNL hDL hf
  have h1 : ((1 : (ZMod N)ˣ →* ℂˣ).comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNL)) *
      (ψ.toUnitHom.comp (ZMod.unitsMap (dvd_of_mul_left_dvd hDL))) ^ 2) = 1 := by
    ext u
    simp only [MonoidHom.one_comp, one_mul, MonoidHom.pow_apply, MonoidHom.comp_apply,
      Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, MonoidHom.one_apply, Units.val_one]
    rw [sq]
    exact sq_of_inv_eq hψr _
  rwa [h1] at h

section QExp

variable {L : ℕ}

theorem coeff_add (x y : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(x + y)).coeff n = (qExpansion 1 ⇑x).coeff n + (qExpansion 1 ⇑y).coeff n := by
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map L),
    map_add]

theorem coeff_smul (c : ℂ) (x : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(c • x)).coeff n = c * (qExpansion 1 ⇑x).coeff n := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map L),
    PowerSeries.coeff_smul, smul_eq_mul]

theorem qExpansion_zero_coeff (n : ℕ) :
    (qExpansion 1 ⇑(0 : CuspForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff n = 0 := by
  simp [UpperHalfPlane.qExpansion_zero]

theorem coeff_sum {ι : Type*} (s : Finset ι) (x : ι → CuspForm ((Gamma1 L).map (mapGL ℝ)) k)
    (n : ℕ) : (qExpansion 1 ⇑(∑ i ∈ s, x i)).coeff n = ∑ i ∈ s, (qExpansion 1 ⇑(x i)).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact qExpansion_zero_coeff n
  | insert i s hi ih => rw [Finset.sum_insert hi, coeff_add, ih, Finset.sum_insert hi]

end QExp

/-- **Twisting back**: if `a_p(H) = ψ(p) a_p(F)` at almost all primes and `M ∣ N D²`, then
`N ∣ M` and `a_m(H) = ψ(m) a_m(F)` at every `m` prime to `D`. -/
theorem coeff_eq_of_twist_back {N M D : ℕ} [NeZero N] [NeZero M] [NeZero D] (hND : N.Coprime D)
    {ψ : DirichletCharacter ℂ D} (hψr : ψ⁻¹ = ψ) (F : Newform N k) (hFχ : F.χ = 1)
    (H : Newform M k) (hHχ : H.χ = 1) (hMdvd : M ∣ N * D * D) (S : Finset ℕ)
    (hrel : ∀ p : ℕ, p.Prime → p ∉ S → Nat.Coprime p (N * M * D) →
      (qExpansion 1 H.toCuspForm).coeff p = ψ p * (qExpansion 1 F.toCuspForm).coeff p) :
    N ∣ M ∧ ∀ m : ℕ, Nat.Coprime m D →
      (qExpansion 1 H.toCuspForm).coeff m = ψ m * (qExpansion 1 F.toCuspForm).coeff m := by
  have hMD1 : M * D ∣ M * D * D := dvd_mul_right _ _
  have hDD1 : D * D ∣ M * D * D := Dvd.intro_left M (mul_assoc M D D).symm
  set Hψ := CuspForm.twist ψ hMD1 hDD1 H.toCuspForm
  have hHχ' : H.toCuspForm ∈ cuspFormCharSpace k 1 := hHχ ▸ H.mem_charSpace
  have hFχ' : F.toCuspForm ∈ cuspFormCharSpace k 1 := hFχ ▸ F.mem_charSpace
  have hHψχ : Hψ ∈ cuspFormCharSpace k 1 := twist_mem_cuspFormCharSpace_one hψr _ _ hHχ'
  have hψsq (m : ℕ) (hm : Nat.Coprime m D) : ψ m * ψ m = 1 := by
    have := sq_of_inv_eq hψr (ZMod.unitOfCoprime m hm)
    rwa [ZMod.coe_unitOfCoprime] at this
  have hL'0 : NeZero (M * D * D) :=
    ⟨mul_ne_zero (mul_ne_zero (NeZero.ne M) (NeZero.ne D)) (NeZero.ne D)⟩
  -- the twist of `H` is a good eigenvector with the eigenvalues of `F`
  have hHψ : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p (M * D * D)),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) Hψ =
        (ψ p * H.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right
          (dvd_of_mul_right_dvd hMD1))) • Hψ := fun p hp hpL =>
    CuspForm.heckeTCuspNat_twist_eq_smul ψ hMD1 hDD1 H.mem_charSpace hp hpL
      (H.heckeTCuspNat_eq_eigenvalue_smul hp _)
  have hagree : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p (M * D * D))
      (hpN : Nat.Coprime p N), p ∉ S →
      ψ p * H.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right (dvd_of_mul_right_dvd hMD1)) =
        F.eigenvalue ⟨p, hp.pos⟩ hpN := by
    intro p hp hpL hpN hpS
    have hpM : Nat.Coprime p M := hpL.coprime_dvd_right (dvd_of_mul_right_dvd hMD1)
    have hpD : Nat.Coprime p D := hpL.coprime_dvd_right (dvd_of_mul_left_dvd hDD1)
    have h1 := hrel p hp hpS (Nat.Coprime.mul_right (Nat.Coprime.mul_right hpN hpM) hpD)
    rw [← H.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpM,
      ← F.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN]
    simp only [PNat.mk_coe]
    rw [h1, ← mul_assoc, hψsq p hpD, one_mul]
  have hHψ1 : (qExpansion 1 ⇑Hψ).coeff 1 = 1 := by
    rw [CuspForm.qExpansion_twist_coeff, Nat.cast_one, map_one, one_mul, H.qExpansion_coeff_one]
  have hHψ0 : Hψ ≠ 0 := by
    intro h; rw [h] at hHψ1; rw [qExpansion_zero_coeff] at hHψ1; exact zero_ne_one hHψ1
  -- `N ∣ M D²`, hence `N ∣ M`
  have hNL' : N ∣ M * D * D := level_dvd_of_eigen hHψχ hHψ0 hHψ F hFχ S
    fun p hp hpL hpN hpS => hagree p hp hpL hpN hpS
  have hNM : N ∣ M := by
    rw [mul_assoc] at hNL'
    exact (Nat.Coprime.mul_right hND hND).dvd_of_dvd_mul_right hNL'
  refine ⟨hNM, ?_⟩
  -- the span of the level-raises of `F`, read on the coefficients prime to `D`
  have hspan := mem_span_levelRaise_newform F hFχ hHψχ hHψ S
    fun p hp hpL hpN hpS => hagree p hp hpL hpN hpS
  have key : ∀ x ∈ Submodule.span ℂ {G | ∃ (d : ℕ) (_ : NeZero d) (h : d * N ∣ M * D * D),
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) F.toCuspForm = G},
      ∃ c : ℂ, ∀ m : ℕ, Nat.Coprime m D →
        (qExpansion 1 ⇑x).coeff m = c * (qExpansion 1 F.toCuspForm).coeff m := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, _, he, rfl⟩ := hx
      by_cases he1 : e = 1
      · subst he1
        refine ⟨1, fun m _ => ?_⟩
        rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map N), ite_eq_left
          (one_dvd m), Nat.div_one, one_mul]
      · refine ⟨0, fun m hm => ?_⟩
        rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map N), zero_mul,
          ite_eq_right]
        intro hem
        apply he1
        have heD : Nat.Coprime e D := Nat.Coprime.coprime_dvd_left hem hm
        have h4 : e * N ∣ N * (D * D * D * D) := by
          have := he.trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hMdvd D) D)
          rw [show N * D * D * D * D = N * (D * D * D * D) by ring] at this
          exact this
        rw [mul_comm e N] at h4
        have he4 : e ∣ D * D * D * D := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos N) h4
        exact Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right heD heD) heD) heD)
          he4
    | zero => exact ⟨0, fun m _ => by rw [qExpansion_zero_coeff, zero_mul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, hcx⟩ := hx
      obtain ⟨cy, hcy⟩ := hy
      exact ⟨cx + cy, fun m hm => by rw [coeff_add, hcx m hm, hcy m hm, add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨cx, hcx⟩ := hx
      exact ⟨a * cx, fun m hm => by rw [coeff_smul, hcx m hm, mul_assoc]⟩
  obtain ⟨c, hc⟩ := key Hψ hspan
  have hc1 : c = 1 := by
    have := hc 1 (Nat.coprime_one_left D)
    rwa [hHψ1, F.qExpansion_coeff_one, mul_one, eq_comm] at this
  intro m hm
  have := hc m hm
  rw [CuspForm.qExpansion_twist_coeff, hc1, one_mul] at this
  calc (qExpansion 1 H.toCuspForm).coeff m
      = (ψ m * ψ m) * (qExpansion 1 H.toCuspForm).coeff m := by rw [hψsq m hm, one_mul]
    _ = ψ m * (qExpansion 1 F.toCuspForm).coeff m := by rw [mul_assoc, this]

/-- **The Fricke involution on the twist of a newform**: `𝒲_{N D²} (F ⊗ ψ) = ε_F ψ(-N) (F ⊗ ψ)`. -/
theorem normalizedFrickeOperatorCusp_twist {N D : ℕ} [NeZero N] [NeZero D] (hND : N.Coprime D)
    {ψ : DirichletCharacter ℂ D} (hψp : ψ.IsPrimitive) (hψr : ψ⁻¹ = ψ)
    (F : Newform N k) (hFχ : F.χ = 1) (hNL : N * D ∣ N * D * D) (hDL : D * D ∣ N * D * D) :
    normalizedFrickeOperatorCusp k (CuspForm.twist ψ hNL hDL F.toCuspForm) =
      (F.frickeSign hFχ * ψ (-(N : ZMod D))) • CuspForm.twist ψ hNL hDL F.toCuspForm := by
  have hΓ : ∀ γ ∈ Gamma0 N, ⇑F.toCuspForm ∣[k] mapGL ℝ γ = ⇑F.toCuspForm := by
    intro γ hγ
    have h := (mem_cuspFormCharSpace_iff_nebentypus k 1 F.toCuspForm).mp (hFχ ▸ F.mem_charSpace)
      ⟨γ, hγ⟩
    rwa [MonoidHom.one_apply, Units.val_one, one_smul] at h
  have hW : atkinLehnerNormalizer N k • (⇑F.toCuspForm ∣[k] frickeGL ℝ N) =
      F.frickeSign hFχ • ⇑F.toCuspForm := by
    have h := congrArg DFunLike.coe (F.normalizedFrickeOperatorCusp_eq_frickeSign_smul hFχ)
    rwa [coe_normalizedFrickeOperatorCusp, FunLike.coe_smul] at h
  have hG : ⇑(CuspForm.twist ψ hNL hDL F.toCuspForm) = twistSum k ψ ⇑F.toCuspForm := by
    ext τ
    rw [CuspForm.twist_apply, twistSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_upperRightHom_apply]
  refine DFunLike.coe_injective ?_
  rw [coe_normalizedFrickeOperatorCusp, FunLike.coe_smul, hG]
  exact fricke_twistSum hND hψp hψr hΓ hW

theorem levelRaise_const_smul {M L d : ℕ} [NeZero M] [NeZero L] [NeZero d] (h : d * M ∣ L) (c : ℂ)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) (c • f) =
      c • CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) f := by
  rw [← CuspForm.levelRaiseₗ_apply, map_smul, CuspForm.levelRaiseₗ_apply]

/-- The constant of `𝒲_L V_d = κ(d, e) V_e 𝒲_M` for `d e M = L`. -/
noncomputable def kappa (k : ℤ) (d e : ℕ) : ℂ :=
  atkinLehnerNormalizer (d * e) k * (d : ℂ)⁻¹ * (e : ℂ) ^ (k - 1)

/-- The Fricke involution on a level-raise of a newform of trivial nebentypus. -/
theorem normalizedFricke_levelRaise_newform {M L d e : ℕ} [NeZero M] [NeZero L] [NeZero d]
    [NeZero e] (H : Newform M k) (hHχ : H.χ = 1) (h : d * e * M = L) (hd : d * M ∣ L)
    (he : e * M ∣ L) :
    normalizedFrickeOperatorCusp k
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hd) H.toCuspForm) =
      (kappa k d e * H.frickeSign hHχ) •
        CuspForm.levelRaise e (Gamma1_map_le_conjAct_scaleGL_of_dvd he) H.toCuspForm := by
  rw [normalizedFrickeOperatorCusp_levelRaise h (Gamma1_map_le_conjAct_scaleGL_of_dvd hd)
    (Gamma1_map_le_conjAct_scaleGL_of_dvd he), H.normalizedFrickeOperatorCusp_eq_frickeSign_smul,
    levelRaise_const_smul he, smul_smul, kappa]

theorem newform_coeff_mul {M : ℕ} [NeZero M] (H : Newform M k) {m n : ℕ} (hmn : Nat.Coprime m n) :
    (qExpansion 1 H.toCuspForm).coeff (m * n) =
      (qExpansion 1 H.toCuspForm).coeff m * (qExpansion 1 H.toCuspForm).coeff n := by
  have := H.toEigenform.qExpansion_coeff_mul H.toEigenform_qExpansion_coeff_one hmn
  simpa only [Newform.toEigenform_toCuspForm] using this

theorem newform_coeff_rec {M : ℕ} [NeZero M] (H : Newform M k) (hHχ : H.χ = 1) {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    (qExpansion 1 H.toCuspForm).coeff (p ^ (j + 2)) =
      (qExpansion 1 H.toCuspForm).coeff p * (qExpansion 1 H.toCuspForm).coeff (p ^ (j + 1)) -
        (if Nat.Coprime p M then (p : ℂ) ^ (k - 1) else 0) *
          (qExpansion 1 H.toCuspForm).coeff (p ^ j) := by
  set pp : ℕ+ := ⟨p, hp.pos⟩ with hppdef
  have hppv : (pp : ℕ) = p := rfl
  have h := H.toEigenform.eigenvalue_prime_pow_add_two (p := pp) hp j
  have e : ∀ n : ℕ+, H.toEigenform.eigenvalue n = (qExpansion 1 H.toCuspForm).coeff (n : ℕ) :=
    H.toEigenform_eigenvalue_eq_qExpansion_coeff
  simp only [e, PNat.pow_coe, hppv, Newform.toEigenform_χ, hHχ] at h
  have h1 : (MulChar.ofUnitHom (1 : (ZMod M)ˣ →* ℂˣ) : DirichletCharacter ℂ M) = 1 := by
    ext x; simp
  rw [h, h1]
  congr 2
  by_cases hpM : Nat.Coprime p M
  · rw [ite_eq_left hpM, MulChar.one_apply
      ((ZMod.isUnit_iff_coprime p M).mpr hpM), one_mul]
  · rw [ite_eq_right hpM, MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

theorem dirichletLift_eq_one {M : ℕ} [NeZero M] (H : Newform M k) (hHχ : H.χ = 1) :
    H.dirichletLift = 1 := by
  rw [Newform.dirichletLift_def, hHχ]
  ext x
  simp

/-- `a_p(H) = 0` when `p² ∣ M` (trivial nebentypus). -/
theorem coeff_prime_eq_zero_of_sq_dvd {M : ℕ} [NeZero M] (H : Newform M k) (hHχ : H.χ = 1)
    {p : ℕ} (hp : p.Prime) (hpsq : 2 ≤ M.factorization p) :
    (qExpansion 1 H.toCuspForm).coeff p = 0 := by
  refine H.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hpsq ?_
  rw [dirichletLift_eq_one H hHχ, DirichletCharacter.conductor_one]
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- `a_p(H)² = p^{k-2}` when `p ∥ M` (trivial nebentypus). -/
theorem coeff_prime_sq_of_exact {M : ℕ} [NeZero M] (H : Newform M k) (hHχ : H.χ = 1)
    {p : ℕ} (hp : p.Prime) (hv : M.factorization p = 1) :
    (qExpansion 1 H.toCuspForm).coeff p ^ 2 = (p : ℂ) ^ (k - 2) := by
  have hpN : p ∣ M := Nat.dvd_of_factorization_pos (by omega)
  have hpsq : ¬ p ^ 2 ∣ M := fun h => by
    have := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp h
    omega
  have h := H.qExpansion_coeff_prime_sq_of_isExactDivisor hp (.of_not_sq_dvd hp hpN hpsq)
    (χ₀ := 1) (by rw [hHχ, MonoidHom.one_comp])
  rw [h, MonoidHom.one_apply, Units.val_one, one_mul]

/-- **The level and the Fricke sign of the primitive twist** by a primitive real character of
squarefree modulus `D` prime to the level (Atkin–Li; Iwaniec, *Topics*, Ch. 7). -/
theorem level_eq_and_frickeSign_eq {N M D : ℕ} [NeZero N] [NeZero M] [NeZero D]
    (hND : N.Coprime D) (hsq : Squarefree D) {ψ : DirichletCharacter ℂ D}
    (hψp : ψ.IsPrimitive) (hψr : ψ⁻¹ = ψ) (F : Newform N k) (hFχ : F.χ = 1)
    (H : Newform M k) (hHχ : H.χ = 1) (S : Finset ℕ)
    (hrel : ∀ p : ℕ, p.Prime → p ∉ S → Nat.Coprime p (N * M * D) →
      (qExpansion 1 H.toCuspForm).coeff p = ψ p * (qExpansion 1 F.toCuspForm).coeff p) :
    M = N * D * D ∧ H.frickeSign hHχ = F.frickeSign hFχ * ψ (-(N : ZMod D)) := by
  have hNL : N * D ∣ N * D * D := dvd_mul_right _ _
  have hDL : D * D ∣ N * D * D := Dvd.intro_left N (mul_assoc N D D).symm
  have hL0 : NeZero (N * D * D) :=
    ⟨mul_ne_zero (mul_ne_zero (NeZero.ne N) (NeZero.ne D)) (NeZero.ne D)⟩
  set G := CuspForm.twist ψ hNL hDL F.toCuspForm with hGdef
  have hFχ' : F.toCuspForm ∈ cuspFormCharSpace k 1 := hFχ ▸ F.mem_charSpace
  have hGχ : G ∈ cuspFormCharSpace k 1 := twist_mem_cuspFormCharSpace_one hψr hNL hDL hFχ'
  have hψsq (m : ℕ) (hm : Nat.Coprime m D) : ψ m * ψ m = 1 := by
    have := sq_of_inv_eq hψr (ZMod.unitOfCoprime m hm)
    rwa [ZMod.coe_unitOfCoprime] at this
  have hGcoef (m : ℕ) : (qExpansion 1 ⇑G).coeff m = ψ m * (qExpansion 1 F.toCuspForm).coeff m :=
    CuspForm.qExpansion_twist_coeff _ _ _ _ m
  have hG1 : (qExpansion 1 ⇑G).coeff 1 = 1 := by
    rw [hGcoef, Nat.cast_one, map_one, one_mul, F.qExpansion_coeff_one]
  have hG0 : G ≠ 0 := by
    intro h; rw [h, qExpansion_zero_coeff] at hG1; exact zero_ne_one hG1
  have hGeig : ∀ (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p (N * D * D)),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G =
        (ψ p * F.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right
          (dvd_of_mul_right_dvd hNL))) • G := fun p hp hpL =>
    CuspForm.heckeTCuspNat_twist_eq_smul ψ hNL hDL F.mem_charSpace hp hpL
      (F.heckeTCuspNat_eq_eigenvalue_smul hp _)
  -- `M ∣ N D²`
  have hML : M ∣ N * D * D := level_dvd_of_eigen hGχ hG0 hGeig H hHχ S fun p hp hpL hpM hpS => by
    have hpN : Nat.Coprime p N := hpL.coprime_dvd_right (dvd_of_mul_right_dvd hNL)
    have hpD : Nat.Coprime p D := hpL.coprime_dvd_right (dvd_of_mul_left_dvd hDL)
    rw [← F.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN,
      ← H.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpM]
    simp only [PNat.mk_coe]
    rw [hrel p hp hpS (Nat.Coprime.mul_right (Nat.Coprime.mul_right hpN hpM) hpD)]
  obtain ⟨hNM, hcoefH⟩ := coeff_eq_of_twist_back hND hψr F hFχ H hHχ hML S hrel
  set a : ℕ → ℂ := fun n => (qExpansion 1 H.toCuspForm).coeff n with hadef
  set c : ℕ → ℂ := fun p => if Nat.Coprime p M then (p : ℂ) ^ (k - 1) else 0 with hcdef
  -- the coefficients of `G` are those of `H`, depleted at the primes of `D`
  have hGdep (m : ℕ) : (qExpansion 1 ⇑G).coeff m = if Nat.Coprime m D then a m else 0 := by
    rw [hGcoef]
    split_ifs with hm
    · exact (hcoefH m hm).symm
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
  -- the complementary divisor `R = N D² / M`
  obtain ⟨R, hR⟩ := hML
  have hR0 : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hR
    exact NeZero.ne _ hR
  have : NeZero R := ⟨hR0⟩
  obtain ⟨t, ht⟩ := hNM
  have hRDD : R ∣ D * D := by
    refine ⟨t, ?_⟩
    have h1 : N * (D * D) = N * (R * t) := by rw [← mul_assoc, hR, ht]; ring
    exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos N) h1)
  have hRD : ∀ p : ℕ, p.Prime → p ∣ R → p ∣ D := fun p hp hpR =>
    (Nat.Prime.dvd_mul hp).mp (hpR.trans hRDD) |>.elim id id
  have hval : ∀ p : ℕ, p.Prime → p ∣ D → M.factorization p + R.factorization p = 2 := by
    intro p hp hpD
    have hDp : D.factorization p = 1 := by
      have h1 := hsq.natFactorization_le_one p
      have h2 := hp.factorization_pos_of_dvd (NeZero.ne D) hpD
      omega
    have hNp : N.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hND h hpD)
    have h := congrArg (fun n : ℕ => n.factorization p) hR
    rw [Nat.factorization_mul (NeZero.ne M) hR0, Nat.factorization_mul
      (mul_ne_zero (NeZero.ne N) (NeZero.ne D)) (NeZero.ne D),
      Nat.factorization_mul (NeZero.ne N) (NeZero.ne D)] at h
    simp only [Finsupp.coe_add, Pi.add_apply, hDp, hNp] at h
    omega
  have hloc : ∀ p : ℕ, p.Prime → p ∣ D → R.factorization p ≤ 2 ∧
      (R.factorization p = 0 → a p = 0 ∧ c p = 0) ∧ (R.factorization p = 1 → c p = 0) := by
    intro p hp hpD
    have hv := hval p hp hpD
    have hcp (h : 1 ≤ M.factorization p) : c p = 0 := by
      rw [hcdef]
      simp only
      rw [ite_eq_right fun hc => (Nat.Prime.coprime_iff_not_dvd hp).mp hc
        (Nat.dvd_of_factorization_pos (by omega))]
    refine ⟨by omega, fun h0 => ⟨coeff_prime_eq_zero_of_sq_dvd H hHχ hp (by omega),
      hcp (by omega)⟩, fun h1 => hcp (by omega)⟩
  have hdep : ∀ m : ℕ, m ≠ 0 → ∑ d ∈ R.divisors, RootNumber.coef a c R d *
      (if d ∣ m then a (m / d) else 0) = if Nat.Coprime m D then a m else 0 := fun m hm =>
    RootNumber.sum_coef_mul_eq (a := a) (c := c) H.qExpansion_coeff_one
      (fun m n hmn => newform_coeff_mul H hmn) (fun p hp j => newform_coeff_rec H hHχ hp j)
      hR0 hRD hloc hm
  -- the depleted combination `E = ∑_{d ∣ R} e(d) V_d H` at level `N D²`
  have hdM (d : R.divisors) : d.1 * M ∣ N * D * D := by
    rw [hR, mul_comm M R]
    exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors d.2) M
  have hdpos (d : R.divisors) : NeZero d.1 := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors d.2)⟩
  set V : R.divisors → CuspForm ((Gamma1 (N * D * D)).map (mapGL ℝ)) k := fun d =>
    CuspForm.levelRaise d.1 (Gamma1_map_le_conjAct_scaleGL_of_dvd (hdM d)) H.toCuspForm
    with hVdef
  set E := ∑ d : R.divisors, RootNumber.coef a c R d.1 • V d with hEdef
  have hVcoef (d : R.divisors) (m : ℕ) :
      (qExpansion 1 ⇑(V d)).coeff m = if d.1 ∣ m then a (m / d.1) else 0 := by
    rw [hVdef]
    exact CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map M) _ _ m
  have hEcoef (m : ℕ) (hm : m ≠ 0) : (qExpansion 1 ⇑E).coeff m =
      ∑ d ∈ R.divisors, RootNumber.coef a c R d * (if d ∣ m then a (m / d) else 0) := by
    rw [hEdef, coeff_sum]
    simp only [coeff_smul, hVcoef]
    exact Finset.sum_coe_sort R.divisors
      (fun d => RootNumber.coef a c R d * (if d ∣ m then a (m / d) else 0))
  have hEG : E = G := by
    refine CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map _)
      (PowerSeries.ext fun m => ?_)
    simp only
    rcases eq_or_ne m 0 with rfl | hm
    · rw [CuspFormClass.qExpansion_coeff_zero E one_pos (one_mem_strictPeriods_Gamma1_map _),
        CuspFormClass.qExpansion_coeff_zero G one_pos (one_mem_strictPeriods_Gamma1_map _)]
    · rw [hEcoef m hm, hdep m hm, hGdep m]
  -- the Fricke involution on `G = E`
  have hWG := normalizedFrickeOperatorCusp_twist hND hψp hψr F hFχ hNL hDL
  set cc := F.frickeSign hFχ * ψ (-(N : ZMod D)) with hccdef
  set eH := H.frickeSign hHχ with heHdef
  have hcc0 : cc ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rcases F.frickeSign_eq_one_or_neg_one hFχ with h | h <;> rw [h] <;> norm_num
    · intro h0
      have := sq_of_inv_eq hψr (-(ZMod.unitOfCoprime N hND))
      rw [Units.val_neg, ZMod.coe_unitOfCoprime, h0, mul_zero] at this
      exact zero_ne_one this
  -- the involution `d ↦ R / d` of the divisors of `R`
  set σ : R.divisors → R.divisors := fun d =>
    ⟨R / d.1, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2), hR0⟩⟩
    with hσdef
  have hσ : Function.Involutive σ := fun d =>
    Subtype.ext (Nat.div_div_self (Nat.dvd_of_mem_divisors d.2) hR0)
  have hWV (d : R.divisors) : normalizedFrickeOperatorCusp k (V d) =
      (kappa k d.1 (σ d).1 * eH) • V (σ d) := by
    have h1 : d.1 * (σ d).1 * M = N * D * D := by
      simp only [hσdef]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2), hR, mul_comm M R]
    exact normalizedFricke_levelRaise_newform H hHχ h1 (hdM d) (hdM (σ d))
  have hWE : normalizedFrickeOperatorCusp k E =
      ∑ d : R.divisors, (RootNumber.coef a c R (σ d).1 * (kappa k (σ d).1 d.1 * eH)) • V d := by
    rw [hEdef, map_sum]
    simp only [map_smul, hWV, smul_smul]
    rw [← Equiv.sum_comp (Function.Involutive.toPerm σ hσ)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Function.Involutive.coe_toPerm, hσ d]
  have hlin : LinearIndependent ℂ V :=
    CuspForm.linearIndependent_levelRaise (one_mem_strictPeriods_Gamma1_map M)
      (d := fun d : R.divisors => d.1) Subtype.val_injective _ H.ne_zero
  have hcoefeq : ∀ d : R.divisors, cc * RootNumber.coef a c R d.1 =
      RootNumber.coef a c R (σ d).1 * (kappa k (σ d).1 d.1 * eH) := by
    have hzero : ∑ d : R.divisors, (cc * RootNumber.coef a c R d.1 -
        RootNumber.coef a c R (σ d).1 * (kappa k (σ d).1 d.1 * eH)) • V d = 0 := by
      have h1 : ∑ d : R.divisors, (cc * RootNumber.coef a c R d.1) • V d = cc • E := by
        rw [hEdef, Finset.smul_sum]
        simp only [smul_smul]
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, h1, ← hWE, hEG, hWG, sub_self]
    intro d
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hzero d)
  have heH0 : eH ≠ 0 := by
    rcases H.frickeSign_eq_one_or_neg_one hHχ with h | h <;> rw [heHdef, h] <;> norm_num
  -- `R = 1`: otherwise a prime `p ∣ R` gives `e(p^v)² = p^{v k}`, impossible
  have hR1 : R = 1 := by
    by_contra hR1
    obtain ⟨p, hp, hpR⟩ := Nat.exists_prime_and_dvd hR1
    have hpD := hRD p hp hpR
    have hv := hval p hp hpD
    have hv1 : 0 < R.factorization p := hp.factorization_pos_of_dvd hR0 hpR
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1 : (p : ℂ) ^ 2 ≠ 1 := by
      intro h
      have : p ^ 2 = 1 := by exact_mod_cast h
      have h2 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
      omega
    set v := R.factorization p with hvdef
    have hPR : p ^ v ∣ R := Nat.ordProj_dvd R p
    have hRR : p ^ v * (R / p ^ v) = R := Nat.ordProj_mul_ordCompl_eq_self R p
    have hcop : Nat.Coprime (R / p ^ v) (p ^ v) :=
      (Nat.Coprime.pow_left v (Nat.coprime_ordCompl hp hR0)).symm
    have hR'0 : R / p ^ v ≠ 0 := by
      intro h; rw [h, mul_zero] at hRR; exact hR0 hRR.symm
    have e1 := hcoefeq ⟨1, Nat.one_mem_divisors.mpr hR0⟩
    have e2 := hcoefeq ⟨p ^ v, Nat.mem_divisors.mpr ⟨hPR, hR0⟩⟩
    simp only [hσdef, Nat.div_one, RootNumber.coef_one, mul_one] at e1 e2
    have hcR : RootNumber.coef a c R R =
        RootNumber.coef a c R (R / p ^ v) * RootNumber.coef a c R (p ^ v) := by
      have := RootNumber.coef_mul a c (R := R) hcop
      rwa [Nat.div_mul_cancel hPR] at this
    rw [hcR] at e1
    set eP := RootNumber.coef a c R (p ^ v) with hePdef
    set eR' := RootNumber.coef a c R (R / p ^ v)
    set A := atkinLehnerNormalizer R k with hAdef
    have hA0 : A ≠ 0 := by
      rw [hAdef, atkinLehnerNormalizer_def]
      exact zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hR0)))
    have hk1 : kappa k R 1 = A * (R : ℂ)⁻¹ := by
      rw [kappa, mul_one, Nat.cast_one, one_zpow, mul_one]
    have hk2 : kappa k (R / p ^ v) (p ^ v) =
        A * ((R / p ^ v : ℕ) : ℂ)⁻¹ * ((p ^ v : ℕ) : ℂ) ^ (k - 1) := by
      rw [kappa, mul_comm (R / p ^ v) (p ^ v), hRR]
    rw [hk1] at e1
    rw [hk2] at e2
    have hRc : (R : ℂ) = ((p ^ v : ℕ) : ℂ) * ((R / p ^ v : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, hRR]
    have hRc0 : ((R / p ^ v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR'0
    have hPc0 : ((p ^ v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hX : eR' * (A * eH) ≠ 0 := by
      intro h0
      apply hcc0
      rw [e1]
      linear_combination (eP * (R : ℂ)⁻¹) * h0
    -- `e(p^v)² = (p^v)^k`
    have hsq' : eP ^ 2 = ((p ^ v : ℕ) : ℂ) ^ k := by
      have h3 : eR' * (A * eH) * (eP ^ 2 - ((p ^ v : ℕ) : ℂ) * ((p ^ v : ℕ) : ℂ) ^ (k - 1)) =
          0 := by
        rw [hRc] at e1
        field_simp at e1 e2
        linear_combination (-eP) * e1 + ((p ^ v : ℕ) : ℂ) * e2
      have h4 := (mul_eq_zero.mp h3).resolve_left hX
      rw [sub_eq_zero] at h4
      rw [h4, ← zpow_one_add₀ hPc0]
      ring_nf
    have hcP : eP = RootNumber.localCoeff a c p v := by
      rw [hePdef, RootNumber.coef_prime_pow a c hp, ite_eq_left hPR]
    have hkey (x : ℂ) (hx : x ≠ 0) (h : x = x * (p : ℂ) ^ 2) : False := by
      apply hp1
      have := mul_left_cancel₀ hx (h.symm.trans (mul_one x).symm)
      exact this
    have hpow (m : ℤ) : (p : ℂ) ^ (m + 2) = (p : ℂ) ^ m * (p : ℂ) ^ 2 := by
      rw [zpow_add₀ hp0]; norm_cast
    rcases (show v = 1 ∨ v = 2 by omega) with hv' | hv'
    · -- `p ∥ M`: `e(p) = -a_p` with `a_p² = p^{k-2}`
      have hMp : M.factorization p = 1 := by omega
      rw [hcP, hv', RootNumber.localCoeff] at hsq'
      simp only [one_ne_zero, ite_false, ite_true, neg_sq] at hsq'
      rw [coeff_prime_sq_of_exact H hHχ hp hMp, pow_one,
        show k = (k - 2) + 2 by ring, hpow, show k - 2 + 2 - 2 = k - 2 by ring] at hsq'
      exact hkey _ (zpow_ne_zero _ hp0) hsq'
    · -- `p ∤ M`: `e(p²) = p^{k-1}`
      have hMp : M.factorization p = 0 := by omega
      have hpM : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
        (hp.factorization_pos_of_dvd (NeZero.ne M) h).ne' hMp
      rw [hcP, hv', RootNumber.localCoeff] at hsq'
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false, ite_true, hcdef,
        ite_eq_left hpM] at hsq'
      have l : ((p : ℂ) ^ (k - 1)) ^ 2 = (p : ℂ) ^ ((k - 1) * 2) := by
        rw [← zpow_natCast, ← zpow_mul]; norm_num
      have r : ((p : ℂ) ^ 2) ^ k = (p : ℂ) ^ ((k - 1) * 2 + 2) := by
        rw [← zpow_natCast (p : ℂ) 2, ← zpow_mul]; congr 1; push_cast; ring
      rw [Nat.cast_pow, l, r, hpow] at hsq'
      exact hkey _ (zpow_ne_zero _ hp0) hsq'
  have hMeq : M = N * D * D := by rw [hR, hR1, mul_one]
  have hGH (m : ℕ) : (qExpansion 1 ⇑G).coeff m = (qExpansion 1 H.toCuspForm).coeff m := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [CuspFormClass.qExpansion_coeff_zero G one_pos (one_mem_strictPeriods_Gamma1_map _),
        CuspFormClass.qExpansion_coeff_zero H.toCuspForm one_pos
          (one_mem_strictPeriods_Gamma1_map M)]
    · rw [← hEG, hEcoef m hm, hR1, Nat.divisors_one, Finset.sum_singleton, RootNumber.coef_one,
        one_mul, ite_eq_left (one_dvd m), Nat.div_one]
  have hWH : normalizedFrickeOperatorCusp k H.toCuspForm = cc • H.toCuspForm := by
    clear_value a c V E σ cc eH
    subst hMeq
    have hGH' : G = H.toCuspForm :=
      CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map _)
        (PowerSeries.ext hGH)
    rw [← hGH', hWG]
  exact ⟨hMeq, H.frickeSign_eq_of_normalizedFrickeOperatorCusp_eq_smul hHχ hWH⟩

end AnalyticRankExpDecay
