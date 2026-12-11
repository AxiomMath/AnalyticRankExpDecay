module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCusp

import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Twist.Hecke

/-!
# A twist of `g` by a `p`-power character as a combination of level raises

Let `χ` be a Dirichlet character modulo `p^j`. The naive twist `twistG S χ = ∑ χ(n) a(n) qⁿ` is a
cusp form of level `q p^{2j}` and nebentypus `χ²`; `twistNewform S χ` is the primitive twist of `g`
by `χ`, a newform of level `levelTw S χ`. The naive twist is an eigenvector of every good Hecke
operator with the eigenvalues of `twistNewform S χ`, so it lies in the span of the level raises
`V_d (twistNewform S χ)`; the level bounds force `d = p^t`, and the first coefficient fixes
`e_0 = 1`.

## Main definitions

* `twistG S χ`: the naive twist of `g` by `χ`.
* `levelTw S χ`, `twistNewform S χ`: the level and the newform of the primitive twist.

## Main results

* `exists_levelTw`: `levelTw S χ = p^c M` with `c ≤ a + 2j`.
* `nebP_twistNewform`: the nebentypus of `twistNewform S χ` factors through `(ℤ/p^c)ˣ`.
* `twistG_eq_sum`: `twistG S χ = ∑_{t} e_t V_{p^t} (twistNewform S χ)` with `e_0 = 1`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243, Theorem 3.2 (the sharp form: at most two terms).
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- The naive twist `∑ χ(n) a(n) qⁿ` of `g` by `χ` modulo `p^j`, at level `q p^{2j}`. -/
def twistG {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) :
    CuspForm ((Gamma1 (g.q * S.p ^ j * S.p ^ j)).map (mapGL ℝ)) (g.k : ℤ) :=
  CuspForm.twist (fun x => χ x) (dvd_mul_right _ _) ⟨g.q, by ring⟩ (toGamma1 g.f)

/-- The coefficients of the naive twist are `χ(n) a(n)`. -/
theorem qExpansion_twistG {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) (n : ℕ) :
    (qExpansion 1 (twistG S χ)).coeff n = χ n * (qExpansion 1 ⇑g.f).coeff n :=
  CuspForm.qExpansion_twist_coeff (fun x : ZMod (S.p ^ j) => χ x) (dvd_mul_right _ _)
    ⟨g.q, by ring⟩ (toGamma1 g.f) n

/-- The level of the primitive twist of `g` by `χ`. -/
abbrev levelTw {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) : ℕ :=
  (toNewform g).primitiveTwistLevel χ

/-- The primitive twist of `g` by `χ`, the newform of level `levelTw S χ` whose good Hecke
eigenvalues are `χ(ℓ) a(ℓ)`. -/
abbrev twistNewform {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) : Newform (levelTw S χ)
    (g.k : ℤ) :=
  (toNewform g).primitiveTwist χ

/-- `levelTw S χ = p^c M` with `c ≤ a + 2j`. -/
theorem exists_levelTw {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) :
    ∃ c, levelTw S χ = S.p ^ c * S.M ∧ c ≤ S.a + 2 * j := by
  have hp := S.hp
  have hM0 : S.M ≠ 0 := NeZero.ne S.M
  have hL : g.q * S.p ^ j * S.p ^ j = S.p ^ (S.a + 2 * j) * S.M := by rw [S.hqM]; ring
  have h1 : levelTw S χ ∣ S.p ^ (S.a + 2 * j) * S.M := by
    rw [← hL]
    exact (toNewform g).primitiveTwistLevel_dvd χ (dvd_mul_right _ _) ⟨g.q, by ring⟩
  have h2 : S.p ^ S.a * S.M ∣ levelTw S χ * S.p ^ j * S.p ^ j := by
    have := (twistNewform S χ).primitiveTwistLevel_dvd χ⁻¹ (L := levelTw S χ * S.p ^ j * S.p ^ j)
      (dvd_mul_right _ _) ⟨levelTw S χ, by ring⟩
    rwa [(toNewform g).primitiveTwistLevel_primitiveTwist_inv, S.hqM] at this
  have hR0 : levelTw S χ ≠ 0 := NeZero.ne _
  generalize levelTw S χ = R at h1 h2 hR0 ⊢
  rw [mul_assoc, ← pow_add, mul_comm R] at h2
  have hcM : ordCompl[S.p] S.M = S.M := by
    rw [Nat.factorization_eq_zero_of_not_dvd S.hpM, pow_zero, Nat.div_one]
  have hcP : ∀ n, ordCompl[S.p] (S.p ^ n * S.M) = S.M := fun n => by
    rw [Nat.ordCompl_self_pow_mul _ _ hp, hcM]
  have hc : ordCompl[S.p] R = S.M := by
    apply Nat.dvd_antisymm
    · simpa [hcP] using Nat.ordCompl_dvd_ordCompl_of_dvd h1 S.p
    · have := Nat.ordCompl_dvd_ordCompl_of_dvd h2 S.p
      rwa [hcP, Nat.ordCompl_self_pow_mul _ _ hp] at this
  refine ⟨R.factorization S.p, ?_, ?_⟩
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self R S.p]
    rw [hc]
  · have := (Nat.factorization_le_iff_dvd hR0
      (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hM0)).mpr h1 S.p
    rwa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hM0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd S.hpM, add_zero, Nat.Prime.factorization_pow hp,
      Finsupp.single_eq_same] at this

/-- The nebentypus of the primitive twist factors through `(ℤ/p^c)ˣ`. -/
theorem nebP_twistNewform {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) {c : ℕ}
    (hc : levelTw S χ = S.p ^ c * S.M) : NebP S (twistNewform S χ) c := by
  intro u hu
  have hp := S.hp
  have hM0 : S.M ≠ 0 := NeZero.ne S.M
  have hcle : c ≤ S.a + 2 * j := by
    obtain ⟨c', hc', hcle⟩ := exists_levelTw S χ
    rw [hc'] at hc
    rwa [← Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero hM0) hc)]
  have hL : g.q * S.p ^ j * S.p ^ j = S.p ^ (S.a + 2 * j) * S.M := by rw [S.hqM]; ring
  have : NeZero (g.q * S.p ^ j * S.p ^ j) :=
    ⟨by rw [hL]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hM0⟩
  have hRL : levelTw S χ ∣ g.q * S.p ^ j * S.p ^ j :=
    (toNewform g).primitiveTwistLevel_dvd χ (dvd_mul_right _ _) ⟨g.q, by ring⟩
  have hNL : g.q ∣ g.q * S.p ^ j * S.p ^ j := ⟨S.p ^ j * S.p ^ j, by ring⟩
  have hML : S.p ^ j ∣ g.q * S.p ^ j * S.p ^ j := ⟨g.q * S.p ^ j, by ring⟩
  have hχ := (toNewform g).primitiveTwist_χ_comp_unitsMap χ hRL hNL hML
  -- a lift `x ≡ 1 (mod p^(a+2j))`, `x ≡ u (mod M)` of `u`
  have hcop := S.coprime_pow_M (S.a + 2 * j)
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop 1 (u : ZMod (levelTw S χ)).val
  have hu' : (u : ZMod (levelTw S χ)).val ≡ 1 [MOD S.p ^ c] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hu
  have hxR : x ≡ (u : ZMod (levelTw S χ)).val [MOD levelTw S χ] := by
    generalize (u : ZMod (levelTw S χ)).val = m at hx2 hu' ⊢
    rw [hc]
    refine (Nat.modEq_and_modEq_iff_modEq_mul (S.coprime_pow_M c)).mp ⟨?_, hx2⟩
    exact (Nat.ModEq.of_dvd (pow_dvd_pow _ hcle) hx1).trans hu'.symm
  have hxu : ((x : ZMod (levelTw S χ))) = (u : ZMod (levelTw S χ)) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hxR, ZMod.natCast_zmod_val]
  have hxcop : x.Coprime (g.q * S.p ^ j * S.p ^ j) := by
    have hxR' : x.Coprime (levelTw S χ) := by
      rw [← ZMod.isUnit_iff_coprime, hxu]; exact u.isUnit
    rw [hL]
    refine Nat.Coprime.mul_right ?_ ?_
    · have := hx1.gcd_eq
      rw [Nat.gcd_one_left] at this
      exact this
    · exact Nat.Coprime.coprime_dvd_right (by rw [hc]; exact dvd_mul_left _ _) hxR'
  have hv : ZMod.unitsMap hRL (ZMod.unitOfCoprime x hxcop) = u := by
    ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hRL, hxu]
  have hvp : ZMod.unitsMap hML (ZMod.unitOfCoprime x hxcop) = 1 := by
    ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hML, Units.val_one]
    have : x ≡ 1 [MOD S.p ^ j] := Nat.ModEq.of_dvd (pow_dvd_pow _ (by omega)) hx1
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr this, Nat.cast_one]
  have := DFunLike.congr_fun hχ (ZMod.unitOfCoprime x hxcop)
  simp only [MonoidHom.comp_apply, hv, hvp, toNewform_χ, MonoidHom.mul_apply,
    MonoidHom.one_apply, one_mul, MonoidHom.pow_apply, map_one, one_pow] at this
  exact this

/-- The `n`-th `q`-expansion coefficient, as a linear functional on `S_k(Γ₁(L))`. -/
private noncomputable def coeffLin (L : ℕ) (k : ℤ) (n : ℕ) :
    CuspForm ((Gamma1 L).map (mapGL ℝ)) k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp ((TauCeti.ModularForm.qExpansionLinearMap (h := 1) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map L) k).comp CuspForm.toModularFormₗ)

private theorem coeffLin_apply {L : ℕ} {k : ℤ} (n : ℕ)
    (G : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) :
    coeffLin L k n G = (qExpansion 1 ⇑G).coeff n := by
  simp only [coeffLin, LinearMap.comp_apply, TauCeti.ModularForm.qExpansionLinearMap_apply,
    CuspForm.toModularFormₗ_eq_coe, ModularFormClass.coe_modularForm]

/-- The naive twist lies in the span of the level raises `V_d (twistNewform S χ)`,
`d · levelTw ∣ L₀`. -/
private theorem twistG_mem_span {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) :
    twistG S χ ∈ Submodule.span ℂ
      {G : CuspForm ((Gamma1 (g.q * S.p ^ j * S.p ^ j)).map (mapGL ℝ)) (g.k : ℤ) |
        ∃ (d : ℕ) (_ : NeZero d) (h : d * levelTw S χ ∣ g.q * S.p ^ j * S.p ^ j),
          TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h)
            (twistNewform S χ).toCuspForm = G} := by
  have hNL : g.q * S.p ^ j ∣ g.q * S.p ^ j * S.p ^ j := dvd_mul_right _ _
  have hML : S.p ^ j * S.p ^ j ∣ g.q * S.p ^ j * S.p ^ j := ⟨g.q, by ring⟩
  have : NeZero (g.q * S.p ^ j * S.p ^ j) :=
    ⟨mul_ne_zero (mul_ne_zero (NeZero.ne g.q) (pow_ne_zero _ S.hp.ne_zero))
      (pow_ne_zero _ S.hp.ne_zero)⟩
  have hR : levelTw S χ ∣ g.q * S.p ^ j * S.p ^ j :=
    (toNewform g).primitiveTwistLevel_dvd χ hNL hML
  have hFχ := CuspForm.twist_mem_cuspFormCharSpace χ hNL hML (toNewform g).mem_charSpace
  have hTχ := (toNewform g).primitiveTwist_χ_comp_unitsMap χ hR (dvd_of_mul_right_dvd hNL)
    (dvd_of_mul_left_dvd hML)
  have key := Newform.mem_span_levelRaise_of_comp_unitsMap_eq (twistNewform S χ) hR hTχ hFχ (by
    intro p' hp' hpL'
    have hpN' : p'.Coprime g.q := hpL'.coprime_dvd_right (dvd_of_mul_right_dvd hNL)
    have hpM' : p'.Coprime (S.p ^ j) := hpL'.coprime_dvd_right (dvd_of_mul_left_dvd hML)
    rw [CuspForm.heckeTCuspNat_twist_eq_smul χ hNL hML
      (toNewform g).mem_charSpace hp' hpL'
      ((toNewform g).heckeTCuspNat_eq_eigenvalue_smul hp' hpN')]
    congr 1
    rw [← (toNewform g).qExpansion_coeff_eq_eigenvalue ⟨p', hp'.pos⟩ hpN',
      ← (twistNewform S χ).qExpansion_coeff_eq_eigenvalue ⟨p', hp'.pos⟩ (hpL'.coprime_dvd_right hR)]
    exact ((toNewform g).qExpansion_coeff_primitiveTwist χ hp' hpN' hpM').symm)
  exact key

/-- **The naive twist through level raises**: `twistG S χ = ∑_t e_t V_{p^t} (twistNewform S χ)`,
`e_0 = 1`.
-/
theorem twistG_eq_sum {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) :
    ∃ (T : ℕ) (e : ℕ → ℂ), e 0 = 1 ∧ T + (levelTw S χ).factorization S.p ≤ S.a + 2 * j ∧
      ∀ τ : ℍ,
      twistG S χ τ = ∑ t ∈ Finset.range (T + 1), e t * (twistNewform S χ).toCuspForm
          (scaleP S t • τ) := by
  obtain ⟨c, hc, hcle⟩ := exists_levelTw S χ
  have hp := S.hp
  have hfc : (levelTw S χ).factorization S.p = c := by
    rw [hc, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (NeZero.ne S.M), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd S.hpM, add_zero, Nat.Prime.factorization_pow hp,
      Finsupp.single_eq_same]
  have hL : g.q * S.p ^ j * S.p ^ j = S.p ^ (S.a + 2 * j) * S.M := by rw [S.hqM]; ring
  have hspan := twistG_mem_span S χ
  have key : ∀ F, F ∈ Submodule.span ℂ
      {G : CuspForm ((Gamma1 (g.q * S.p ^ j * S.p ^ j)).map (mapGL ℝ)) (g.k : ℤ) |
        ∃ (d : ℕ) (_ : NeZero d) (h : d * levelTw S χ ∣ g.q * S.p ^ j * S.p ^ j),
          TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h)
            (twistNewform S χ).toCuspForm = G} → ∃ e : ℕ → ℂ, coeffLin _ _ 1 F = e 0 ∧ ∀ τ : ℍ,
      F τ = ∑ t ∈ Finset.range (S.a + 2 * j - c + 1),
        e t * (twistNewform S χ).toCuspForm (scaleP S t • τ) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨d, _, hdR, rfl⟩ := hG
      have hd' : d * S.p ^ c ∣ S.p ^ (S.a + 2 * j) := by
        rw [hL, hc, ← mul_assoc] at hdR
        exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (NeZero.ne S.M)) hdR
      obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_dvd hd')
      have ht : t ≤ S.a + 2 * j - c := by
        rw [← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd'
        omega
      refine ⟨fun s => if s = t then 1 else 0, ?_, fun τ => ?_⟩
      · rw [coeffLin_apply, TauCeti.CuspForm.qExpansion_levelRaise_coeff
          (TauCeti.one_mem_strictPeriods_Gamma1_map _)]
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp [(twistNewform S χ).isNorm]
        · have : ¬ S.p ^ t ∣ 1 := fun h => by
            have := Nat.le_of_dvd one_pos h
            have := Nat.one_lt_pow htpos.ne' hp.one_lt
            omega
          simp [this, htpos.ne]
      · rw [TauCeti.CuspForm.levelRaise_apply, Finset.sum_eq_single t]
        · simp [scaleP]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    | zero => exact ⟨0, by simp, fun τ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he, hx⟩ := hx
      obtain ⟨e', he', hy⟩ := hy
      refine ⟨e + e', by rw [map_add, he, he', Pi.add_apply], fun τ => ?_⟩
      rw [add_apply, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [Pi.add_apply, add_mul]
    | smul r x _ hx =>
      obtain ⟨e, he, hx⟩ := hx
      refine ⟨r • e, by rw [map_smul, he, Pi.smul_apply], fun τ => ?_⟩
      rw [smul_apply, hx, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  obtain ⟨e, he, hτ⟩ := key _ hspan
  refine ⟨S.a + 2 * j - c, e, ?_, by omega, hτ⟩
  rw [← he, coeffLin_apply, qExpansion_twistG, Nat.cast_one, map_one, one_mul]
  exact g.normalized

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
