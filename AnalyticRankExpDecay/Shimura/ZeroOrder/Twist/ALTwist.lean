module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistSpan

import TauCeti.NumberTheory.ModularForms.AtkinLehner.PseudoEigenvalue

/-!
# The Atkin–Lehner image at `p` of a twist is the inverse twist

Let `ψ` be a character modulo `p^j` with `levelTw S ψ = p^c M`. The conjugate newform of
`twistNewform S ψ` has nebentypus `ψ⁻²` and good coefficients `ψ⁻¹(ℓ) a_g(ℓ)` (`a_g` is real), so by
uniqueness of the primitive twist it is `twistNewform S ψ⁻¹`, at the same level. The nebentypus of
`twistNewform S ψ` factors through `(ℤ/p^c)ˣ`, so its Atkin–Lehner transform at `p^c` is its
conjugate, and every Atkin–Lehner matrix `W` of that level for `p^c` maps `twistNewform S ψ` to a
multiple of `twistNewform S ψ⁻¹`.

## Main results

* `levelTw_inv`: `levelTw S ψ⁻¹ = levelTw S ψ`.
* `slash_al_twistNewform`: `twistNewform S ψ ∣ W = μ · twistNewform S ψ⁻¹` for some `μ`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
  TauCeti

open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-- `g` has real coefficients: its conjugate newform is itself. -/
private theorem conj_toNewform : (toNewform g).conj = toNewform g :=
  (toNewform g).conj_eq_self_of_χ_eq_one (toNewform_χ g)

/-- The conjugate of the primitive twist by `ψ` is the primitive twist by `ψ⁻¹`, with its level:
both have nebentypus `ψ⁻²` and good coefficients `conj (ψ(ℓ) a_g(ℓ)) = ψ⁻¹(ℓ) a_g(ℓ)`. -/
private theorem level_and_coe_conj {j : ℕ} (ψ : DirichletCharacter ℂ (S.p ^ j)) :
    levelTw S ψ = levelTw S ψ⁻¹ ∧
      ⇑(twistNewform S ψ).conj.toCuspForm = ⇑(twistNewform S ψ⁻¹).toCuspForm := by
  have hR : levelTw S ψ ∣ levelTw S ψ * g.q * S.p ^ j :=
    Dvd.intro (g.q * S.p ^ j) (mul_assoc _ _ _).symm
  have hNL : g.q ∣ levelTw S ψ * g.q * S.p ^ j := (Dvd.intro_left _ rfl).mul_right _
  have hML : S.p ^ j ∣ levelTw S ψ * g.q * S.p ^ j := Dvd.intro_left _ rfl
  have : NeZero (levelTw S ψ * g.q * S.p ^ j) :=
    ⟨by simp [NeZero.ne (levelTw S ψ), NeZero.ne g.q, S.hp.ne_zero]⟩
  refine (toNewform g).level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist ψ⁻¹
    (twistNewform S ψ).conj hR hNL hML ?_ (S := ∅) fun ℓ hℓ hℓL _ => ?_
  · have hχ := (toNewform g).primitiveTwist_χ_comp_unitsMap ψ hR hNL hML
    rw [toNewform_χ, MonoidHom.one_comp, one_mul] at hχ ⊢
    rw [Newform.χ_conj]
    ext u
    have hu := congrArg (fun φ => ((φ u : ℂˣ) : ℂ)) hχ
    simp only [MonoidHom.comp_apply, MonoidHom.pow_apply] at hu
    simp only [MonoidHom.comp_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, hu, MulChar.coe_toUnitHom, MulChar.inv_apply_eq_inv',
      Units.val_pow_eq_pow_val, inv_pow]
  · have hℓN : ℓ.Coprime g.q := hℓL.coprime_dvd_right hNL
    have hℓM : ℓ.Coprime (S.p ^ j) := hℓL.coprime_dvd_right hML
    have hreal : (starRingEnd ℂ) ((qExpansion 1 (toNewform g).toCuspForm).coeff ℓ) =
        (qExpansion 1 (toNewform g).toCuspForm).coeff ℓ := by
      have := congrArg (fun F => (qExpansion 1 F).coeff ℓ)
        (congrArg (fun F : Newform g.q (g.k : ℤ) => (⇑F.toCuspForm : ℍ → ℂ))
          (conj_toNewform (g := g)))
      rw [Newform.qExpansion_conj, PowerSeries.coeff_map] at this
      exact this
    rw [Newform.qExpansion_conj, PowerSeries.coeff_map,
      Newform.qExpansion_coeff_primitiveTwist (toNewform g) ψ hℓ hℓN hℓM, map_mul, hreal,
      starRingEnd_apply, MulChar.star_apply']

/-- The primitive twists by `ψ` and `ψ⁻¹` have the same level. -/
theorem levelTw_inv {j : ℕ} (ψ : DirichletCharacter ℂ (S.p ^ j)) :
    levelTw S ψ⁻¹ = levelTw S ψ :=
  (level_and_coe_conj S ψ).1.symm

/-- A character of `(ℤ/N)ˣ` trivial on the units `≡ 1 (mod p^c)` factors through `(ℤ/p^c)ˣ`. -/
private theorem exists_eq_comp_unitsMap {N : ℕ} [NeZero N] {k : ℤ} (F : Newform N k) {c : ℕ}
    (hcN : S.p ^ c ∣ N) (hF : NebP S F c) :
    ∃ ψ' : (ZMod (S.p ^ c))ˣ →* ℂˣ, F.χ = ψ'.comp (ZMod.unitsMap hcN) := by
  have hsurj := ZMod.unitsMap_surjective (m := N) hcN
  have hker : (ZMod.unitsMap hcN).ker ≤ F.χ.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    apply hF u
    have := congrArg (fun v : (ZMod (S.p ^ c))ˣ => (v : ZMod (S.p ^ c))) hu
    simp only [ZMod.unitsMap_val, Units.val_one] at this
    rwa [ZMod.cast_eq_val] at this
  exact ⟨(ZMod.unitsMap hcN).liftOfRightInverse (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨F.χ, hker⟩,
    (MonoidHom.liftOfRightInverse_comp (ZMod.unitsMap hcN) _ _ ⟨F.χ, hker⟩).symm⟩

/-- **The Atkin–Lehner image of a twist**: `twistNewform S ψ ∣ W = μ · twistNewform S ψ⁻¹` for every
Atkin–Lehner matrix `W` of level `levelTw S ψ` for `p^c`. -/
theorem slash_al_twistNewform {j : ℕ} (ψ : DirichletCharacter ℂ (S.p ^ j)) {c : ℕ}
    (hc : levelTw S ψ = S.p ^ c * S.M) {W : Matrix (Fin 2) (Fin 2) ℤ}
    (hW : IsAtkinLehnerMatrix (levelTw S ψ) (S.p ^ c) W) :
    ∃ μ : ℂ, ⇑(twistNewform S ψ).toCuspForm ∣[(g.k : ℤ)] atkinLehnerGL (pow_pos S.hp.pos c) hW =
      μ • ⇑(twistNewform S ψ⁻¹).toCuspForm := by
  have hQN : S.p ^ c ∣ levelTw S ψ := hc ▸ dvd_mul_right _ _
  have hex := hW.isExactDivisor (pow_ne_zero c S.hp.ne_zero) hQN
  obtain ⟨ψ', hψ'⟩ := exists_eq_comp_unitsMap S (twistNewform S ψ) hQN (nebP_twistNewform S ψ hc)
  have hT := (twistNewform S ψ).atkinLehnerTransform_eq_conj_of_χ_eq_comp_left hex ψ' hψ'
  obtain ⟨μ, hμ⟩ := ((twistNewform S ψ).atkinLehnerTransform_eq_iff _ hex hW).mp hT
  refine ⟨μ, ?_⟩
  have h := congrArg (fun F : CuspForm _ _ => (⇑F : ℍ → ℂ)) hμ
  simp only [coe_atkinLehnerOperatorGamma1Cusp] at h
  rw [h, FunLike.coe_smul, (level_and_coe_conj S ψ).2]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

end
