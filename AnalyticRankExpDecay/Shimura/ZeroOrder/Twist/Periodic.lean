module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.TwistSpan

/-!
# Slashes of a twist by `W⁻¹ σ` have width-`q` expansions

For `χ` modulo `p^j` with `j ≤ a`, `W = alGL S a` and `σ ∈ SL₂(ℤ)`, the function
`(twistG S χ ∣ W⁻¹) ∣ σ` is a combination of slashes of `g` by elements of `SL₂(ℤ)`: the twist is
`p^{-j} ∑_{a'} 𝓕χ(a') g(· + a'/p^j)`, and
`[[1, x], [0, 1]] W⁻¹ = diag(p^a, 1)⁻¹ [[1, p^a x], [0, 1]] sLift⁻¹` with
`g ∣ diag(p^a, 1)⁻¹ = λ⁻¹ g ∣ sLift`. Hence it has an expansion of width `q`.

## Main definitions

* `PosDet A`: `A ∈ GL₂(ℝ)` has positive determinant.

## Main results

* `slash_scaleP_inv`: `g ∣ diag(p^a, 1)⁻¹ = λ⁻¹ g ∣ sLift`.
* `exists_hasQExp_twistG_slash`: `(twistG S χ ∣ W⁻¹) ∣ σ` has a width-`q` expansion.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 ZMod
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist

variable {g : HolomorphicNewform} (S : Setup g)

/-! ### Positive determinants -/

/-- `GL₂(ℝ)` elements of positive determinant. -/
def PosDet (A : GL (Fin 2) ℝ) : Prop := 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det

/-- Inverses of positive-determinant matrices have positive determinant. -/
theorem PosDet.inv {A : GL (Fin 2) ℝ} (h : PosDet A) : PosDet A⁻¹ := by
  unfold PosDet at *
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv]
  simp only [Ring.inverse_eq_inv', inv_pos]
  positivity

/-- Products of positive-determinant matrices have positive determinant. -/
theorem PosDet.mul {A B : GL (Fin 2) ℝ} (hA : PosDet A) (hB : PosDet B) : PosDet (A * B) := by
  unfold PosDet at *
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
  positivity

theorem posDet_SL (σ : SL(2, ℤ)) : PosDet (σ : GL (Fin 2) ℝ) := by
  unfold PosDet
  rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
  norm_num

theorem posDet_upperRightHom (x : ℝ) : PosDet (upperRightHom x) := by
  unfold PosDet
  simp [Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.det_fin_two_of]

theorem posDet_scaleGL (d : ℕ) [NeZero d] : PosDet (TauCeti.scaleGL d) := by
  unfold PosDet
  rw [TauCeti.coe_scaleGL, Matrix.det_fin_two_of]
  simp only [mul_one, mul_zero, sub_zero]
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)

theorem posDet_scaleP (t : ℕ) : PosDet (scaleP S t) := posDet_scaleGL _

theorem posDet_alGL (c : ℕ) : PosDet (alGL S c) := (posDet_SL _).mul (posDet_scaleP S c)

/-- Slashing by a positive-determinant matrix commutes with scalars. -/
theorem smul_slash_pos {A : GL (Fin 2) ℝ} (hA : PosDet A) (k : ℤ) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] A = c • (f ∣[k] A) :=
  ModularForm.smul_slash_of_det_pos k hA f c

/-- `g ∣ diag(p^a,1)⁻¹ = λ⁻¹ g ∣ sLift`. -/
theorem slash_scaleP_inv : ⇑g.f ∣[(g.k : ℤ)] (scaleP S S.a)⁻¹ =
    (alEig S)⁻¹ • (⇑g.f ∣[(g.k : ℤ)] ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)) := by
  have h := slash_alGL S
  have h2 : ⇑g.f ∣[(g.k : ℤ)] ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      alEig S • (⇑g.f ∣[(g.k : ℤ)] (scaleP S S.a)⁻¹) := by
    calc ⇑g.f ∣[(g.k : ℤ)] ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)
        = ⇑g.f ∣[(g.k : ℤ)] (alGL S S.a * (scaleP S S.a)⁻¹) := by
          rw [alGL, mul_inv_cancel_right]
      _ = (alEig S • ⇑g.f) ∣[(g.k : ℤ)] (scaleP S S.a)⁻¹ := by rw [SlashAction.slash_mul, h]
      _ = alEig S • (⇑g.f ∣[(g.k : ℤ)] (scaleP S S.a)⁻¹) :=
          smul_slash_pos (posDet_scaleP S S.a).inv _ _ _
  rw [h2, smul_smul, inv_mul_cancel₀ (alEig_ne_zero S), one_smul]

/-- `[[1,x],[0,1]] diag(p^a,1)⁻¹ = diag(p^a,1)⁻¹ [[1, p^a x],[0,1]]`. -/
theorem upperRightHom_mul_scaleP_inv (x : ℝ) :
    upperRightHom x * (scaleP S S.a)⁻¹ =
      (scaleP S S.a)⁻¹ * upperRightHom (((S.p ^ S.a : ℕ) : ℝ) * x) := by
  have h : scaleP S S.a * upperRightHom x =
      upperRightHom (((S.p ^ S.a : ℕ) : ℝ) * x) * scaleP S S.a := by
    ext i j
    simp only [scaleP, Matrix.GeneralLinearGroup.coe_mul, TauCeti.coe_scaleGL,
      Matrix.GeneralLinearGroup.upperRightHom_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_assoc, mul_inv_cancel, mul_one]

/-- `(twistG S χ ∣ W⁻¹) ∣ σ` has a width-`q` expansion, for `χ` modulo `p^j`, `j ≤ a`. -/
theorem exists_hasQExp_twistG_slash {j : ℕ} (χ : DirichletCharacter ℂ (S.p ^ j)) (hj : j ≤ S.a)
    (σ : SL(2, ℤ)) :
    ∃ c, HasQExp ((⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ) g.q c := by
  -- the translates
  let γ : ZMod (S.p ^ j) → SL(2, ℤ) := fun a =>
    sLift S * ModularGroup.T ^ ((S.p ^ (S.a - j) * a.val : ℕ) : ℤ) * (sLift S)⁻¹ * σ
  have hterm : ∀ a : ZMod (S.p ^ j),
      ((⇑g.f ∣[(g.k : ℤ)] upperRightHom ((a.val : ℝ) / ((S.p ^ j : ℕ) : ℝ))) ∣[(g.k : ℤ)]
        (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ = (alEig S)⁻¹ • (⇑g.f ∣[(g.k : ℤ)] γ a) := by
    intro a
    have hx : ((S.p ^ S.a : ℕ) : ℝ) * ((a.val : ℝ) / ((S.p ^ j : ℕ) : ℝ)) =
        (((S.p ^ (S.a - j) * a.val : ℕ) : ℤ) : ℝ) := by
      have hP : ((S.p ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (S.p ^ j))
      have hpow : (S.p ^ S.a : ℕ) = S.p ^ (S.a - j) * S.p ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      have hp' : (S.p : ℝ) ≠ 0 := by exact_mod_cast S.hp.ne_zero
      rw [hpow]
      push_cast
      field_simp
    have hM : upperRightHom ((a.val : ℝ) / ((S.p ^ j : ℕ) : ℝ)) *
        ((alGL S S.a)⁻¹ * (σ : GL (Fin 2) ℝ)) =
        (scaleP S S.a)⁻¹ * (upperRightHom ((((S.p ^ (S.a - j) * a.val : ℕ) : ℤ) : ℝ)) *
          ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ * (σ : GL (Fin 2) ℝ)) := by
      rw [alGL, _root_.mul_inv_rev, mul_assoc (scaleP S S.a)⁻¹, ← mul_assoc,
        upperRightHom_mul_scaleP_inv, hx]
      group
    have hγ : ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ) *
        (upperRightHom ((((S.p ^ (S.a - j) * a.val : ℕ) : ℤ) : ℝ)) *
          ((sLift S : SL(2, ℤ)) : GL (Fin 2) ℝ)⁻¹ * (σ : GL (Fin 2) ℝ)) = (γ a : GL (Fin 2) ℝ) := by
      simp only [γ, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, map_mul, map_inv,
        TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom]
      group
    rw [ModularForm.SL_slash, ModularForm.SL_slash (γ := γ a), ← SlashAction.slash_mul,
      ← SlashAction.slash_mul, hM, SlashAction.slash_mul, slash_scaleP_inv,
      smul_slash_pos (((posDet_upperRightHom _).mul (posDet_SL _).inv).mul (posDet_SL _)),
      ← SlashAction.slash_mul, hγ]
  -- the twist as a sum of translates
  have htw : ⇑(twistG S χ) = ((S.p ^ j : ℕ) : ℂ)⁻¹ • ∑ a : ZMod (S.p ^ j), 𝓕 (fun x => χ x) a •
      (⇑g.f ∣[(g.k : ℤ)] upperRightHom ((a.val : ℝ) / ((S.p ^ j : ℕ) : ℝ))) := by
    funext τ
    simp only [twistG, CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      TauCeti.ModularForm.slash_upperRightHom_apply, coe_toGamma1]
  have hpos := (posDet_alGL S S.a).inv
  have hfun : (⇑(twistG S χ) ∣[(g.k : ℤ)] (alGL S S.a)⁻¹) ∣[(g.k : ℤ)] σ =
      ((S.p ^ j : ℕ) : ℂ)⁻¹ • ∑ a : ZMod (S.p ^ j), 𝓕 (fun x => χ x) a •
        ((alEig S)⁻¹ • (⇑g.f ∣[(g.k : ℤ)] γ a)) := by
    rw [htw, smul_slash_pos hpos, ModularForm.SL_smul_slash, SlashAction.sum_slash,
      SlashAction.sum_slash]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_slash_pos hpos, ModularForm.SL_smul_slash, hterm a]
  rw [hfun]
  refine ⟨fun n => ((S.p ^ j : ℕ) : ℂ)⁻¹ * ∑ a : ZMod (S.p ^ j), 𝓕 (fun x => χ x) a *
    ((alEig S)⁻¹ * Hecke.slashCoeff g (γ a) n), ?_⟩
  refine (HasQExp.sum _ (fun a _ =>
    ((hasQExp_slashCoeff g (γ a)).const_mul _).const_mul _)).const_mul _ |>.congr_fun ?_
  intro τ
  simp [Finset.mul_sum, smul_eq_mul]

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist
