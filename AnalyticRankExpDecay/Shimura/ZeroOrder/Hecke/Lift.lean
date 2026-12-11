module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Coeff

/-!
# Lifts congruent to `1` modulo an auxiliary prime, and the diagonal conjugation

Every `x ∈ SL₂(ℤ/q)` lifts to some `σ ∈ SL₂(ℤ)` with `σ ≡ 1 (mod ℓ)`, for any `ℓ` prime to `q`
(surjectivity of `SL₂(ℤ) → SL₂(ℤ/q)` and a Chinese remainder argument). Conjugation by
`diag(1, u)`, `u ∈ (ℤ/q)ˣ`, is the automorphism `[[a, b], [c, d]] ↦ [[a, u⁻¹b], [uc, d]]` of
`SL₂(ℤ/q)`; it describes how the Hecke operator at a prime `ℓ ∤ q` moves the cusps.

## Main definitions

* `conjD u x`: `diag(1, u) x diag(1, u)⁻¹`.

## Main results

* `conjD_mul`, `conjD_conjD`, `conjD_one`: `conjD u` is a group automorphism and
  `conjD u ∘ conjD v = conjD (u v)`.
* `exists_lift_one_mod_coprime`: a lift of `x ∈ SL₂(ℤ/N)` to `SL₂(ℤ)` that is `≡ 1 (mod ℓ)`.
-/

@[expose] public noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- `diag(1, u) x diag(1, u)⁻¹`. -/
def conjD {q : ℕ} (u : (ZMod q)ˣ) (x : SL(2, ZMod q)) : SL(2, ZMod q) :=
  ⟨!![x 0 0, x 0 1 * (u⁻¹ : (ZMod q)ˣ); x 1 0 * u, x 1 1], by
    have hx := x.2
    rw [Matrix.det_fin_two] at hx
    rw [Matrix.det_fin_two_of]
    have hu : ((u : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
    linear_combination hx - x 0 1 * x 1 0 * hu⟩

@[simp] theorem conjD_apply {q : ℕ} (u : (ZMod q)ˣ) (x : SL(2, ZMod q)) (i j : Fin 2) :
    (conjD u x) i j = !![x 0 0, x 0 1 * (u⁻¹ : (ZMod q)ˣ); x 1 0 * u, x 1 1] i j := rfl

theorem conjD_mul {q : ℕ} (u : (ZMod q)ˣ) (x y : SL(2, ZMod q)) :
    conjD u (x * y) = conjD u x * conjD u y := by
  ext i j
  have hu : ((u : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
  have hu' : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := u.inv_mul
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, conjD_apply,
      coe_mul, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, add_right_inj, add_left_inj]
  all_goals first
    | ring1
    | (linear_combination (-(x 0 1 * y 1 0)) * hu')
    | (linear_combination (-(x 1 0 * y 0 1)) * hu)

theorem conjD_conjD {q : ℕ} (u v : (ZMod q)ˣ) (x : SL(2, ZMod q)) :
    conjD u (conjD v x) = conjD (u * v) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, mul_assoc]

theorem conjD_one {q : ℕ} (x : SL(2, ZMod q)) : conjD 1 x = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem conjD_neg {q : ℕ} (u : (ZMod q)ˣ) (x : SL(2, ZMod q)) : conjD u (-x) = -conjD u x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_neg]

/-- `[[1, t], [0, 1]]` is fixed up to rescaling of `t`. -/
theorem conjD_T_zpow (g : HolomorphicNewform) (u : (ZMod g.q)ˣ) (j : ℤ) :
    ∃ j' : ℤ, conjD u (reductionHom g (ModularGroup.T ^ j)) = reductionHom g
        (ModularGroup.T ^ j') := by
  obtain ⟨j', hj'⟩ := ZMod.intCast_surjective ((j : ZMod g.q) * ((u⁻¹ : (ZMod g.q)ˣ) : ZMod g.q))
  refine ⟨j', ?_⟩
  have e : ∀ n : ℤ, ∀ i k : Fin 2, (reductionHom g (ModularGroup.T ^ n)) i k =
      (((ModularGroup.T ^ n : SL(2, ℤ)) i k : ℤ) : ZMod g.q) := fun n i k => rfl
  ext i k
  fin_cases i <;> fin_cases k <;> simp only [conjD_apply, e, ModularGroup.coe_T_zpow] <;>
    simp [hj']

/-- A lift of `x ∈ SL₂(ℤ/N)` that is `≡ 1 (mod ℓ)`, for `ℓ` prime to `N`. -/
theorem exists_lift_one_mod_coprime {N ℓ : ℕ} [NeZero N] (hNℓ : Nat.Coprime N ℓ)
    (x : SL(2, ZMod N)) :
    ∃ σ : SL(2, ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) σ = x ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) σ = 1 := by
  obtain ⟨σ₀, hσ₀⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) x
  obtain ⟨u, v, huv⟩ : IsCoprime (N : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.mpr hNℓ
  have heq_q : ((v * ℓ : ℤ) : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) huv
    push_cast at this ⊢; simpa using this
  have heℓ_q : ((u * N : ℤ) : ZMod N) = 0 := by simp
  have heq_ℓ : ((v * ℓ : ℤ) : ZMod ℓ) = 0 := by simp
  have heℓ_ℓ : ((u * N : ℤ) : ZMod ℓ) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod ℓ) huv
    push_cast at this ⊢; simpa using this
  set Nm : Matrix (Fin 2) (Fin 2) ℤ := ((σ₀⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) with hN
  set M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => (if i = j then v * ℓ else 0) + u * N * Nm i j with hM
  have hMq : M.map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM, heq_q, heℓ_q]
  have hMℓ : M.map (Int.castRingHom (ZMod ℓ)) = Nm.map (Int.castRingHom (ZMod ℓ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM, heq_ℓ, heℓ_ℓ]
  have hdetq : (M.det : ZMod N) = 1 := by
    have := (Int.castRingHom (ZMod N)).map_det M
    simp only [RingHom.mapMatrix_apply] at this
    rw [eq_intCast] at this; rw [this, hMq, Matrix.det_one]
  have hdetℓ : (M.det : ZMod ℓ) = 1 := by
    have := (Int.castRingHom (ZMod ℓ)).map_det M
    simp only [RingHom.mapMatrix_apply] at this
    rw [eq_intCast] at this
    rw [this, hMℓ]
    have h2 := (Int.castRingHom (ZMod ℓ)).map_det Nm
    simp only [RingHom.mapMatrix_apply] at h2
    rw [eq_intCast] at h2
    rw [← h2, (σ₀⁻¹).2]; simp
  have hdet : (M.det : ZMod (N * ℓ)) = 1 := by
    rw [show ((1 : ZMod (N * ℓ))) = ((1 : ℤ) : ZMod (N * ℓ)) by simp,
      ZMod.intCast_eq_intCast_iff]
    have h1 : M.det ≡ 1 [ZMOD N] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simpa using hdetq
    have h2 : M.det ≡ 1 [ZMOD ℓ] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simpa using hdetℓ
    have := (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hNℓ)).mp ⟨h1, h2⟩
    exact_mod_cast this
  set y : SL(2, ZMod (N * ℓ)) := ⟨M.map (Int.castRingHom (ZMod (N * ℓ))), by
    have := (Int.castRingHom (ZMod (N * ℓ))).map_det M
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this]; simpa using hdet⟩
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N * ℓ) y
  have hγM : ∀ i j, (γ i j : ℤ) ≡ M i j [ZMOD (N * ℓ : ℕ)] := by
    intro i j
    rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg (fun z : SL(2, ZMod (N * ℓ)) => z i j) hγ
    simpa [y, Matrix.SpecialLinearGroup.map_apply_coe] using this
  have hγq : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = 1 := by
    ext i j
    have h := (hγM i j).of_dvd (by push_cast; exact dvd_mul_right _ _)
    rw [← ZMod.intCast_eq_intCast_iff] at h
    have h' := congrFun (congrFun hMq i) j
    simp only [Matrix.map_apply, eq_intCast] at h'
    simp [h, h']
  have hγℓ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) γ =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) σ₀⁻¹ := by
    ext i j
    have h := (hγM i j).of_dvd (by push_cast; exact dvd_mul_left _ _)
    rw [← ZMod.intCast_eq_intCast_iff] at h
    have h' := congrFun (congrFun hMℓ i) j
    simp only [Matrix.map_apply, eq_intCast] at h'
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      eq_intCast]
    rw [h, h']
  refine ⟨γ * σ₀, ?_, ?_⟩
  · rw [map_mul, hγq, one_mul]; exact hσ₀
  · rw [map_mul, hγℓ, ← map_mul, inv_mul_cancel, map_one]

/-- A lift of `x ∈ SL₂(ℤ/q)` that is `≡ 1 (mod ℓ)`, entrywise. -/
theorem exists_lift_one_mod (g : HolomorphicNewform) {ℓ : ℕ} (hℓq : Nat.Coprime g.q ℓ)
    (x : SL(2, ZMod g.q)) :
    ∃ σ : SL(2, ℤ), reductionHom g σ = x ∧ ∀ i j : Fin 2,
      ((σ i j : ℤ) : ZMod ℓ) = (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j := by
  obtain ⟨σ, hσx, hσℓ⟩ := exists_lift_one_mod_coprime hℓq x
  refine ⟨σ, hσx, fun i j => ?_⟩
  have := congrArg (fun z : SL(2, ZMod ℓ) => z i j) hσℓ
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_intCast, Matrix.SpecialLinearGroup.coe_one] using this

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
