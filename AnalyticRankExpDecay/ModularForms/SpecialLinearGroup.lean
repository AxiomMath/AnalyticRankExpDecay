module

public import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Tactic.Lemma

/-!
# Elementary facts about `SL(2, ℤ)` and `Γ₀(N)`

The determinant identity and the entries of the inverse of a matrix in `SL(2, ℤ)`, and `1` as a
strict period of `Γ₀(N)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped MatrixGroups

/-- `T ∈ Γ₀(q)`, so `1` is a strict period. -/
lemma one_mem_strictPeriods_Gamma0 (q : ℕ) :
    (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 q).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  simp [CongruenceSubgroup.strictPeriods_Gamma0]

/-- The determinant identity `a d - b c = 1` for `γ ∈ SL(2, ℤ)`. -/
lemma sl_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe; rwa [Matrix.det_fin_two] at h

/-- The entries of the inverse of a matrix in `SL(2, ℤ)`. -/
lemma sl2_inv_entries (A : SL(2, ℤ)) :
    (A⁻¹ : SL(2, ℤ)) 0 0 = A 1 1 ∧ (A⁻¹ : SL(2, ℤ)) 0 1 = -A 0 1 ∧
      (A⁻¹ : SL(2, ℤ)) 1 0 = -A 1 0 ∧ (A⁻¹ : SL(2, ℤ)) 1 1 = A 0 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
  have hdet := sl_det_eq_one A
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ) * B = 1 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp [B, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
    · simp [B, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [B, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
  have hBdet : B.det = 1 := by simp only [B, Matrix.det_fin_two_of]; linear_combination hdet
  rw [show A⁻¹ = (⟨B, hBdet⟩ : SL(2, ℤ)) from inv_eq_of_mul_eq_one_right (Subtype.ext hmul)]
  exact ⟨rfl, rfl, rfl, rfl⟩

end AnalyticRankExpDecay
