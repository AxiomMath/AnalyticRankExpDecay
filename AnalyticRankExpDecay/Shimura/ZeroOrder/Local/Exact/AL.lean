module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Coeff

import Mathlib.GroupTheory.Nilpotent

import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Slash
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Infinity -- shake: keep

/-!
# The Atkin–Lehner involution `W_p` at a cusp with `p ∤ c`

Let `W = [[p a, b], [q c, p d]]` be an Atkin–Lehner matrix for `p ∥ q = p M`, with `g ∣ W = C g`.
For `σ ∈ SL₂(ℤ)` with `p ∤ σ₁₀`, pick `j ≡ 0 (mod M)` with `p ∣ (σ T^j)₁₁`. Then
`s = σ T^j` satisfies `s · diag(p, 1) = W ρ` for an explicit `ρ ∈ SL₂(ℤ)` with `p ∣ ρ₁₀`, and
comparing `(g ∣ s) ∣ diag(p, 1) = C (g ∣ ρ)` on `q`-expansions relates the coefficients of `g` at
the cusp `σ` to those at the cusp `ρ`, of the other `p`-type.

## Main results

* `al_slashCoeff`: `‖slashCoeff g σ n‖ = (‖C‖ / p^{k-1}) ‖slashCoeff g ρ (p n)‖` for some `ρ` with
  `p ∣ ρ₁₀` and `M ∣ ρ₁₀ σ₁₁ - p ρ₁₁ σ₁₀`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact

open Hecke

variable {g : HolomorphicNewform} {p M : ℕ}

/-- **`W_p` at a cusp with `p ∤ σ₁₀`.** -/
theorem al_slashCoeff (hp : p.Prime) (hqM : g.q = p * M) (hpM : ¬ p ∣ M)
    {W : Matrix (Fin 2) (Fin 2) ℤ} (hW : IsAtkinLehnerMatrix g.q p W) {C : ℂ}
    (hC : ⇑g.f ∣[(g.k : ℤ)] atkinLehnerGL hp.pos hW = C • ⇑g.f) (hC0 : C ≠ 0)
    (σ : SL(2, ℤ)) (hσ : ¬ (p : ℤ) ∣ σ 1 0) :
    ∃ ρ : SL(2, ℤ), (p : ℤ) ∣ ρ 1 0 ∧ (M : ℤ) ∣ ρ 1 0 * σ 1 1 - p * ρ 1 1 * σ 1 0 ∧
      ∀ n : ℕ, ‖slashCoeff g σ n‖ = ‖C‖ / ‖(p : ℂ) ^ ((g.k : ℤ) - 1)‖ * ‖slashCoeff g ρ
          (p * n)‖ := by
  have hp0 : 0 < p := hp.pos
  have := Fact.mk hp
  -- the entries of `W`
  obtain ⟨a, ha⟩ := hW.dvd_apply_zero_zero
  obtain ⟨c, hc⟩ := hW.dvd_apply_one_zero
  obtain ⟨d, hd⟩ := hW.dvd_apply_one_one
  have hdet := hW.det_eq
  rw [Matrix.det_fin_two, ha, hc, hd, hqM] at hdet
  push_cast at hdet
  set b := W 0 1 with hb
  have h1 : (p : ℤ) * a * d - M * b * c = 1 := by
    have : (p : ℤ) * (p * a * d - M * b * c) = p * 1 := by linear_combination hdet
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) this
  -- the translation `T^j`, `j = M t`
  have hne : ((σ 1 0 : ℤ) : ZMod p) * (M : ZMod p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
      (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective
    (-((σ 1 1 : ℤ) : ZMod p) * (((σ 1 0 : ℤ) : ZMod p) * (M : ZMod p))⁻¹)
  obtain ⟨h, hh⟩ : (p : ℤ) ∣ σ 1 0 * (M * t) + σ 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht, show ((σ 1 0 : ℤ) : ZMod p) * ((M : ZMod p) * (-((σ 1 1 : ℤ) : ZMod p) *
        (((σ 1 0 : ℤ) : ZMod p) * (M : ZMod p))⁻¹)) = -((σ 1 1 : ℤ) : ZMod p) *
        ((((σ 1 0 : ℤ) : ZMod p) * (M : ZMod p)) * (((σ 1 0 : ℤ) : ZMod p) * (M : ZMod p))⁻¹)
        by ring, mul_inv_cancel₀ hne]
    ring
  set s : SL(2, ℤ) := σ * ModularGroup.T ^ ((M : ℤ) * t) with hs_def
  have hs : ∀ i j : Fin 2, s i j = !![σ 0 0, σ 0 0 * (M * t) + σ 0 1;
      σ 1 0, σ 1 0 * (M * t) + σ 1 1] i j := by
    intro i j
    rw [hs_def, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hs10 : s 1 0 = σ 1 0 := by simpa using hs 1 0
  have hs11 : s 1 1 = p * h := by rw [hs 1 1]; simpa using hh
  have hsdet : s 0 0 * (p * h) - s 0 1 * s 1 0 = 1 := by
    have := s.2; rw [Matrix.det_fin_two, hs11] at this; exact this
  -- the matrix `ρ`
  let ρ : SL(2, ℤ) := ⟨!![p * d * s 0 0 - b * s 1 0, d * s 0 1 - b * h;
      -(p * M * c * s 0 0) + p * a * s 1 0, -(M * c * s 0 1) + p * a * h], by
    rw [Matrix.det_fin_two_of]
    linear_combination (p * h * s 0 0 - s 0 1 * s 1 0) * h1 + hsdet⟩
  have hρ : ∀ i j : Fin 2, ρ i j = !![p * d * s 0 0 - b * s 1 0, d * s 0 1 - b * h;
      -(p * M * c * s 0 0) + p * a * s 1 0, -(M * c * s 0 1) + p * a * h] i j := fun _ _ => rfl
  -- `s · diag(p, 1) = W ρ`
  have hmat : (s : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1] =
      W * (ρ : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [hρ] <;>
      simp [ha, hc, hd, hqM, ← hb, hs11]
    · linear_combination (-(p : ℤ) * s 0 0) * h1
    · linear_combination (-(s 0 1)) * h1
    · linear_combination (-(p : ℤ) * s 1 0) * h1
    · linear_combination (-(p : ℤ) * h) * h1
  have hco : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) :=
    fun A i j => rfl
  have hGL : (s : GL (Fin 2) ℝ) * Hecke.αInf p hp0 = atkinLehnerGL hp0 hW * (ρ : GL (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL]
    have e1 := congrArg (fun A => (A.map (Int.cast : ℤ → ℝ)) i j) hmat
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two] at e1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hco, Matrix.map_apply]
    push_cast at e1
    fin_cases i <;> fin_cases j <;>
      simpa [Hecke.αInf, Matrix.GeneralLinearGroup.mkOfDetNeZero] using e1
  -- the slashed relation
  set F := ⇑g.f
  set k : ℤ := (g.k : ℤ)
  have hslash : (F ∣[k] s) ∣[k] Hecke.αInf p hp0 = C • (F ∣[k] ρ) := by
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hGL, SlashAction.slash_mul, hC,
      ← ModularForm.SL_slash, ModularForm.SL_smul_slash]
  -- compare expansions
  set P : ℂ := (p : ℂ) ^ (k - 1)
  have hP : P ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left hp0 h
  have key : ∀ τ : ℍ, HasSum (fun m => (if p ∣ m then C⁻¹ * P * slashCoeff g s (m / p) else 0) *
      Function.Periodic.qParam (g.q : ℝ) τ ^ m) ((F ∣[k] ρ) τ) := by
    intro τ
    have hval := congrFun hslash τ
    rw [slash_αInf_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hρτ : (F ∣[k] ρ) τ = C⁻¹ * P * (F ∣[k] s) (Hecke.αInf p hp0 • τ) := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hC0]; exact hval.symm
    rw [hρτ]
    have h := (hasSum_slashCoeff g s (Hecke.αInf p hp0 • τ)).mul_left (C⁻¹ * P)
    rw [qParam_q_αInf] at h
    rw [← hinj.hasSum_iff]
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp0]
      rw [← pow_mul, mul_comm p m]
      ring
    · intro y hy
      have : ¬ p ∣ y := fun ⟨m, hm⟩ => hy ⟨m, hm.symm⟩
      simp [this]
  have hcoef : ∀ n, slashCoeff g ρ (p * n) = C⁻¹ * P * slashCoeff g s n := by
    intro n
    have := slashCoeff_unique g ρ key (p * n)
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp0] at this
    exact this.symm
  refine ⟨ρ, ?_, ?_, fun n => ?_⟩
  · rw [hρ]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    exact ⟨-(M * c * s 0 0) + a * s 1 0, by ring⟩
  · rw [hρ, hρ]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hs10]
    have hh' : (p : ℤ) * h = σ 1 0 * (M * t) + σ 1 1 := hh.symm
    exact ⟨-(p * c * s 0 0 * σ 1 1) + p * c * s 0 1 * σ 1 0 - p * a * σ 1 0 ^ 2 * t, by
      linear_combination (-(p : ℤ) * a * σ 1 0) * hh'⟩
  · rw [hcoef n, ← norm_slashCoeff_mul_T_zpow g σ ((M : ℤ) * t) n, ← hs_def, norm_mul, norm_mul,
      norm_inv]
    have hC' : ‖C‖ ≠ 0 := norm_ne_zero_iff.mpr hC0
    have hP' : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP
    field_simp

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact
