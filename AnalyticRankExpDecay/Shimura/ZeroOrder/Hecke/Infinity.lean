module

public import AnalyticRankExpDecay.Basic

import TauCeti.NumberTheory.ModularForms.Cusps.Basic

import AnalyticRankExpDecay.NewForms.Gamma1
import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount
import AnalyticRankExpDecay.Twists.AtkinLi.NewformCoefficients

/-!
# The Hecke relation at a good prime, as an identity of functions

For a prime `ℓ ∤ q`, put `α_∞ = diag(ℓ, 1)` and `α_j = [[1, q j], [0, ℓ]]` for `j < ℓ`. Then

`a(ℓ) g = g ∣[k] α_∞ + ∑_{j < ℓ} g ∣[k] α_j`,

i.e. `a(ℓ) g(τ) = ℓ^{k-1} g(ℓτ) + ℓ⁻¹ ∑_j g((τ + q j)/ℓ)`. Both sides are compared through their
`q`-expansions at `∞`, using `∑_{j < ℓ} e(n q j/ℓ) = ℓ [ℓ ∣ n]` and the Hecke recursion
`a(ℓ m) = a(ℓ) a(m) - ℓ^{k-1} a(m/ℓ)`.

## Main definitions

* `aCoef`: the `q`-expansion coefficients of `g` at `∞`.
* `αInf`, `αFin`: the matrices `diag(ℓ, 1)` and `[[1, q j], [0, ℓ]]`.

## Main results

* `hecke_slash`: `a(ℓ) g = g ∣[k] α_∞ + ∑_{j < ℓ} g ∣[k] α_j` for a prime `ℓ ∤ q`.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke

/-- The `q`-expansion coefficients of `g` at `∞`. -/
def aCoef (g : HolomorphicNewform) (n : ℕ) : ℂ := (qExpansion 1 ⇑g.f).coeff n

/-- `diag(ℓ, 1)`. -/
def αInf (ℓ : ℕ) (hℓ : 0 < ℓ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(ℓ : ℝ), 0; 0, 1]
    (by simp only [det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]; omega)

/-- `[[1, q j], [0, ℓ]]`. -/
def αFin (q ℓ : ℕ) (hℓ : 0 < ℓ) (j : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, ((q * j : ℕ) : ℝ); 0, (ℓ : ℝ)]
    (by
      simp only [Nat.cast_mul, det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
      omega)

theorem det_αInf {ℓ : ℕ} (hℓ : 0 < ℓ) : (αInf ℓ hℓ).det.val = ℓ := by
  simp [αInf, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]

theorem det_αFin (q : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) : (αFin q ℓ hℓ j).det.val = ℓ := by
  simp [αFin, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]

theorem coe_αInf_smul {ℓ : ℕ} (hℓ : 0 < ℓ) (τ : ℍ) : ((αInf ℓ hℓ • τ : ℍ) : ℂ) = ℓ * τ := by
  have hd : 0 < (αInf ℓ hℓ).det.val := by rw [det_αInf]; exact_mod_cast hℓ
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, αInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem coe_αFin_smul (q : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) (τ : ℍ) :
    ((αFin q ℓ hℓ j • τ : ℍ) : ℂ) = (τ + (q * j : ℕ)) / ℓ := by
  have hd : 0 < (αFin q ℓ hℓ j).det.val := by rw [det_αFin]; exact_mod_cast hℓ
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, αFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem slash_αInf_apply (F : ℍ → ℂ) (k : ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (τ : ℍ) :
    (F ∣[k] αInf ℓ hℓ) τ = (ℓ : ℂ) ^ (k - 1) * F (αInf ℓ hℓ • τ) := by
  have hd : 0 < (αInf ℓ hℓ).det.val := by rw [det_αInf]; exact_mod_cast hℓ
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos hd]
  have hden : denom (αInf ℓ hℓ) τ = 1 := by
    simp [denom, αInf, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hden, det_αInf, abs_of_pos (by exact_mod_cast hℓ)]
  simp [mul_comm]

theorem slash_αFin_apply (F : ℍ → ℂ) (k : ℤ) (q : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) (τ : ℍ) :
    (F ∣[k] αFin q ℓ hℓ j) τ = (ℓ : ℂ)⁻¹ * F (αFin q ℓ hℓ j • τ) := by
  have hd : 0 < (αFin q ℓ hℓ j).det.val := by rw [det_αFin]; exact_mod_cast hℓ
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos hd]
  have hden : denom (αFin q ℓ hℓ j) τ = ℓ := by
    simp [denom, αFin, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  rw [hden, det_αFin, abs_of_pos (by exact_mod_cast hℓ)]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  simp only [ContinuousAlgEquiv.refl_apply]
  push_cast
  rw [_root_.zpow_neg, zpow_sub₀ hℓ0, zpow_one]
  field_simp

/-- The `q`-expansion of `g` at `∞`. -/
theorem hasSum_aCoef (g : HolomorphicNewform) (τ : ℍ) :
    HasSum (fun n => aCoef g n * Function.Periodic.qParam 1 τ ^ n) (g.f τ) :=
  ModularForm.hasSum_qExpansion (f := g.f) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map g.q) τ

theorem qParam_one_eq (z : ℂ) :
    Function.Periodic.qParam 1 z = cexp (2 * Real.pi * Complex.I * z) := by
  simp [Function.Periodic.qParam]

theorem qParam_αInf (ℓ : ℕ) (hℓ : 0 < ℓ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((αInf ℓ hℓ • τ : ℍ) : ℂ) = Function.Periodic.qParam 1 τ ^ ℓ := by
  rw [coe_αInf_smul, qParam_one_eq, qParam_one_eq, ← Complex.exp_nat_mul]
  congr 1; ring

/-- `∑_{j < ℓ} e(α_j τ)^n = ℓ [ℓ ∣ n] e(τ)^{n/ℓ}`, the character sum behind the Hecke relation. -/
theorem sum_qParam_αFin (q : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ q) (τ : ℍ) (n : ℕ) :
    ∑ j ∈ Finset.range ℓ, Function.Periodic.qParam 1 ((αFin q ℓ hℓ.pos j • τ : ℍ) : ℂ) ^ n =
      if ℓ ∣ n then (ℓ : ℂ) * Function.Periodic.qParam 1 τ ^ (n / ℓ) else 0 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hterm : ∀ j ∈ Finset.range ℓ,
      Function.Periodic.qParam 1 ((αFin q ℓ hℓ.pos j • τ : ℍ) : ℂ) ^ n =
        cexp (2 * Real.pi * Complex.I * n * τ / ℓ) *
          cexp (2 * Real.pi * Complex.I * j * ((n * q : ℕ) : ℤ) / ℓ) := by
    intro j _
    rw [coe_αFin_smul, qParam_one_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    CuspDirichlet.sum_exp_orthogonality hℓ.pos]
  have hdvd : ((ℓ : ℤ) ∣ ((n * q : ℕ) : ℤ)) ↔ ℓ ∣ n := by
    rw [Int.natCast_dvd_natCast]
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · exact h
      · exact absurd h hℓq
    · intro h; exact h.mul_right q
  by_cases h : ℓ ∣ n
  · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hℓ.pos, qParam_one_eq, ← Complex.exp_nat_mul]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right (fun h' => h (hdvd.mp h')), ite_eq_right h, mul_zero]

/-- **The Hecke relation at a good prime**: `a(ℓ) g = g ∣[k] α_∞ + ∑_{j < ℓ} g ∣[k] α_j` for a prime
`ℓ ∤ q`. -/
theorem hecke_slash (g : HolomorphicNewform) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ g.q) :
    aCoef g ℓ • ⇑g.f = ⇑g.f ∣[(g.k : ℤ)] αInf ℓ hℓ.pos +
      ∑ j ∈ Finset.range ℓ, ⇑g.f ∣[(g.k : ℤ)] αFin g.q ℓ hℓ.pos j := by
  funext τ
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
  rw [slash_αInf_apply]
  simp only [slash_αFin_apply]
  set Q := Function.Periodic.qParam 1 (τ : ℂ) with hQ
  set a := aCoef g
  have hinj : Function.Injective (fun m : ℕ => ℓ * m) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left hℓ.pos h
  -- the `α_∞` term
  have HInf : HasSum (fun m => (if ℓ ∣ m then a (m / ℓ) else 0) * Q ^ m)
      (g.f (αInf ℓ hℓ.pos • τ)) := by
    have h := hasSum_aCoef g (αInf ℓ hℓ.pos • τ)
    rw [qParam_αInf] at h
    rw [← hinj.hasSum_iff]
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hℓ.pos]
      rw [← pow_mul, mul_comm ℓ m]
    · intro x hx
      have : ¬ ℓ ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
      simp [this]
  -- the `α_j` terms
  have HFin : HasSum (fun m => (ℓ : ℂ) * a (ℓ * m) * Q ^ m)
      (∑ j ∈ Finset.range ℓ, g.f (αFin g.q ℓ hℓ.pos j • τ)) := by
    have h := hasSum_sum (s := Finset.range ℓ) (fun j _ => hasSum_aCoef g (αFin g.q ℓ hℓ.pos j • τ))
    simp only [← Finset.mul_sum, sum_qParam_αFin g.q hℓ hℓq τ] at h
    rw [← hinj.hasSum_iff] at h
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hℓ.pos]
      ring
    · intro x hx
      have : ¬ ℓ ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
      simp [this]
  have H := (HInf.mul_left ((ℓ : ℂ) ^ ((g.k : ℤ) - 1))).add (HFin.mul_left (ℓ : ℂ)⁻¹)
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have H' : HasSum (fun m => a ℓ * (a m * Q ^ m))
      ((ℓ : ℂ) ^ ((g.k : ℤ) - 1) * g.f (αInf ℓ hℓ.pos • τ) +
        (ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range ℓ, g.f (αFin g.q ℓ hℓ.pos j • τ)) := by
    convert H using 1
    funext m
    have hrel := coeff_prime_mul_of_not_dvd_level g hℓ hℓq m
    have hk : ((ℓ : ℂ) ^ ((g.k : ℤ) - 1)) = (ℓ : ℂ) ^ (g.k - 1) := by
      rw [← zpow_natCast]; congr 1
      have := g.two_le_k; push_cast [Nat.cast_sub (show 1 ≤ g.k by omega)]; ring
    rw [hk]
    simp only [a, aCoef] at hrel ⊢
    unfold seqV at hrel
    field_simp
    split_ifs at hrel ⊢ <;> linear_combination (-1 : ℂ) * Q ^ m * hrel
  rw [Finset.mul_sum] at H'
  exact (H'.unique ((hasSum_aCoef g τ).mul_left (a ℓ))).symm

end AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke
