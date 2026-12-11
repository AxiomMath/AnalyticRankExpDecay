module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
public import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import Mathlib.Tactic.Lemma

/-!
# Quadratic Gauss sums

Elementary facts on the quadratic Gauss sums `τ_k(m) = ∑_{b < m} (b/m) e^{2πibk/m}` at odd moduli
`m ≥ 1`. At frequency zero the sum is a character sum of the Jacobi character modulo `m`, so it
vanishes unless `m` is a square, when it counts the residues coprime to `m`. For general `k`,
`τ_k(m)` is a sum of an `m`-periodic function over `0, …, m-1`, hence invariant under shifts of
the summation variable, it satisfies the reflection `τ_{-k}(m) = (-1/m) τ_k(m)`, and it is trivially
bounded by `m`.

## Main results

* `quadraticGaussTau_zero_eq`: `τ₀(m) = φ(m) · 𝟙_{m = □}` for odd `m`.
* `quadraticGaussTau_eq_sum_shift`: shift invariance of the summation variable.
* `quadraticGaussTau_neg`: `τ_{-k}(m) = (-1/m) τ_k(m)` for odd `m`.
* `norm_quadraticGaussTau_le`: `‖τ_k(m)‖ ≤ m` for odd `m`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- At an odd square modulus `r²`, the symbol is the coprimality indicator. -/
private theorem jacobiSym_square_modulus (b : ℤ) {r : ℕ} (hr : r ≠ 0) :
    jacobiSym b (r * r) = if b.gcd (r : ℤ) = 1 then 1 else 0 := by
  have : NeZero r := ⟨hr⟩
  rw [jacobiSym.mul_right]
  split_ifs with hg
  · rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> simp [h]
  · have : jacobiSym b r = 0 := by
      rw [jacobiSym.eq_zero_iff]
      exact ⟨by exact_mod_cast hr, hg⟩
    simp [this]

/-- The zero-frequency Gauss sum as a sum of Jacobi symbols over `ZMod m`. -/
private theorem quadraticGaussTau_zero_eq_sum_zmod {m : ℕ} [NeZero m] (hm : Odd m) :
    quadraticGaussTau 0 m = ∑ x : ZMod m, oddJacobiCharacter m hm x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hm.pos; omega⟩
  simp only [quadraticGaussTau, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro x _
  rw [quadraticCharacter_natCast_eq_jacobiSym _ hm]
  rfl

/-- `τ₀(m) = φ(m) · 𝟙_{m = □}` for odd `m`. -/
theorem quadraticGaussTau_zero_eq {m : ℕ} (hm : Odd m) :
    quadraticGaussTau 0 m = if IsSquare m then (Nat.totient m : ℂ) else 0 := by
  split_ifs with hs
  · obtain ⟨r, rfl⟩ := hs
    have hr : r ≠ 0 := by rintro rfl; exact absurd hm (by decide)
    simp only [quadraticGaussTau, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    simp_rw [quadraticCharacter_natCast_eq_jacobiSym _ hm]
    simp_rw [jacobiSym_square_modulus _ hr]
    rw [Nat.totient, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    have : ((b : ℤ).gcd (r : ℤ) = 1) ↔ Nat.Coprime (r * r) b := by
      rw [Int.gcd_natCast_natCast, Nat.coprime_comm, Nat.coprime_mul_iff_right, and_self,
        Nat.coprime_iff_gcd_eq_one]
    by_cases h : Nat.Coprime (r * r) b
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]; simp
    · rw [ite_eq_right (mt this.mp h), ite_eq_right h]; simp
  · have : NeZero m := ⟨hm.pos.ne'⟩
    rw [quadraticGaussTau_zero_eq_sum_zmod hm]
    exact MulChar.sum_eq_zero_of_ne_one (oddJacobiCharacter_ne_one_of_not_square hm hs)

/-- The summand `n ↦ (n/m) e^{2π i n k/m}` of `τ_k(m)`, as a function of an integer `n`. -/
noncomputable def gaussTauTerm (k : ℤ) (m : ℕ) (n : ℤ) : ℂ :=
  quadraticCharacter n (m : ℤ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (k : ℂ) / (m : ℂ))

theorem quadraticGaussTau_eq_sum_gaussTauTerm (k : ℤ) (m : ℕ) :
    quadraticGaussTau k m = ∑ b ∈ Finset.range m, gaussTauTerm k m (b : ℤ) := by
  unfold quadraticGaussTau gaussTauTerm
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rfl

theorem gaussTauTerm_periodic (k : ℤ) {m : ℕ} (hm : Odd m) :
    Function.Periodic (gaussTauTerm k m) (m : ℤ) := by
  intro n
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  unfold gaussTauTerm
  rw [quadraticCharacter_natCast_modEq hm (show n + (m : ℤ) ≡ n [ZMOD m] by
    simp [Int.ModEq])]
  congr 1
  have : 2 * (Real.pi : ℂ) * Complex.I * (((n + (m : ℤ) : ℤ)) : ℂ) * (k : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (k : ℂ) / (m : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shift invariance of the Gauss sum: `∑_{b<m} (b+s / m) e((b+s)k/m) = τ_k(m)`. -/
theorem quadraticGaussTau_eq_sum_shift (k : ℤ) {m : ℕ} (hm : Odd m) (s : ℤ) :
    ∑ b ∈ Finset.range m, gaussTauTerm k m ((b : ℤ) + s) = quadraticGaussTau k m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  rw [quadraticGaussTau_eq_sum_gaussTauTerm]
  have := sum_range_periodic_affine (gaussTauTerm k m) (gaussTauTerm_periodic k hm) 1 s
    (by simp)
  simpa only [one_mul] using this

/-- Reflection: `τ_{-k}(m) = (-1/m) τ_k(m)` for odd `m`. -/
theorem quadraticGaussTau_neg (k : ℤ) {m : ℕ} (hm : Odd m) :
    quadraticGaussTau (-k) m = quadraticCharacter (-1) (m : ℤ) * quadraticGaussTau k m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hu : IsUnit ((-1 : ℤ) : ZMod m) := by simp
  rw [quadraticGaussTau_eq_sum_gaussTauTerm, quadraticGaussTau_eq_sum_gaussTauTerm,
    ← sum_range_periodic_affine (gaussTauTerm (-k) m) (gaussTauTerm_periodic (-k) hm) (-1) 0 hu,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold gaussTauTerm
  rw [add_zero, quadraticCharacter_natCast_mul_left (-1) (b : ℤ) hm, mul_assoc]
  congr 2
  push_cast
  congr 1
  ring

/-- The trivial bound `‖τ_k(m)‖ ≤ m` for odd `m`. -/
theorem norm_quadraticGaussTau_le (k : ℤ) {m : ℕ} :
    ‖quadraticGaussTau k m‖ ≤ m := by
  rw [quadraticGaussTau_eq_sum_gaussTauTerm]
  calc ‖∑ b ∈ Finset.range m, gaussTauTerm k m (b : ℤ)‖
      ≤ ∑ b ∈ Finset.range m, ‖gaussTauTerm k m (b : ℤ)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Finset.range m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun b _ => ?_
      unfold gaussTauTerm
      rw [norm_mul]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((b : ℤ) : ℂ) * (k : ℂ) / (m : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.div_re]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
      exact norm_quadraticCharacter_le_one _ _
    _ = m := by simp

section

open Filter Topology

lemma quadraticGauss_one (k : ℤ) : quadraticGauss k 1 = 1 := by
  simp [quadraticGauss, gaussNormalizer, quadraticGaussTau, quadraticCharacter]
  ring

end

end AnalyticRankExpDecay
