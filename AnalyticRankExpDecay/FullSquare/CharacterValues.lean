module

public import AnalyticRankExpDecay.PrimeModel.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Quadratic characters take values in `{-1, 0, 1}`

The values `χ_Δ(p)` of the quadratic characters (`quadraticCharacter`), and hence the values of
the fixed class state `fixedClassState f s₀ a` at the bad primes of `f`, lie in `{-1, 0, 1}`.
By `norm_le_one_of_mem_states` such states have norm at most `1`, which is the form in which the
norm bounds for the full square use them.

## Main results

* `quadraticCharacter_mem_neg_one_zero_one`: `χ_Δ(p) ∈ {-1, 0, 1}`.
* `fixedClassState_mem_neg_one_zero_one`: the fixed class state lies in `{-1, 0, 1}` at the bad
  primes.
-/

@[expose] public section

open scoped ContDiff

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### The values `-1`, `0`, `1` -/

private def IsSignOrZero (z : ℂ) : Prop := z = (-1 : ℂ) ∨ z = 0 ∨ z = 1

private lemma IsSignOrZero.mem {z : ℂ} (h : IsSignOrZero z) : z ∈ ({-1, 0, 1} : Set ℂ) := by
  simpa [IsSignOrZero, Set.mem_insert_iff] using h

private lemma IsSignOrZero.mul {a b : ℂ} (ha : IsSignOrZero a) (hb : IsSignOrZero b) : IsSignOrZero
    (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [IsSignOrZero]

private lemma isSignOrZero_neg_one_pow (k : ℕ) : IsSignOrZero ((-1 : ℂ) ^ k) := by
  induction k with
  | zero => norm_num [IsSignOrZero]
  | succ k ih =>
    rw [pow_succ]
    exact IsSignOrZero.mul ih (by norm_num [IsSignOrZero])

private lemma IsSignOrZero.pow {a : ℂ} (ha : IsSignOrZero a) (k : ℕ) : IsSignOrZero (a ^ k) := by
  rcases ha with rfl | rfl | rfl
  · exact isSignOrZero_neg_one_pow k
  · by_cases hk : k = 0
    · subst k; norm_num [IsSignOrZero]
    · norm_num [IsSignOrZero, hk]
  · norm_num [IsSignOrZero]

private lemma isSignOrZero_kroneckerLocal (Delta : ℤ) (p : ℕ) : IsSignOrZero
    (kroneckerLocal Delta p) := by
  unfold kroneckerLocal IsSignOrZero
  split_ifs <;> simp

private lemma isSignOrZero_quadraticCharacter (Delta : ℤ) (p : ℕ) : IsSignOrZero
    (quadraticCharacter Delta (p : ℤ)) := by
  by_cases hp0 : p = 0
  · subst p
    unfold quadraticCharacter IsSignOrZero
    by_cases h : |Delta| = 1
    · simp [h]
    · simp [h]
  · rw [quadraticCharacter]
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
    have hpos : ¬ (p : ℤ) < 0 := by exact_mod_cast (Nat.not_lt_zero p)
    rw [ite_eq_right hpz, ite_eq_right (by intro h; exact hpos h.1), one_mul, Int.natAbs_natCast]
    change (IsSignOrZero
        (∏ a ∈ p.factorization.support, kroneckerLocal Delta a ^ p.factorization a))
    exact Finset.prod_induction (fun a => kroneckerLocal Delta a ^ p.factorization a) IsSignOrZero
      (by intro a b hma hmb; exact IsSignOrZero.mul hma hmb)
      (by unfold IsSignOrZero; simp)
      (by intro a hac; exact IsSignOrZero.pow (isSignOrZero_kroneckerLocal Delta a) _)

lemma quadraticCharacter_mem_neg_one_zero_one (Delta : ℤ) (p : ℕ) :
    quadraticCharacter Delta (p : ℤ) ∈ ({-1, 0, 1} : Set ℂ) := by
  exact IsSignOrZero.mem (isSignOrZero_quadraticCharacter Delta p)

/-- The fixed class state lies in `{-1, 0, 1}` at the bad primes. -/
lemma fixedClassState_mem_neg_one_zero_one (f : HolomorphicNewform) (s₀ a : ℤ)
    {p : ℕ} (hp : p ∈ badPrimes f) :
    fixedClassState f s₀ a p ∈ ({-1, 0, 1} : Set ℂ) := by
  unfold fixedClassState
  rw [ite_eq_left hp]
  exact quadraticCharacter_mem_neg_one_zero_one (s₀ * a) p

end AnalyticRankExpDecay

end
