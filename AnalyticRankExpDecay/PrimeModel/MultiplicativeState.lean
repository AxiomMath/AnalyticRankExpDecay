module

public import AnalyticRankExpDecay.PrimeModel.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Multiplicative states

The completely multiplicative function `n ↦ ξ(n) = ∏_{p^a ∥ n} ξ(p)^a` attached to a prime state
`ξ`: its values at `1` and at prime powers, multiplicativity, the product formula over the prime
factors, and its dependence on the prime factors only.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- `ξ(1) = 1`. -/
theorem multiplicativeState_one (ξ : ℕ → ℂ) : multiplicativeState ξ 1 = 1 := by
  simp [multiplicativeState]

/-- `ξ(p^k) = ξ(p)^k` for a prime `p`. -/
theorem multiplicativeState_prime_pow (ξ : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    multiplicativeState ξ (p ^ k) = ξ p ^ k := by
  rw [multiplicativeState, hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

/-- The multiplicative state is completely multiplicative on positive arguments. -/
theorem multiplicativeState_mul (ξ : ℕ → ℂ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    multiplicativeState ξ (m * n) = multiplicativeState ξ m * multiplicativeState ξ n := by
  change (m * n).factorization.prod (fun p e => ξ p ^ e) =
    m.factorization.prod (fun p e => ξ p ^ e) * n.factorization.prod (fun p e => ξ p ^ e)
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ e1 e2 => by rw [pow_add])

/-- `multiplicativeState ξ n` is the product over the distinct prime divisors of `n`. -/
lemma multiplicativeState_eq_prod (ξ : ℕ → ℂ) (n : ℕ) :
    multiplicativeState ξ n = ∏ p ∈ n.primeFactors, ξ p ^ n.factorization p := by
  unfold multiplicativeState
  rw [Finsupp.prod, Nat.support_factorization]

/-- `ξ(n)` depends only on the coordinates at the prime factors of `n`. -/
theorem multiplicativeState_congr_primeFactors {ξ ξ' : ℕ → ℂ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, ξ p = ξ' p) :
    multiplicativeState ξ n = multiplicativeState ξ' n := by
  unfold multiplicativeState
  refine Finsupp.prod_congr fun p hp => ?_
  rw [h p (by simpa [Nat.support_factorization] using hp)]

end AnalyticRankExpDecay
