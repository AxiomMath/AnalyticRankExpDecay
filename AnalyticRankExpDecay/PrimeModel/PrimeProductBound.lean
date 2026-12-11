module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import AnalyticRankExpDecay.Analysis.Real.Inequalities

/-!
# Elementary Euler-product bounds

For real `s > 1`, a finite product over primes `∏_{p ∈ T} (1 + p^{-s})` expands into distinct
squarefree terms of the series `∑ n^{-s}`, which is at most `1 + 1/(s-1)` by comparison with
`∫_1^∞ t^{-s} dt` (`tsum_one_div_rpow_le`). Raising to the `k`-th power bounds
`∏_{p ∈ T} (1 + k p^{-s})`.

## Main results

* `prod_one_add_rpow_le_tsum`: `∏_{p ∈ T} (1 + p^{-s}) ≤ ∑ n^{-s}`.
* `prod_one_add_mul_rpow_le`: `∏_{p ∈ T} (1 + k p^{-s}) ≤ (1 + 1/(s-1))^k`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.PrimeModel

/-- A finite product over primes of `1 + p^{-s}` is at most the full series. -/
theorem prod_one_add_rpow_le_tsum {s : ℝ} (hs : 1 < s) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, (1 + 1 / (p : ℝ) ^ s)) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  classical
  have hsum := Real.summable_one_div_nat_rpow.mpr hs
  rw [Finset.prod_one_add]
  have hterm : ∀ U ∈ T.powerset, (∏ p ∈ U, 1 / (p : ℝ) ^ s) = 1 / ((∏ p ∈ U, p : ℕ) : ℝ) ^ s := by
    intro U _
    rw [Nat.cast_prod, ← Real.finsetProd_rpow U (fun p : ℕ => (p : ℝ))
      (fun p _ => Nat.cast_nonneg p) s, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) (T.powerset : Set (Finset ℕ)) := by
    intro U hU V hV hUV
    have hU' : ∀ p ∈ U, p.Prime := fun p hp => hT p (Finset.mem_powerset.mp hU hp)
    have hV' : ∀ p ∈ V, p.Prime := fun p hp => hT p (Finset.mem_powerset.mp hV hp)
    rw [← Nat.primeFactors_prod hU', ← Nat.primeFactors_prod hV']
    exact congrArg Nat.primeFactors hUV
  rw [← Finset.sum_image (f := fun n : ℕ => 1 / (n : ℝ) ^ s) hinj]
  exact hsum.sum_le_tsum _ (fun n _ => by positivity)

/-- `∏_{p ∈ T} (1 + k p^{-s}) ≤ (1 + 1/(s-1))^k` for a finite set `T` of primes. -/
theorem prod_one_add_mul_rpow_le {s : ℝ} (hs : 1 < s) (k : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, (1 + k / (p : ℝ) ^ s)) ≤ (1 + 1 / (s - 1)) ^ k := by
  calc (∏ p ∈ T, (1 + k / (p : ℝ) ^ s))
      ≤ ∏ p ∈ T, (1 + 1 / (p : ℝ) ^ s) ^ k := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p _
        have h := one_add_mul_le_pow (a := 1 / (p : ℝ) ^ s)
          (by have : 0 ≤ 1 / (p : ℝ) ^ s := by positivity
              linarith) k
        calc 1 + (k : ℝ) / (p : ℝ) ^ s = 1 + (k : ℝ) * (1 / (p : ℝ) ^ s) := by ring
          _ ≤ _ := h
    _ = (∏ p ∈ T, (1 + 1 / (p : ℝ) ^ s)) ^ k := Finset.prod_pow _ _ _
    _ ≤ (1 + 1 / (s - 1)) ^ k := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg (fun p _ => by positivity))
        exact (prod_one_add_rpow_le_tsum hs T hT).trans (tsum_one_div_rpow_le hs)


end AnalyticRankExpDecay.PrimeModel
