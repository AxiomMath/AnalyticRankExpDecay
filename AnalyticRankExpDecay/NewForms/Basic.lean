module

public import AnalyticRankExpDecay.Twists.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Elementary facts about newforms

The level of a newform is positive, its first normalized Hecke eigenvalue is `λ_g(1) = 1`, and
the bad primes `S_g = {p ∣ 2 q_g}` are primes containing `2`.

## Main results

* `HolomorphicNewform.level_ne_zero`: `q_g ≠ 0`.
* `normalizedHeckeCoeff_one`, `ofReal_normalizedHeckeCoeff_one`: `λ_g(1) = 1`.
* `HolomorphicNewform.prime_of_mem_badPrimes`, `HolomorphicNewform.two_mem_badPrimes`,
  `HolomorphicNewform.not_dvd_level_of_not_mem_badPrimes`,
  `HolomorphicNewform.three_le_of_not_mem_badPrimes`: the bad primes.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- `λ_g(1) = 1`. -/
theorem normalizedHeckeCoeff_one (g : HolomorphicNewform) : normalizedHeckeCoeff g 1 = 1 := by
  simp [normalizedHeckeCoeff, g.normalized]

/-- `λ_g(1) = 1`, as a complex number. -/
theorem ofReal_normalizedHeckeCoeff_one (g : HolomorphicNewform) :
    ((normalizedHeckeCoeff g 1 : ℝ) : ℂ) = 1 := by
  rw [normalizedHeckeCoeff_one, Complex.ofReal_one]

namespace HolomorphicNewform

variable (f : HolomorphicNewform)

theorem level_ne_zero : level f ≠ 0 := by
  have := f.one_le_q
  unfold level
  omega

theorem prime_of_mem_badPrimes {p : ℕ} (h : p ∈ badPrimes f) : p.Prime :=
  (Nat.mem_primeFactors.mp h).1

theorem two_mem_badPrimes : 2 ∈ badPrimes f := by
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, dvd_mul_right 2 _, by have := f.level_ne_zero; omega⟩

theorem not_dvd_level_of_not_mem_badPrimes {p : ℕ} (hp : p.Prime) (hpS : p ∉ badPrimes f) :
    ¬ p ∣ level f := by
  intro h
  apply hpS
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  exact ⟨hp, dvd_mul_of_dvd_right h 2, by have := f.level_ne_zero; omega⟩

theorem three_le_of_not_mem_badPrimes {p : ℕ} (hp : p.Prime) (hpS : p ∉ badPrimes f) :
    3 ≤ p := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := fun h => hpS (h ▸ f.two_mem_badPrimes)
  omega

end HolomorphicNewform

lemma satakeAlpha_add_satakeBeta (g : HolomorphicNewform) (p : ℕ) :
    satakeAlpha g p + satakeBeta g p = ((normalizedHeckeCoeff g p : ℝ) : ℂ) := by
  unfold satakeAlpha satakeBeta
  ring

lemma two_dvd_badProduct (g : HolomorphicNewform) : 2 ∣ badProduct g :=
  Finset.dvd_prod_of_mem _ (g.two_mem_badPrimes)

/-- The weight of a newform is positive. -/
theorem HolomorphicNewform.k_pos (h : HolomorphicNewform) : 0 < (h.k : ℤ) := by
  have := h.two_le_k; omega

theorem normalizedHeckeCoeff_zero (h : HolomorphicNewform) : normalizedHeckeCoeff h 0 = 0 := by
  simp [normalizedHeckeCoeff]

end AnalyticRankExpDecay
