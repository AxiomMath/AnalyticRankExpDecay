module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors

/-!
# Divisors and factorizations

Elementary identities for divisors and factorizations: the divisors of `n` as a filtered interval,
and the vanishing of the factorization outside the prime factors.
-/

@[expose] public section

namespace AnalyticRankExpDecay

section

/-- The factorization of `n` vanishes outside its prime factors. -/
theorem factorization_eq_zero_of_notMem {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

end

section

/-- The divisors of `n` are the elements of `[1, n]` dividing `n`. -/
theorem filter_Icc_dvd_eq_divisors (n : ℕ) :
    (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by omega⟩
  · rintro ⟨h3, h4⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero h4),
      Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3⟩, h3⟩

end

end AnalyticRankExpDecay
