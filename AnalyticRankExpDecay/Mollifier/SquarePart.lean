module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.NewForms.Basic
import Mathlib.Tactic.Lemma

/-!
# Radicals, square parts and frequency discriminants

Elementary arithmetic of the index sets of the mollified mean square: the prime `2` divides the
bad product `P_g`, so integers coprime to `P_g` are odd; the radical `rad b = ∏_{p ∣ b} p` and the
outside radical `a₀(v, b) = ∏_{p ∣ v, p ∤ b} p` are positive and squarefree; and the square root
`r = ∏ p^{⌊v_p(m)/2⌋}` of the square part of `m ≠ 0` satisfies `r² ∣ m` with `m / r²` squarefree,
so that `Δ(m / r²)` is a fundamental discriminant.

## Main results

* `odd_of_coprime_badProduct`: an integer coprime to `P_g` is odd.
* `squarefree_natRadical`, `squarefree_outsideSquarepartRadical`: both radicals are squarefree.
* `factorization_squareRootOfSquarePart`: `v_p(r) = ⌊v_p(m)/2⌋`.
* `sq_squareRootOfSquarePart_dvd`, `squarefree_div_sq_squareRootOfSquarePart`: `r² ∣ m` and
  `m / r²` is squarefree for `m ≠ 0`.
* `isFundamental_frequencyDiscriminant`: `Δ(k)` is fundamental for squarefree `k`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The bad product -/

/-- Integers coprime to `P_g` are odd. -/
lemma odd_of_coprime_badProduct {g : HolomorphicNewform} {n : ℕ}
    (h : Nat.Coprime n (badProduct g)) : Odd n := by
  have hc : Nat.Coprime n 2 := Nat.Coprime.coprime_dvd_right (two_dvd_badProduct g) h
  rcases Nat.even_or_odd n with he | ho
  · have := Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp he) hc
    norm_num at this
  · exact ho

/-! ### Radicals -/

lemma natRadical_dvd (b : ℕ) : natRadical b ∣ b := Nat.prod_primeFactors_dvd b

lemma squarefree_natRadical (b : ℕ) : Squarefree (natRadical b) :=
  Nat.squarefree_prod_primeFactors b

lemma natRadical_pos (b : ℕ) : 0 < natRadical b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma prime_dvd_of_dvd_natRadical {b p : ℕ} (hp : p.Prime) (h : p ∣ natRadical b) :
    p ∣ b :=
  (hp.dvd_of_dvd_pow (n := 1) (by simpa using h.trans (natRadical_dvd b)))

lemma outsideSquarepartRadical_pos (v b : ℕ) : 0 < outsideSquarepartRadical v b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- `a₀(v, b)` divides `v`. -/
lemma outsideSquarepartRadical_dvd (v b : ℕ) : outsideSquarepartRadical v b ∣ v := by
  unfold outsideSquarepartRadical
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd v)

/-- If `v ∣ M b²`, then `a₀(v, b) ∣ M`. -/
lemma outsideSquarepartRadical_dvd_of_dvd_mul_sq {v b M : ℕ} (h : v ∣ M * b ^ 2) :
    outsideSquarepartRadical v b ∣ M := by
  unfold outsideSquarepartRadical
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp1
    rcases hpp.prime.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp1).trans h) with h' | h'
    · exact h'
    · exact absurd (hpp.prime.dvd_of_dvd_pow h') hp2

/-- A prime dividing `a₀(v, b)` divides `v` and not `b`. -/
lemma prime_dvd_of_dvd_outsideSquarepartRadical {v b p : ℕ} (hp : p.Prime)
    (h : p ∣ outsideSquarepartRadical v b) : p ∣ v ∧ ¬ p ∣ b := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  obtain ⟨hqv, hqb⟩ := Finset.mem_filter.mp hq
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqv)).mp hpq
  exact ⟨Nat.dvd_of_mem_primeFactors hqv, hqb⟩

lemma squarefree_outsideSquarepartRadical (v b : ℕ) :
    Squarefree (outsideSquarepartRadical v b) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).squarefree

lemma coprime_outsideSquarepartRadical (v b : ℕ) :
    Nat.Coprime (outsideSquarepartRadical v b) b :=
  Nat.coprime_of_dvd fun _ hp h1 h2 => (prime_dvd_of_dvd_outsideSquarepartRadical hp h1).2 h2

/-- Every prime of `a₀ d b²` with `d ∣ rad b` divides `v b`. -/
lemma prime_dvd_mul_of_dvd_outsideSquarepartRadical {v b d p : ℕ} (hp : p.Prime)
    (hd : d ∣ natRadical b) (h : p ∣ outsideSquarepartRadical v b * d * b ^ 2) :
    p ∣ v * b := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact dvd_mul_of_dvd_left (prime_dvd_of_dvd_outsideSquarepartRadical hp h).1 b
    · exact dvd_mul_of_dvd_right (prime_dvd_of_dvd_natRadical hp (h.trans hd)) v
  · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) v

/-! ### The square root of the square part -/

lemma squareRootOfSquarePart_ne_zero (m : ℤ) : squareRootOfSquarePart m ≠ 0 := by
  unfold squareRootOfSquarePart
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)).ne_zero

lemma squareRootOfSquarePart_pos (m : ℤ) : 0 < squareRootOfSquarePart m :=
  Nat.pos_of_ne_zero (squareRootOfSquarePart_ne_zero m)

/-- `v_p(r) = ⌊v_p(m) / 2⌋`. -/
lemma factorization_squareRootOfSquarePart (m : ℤ) (p : ℕ) :
    (squareRootOfSquarePart m).factorization p = m.natAbs.factorization p / 2 := by
  unfold squareRootOfSquarePart
  rw [Finsupp.prod, Nat.factorization_prod (fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)).ne_zero),
    Finsupp.finsetSum_apply]
  have hs : ∀ q ∈ m.natAbs.factorization.support,
      (q ^ (m.natAbs.factorization q / 2)).factorization p =
        if q = p then m.natAbs.factorization q / 2 else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)
    rw [Nat.factorization_pow, Finsupp.smul_apply, hqp.factorization, Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, Nat.zero_div]

lemma sq_squareRootOfSquarePart_dvd_natAbs (m : ℤ) :
    squareRootOfSquarePart m ^ 2 ∣ m.natAbs := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (squareRootOfSquarePart_ne_zero m))
    (Int.natAbs_ne_zero.mpr hm)]
  refine Finsupp.le_def.mpr fun p => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_squareRootOfSquarePart]
  omega

lemma sq_squareRootOfSquarePart_dvd (m : ℤ) : (squareRootOfSquarePart m : ℤ) ^ 2 ∣ m := by
  exact_mod_cast Int.natCast_dvd.mpr (sq_squareRootOfSquarePart_dvd_natAbs m)

/-- `m = (m / r²) r²`. -/
lemma div_sq_squareRootOfSquarePart_mul (m : ℤ) :
    m / (squareRootOfSquarePart m : ℤ) ^ 2 * (squareRootOfSquarePart m : ℤ) ^ 2 = m :=
  Int.ediv_mul_cancel (sq_squareRootOfSquarePart_dvd m)

lemma div_sq_squareRootOfSquarePart_ne_zero {m : ℤ} (hm : m ≠ 0) :
    m / (squareRootOfSquarePart m : ℤ) ^ 2 ≠ 0 := by
  intro h
  have := div_sq_squareRootOfSquarePart_mul m
  rw [h, zero_mul] at this
  exact hm this.symm

/-- The squarefree part `m / r²` of `m ≠ 0` is squarefree. -/
lemma squarefree_div_sq_squareRootOfSquarePart {m : ℤ} (hm : m ≠ 0) :
    Squarefree (m / (squareRootOfSquarePart m : ℤ) ^ 2) := by
  set r := squareRootOfSquarePart m
  set k := m / (r : ℤ) ^ 2
  have hkr : m = k * (r : ℤ) ^ 2 := (div_sq_squareRootOfSquarePart_mul m).symm
  have hk0 : k ≠ 0 := div_sq_squareRootOfSquarePart_ne_zero hm
  rw [← Int.squarefree_natAbs]
  have hn : m.natAbs = k.natAbs * r ^ 2 := by
    rw [hkr, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [Nat.squarefree_iff_factorization_le_one (Int.natAbs_ne_zero.mpr hk0)]
  intro p
  have h : m.natAbs.factorization p = (k.natAbs * r ^ 2).factorization p := by rw [hn]
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hk0)
      (pow_ne_zero 2 (squareRootOfSquarePart_ne_zero m)),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_squareRootOfSquarePart] at h
  omega

/-- A prime whose square divides `m ≠ 0` divides `r`. -/
lemma dvd_squareRootOfSquarePart {m : ℤ} (hm : m ≠ 0) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ^ 2 ∣ m) : p ∣ squareRootOfSquarePart m := by
  have hn0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have h' : p ^ 2 ∣ m.natAbs := Int.natCast_dvd.mp (by exact_mod_cast h)
  have he := (hp.pow_dvd_iff_le_factorization hn0).mp h'
  rw [hp.dvd_iff_one_le_factorization (squareRootOfSquarePart_ne_zero m),
    factorization_squareRootOfSquarePart]
  omega

/-! ### Frequency discriminants -/

lemma frequencyDiscriminant_injective : Function.Injective frequencyDiscriminant := by
  intro h h' e
  unfold frequencyDiscriminant at e
  split_ifs at e <;> omega

/-- `Δ(k)` is a fundamental discriminant for squarefree `k`. -/
lemma isFundamental_frequencyDiscriminant {k : ℤ} (hk : Squarefree k) :
    IsFundamental (frequencyDiscriminant k) := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have h4 : k % 4 ≠ 0 := by
    intro he
    have hd : (2 : ℤ) * 2 ∣ k := by simpa using Int.dvd_of_emod_eq_zero he
    have hu := hk 2 hd
    norm_num [Int.isUnit_iff] at hu
  unfold frequencyDiscriminant
  split_ifs with h1
  · exact Or.inl ⟨hk0, hk, h1⟩
  · exact Or.inr ⟨k, hk0, hk, by omega, rfl⟩

lemma abs_frequencyDiscriminant_le (k : ℤ) :
    |(frequencyDiscriminant k : ℝ)| ≤ 4 * |(k : ℝ)| := by
  unfold frequencyDiscriminant
  split_ifs
  · nlinarith [abs_nonneg (k : ℝ)]
  · push_cast
    rw [abs_mul]
    norm_num

end AnalyticRankExpDecay

end
