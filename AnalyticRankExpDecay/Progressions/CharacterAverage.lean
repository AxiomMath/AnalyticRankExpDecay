module

public import AnalyticRankExpDecay.Mollifier.Defs
import Mathlib.Tactic.Lemma
import AnalyticRankExpDecay.Progressions.SquareGoodPart
import AnalyticRankExpDecay.Progressions.SquarefreeAverages

/-!
# The squarefree character average in a fixed progression

For `Q ≥ 1` with `8 ∣ Q`, a weight `Φ ∈ C_c^∞((0, ∞))` and `(a, Q) = 1`, `s a ≡ 1 (mod 4)`,
`∑_{r ≡ a (Q)} μ²(r) χ_{sr}(n) Φ(r/D) = d_Q D (∫ Φ) 𝔼_{sf} ξ(n) + O(D^{1/2} n^{1/4} √(log 2n))`,
where the expectation is over the squarefree prime model (`ν_p = 1/(p+1)`) with the states at the
primes of `Q` prescribed by `η_{Q,s,a}`.

The proof dissects `n = n_Q n₁ n₂²` (`squarefreeSplitQ`, `squarefreeSplit1`, `squarefreeSplit2`):
`n_Q` is the part of `n` at the primes of `Q`, and `n₁` is squarefree and coprime to `Q`. If
`n₁ > 1`, the expectation vanishes (an odd moment) and the sum is small by
`exists_norm_tsum_quadraticCharacter_le`; if `n₁ = 1`, the expectation is
`η(n_Q) ∏_{p ∣ n₂} p/(p+1)` and `principal_progression_average` gives the asymptotic.

## Main results

* `squarefree_character_average`: the asymptotic above, with a constant depending on `Q` and `Φ`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped BigOperators

/-! ### Squarefree-model expectation of a multiplicative state -/

/-- In the squarefree model (`ν_p = 1/(p+1)`) the even moment is `𝔼[ξ_p^(2k)] = p/(p+1)`. -/
private lemma squarefreeMoment_even (p : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i : Fin 3, ((((i : Fin 3) : ℕ) : ℂ) - 1) ^ (2 * k) *
        ((primeStateLaw (fun p : ℕ => 1 / ((p : ℝ) + 1)) p i : ℝ) : ℂ)) =
      (p : ℂ) / ((p : ℂ) + 1) := by
  have hneg : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hzero : (0 : ℂ) ^ (2 * k) = 0 := zero_pow (by omega)
  simp [Fin.sum_univ_three, primeStateLaw, hneg, hzero]
  field_simp
  ring

/-- In the squarefree model the odd moment vanishes: `𝔼[ξ_p^(2e+1)] = 0`. -/
private lemma squarefreeMoment_odd (p : ℕ) (e : ℕ) :
    (∑ i : Fin 3, ((((i : Fin 3) : ℕ) : ℂ) - 1) ^ (2 * e + 1) *
        ((primeStateLaw (fun p : ℕ => 1 / ((p : ℝ) + 1)) p i : ℝ) : ℂ)) = 0 := by
  have hneg : (-1 : ℂ) ^ (2 * e + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  have hzero : (0 : ℂ) ^ (2 * e + 1) = 0 := zero_pow (by omega)
  simp [Fin.sum_univ_three, primeStateLaw, hneg, hzero]
  ring

/-! ### The dissection `n = nQ · n₁ · n₂²` -/

open scoped Classical in
/-- `nQ`: the part of `n` supported on the primes of `Q`, with full exponents. -/
private noncomputable def squarefreeSplitQ (Q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ Q), p ^ (n.factorization p)

open scoped Classical in
/-- `n₁`: the squarefree part of `n` supported on primes not dividing `Q` with odd exponent. -/
private noncomputable def squarefreeSplit1 (Q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q ∧ Odd (n.factorization p)), p

open scoped Classical in
/-- `n₂`: the part of `n` made of the half-exponents at the primes not dividing `Q`. -/
private noncomputable def squarefreeSplit2 (Q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q), p ^ (n.factorization p / 2)

private lemma squarefreeSplitQ_pos (Q n : ℕ) : 0 < squarefreeSplitQ Q n := by
  unfold squarefreeSplitQ
  apply Finset.prod_pos
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp1, _⟩
  exact pow_pos (Nat.Prime.pos ((Nat.mem_primeFactors.mp hp1).1)) _

private lemma squarefreeSplit1_pos (Q n : ℕ) : 0 < squarefreeSplit1 Q n := by
  unfold squarefreeSplit1
  apply Finset.prod_pos
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp1, _⟩
  exact Nat.Prime.pos ((Nat.mem_primeFactors.mp hp1).1)

private lemma squarefreeSplit2_pos (Q n : ℕ) : 0 < squarefreeSplit2 Q n := by
  unfold squarefreeSplit2
  apply Finset.prod_pos
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp1, _⟩
  exact pow_pos (Nat.Prime.pos ((Nat.mem_primeFactors.mp hp1).1)) _

/-- The `p`-adic valuation of a prime `q` is `1` at `q` and `0` elsewhere. -/
private lemma prime_factorization_apply {q p : ℕ} (hq : q.Prime) :
    q.factorization p = if p = q then 1 else 0 := by
  rw [hq.factorization, Finsupp.single_apply]
  simp only [eq_comm]

/-- The `p`-adic valuation of `∏ q ∈ G, q ^ (e q)` is `e p` when `p ∈ G`, and `0` otherwise. -/
private lemma factorization_prod_filter (G : Finset ℕ) (e : ℕ → ℕ)
    (hpr : ∀ q ∈ G, q.Prime) (p : ℕ) :
    (∏ q ∈ G, q ^ e q).factorization p = if p ∈ G then e p else 0 := by
  classical
  have hS : ∀ q ∈ G, q ^ e q ≠ 0 := fun q hq => pow_ne_zero _ (Nat.Prime.ne_zero (hpr q hq))
  rw [Nat.factorization_prod hS, Finsupp.finsetSum_apply]
  calc
    ∑ q ∈ G, (q ^ e q).factorization p
        = ∑ q ∈ G, e q * (q.factorization p) := by
          apply Finset.sum_congr rfl
          intro q hq
          simp
    _ = ∑ q ∈ G, e q * (if p = q then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [prime_factorization_apply (hpr q hq)]
    _ = if p ∈ G then e p else 0 := by
          by_cases hp : p ∈ G
          · rw [ite_eq_left hp, Finset.sum_eq_single p]
            · simp
            · intro q hq hqp
              have hpne : p ≠ q := fun hpq => hqp (Eq.symm hpq)
              simp [hpne]
            · intro h
              exact False.elim (h hp)
          · rw [ite_eq_right hp]
            apply Finset.sum_eq_zero
            intro q hq
            by_cases hpq : p = q
            · exact False.elim (hp (hpq ▸ hq))
            · simp [hpq]

/-- The `p`-adic valuation of `nQ`. -/
private lemma squarefreeSplitQ_factorization (Q n p : ℕ) :
    (squarefreeSplitQ Q n).factorization p =
      if p ∈ n.primeFactors.filter (fun p => p ∣ Q) then n.factorization p else 0 := by
  unfold squarefreeSplitQ
  exact factorization_prod_filter
    (G := n.primeFactors.filter (fun p => p ∣ Q)) (e := fun q => n.factorization q)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1) p

/-- The `p`-adic valuation of `n₁` is `1` exactly at the odd-exponent primes outside `Q`. -/
private lemma squarefreeSplit1_factorization (Q n p : ℕ) :
    (squarefreeSplit1 Q n).factorization p =
      if p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q ∧ Odd (n.factorization p)) then 1 else 0 := by
  unfold squarefreeSplit1
  simpa using factorization_prod_filter
    (G := n.primeFactors.filter (fun p => ¬p ∣ Q ∧ Odd (n.factorization p))) (e := fun _ => 1)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1) p

/-- The `p`-adic valuation of `n₂` is half the exponent of `n` at the primes outside `Q`. -/
private lemma squarefreeSplit2_factorization (Q n p : ℕ) :
    (squarefreeSplit2 Q n).factorization p =
      if p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q) then n.factorization p / 2 else 0 := by
  unfold squarefreeSplit2
  exact factorization_prod_filter
    (G := n.primeFactors.filter (fun p => ¬p ∣ Q)) (e := fun q => n.factorization q / 2)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1) p

/-- The primes of `nQ` divide `Q`. -/
private lemma squarefreeSplitQ_full {Q n p : ℕ} (hpp : p.Prime)
    (hpQ : p ∣ squarefreeSplitQ Q n) : p ∣ Q := by
  have hv : (squarefreeSplitQ Q n).factorization p ≠ 0 := by
    intro hz
    rcases (Nat.factorization_eq_zero_iff (squarefreeSplitQ Q n) p).mp hz with hnp | hpd | hn0
    · exact (hnp hpp).elim
    · exact (hpd hpQ).elim
    · exact (ne_of_gt (squarefreeSplitQ_pos Q n)) hn0
  rw [squarefreeSplitQ_factorization] at hv
  by_cases h : p ∈ n.primeFactors.filter (fun p => p ∣ Q)
  · exact (Finset.mem_filter.mp h).2
  · simp [h] at hv

/-- The squarefree part `n₁` is squarefree. -/
private lemma squarefreeSplit1_squarefree (Q n : ℕ) : Squarefree (squarefreeSplit1 Q n) := by
  rw [Nat.squarefree_iff_factorization_le_one (ne_of_gt (squarefreeSplit1_pos Q n))]
  intro p
  rw [squarefreeSplit1_factorization]
  split_ifs <;> omega

/-- No prime dividing `n₁` divides `Q`. -/
private lemma squarefreeSplit1_not_dvd_Q {Q n p : ℕ} (hpp : p.Prime)
    (hp1 : p ∣ squarefreeSplit1 Q n) : ¬ p ∣ Q := by
  have hv : (squarefreeSplit1 Q n).factorization p ≠ 0 := by
    intro hz
    rcases (Nat.factorization_eq_zero_iff (squarefreeSplit1 Q n) p).mp hz with hnp | hpd | hn0
    · exact (hnp hpp).elim
    · exact (hpd hp1).elim
    · exact (ne_of_gt (squarefreeSplit1_pos Q n)) hn0
  rw [squarefreeSplit1_factorization] at hv
  by_cases h : p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q ∧ Odd (n.factorization p))
  · exact (Finset.mem_filter.mp h).2.1
  · simp [h] at hv

/-- No prime dividing `n₂` divides `Q`. -/
private lemma squarefreeSplit2_not_dvd_Q {Q n p : ℕ} (hpp : p.Prime)
    (hp2 : p ∣ squarefreeSplit2 Q n) : ¬ p ∣ Q := by
  have hv : (squarefreeSplit2 Q n).factorization p ≠ 0 := by
    intro hz
    rcases (Nat.factorization_eq_zero_iff (squarefreeSplit2 Q n) p).mp hz with hnp | hpd | hn0
    · exact (hnp hpp).elim
    · exact (hpd hp2).elim
    · exact (ne_of_gt (squarefreeSplit2_pos Q n)) hn0
  rw [squarefreeSplit2_factorization] at hv
  by_cases h : p ∈ n.primeFactors.filter (fun p => ¬p ∣ Q)
  · exact (Finset.mem_filter.mp h).2
  · simp [h] at hv

/-- Coprime if no prime divisor of the first number divides the second. -/
private lemma coprime_of_no_prime_dvd {a b : ℕ} (hb : b ≠ 0)
    (h : ∀ p, p.Prime → p ∣ a → ¬ p ∣ b) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hgle : 1 ≤ Nat.gcd a b := by
    have : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
    omega
  have hg : 1 < Nat.gcd a b := by omega
  rcases Nat.exists_prime_and_dvd (ne_of_gt hg) with ⟨p, hp, hpg⟩
  exact (h p hp (dvd_trans hpg (Nat.gcd_dvd_left a b))
    (dvd_trans hpg (Nat.gcd_dvd_right a b))).elim

/-- `(n₁ · n₂, Q) = 1`. -/
private lemma squarefree_split_coprime {Q n : ℕ} (hQ : Q ≠ 0) :
    Nat.Coprime (squarefreeSplit1 Q n * squarefreeSplit2 Q n) Q := by
  exact Nat.Coprime.mul_left
    (coprime_of_no_prime_dvd hQ (fun p hpp hp1 => squarefreeSplit1_not_dvd_Q hpp hp1))
    (coprime_of_no_prime_dvd hQ (fun p hpp hp2 => squarefreeSplit2_not_dvd_Q hpp hp2))

/-- `n = nQ · n₁ · n₂²`. -/
private lemma squarefree_split_eq {Q n : ℕ} (hn : n ≠ 0) :
    n = squarefreeSplitQ Q n * squarefreeSplit1 Q n * (squarefreeSplit2 Q n) ^ 2 := by
  have hr : 0 < squarefreeSplitQ Q n * squarefreeSplit1 Q n * (squarefreeSplit2 Q n) ^ 2 := by
    exact Nat.mul_pos (Nat.mul_pos (squarefreeSplitQ_pos Q n) (squarefreeSplit1_pos Q n))
      (pow_pos (squarefreeSplit2_pos Q n) _)
  apply Nat.eq_of_factorization_eq hn (ne_of_gt hr)
  intro p
  rw [Nat.factorization_mul (mul_ne_zero (ne_of_gt (squarefreeSplitQ_pos Q n))
      (ne_of_gt (squarefreeSplit1_pos Q n))) (pow_ne_zero 2 (ne_of_gt (squarefreeSplit2_pos Q n))),
    Nat.factorization_mul (ne_of_gt (squarefreeSplitQ_pos Q n))
        (ne_of_gt (squarefreeSplit1_pos Q n)),
    Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [squarefreeSplitQ_factorization, squarefreeSplit1_factorization,
      squarefreeSplit2_factorization]
  by_cases hpp : p.Prime
  · by_cases hpn : p ∣ n
    · by_cases hpQ : p ∣ Q
      · simp [Finset.mem_filter, Nat.mem_primeFactors, hpp, hpn, hpQ, hn]
      · by_cases hpo : Odd (n.factorization p)
        · rcases hpo with ⟨k, hk⟩
          rw [hk]
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [Finset.mem_filter, Nat.mem_primeFactors, hpp, hpn, hpQ, hn, hk, Nat.odd_iff, hmod]
          omega
        · have hpe : Even (n.factorization p) := Nat.not_odd_iff_even.mp hpo
          rcases hpe with ⟨k, hk⟩
          rw [hk]
          have hmod : (k + k) % 2 = 0 := by omega
          simp [Finset.mem_filter, Nat.mem_primeFactors, hpp, hpn, hpQ, hn, hk, Nat.odd_iff, hmod]
          omega
    · simp [Finset.mem_filter, Nat.mem_primeFactors, hpp, hpn, hn]
  · rw [(Nat.factorization_eq_zero_iff n p).mpr (Or.inl hpp)]
    simp [Finset.mem_filter, Nat.mem_primeFactors, hpp, hn]

/-! ### The squarefree expectation of `ξ(n)` under the fixed-progression state -/

/-- The state value at a prime `p ∈ P \ S` of the extension `finitePrimeExtension S eta P s`,
with the bookkeeping element `p : ↑(P \ S)`. -/
private lemma finitePrimeExtension_apply_of_mem (S P : Finset ℕ) (eta : ℕ → ℂ)
    (s : (P \ S : Finset ℕ) → Fin 3) {p : ℕ} (hp : p ∈ P \ S) :
    finitePrimeExtension S eta P s p = ((((s ⟨p, hp⟩ : Fin 3) : ℕ) : ℂ) - 1) := by
  unfold finitePrimeExtension
  rw [dite_eq_left hp]

/-- The state value at a fixed prime `p ∈ S` is the prescribed value. -/
private lemma finitePrimeExtension_apply_fixed (S P : Finset ℕ) (eta : ℕ → ℂ)
    (s : (P \ S : Finset ℕ) → Fin 3) {p : ℕ} (hp : p ∈ S) (hpP : p ∉ P \ S) :
    finitePrimeExtension S eta P s p = eta p := by
  unfold finitePrimeExtension
  rw [dite_eq_right hpP, ite_eq_left hp]

/-- `multiplicativeState ξ n` unfolds to the product over the prime factors of `n`. -/
private lemma multiplicativeState_eq_prod (ξ : ℕ → ℂ) {n : ℕ} :
    multiplicativeState ξ n = ∏ p ∈ n.primeFactors, ξ p ^ n.factorization p := by
  rfl

/-- The extension of a state to `n` factors as the fixed values at `P ∩ S` times the running
states at `P \ S`. -/
private lemma multiplicativeState_extension_eq (S P : Finset ℕ) (eta : ℕ → ℂ)
    (s : (P \ S : Finset ℕ) → Fin 3) {n : ℕ} (hP : n.primeFactors = P) :
    multiplicativeState (finitePrimeExtension S eta P s) n =
      (∏ p ∈ P ∩ S, (eta p) ^ (n.factorization p)) *
        (∏ p : (P \ S : Finset ℕ), ((((s p : Fin 3) : ℕ) : ℂ) - 1) ^ (n.factorization p.1)) := by
  classical
  set g : ℕ → ℂ := fun p => finitePrimeExtension S eta P s p ^ n.factorization p with hg
  rw [multiplicativeState_eq_prod, hP]
  change ∏ p ∈ P, g p = _
  have hsplit : ∏ p ∈ P, g p = (∏ p ∈ P \ S, g p) * ∏ p ∈ P ∩ S, g p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter P S), Finset.sdiff_union_inter]
  rw [hsplit, mul_comm]
  have hPS : ∀ p ∈ P ∩ S, g p = eta p ^ n.factorization p := by
    intro p hp
    have hp' := Finset.mem_inter.mp hp
    simp only [hg]
    rw [finitePrimeExtension_apply_fixed S P eta s hp'.2
      (fun h => (Finset.mem_sdiff.mp h).2 hp'.2)]
  have hsd : ∏ p ∈ P \ S, g p =
      ∏ p : (P \ S : Finset ℕ), ((((s p : Fin 3) : ℕ) : ℂ) - 1) ^ (n.factorization p.1) := by
    rw [← Finset.prod_coe_sort (P \ S) g]
    refine Fintype.prod_congr _ _ fun p => ?_
    simp only [hg]
    rw [finitePrimeExtension_apply_of_mem S P eta s p.2]
  rw [Finset.prod_congr rfl hPS, hsd]

/-- The squarefree expectation of `ξ(n)`: factors as the fixed-character part times the product
of the local moments at the primes outside `S`. -/
private lemma squarefree_expectation_decompose (S P : Finset ℕ) (eta : ℕ → ℂ) {n : ℕ}
    (hP : n.primeFactors = P) :
    squarefreePrimeExpectation S P eta (fun ξ => multiplicativeState ξ n) =
      (∏ p ∈ P ∩ S, (eta p) ^ (n.factorization p)) *
        (∏ p : (P \ S : Finset ℕ), (∑ i : Fin 3,
          ((((i : Fin 3) : ℕ) : ℂ) - 1) ^ (n.factorization p.1) *
            ((primeStateLaw (fun p : ℕ => 1 / ((p : ℝ) + 1)) p.1 i : ℝ) : ℂ))) := by
  classical
  unfold squarefreePrimeExpectation finitePrimeExpectation
  simp_rw [multiplicativeState_extension_eq S P eta _ hP, mul_assoc,
    ← Finset.prod_mul_distrib]
  rw [← Finset.mul_sum, Fintype.prod_sum]

/-! ### The expectation in the two cases of the dissection -/

private lemma mem_primeFactors_sdiff_iff {Q n p : ℕ} (hQ : Q ≠ 0) :
    p ∈ n.primeFactors \ Q.primeFactors ↔ p ∈ n.primeFactors ∧ ¬ p ∣ Q := by
  simp only [Finset.mem_sdiff, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨h, fun h' => hq ⟨h.1, h', hQ⟩⟩
  · rintro ⟨h, hq⟩
    exact ⟨h, fun h' => hq h'.2.1⟩

/-- The fixed part of the expectation is the multiplicative state of `nQ`. -/
private lemma prod_inter_primeFactors_eq_multiplicativeState {Q n : ℕ} (hQ : Q ≠ 0) (eta : ℕ → ℂ) :
    ∏ p ∈ n.primeFactors ∩ Q.primeFactors, eta p ^ n.factorization p =
      multiplicativeState eta (squarefreeSplitQ Q n) := by
  classical
  have hmem : ∀ p, p ∈ n.primeFactors.filter (fun p => p ∣ Q) ↔
      p ∈ n.primeFactors ∩ Q.primeFactors := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_inter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨h, h.1, hq, hQ⟩
    · rintro ⟨h, -, hq, -⟩
      exact ⟨h, hq⟩
  have hpf : (squarefreeSplitQ Q n).primeFactors = n.primeFactors ∩ Q.primeFactors := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, squarefreeSplitQ_factorization]
    constructor
    · intro h
      split_ifs at h with hh
      · exact (hmem p).mp hh
      · exact absurd rfl h
    · intro hp
      rw [ite_eq_left ((hmem p).mpr hp)]
      have hp' := Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1
      exact (Nat.Prime.factorization_pos_of_dvd hp'.1 hp'.2.2 hp'.2.1).ne'
  rw [multiplicativeState_eq_prod, hpf]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [squarefreeSplitQ_factorization, ite_eq_left ((hmem p).mpr hp)]

private lemma even_factorization_of_squarefreeSplit1_eq_one {Q n p : ℕ} (hQ : Q ≠ 0)
    (h1 : squarefreeSplit1 Q n = 1) (hp : p ∈ n.primeFactors \ Q.primeFactors) :
    Even (n.factorization p) := by
  classical
  have hv := squarefreeSplit1_factorization Q n p
  rw [h1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hv
  rw [mem_primeFactors_sdiff_iff hQ] at hp
  by_contra hne
  rw [ite_eq_left (Finset.mem_filter.mpr ⟨hp.1, hp.2, Nat.not_even_iff_odd.mp hne⟩)] at hv
  exact absurd hv (by norm_num)

private lemma factorization_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  have hp' := Nat.mem_primeFactors.mp hp
  exact Nat.Prime.factorization_pos_of_dvd hp'.1 hp'.2.2 hp'.2.1

/-- In the square case `n₁ = 1`, the primes of `n₂` are the primes of `n` outside `Q`. -/
private lemma primeFactors_squarefreeSplit2 {Q n : ℕ} (hQ : Q ≠ 0) (h1 : squarefreeSplit1 Q n = 1) :
    (squarefreeSplit2 Q n).primeFactors = n.primeFactors \ Q.primeFactors := by
  classical
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, squarefreeSplit2_factorization]
  constructor
  · intro h
    split_ifs at h with hh
    · exact (mem_primeFactors_sdiff_iff hQ).mpr (Finset.mem_filter.mp hh)
    · exact absurd rfl h
  · intro hp
    have he := even_factorization_of_squarefreeSplit1_eq_one hQ h1 hp
    have hpos := factorization_pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    rw [ite_eq_left (Finset.mem_filter.mpr ((mem_primeFactors_sdiff_iff hQ).mp hp))]
    obtain ⟨k, hk⟩ := he
    omega

/-- The squarefree expectation of `ξ(n)` in the square case `n₁ = 1`. -/
private lemma squarefreePrimeExpectation_of_squarefreeSplit1_eq_one {Q n : ℕ} (hQ : Q ≠ 0)
    (eta : ℕ → ℂ)
    (h1 : squarefreeSplit1 Q n = 1) :
    squarefreePrimeExpectation Q.primeFactors n.primeFactors eta
        (fun xi => multiplicativeState xi n) =
      multiplicativeState eta (squarefreeSplitQ Q n) *
        ∏ p ∈ (squarefreeSplit2 Q n).primeFactors, ((p : ℂ) / ((p : ℂ) + 1)) := by
  classical
  rw [squarefree_expectation_decompose _ _ _ rfl,
      prod_inter_primeFactors_eq_multiplicativeState hQ,
    primeFactors_squarefreeSplit2 hQ h1]
  congr 1
  rw [← Finset.prod_coe_sort (n.primeFactors \ Q.primeFactors)
    (fun p : ℕ => (p : ℂ) / ((p : ℂ) + 1))]
  refine Fintype.prod_congr _ _ fun p => ?_
  obtain ⟨k, hk⟩ := even_factorization_of_squarefreeSplit1_eq_one hQ h1 p.2
  have hpos := factorization_pos_of_mem_primeFactors (Finset.mem_sdiff.mp p.2).1
  rw [hk, show k + k = 2 * k by ring]
  exact squarefreeMoment_even p.1 k (by omega)

/-- The squarefree expectation of `ξ(n)` vanishes in the nonsquare case `n₁ > 1`. -/
private lemma squarefreePrimeExpectation_eq_zero_of_one_lt_squarefreeSplit1 {Q n : ℕ} (hQ : Q ≠ 0)
    (eta : ℕ → ℂ)
    (h1 : 1 < squarefreeSplit1 Q n) :
    squarefreePrimeExpectation Q.primeFactors n.primeFactors eta
        (fun xi => multiplicativeState xi n) = 0 := by
  classical
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h1)
  have hv : (squarefreeSplit1 Q n).factorization p ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd hp (squarefreeSplit1_pos Q n).ne' hpd).ne'
  rw [squarefreeSplit1_factorization] at hv
  split_ifs at hv with hh
  · obtain ⟨hpn, hpQ, hodd⟩ := Finset.mem_filter.mp hh
    have hmem : p ∈ n.primeFactors \ Q.primeFactors :=
        (mem_primeFactors_sdiff_iff hQ).mpr ⟨hpn, hpQ⟩
    rw [squarefree_expectation_decompose _ _ _ rfl]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨p, hmem⟩)
    obtain ⟨e, he⟩ := hodd
    simp only
    rw [he]
    exact squarefreeMoment_odd p e
  · exact absurd rfl hv

/-- **Fixed-progression squarefree character average.** Let `Q ≥ 1` with `8 ∣ Q`, and fix a smooth
compactly supported weight `Φ` with support in `(0, ∞)`. There is a constant `C = C_{Q,Φ}` such
that for all `s ∈ {-1, 1}`, `a ∈ ℤ` with `(a, Q) = 1` and `s a ≡ 1 (mod 4)`, all `D ≥ 1` and every
integer `n ≥ 1`,
`∑_{r > 0 squarefree, r ≡ a (Q)} χ_{s r}(n) Φ(r/D) = d_Q D (∫ Φ) 𝔼_{sf, S_Q, η_{Q,s,a}} ξ(n) + E`
with `|E| ≤ C D^{1/2} n^{1/4} √(log (2 n))`. Here `S_Q` is the set of prime divisors of `Q`, the
states at the primes of `Q` are prescribed to be `η_{Q,s,a}`, and the expectation of `ξ(n)` is
taken over the finite prime set of the prime divisors of `n` (it depends only on those
coordinates). The sum over `r` has finite support, since `Φ` has compact support. -/
theorem squarefree_character_average (Q : ℕ) (hQ1 : 1 ≤ Q) (hQ8 : 8 ∣ Q)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : tsupport Φ ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s a : ℤ) (D : ℝ) (n : ℕ), (s = 1 ∨ s = -1) → Int.gcd a Q = 1 →
      s * a ≡ 1 [ZMOD 4] → 1 ≤ D → 1 ≤ n →
        ‖(∑' r : ℕ, if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD Q] then
              quadraticCharacter (s * (r : ℤ)) (n : ℤ) * ((Φ ((r : ℝ) / D) : ℝ) : ℂ) else 0) -
            (squarefreeProgressionDensity Q : ℂ) * (D : ℂ) * ((∫ x, Φ x : ℝ) : ℂ) *
              squarefreePrimeExpectation Q.primeFactors n.primeFactors (progressionState Q s a)
                (fun xi => multiplicativeState xi n)‖ ≤
          C * D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * n)) := by
  classical
  have hQ0 : Q ≠ 0 := by omega
  obtain ⟨C₁, hC₁, h97⟩ := exists_norm_tsum_quadraticCharacter_le Q hQ1 hQ8 Φ hΦ hΦc hΦs
  have hΦ' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (Φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hΦ
  have hΦc' : HasCompactSupport (fun x => (Φ x : ℂ)) := hΦc.comp_left Complex.ofReal_zero
  have hΦs' : tsupport (fun x => (Φ x : ℂ)) ⊆ Set.Ioi 0 := by
    have hsupp : Function.support (fun x => (Φ x : ℂ)) = Function.support Φ := by
      ext x
      simp [Function.mem_support]
    rw [tsupport, hsupp]
    exact hΦs
  obtain ⟨C₂, hC₂, h99⟩ := principal_progression_average hQ1 hQ8 hΦ' hΦc' hΦs'
  have hl2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hC₂' : 0 ≤ C₂ / Real.sqrt (Real.log 2) := div_nonneg hC₂ hl2.le
  refine ⟨C₁ + C₂ / Real.sqrt (Real.log 2), add_nonneg hC₁ hC₂', ?_⟩
  intro s a D n hs ha hsa hD hn
  have hn0 : n ≠ 0 := by omega
  have hsplit := squarefree_split_eq (Q := Q) hn0
  have hfull : ∀ p : ℕ, p.Prime → p ∣ squarefreeSplitQ Q n → p ∣ Q :=
    fun p hp h => squarefreeSplitQ_full hp h
  have hcop := squarefree_split_coprime (n := n) hQ0
  have hsq := squarefreeSplit1_squarefree Q n
  have hR0 : 0 ≤ D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hlog : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 * n)) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  rcases Nat.lt_or_ge 1 (squarefreeSplit1 Q n) with h1 | h1
  · rw [squarefreePrimeExpectation_eq_zero_of_one_lt_squarefreeSplit1 hQ0 _ h1, mul_zero,
      sub_zero]
    refine (h97 a s D n _ _ _ ha hs.symm hsa hD (squarefreeSplitQ_pos Q n)
      (squarefreeSplit2_pos Q n) hsplit hfull hcop hsq h1).trans ?_
    have h0 : 0 ≤ D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * n)) := by
      positivity
    calc C₁ * D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ)))
        = C₁ * (D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * n))) := by
          ring
      _ ≤ (C₁ + C₂ / Real.sqrt (Real.log 2)) *
            (D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * n))) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = _ := by ring
  · have h1' : squarefreeSplit1 Q n = 1 := le_antisymm h1 (squarefreeSplit1_pos Q n)
    have hsplit' : n = squarefreeSplitQ Q n * squarefreeSplit2 Q n ^ 2 := by
      rw [h1', mul_one] at hsplit
      exact hsplit
    have hcop2 : Nat.Coprime (squarefreeSplit2 Q n) Q := by
      rw [h1', one_mul] at hcop
      exact hcop
    have hb := h99 a s D n _ _ (Int.isCoprime_iff_gcd_eq_one.mpr ha) hs.symm hsa hD
      (squarefreeSplitQ_pos Q n) (squarefreeSplit2_pos Q n) hsplit' hfull hcop2
    rw [integral_complex_ofReal] at hb
    rw [squarefreePrimeExpectation_of_squarefreeSplit1_eq_one hQ0 _ h1']
    have heq : (squarefreeProgressionDensity Q : ℂ) * (D : ℂ) * ((∫ x, Φ x : ℝ) : ℂ) *
        (multiplicativeState (progressionState Q s a) (squarefreeSplitQ Q n) *
          ∏ p ∈ (squarefreeSplit2 Q n).primeFactors, ((p : ℂ) / ((p : ℂ) + 1))) =
        progressionFixedCharacter Q s a (squarefreeSplitQ Q n) *
          (squarefreeProgressionDensity Q : ℂ) * (D : ℂ) * ((∫ x, Φ x : ℝ) : ℂ) *
            ∏ p ∈ (squarefreeSplit2 Q n).primeFactors, ((p : ℂ) / ((p : ℂ) + 1)) := by
      unfold progressionFixedCharacter
      ring
    rw [heq]
    refine hb.trans ?_
    set R := D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
    calc C₂ * D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
        = C₂ / Real.sqrt (Real.log 2) * R * Real.sqrt (Real.log 2) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc,
            div_self hl2.ne', mul_one]
          ring
      _ ≤ C₂ / Real.sqrt (Real.log 2) * R * Real.sqrt (Real.log (2 * n)) := by
          gcongr
      _ ≤ (C₁ + C₂ / Real.sqrt (Real.log 2)) * R * Real.sqrt (Real.log (2 * n)) := by
          gcongr
          linarith
      _ = _ := by ring

end AnalyticRankExpDecay

end
