module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Algebra.Order.Floor.Semifield

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import Mathlib.Tactic.Lemma

/-!
# Li's inflation inequality

Li's inflation inequality (`liMoment_le_inflation`) bounds the second moment `B_h(M, N, t)` over
fundamental discriminants by the moments over all integers at the inflated length `X = A_infl M`
and `2X`, plus the moments at the shorter lengths `N / p` and `N / p²` for primes `p` in
`[√A_infl, √(2 A_infl)]`, with the saving `log A_infl / √A_infl`.

The proof inflates each fundamental `m` by `p²` for the primes `p ∉ S_g` in that range: the Hecke
relation at `p` writes the Li polynomial at `m` as the one at `m p²` plus the terms at the lengths
`N / p` and `N / p²` (`liMoment_inflation_identity`). Squaring, averaging over the
`≫ √A_infl / log A_infl` primes of the range, and noting that each integer of `[X, 4X)` arises
from boundedly many pairs `(m, p)` (`liMoment_inflation_card_bound`) gives the inequality.

## Main results

* `liMoment_le_inflation`: Li's inflation inequality, uniformly in the newforms with a fixed set
  of bad primes.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The local Kronecker value of the numerator `p²` at a prime `q`, for an odd prime `p`. -/
private lemma kroneckerLocal_sq_prime {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) :
    kroneckerLocal ((p : ℤ) ^ 2) q = if q = p then 0 else 1 := by
  classical
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  unfold kroneckerLocal
  by_cases hq2 : q = 2
  · subst hq2
    have hqp : (2 : ℕ) ≠ p := fun h => hp2 h.symm
    rw [ite_eq_left rfl, ite_eq_right hqp]
    have h2 : (p : ℤ) % 2 = 1 := by
      rcases hpodd with ⟨k, hk⟩
      omega
    have h8 : (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 3 ∨ (p : ℤ) % 8 = 5 ∨ (p : ℤ) % 8 = 7 := by omega
    have hsq8 : ((p : ℤ) ^ 2) % 8 = 1 := by
      rw [pow_two, Int.mul_emod]
      rcases h8 with h | h | h | h <;> rw [h] <;> norm_num
    have hsq2 : ((p : ℤ) ^ 2) % 2 = 1 := by omega
    rw [ite_eq_right (by omega), ite_eq_left (Or.inl hsq8)]
  · rw [ite_eq_right hq2]
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left (dvd_pow_self _ two_ne_zero), ite_eq_left rfl]
    · rw [ite_eq_right hqp]
      have hnd : ¬ (q : ℤ) ∣ (p : ℤ) ^ 2 := by
        intro hd
        have hd' : q ∣ p ^ 2 := by exact_mod_cast hd
        have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd')
        exact hqp this
      rw [ite_eq_right hnd, ite_eq_left ⟨(p : ZMod q), by push_cast; ring⟩]

/-- `χ_{p²}(n) = 1` if `p ∤ n` and `0` if `p ∣ n`, for an odd prime `p` and `n ≥ 1`. -/
private lemma quadraticCharacter_sq_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hn : n ≠ 0) :
    quadraticCharacter ((p : ℤ) ^ 2) (n : ℤ) = if p ∣ n then 0 else 1 := by
  classical
  rw [quadraticCharacter_natCast_of_ne_zero _ hn]
  unfold Finsupp.prod
  split_ifs with hpn
  · apply Finset.prod_eq_zero (i := p)
    · rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hp, hpn, hn⟩
    · simp only
      rw [kroneckerLocal_sq_prime hp hp2 hp, ite_eq_left rfl,
        zero_pow (hp.factorization_pos_of_dvd hn hpn).ne']
  · apply Finset.prod_eq_one
    intro q hq
    rw [Nat.support_factorization] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hne : q ≠ p := by
      rintro rfl
      exact hpn (Nat.dvd_of_mem_primeFactors hq)
    simp only
    rw [kroneckerLocal_sq_prime hp hp2 hqp, ite_eq_right hne, one_pow]

/-- Reindexing the multiples of `p` in `[1, L]`. -/
private lemma sum_Icc_dvd (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (if p ∣ n then f n else 0) =
      ∑ n ∈ Finset.Icc 1 (L / p), f (p * n) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij' (fun n => p * n) (fun n => n / p)
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p n⟩
    · nlinarith
    · have := (Nat.le_div_iff_mul_le hp).mp hn.2
      linarith [mul_comm n p]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_Icc]
    refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hp, Nat.div_le_div_right hn.1.2⟩
  · intro n _
    exact Nat.mul_div_cancel_left n hp
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro n _
    rfl

/-- A prime outside `S_g` is coprime to `P_g`. -/
private lemma coprime_badProduct {g : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes g) : Nat.Coprime p (badProduct g) := by
  unfold badProduct
  apply Nat.Coprime.prod_right
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by unfold badPrimes at hq; exact hq)
  exact (Nat.coprime_primes hp hqp).mpr (fun h => hpS (h ▸ hq))

/-- The inflation identity: removing the multiples of an inflating prime `p ∉ S_g` from the Li
polynomial and expressing them through the Hecke recurrence. -/
private lemma liMoment_inflation_identity
    (g h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∉ badPrimes g) (m : ℤ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    liPolynomialG g h m N t =
      liPolynomialG g h (m * (p : ℤ) ^ 2) N t +
        ((normalizedHeckeCoeff h p : ℝ) : ℂ) * (quadraticCharacter m (p : ℤ) *
          (p : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) * liPolynomialG g h m (N / p) t -
        (if p ∣ level h then 0 else 1) * (quadraticCharacter m (p : ℤ) *
          (p : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) ^ 2 *
          liPolynomialG g h m (N / (p : ℝ) ^ 2) t := by
  classical
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hcop := coprime_badProduct hp hpS
  set s : ℂ := -(1 / 2 : ℂ) - (t : ℂ) * Complex.I with hs
  set c : ℂ := quadraticCharacter m (p : ℤ) * (p : ℂ) ^ s with hc
  set ε : ℂ := if p ∣ level h then 0 else 1 with hε
  set P := badProduct g with hPdef
  set T : ℤ → ℝ → ℕ → ℂ := fun m' N' n => if Nat.Coprime n P then
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m' (n : ℤ) * (n : ℂ) ^ s *
        ((liCutoff ((n : ℝ) / N') : ℝ) : ℂ) else 0 with hT
  have hP : ∀ m' N', liPolynomialG g h m' N' t = ∑ n ∈ Finset.Icc 1 ⌊4 * N'⌋₊, T m' N' n := by
    intro m' N'
    rfl
  rw [hP, hP, hP, hP]
  set L := ⌊4 * N⌋₊ with hL
  have hL1 : ⌊4 * (N / p)⌋₊ = L / p := by
    rw [hL, ← Nat.floor_div_natCast]
    congr 1
    ring
  have hL2 : ⌊4 * (N / (p : ℝ) ^ 2)⌋₊ = L / p / p := by
    rw [hL, Nat.div_div_eq_div_mul, ← Nat.floor_div_natCast]
    congr 1
    push_cast
    ring
  rw [hL1, hL2]
  have h1 : ∀ n ∈ Finset.Icc 1 L,
      T m N n = T (m * (p : ℤ) ^ 2) N n + (if p ∣ n then T m N n else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    simp only [hT]
    rw [quadraticCharacter_natCast_mul_left_of_ne_zero _ _ hn0,
        quadraticCharacter_sq_prime hp hp2 hn0]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_Icc_dvd _ hp0]
  set T2 : ℕ → ℂ := fun n => if Nat.Coprime n P then
      ((normalizedHeckeCoeff h (n / p) : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) * (n : ℂ) ^ s *
        ((liCutoff ((n : ℝ) / (N / p)) : ℝ) : ℂ) else 0 with hT2
  have h2 : ∀ n ∈ Finset.Icc 1 (L / p), T m N (p * n) =
      ((normalizedHeckeCoeff h p : ℝ) : ℂ) * c * T m (N / p) n -
        ε * c * (if p ∣ n then T2 n else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hrec := ofReal_normalizedHeckeCoeff_prime_mul h hp hn1
    have hcopn : Nat.Coprime (p * n) P ↔ Nat.Coprime n P := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨fun h => h.2, fun h => ⟨hcop, h⟩⟩
    have hW : ((p * n : ℕ) : ℝ) / N = (n : ℝ) / (N / p) := by
      push_cast
      field_simp
    simp only [hT, hT2, hcopn, hW, hc, hε]
    rw [hrec, quadraticCharacter_natCast_mul m hp.ne_zero hn0, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_dvd _ hp0]
  have h3 : ∀ n ∈ Finset.Icc 1 (L / p / p), T2 (p * n) = c * T m (N / (p : ℝ) ^ 2) n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hcopn : Nat.Coprime (p * n) P ↔ Nat.Coprime n P := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨fun h => h.2, fun h => ⟨hcop, h⟩⟩
    have hW : ((p * n : ℕ) : ℝ) / (N / p) = (n : ℝ) / (N / (p : ℝ) ^ 2) := by
      push_cast
      field_simp
    simp only [hT, hT2, hcopn, hW, Nat.mul_div_cancel_left n hp0, hc]
    rw [quadraticCharacter_natCast_mul m hp.ne_zero hn0, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
  ring

/-- The squared inflation inequality for one inflating prime. -/
private lemma liMoment_inflation_sq_bound (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpS : p ∉ badPrimes g) (m : ℤ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ‖liPolynomialG g h m N t‖ ^ 2 ≤
      12 * (‖liPolynomialG g h (m * (p : ℤ) ^ 2) N t‖ ^ 2 +
        ‖liPolynomialG g h m (N / p) t‖ ^ 2 / p +
        ‖liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ ^ 2 / (p : ℝ) ^ 2) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  set x := ‖liPolynomialG g h (m * (p : ℤ) ^ 2) N t‖ with hx
  set y := ‖liPolynomialG g h m (N / p) t‖ with hy
  set z := ‖liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ with hz
  set q : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ^ 2 = (p : ℝ)⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le]
    norm_num [Real.rpow_neg_one]
  set c : ℂ := quadraticCharacter m (p : ℤ) * (p : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)
    with hc
  have hχ : ‖quadraticCharacter m (p : ℤ)‖ ≤ 1 := by
    rw [quadraticCharacter_natCast_eq_jacobiSym m (hp.odd_of_ne_two hp2)]
    rcases jacobiSym.trichotomy m p with h | h | h <;> simp [h]
  have hcn : ‖c‖ ≤ q := by
    rw [hc, norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
    have hre : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) := by simp
    rw [hre, ← hq]
    calc ‖quadraticCharacter m (p : ℤ)‖ * q ≤ 1 * q := mul_le_mul_of_nonneg_right hχ hq0
      _ = q := one_mul q
  have hlam : ‖((normalizedHeckeCoeff h p : ℝ) : ℂ)‖ ≤ 2 := by
    have := abs_normalizedHeckeCoeff_prime_pow_le hRP h p hp 1
    rw [pow_one] at this
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num at this
    linarith
  have hε : ‖(if p ∣ level h then (0 : ℂ) else 1)‖ ≤ 1 := by
    split_ifs <;> simp
  have hnorm : ‖liPolynomialG g h m N t‖ ≤ x + 2 * q * y + q ^ 2 * z := by
    rw [liMoment_inflation_identity g h hp hp2 hpS m hN t, ← hc]
    refine (norm_sub_le _ _).trans ?_
    have h0 := norm_add_le (liPolynomialG g h (m * (p : ℤ) ^ 2) N t)
      (((normalizedHeckeCoeff h p : ℝ) : ℂ) * c * liPolynomialG g h m (N / p) t)
    have h1 : ‖((normalizedHeckeCoeff h p : ℝ) : ℂ) * c * liPolynomialG g h m (N / p) t‖ ≤
        2 * q * y := by
      rw [norm_mul, norm_mul, hy]
      gcongr
    have h2 : ‖(if p ∣ level h then (0 : ℂ) else 1) * c ^ 2 *
        liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ ≤ q ^ 2 * z := by
      rw [norm_mul, norm_mul, norm_pow, hz]
      have hc2 : ‖c‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcn 2
      calc ‖(if p ∣ level h then (0 : ℂ) else 1)‖ * ‖c‖ ^ 2 * z ≤ 1 * q ^ 2 * z := by
            gcongr
        _ = q ^ 2 * z := by ring
    linarith
  have hsq : ‖liPolynomialG g h m N t‖ ^ 2 ≤ (x + 2 * q * y + q ^ 2 * z) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h3 : (x + 2 * q * y + q ^ 2 * z) ^ 2 ≤
      3 * (x ^ 2 + (2 * q * y) ^ 2 + (q ^ 2 * z) ^ 2) := by
    nlinarith [sq_nonneg (x - 2 * q * y), sq_nonneg (2 * q * y - q ^ 2 * z),
      sq_nonneg (x - q ^ 2 * z)]
  have hb : (2 * q * y) ^ 2 = 4 * (y ^ 2 / p) := by
    rw [show (2 * q * y) ^ 2 = 4 * q ^ 2 * y ^ 2 by ring, hq2]
    field_simp
  have hc' : (q ^ 2 * z) ^ 2 = z ^ 2 / (p : ℝ) ^ 2 := by
    rw [mul_pow, hq2]
    field_simp
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy2 : 0 ≤ y ^ 2 / p := by positivity
  have hz2 : 0 ≤ z ^ 2 / (p : ℝ) ^ 2 := by positivity
  rw [hb, hc'] at h3
  linarith

/-- An odd prime square does not divide a fundamental discriminant. -/
private lemma IsFundamental.not_sq_dvd {m : ℤ} (hm : IsFundamental m) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ (p : ℤ) ^ 2 ∣ m := by
  have hsq : ∀ m₀ : ℤ, Squarefree m₀ → ¬ (p : ℤ) ^ 2 ∣ m₀ := by
    intro m₀ hm₀ hd
    have hu := hm₀ (p : ℤ) (by rw [← pow_two]; exact hd)
    rw [Int.isUnit_iff] at hu
    have h1 : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
    omega
  rcases hm with ⟨_, hsf, _⟩ | ⟨m₀, _, hsf, _, rfl⟩
  · exact hsq m hsf
  · intro hd
    have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
      have h : Nat.Coprime (p ^ 2) (2 ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      have h' := Nat.isCoprime_iff_coprime.mpr h
      push_cast at h'
      exact h'
    exact hsq m₀ hsf (hcop.dvd_of_dvd_mul_left hd)

private lemma bounds_of_mem_liDyadicRange {Y : ℝ} {D : ℤ} (h : D ∈ liDyadicRange Y) :
    Y ≤ |(D : ℝ)| ∧ |(D : ℝ)| < 2 * Y := by
  classical
  unfold liDyadicRange at h
  rw [Finset.mem_filter] at h
  exact h.2

/-- Membership in a dyadic range from the two real bounds. -/
lemma mem_liDyadicRange_of_le {M : ℝ} {m : ℤ} (h1 : M ≤ |(m : ℝ)|)
    (h2 : |(m : ℝ)| < 2 * M) :
    m ∈ liDyadicRange M := by
  unfold liDyadicRange
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, h1, h2⟩
  have hc : (|m| : ℤ) ≤ ⌈2 * M⌉ := by
    apply Int.le_ceil_iff.mpr
    rw [Int.cast_abs]
    linarith
  exact abs_le.mp hc

/-- The summed inflation inequality: `#PP · B_h(M,N,t) ≤ 12 [B^all(X) + B^all(2X) + ∑_p …]`
for any set `PP` of odd primes `p ∉ S_g` with `A_infl ≤ p² ≤ 2 A_infl`. -/
private lemma liMoment_inflation_card_bound (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (t : ℝ) {Ai X : ℝ} (hAi : 0 < Ai) (hX : X = Ai * M)
    (PP : Finset ℕ)
    (hPP : ∀ p ∈ PP, p.Prime ∧ p ≠ 2 ∧ p ∉ badPrimes g ∧ Ai ≤ (p : ℝ) ^ 2 ∧
      (p : ℝ) ^ 2 ≤ 2 * Ai) :
    (PP.card : ℝ) * liMoment g h M N t ≤
      12 * (integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t +
        ∑ p ∈ PP, (liMoment g h M (N / (p : ℝ)) t / (p : ℝ) +
          liMoment g h M (N / (p : ℝ) ^ 2) t / (p : ℝ) ^ 2)) := by
  classical
  set F := (liDyadicRange M).filter (fun m => IsFundamental m) with hF
  have hB : ∀ N' : ℝ, liMoment g h M N' t = ∑ m ∈ F, ‖liPolynomialG g h m N' t‖ ^ 2 := by
    intro N'
    unfold liMoment
    rw [hF]
  set f : ℤ → ℝ := fun D => ‖liPolynomialG g h D N t‖ ^ 2 with hf
  -- the inflated terms
  have hinj : ∑ m ∈ F, ∑ p ∈ PP, f (m * (p : ℤ) ^ 2) ≤
      integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t := by
    rw [← Finset.sum_product']
    have hinjOn : Set.InjOn (fun x : ℤ × ℕ => x.1 * (x.2 : ℤ) ^ 2) ↑(F ×ˢ PP) := by
      rintro ⟨m, p⟩ hmp ⟨m', p'⟩ hmp' heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hmp hmp'
      simp only at heq
      obtain ⟨hp, hp2, -⟩ := hPP p hmp.2
      obtain ⟨hp', hp2', -⟩ := hPP p' hmp'.2
      have hm' : IsFundamental m' := (Finset.mem_filter.mp hmp'.1).2
      have hpp : p = p' := by
        by_contra hne
        have hd : (p : ℤ) ^ 2 ∣ m' * (p' : ℤ) ^ 2 := ⟨m, by rw [← heq]; ring⟩
        have hcop : IsCoprime ((p : ℤ) ^ 2) ((p' : ℤ) ^ 2) := by
          have h : Nat.Coprime (p ^ 2) (p' ^ 2) :=
            Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hp').mpr hne)
          have h' := Nat.isCoprime_iff_coprime.mpr h
          push_cast at h'
          exact h'
        exact IsFundamental.not_sq_dvd hm' hp hp2 (hcop.dvd_of_dvd_mul_right hd)
      subst hpp
      have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
      have := mul_right_cancel₀ hp0 heq
      rw [this]
    rw [← Finset.sum_image (f := f) hinjOn]
    have hsub : (F ×ˢ PP).image (fun x : ℤ × ℕ => x.1 * (x.2 : ℤ) ^ 2) ⊆
        liDyadicRange X ∪ liDyadicRange (2 * X) := by
      intro D hD
      rw [Finset.mem_image] at hD
      obtain ⟨⟨m, p⟩, hmp, rfl⟩ := hD
      rw [Finset.mem_product] at hmp
      obtain ⟨hm1, hm2⟩ := bounds_of_mem_liDyadicRange (Finset.mem_filter.mp hmp.1).1
      obtain ⟨-, -, -, hp1, hp2⟩ := hPP p hmp.2
      have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by linarith
      have habs : |((m * (p : ℤ) ^ 2 : ℤ) : ℝ)| = |(m : ℝ)| * (p : ℝ) ^ 2 := by
        push_cast
        rw [abs_mul, abs_of_pos hpos]
      have hlo : X ≤ |(m : ℝ)| * (p : ℝ) ^ 2 := by
        rw [hX]
        calc Ai * M = M * Ai := by ring
          _ ≤ |(m : ℝ)| * (p : ℝ) ^ 2 := mul_le_mul hm1 hp1 hAi.le (by linarith)
      have hhi : |(m : ℝ)| * (p : ℝ) ^ 2 < 2 * (2 * X) := by
        rw [hX]
        calc |(m : ℝ)| * (p : ℝ) ^ 2 < 2 * M * (p : ℝ) ^ 2 := mul_lt_mul_of_pos_right hm2 hpos
          _ ≤ 2 * M * (2 * Ai) := mul_le_mul_of_nonneg_left hp2 (by linarith)
          _ = 2 * (2 * (Ai * M)) := by ring
      rw [Finset.mem_union]
      by_cases hc : |(m : ℝ)| * (p : ℝ) ^ 2 < 2 * X
      · left
        exact mem_liDyadicRange_of_le (by rw [habs]; exact hlo) (by rw [habs]; exact hc)
      · right
        exact mem_liDyadicRange_of_le (by rw [habs]; linarith) (by rw [habs]; exact hhi)
    have hdisj : Disjoint (liDyadicRange X) (liDyadicRange (2 * X)) := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      have := (bounds_of_mem_liDyadicRange h1).2
      have := (bounds_of_mem_liDyadicRange h2).1
      linarith
    calc ∑ D ∈ (F ×ˢ PP).image (fun x : ℤ × ℕ => x.1 * (x.2 : ℤ) ^ 2), f D
        ≤ ∑ D ∈ liDyadicRange X ∪ liDyadicRange (2 * X), f D :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun D _ _ => by positivity)
      _ = integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t := by
          rw [Finset.sum_union hdisj]
          rfl
  -- the pointwise inequality, summed
  have hpt : ∀ m ∈ F, ∀ p ∈ PP, ‖liPolynomialG g h m N t‖ ^ 2 ≤
      12 * (f (m * (p : ℤ) ^ 2) + ‖liPolynomialG g h m (N / p) t‖ ^ 2 / p +
        ‖liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ ^ 2 / (p : ℝ) ^ 2) := by
    intro m _ p hp
    obtain ⟨hpp, hp2, hpS, -⟩ := hPP p hp
    exact liMoment_inflation_sq_bound hRP g h hpp hp2 hpS m hN t
  calc (PP.card : ℝ) * liMoment g h M N t
      = ∑ m ∈ F, ∑ p ∈ PP, ‖liPolynomialG g h m N t‖ ^ 2 := by
        rw [hB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ F, ∑ p ∈ PP, 12 * (f (m * (p : ℤ) ^ 2) +
          ‖liPolynomialG g h m (N / p) t‖ ^ 2 / p +
          ‖liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ ^ 2 / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p hp => hpt m hm p hp
    _ = 12 * (∑ m ∈ F, ∑ p ∈ PP, f (m * (p : ℤ) ^ 2) +
          ∑ p ∈ PP, (liMoment g h M (N / (p : ℝ)) t / (p : ℝ) +
            liMoment g h M (N / (p : ℝ) ^ 2) t / (p : ℝ) ^ 2)) := by
        simp only [hB, Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := F) (t := PP)
          (f := fun m p => ‖liPolynomialG g h m (N / p) t‖ ^ 2 / p),
          Finset.sum_comm (s := F) (t := PP)
          (f := fun m p => ‖liPolynomialG g h m (N / (p : ℝ) ^ 2) t‖ ^ 2 / (p : ℝ) ^ 2)]
        ring
    _ ≤ 12 * (integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t +
          ∑ p ∈ PP, (liMoment g h M (N / (p : ℝ)) t / (p : ℝ) +
            liMoment g h M (N / (p : ℝ) ^ 2) t / (p : ℝ) ^ 2)) := by
        linarith



/-- **Li's inflation inequality.** There exist constants `A_g ≥ 1` and `C_g > 0`, depending only
on the bad-prime set `S_g` (uniformly in all `g` with `S_g = S` for a fixed `S`), such that for
`M, N > 0`, `t ∈ ℝ`, `h ∈ ℋ_g` and `A ≥ A_g`, with `A_infl = A_infl(A, M, N, t)` and `X = A_infl M`,
`B_h(M,N,t) ≤ C_g (log A_infl / √A_infl) [B_h^all(X,N,t) + B_h^all(2X,N,t)
  + ∑_{√A_infl ≤ p ≤ √(2 A_infl), p ∉ S_g} (B_h(M,N/p,t)/p + B_h(M,N/p²,t)/p²)]`,
the sum running over primes `p`. -/
theorem liMoment_le_inflation (hRP : RamanujanPetersson) (S : Finset ℕ) :
    ∃ Ag : ℝ, 1 ≤ Ag ∧ ∃ Cg : ℝ, 0 < Cg ∧
      ∀ g : HolomorphicNewform, badPrimes g = S →
        ∀ M N t : ℝ, 0 < M → 0 < N → ∀ h ∈ fixedTwistOrbit g, ∀ A : ℝ, Ag ≤ A →
          ∀ Ai : ℝ, Ai = inflationParameter A M N t → ∀ X : ℝ, X = Ai * M →
            liMoment g h M N t ≤
              Cg * (Real.log Ai / Real.sqrt Ai) *
                (integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t +
                  ∑ p ∈ (Finset.range (⌊Real.sqrt (2 * Ai)⌋₊ + 1)).filter
                      (fun p : ℕ => p.Prime ∧ Real.sqrt Ai ≤ (p : ℝ) ∧
                        (p : ℝ) ≤ Real.sqrt (2 * Ai) ∧ p ∉ badPrimes g),
                    (liMoment g h M (N / (p : ℝ)) t / (p : ℝ) +
                      liMoment g h M (N / (p : ℝ) ^ 2) t / (p : ℝ) ^ 2)) := by
  classical
  obtain ⟨c, hc, A₀, hA₀⟩ := prime_count_sqrt_interval_lower
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < c / (2 * ((S.card : ℝ) + 1)) by positivity)
  obtain ⟨A₁, hA₁⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max 9 A₀) A₁, le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)),
    24 / c, by positivity, ?_⟩
  intro g hgS M N t hM hN h _ A hA Ai hAi X hX
  have hA9 : 9 ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hAA0 : A₀ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hAA1 : A₁ ≤ A := le_trans (le_max_right _ _) hA
  have hAiA : A ≤ Ai := by
    rw [hAi, inflationParameter]
    have h1 : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
    have h2 : 1 ≤ (max 1 (N / M)) ^ 2 := one_le_pow₀ (le_max_left _ _)
    have hA0 : 0 ≤ A := by linarith
    calc A = A * 1 * 1 := by ring
      _ ≤ A * (1 + |t|) ^ 3 * (max 1 (N / M)) ^ 2 := by gcongr
  have hAi9 : 9 ≤ Ai := by linarith
  have hAi0 : 0 < Ai := by linarith
  have hlog : 0 < Real.log Ai := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt Ai := Real.sqrt_pos.mpr hAi0
  have hsqrt3 : 3 ≤ Real.sqrt Ai := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    exact Real.sqrt_le_sqrt hAi9
  set PP := (Finset.range (⌊Real.sqrt (2 * Ai)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.sqrt Ai ≤ (p : ℝ) ∧
        (p : ℝ) ≤ Real.sqrt (2 * Ai) ∧ p ∉ badPrimes g) with hPPdef
  have hPP : ∀ p ∈ PP, p.Prime ∧ p ≠ 2 ∧ p ∉ badPrimes g ∧ Ai ≤ (p : ℝ) ^ 2 ∧
      (p : ℝ) ^ 2 ≤ 2 * Ai := by
    intro p hp
    rw [hPPdef, Finset.mem_filter] at hp
    obtain ⟨-, hpp, h1, h2, hpS⟩ := hp
    refine ⟨hpp, ?_, hpS, ?_, ?_⟩
    · rintro rfl
      norm_num at h1
      linarith
    · have := pow_le_pow_left₀ hsqrt.le h1 2
      rwa [Real.sq_sqrt hAi0.le] at this
    · have := pow_le_pow_left₀ (Nat.cast_nonneg p) h2 2
      rwa [Real.sq_sqrt (by linarith)] at this
  have hcard := liMoment_inflation_card_bound hRP g h hM hN t hAi0 hX PP hPP
  set u := Real.sqrt Ai / Real.log Ai with hu
  have hu0 : 0 < u := div_pos hsqrt hlog
  have hK : c / 2 * u ≤ (PP.card : ℝ) := by
    have h0 := hA₀ Ai (by linarith)
    have hsub : (Finset.Iic ⌊Real.sqrt (2 * Ai)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt Ai ≤ p) ⊆ PP ∪ S := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Iic] at hp
      rw [Finset.mem_union]
      by_cases hpS : p ∈ S
      · right
        exact hpS
      · left
        rw [hPPdef, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, hp.2.1, hp.2.2, ?_, by rw [hgS]; exact hpS⟩
        exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hp.1
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le PP S)
    have hcast : (((Finset.Iic ⌊Real.sqrt (2 * Ai)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt Ai ≤ p)).card : ℝ) ≤ PP.card + S.card := by
      exact_mod_cast hc1
    have h1 := hA₁ Ai (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog,
      abs_of_pos (Real.rpow_pos_of_pos hAi0 _), ← Real.sqrt_eq_rpow] at h1
    have h2 : 2 * ((S.card : ℝ) + 1) ≤ c * u := by
      rw [hu, ← mul_div_assoc, le_div_iff₀ hlog]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ((S.card : ℝ) + 1) by positivity)
      calc 2 * ((S.card : ℝ) + 1) * Real.log Ai
          ≤ 2 * ((S.card : ℝ) + 1) * (c / (2 * ((S.card : ℝ) + 1)) * Real.sqrt Ai) := this
        _ = c * Real.sqrt Ai := by field_simp
    have h0' : c * u ≤ (((Finset.Iic ⌊Real.sqrt (2 * Ai)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.sqrt Ai ≤ p)).card : ℝ) := by
      rw [hu, ← mul_div_assoc]
      exact h0
    linarith
  set Br := integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t +
      ∑ p ∈ PP, (liMoment g h M (N / (p : ℝ)) t / (p : ℝ) +
        liMoment g h M (N / (p : ℝ) ^ 2) t / (p : ℝ) ^ 2) with hBr
  have hB0 : 0 ≤ liMoment g h M N t := Finset.sum_nonneg (fun _ _ => by positivity)
  have hκ : 0 < c / 2 * u := by positivity
  have key : liMoment g h M N t * (c / 2 * u) ≤ 12 * Br := by
    calc liMoment g h M N t * (c / 2 * u) ≤ liMoment g h M N t * (PP.card : ℝ) :=
          mul_le_mul_of_nonneg_left hK hB0
      _ = (PP.card : ℝ) * liMoment g h M N t := mul_comm _ _
      _ ≤ 12 * Br := hcard
  have hle : liMoment g h M N t ≤ 12 * Br / (c / 2 * u) := (le_div_iff₀ hκ).mpr key
  calc liMoment g h M N t ≤ 12 * Br / (c / 2 * u) := hle
    _ = 24 / c * (Real.log Ai / Real.sqrt Ai) * Br := by
        rw [hu]
        field_simp
        ring



end AnalyticRankExpDecay
