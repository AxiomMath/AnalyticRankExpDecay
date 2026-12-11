/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich (source statements), Axiom Math
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Lemma

/-!
# Mertens' first theorem with the constant `2`

For every real `x ≥ 2`, `|∑_{p ≤ x} log p / p − log x| ≤ 2`.

The proof goes through Legendre's formula `log n! = ∑_{p ≤ n} v_p(n!) log p` with `n = ⌊x⌋₊`,
the elementary bounds `⌊n / p⌋ ≤ v_p(n!) ≤ n / (p - 1)`, the estimates
`n log n - n + log n / 2 + log (2π) / 2 ≤ log n! ≤ n log n` (Stirling and `n! ≤ nⁿ`),
Chebyshev's bound `θ(x) ≤ x log 4`, and the explicit bound `∑_p log p / (p (p - 1)) ≤ 1`, which is
checked numerically for `p ≤ 19` and by a telescoping majorant beyond.

TauCeti (`Chebyshev.abs_sum_primesLE_log_div_sub_log_le`) proves the same estimate with the
constant `log 4 + 4`; only the constant is sharpened here.

## Main definitions

* `primeLogDivSum`: `∑_{p ≤ x} (log p)/p`.

## Main results

* `sum_log_div_mul_pred_le_one`: `∑_{p ≤ n} log p / (p (p - 1)) ≤ 1`.
* `abs_sum_log_div_sub_log_le_two`: `|primeLogDivSum x - log x| ≤ 2` for `x ≥ 2`.

## References

* L. Goldmakher, *A quick proof of Mertens' theorem*.
-/

@[expose] public section

open scoped Nat

namespace AnalyticRankExpDecay.Mertens

open Real Finset

/-! ### The elementary sums -/

/-- The prime part of Mertens' first theorem: `∑_{p ≤ x} (log p)/p`. -/
noncomputable def primeLogDivSum (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p

/-- The exponent of a prime `p` in `n!` is at least `⌊n / p⌋`. -/
lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n !).factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
  rw [hp.pow_dvd_factorial_iff (Nat.lt_succ_self (Nat.log p n))]
  rcases lt_or_ge n p with h | h
  · simp [Nat.div_eq_of_lt h]
  · have h1 : 1 ∈ Ico 1 (Nat.log p n + 1) := by
      simp only [mem_Ico, le_refl, true_and]
      have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using h)
      omega
    calc n / p = n / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Ico 1 (Nat.log p n + 1), n / p ^ i :=
        single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1

/-- The exponent of a prime `p` in `n!` is at most `n / (p - 1)`. -/
lemma factorization_factorial_le_div_pred {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n !).factorization p ≤ n / (p - 1) := by
  have hd : p ^ (n !).factorization p ∣ n ! :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).2 le_rfl
  have h1 := (pow_dvd_iff_le_emultiplicity.1 hd).trans (hp.emultiplicity_factorial_le_div_pred n)
  exact_mod_cast h1

/-- Legendre's formula in logarithmic form. -/
lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℕ) = ∑ p ∈ Ioc 0 n with p.Prime, ((n !).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨hpp.pos, (Nat.Prime.dvd_factorial hpp).1 hdvd⟩, hpp⟩
  · intro i _
    simp

/-- For `0 < a ≤ b`, `log b ≤ log a + (b - a) / a`. -/
lemma log_le_log_add {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b ≤ Real.log a + (b - a) / a := by
  have hb : 0 < b := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have : b / a - 1 = (b - a) / a := by field_simp
  linarith

/-- The telescoping majorant `(log m + 11/10) / m` for the tail of `∑ log m / (m (m - 1))`. -/
noncomputable def tailBound (m : ℕ) : ℝ := (Real.log m + 11 / 10) / m

/-- The telescoping step: the summand at `N + 1` is bounded by the drop of `tailBound`. -/
lemma log_div_le_tailBound_sub {N : ℕ} (hN : 19 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1)) ≤
      tailBound N - tailBound (N + 1) := by
  unfold tailBound
  push_cast
  have hN' : (19 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hlog := log_le_log_add hpos (by linarith : (N : ℝ) ≤ N + 1)
  have hsimp : ((N : ℝ) + 1 - N) / N = 1 / N := by ring
  rw [hsimp] at hlog
  have hN0 : (N : ℝ) ≠ 0 := hpos.ne'
  have hN1 : (N : ℝ) + 1 ≠ 0 := by linarith
  rw [show (N : ℝ) + 1 - 1 = N by ring]
  have e : (Real.log N + 11 / 10) / N - (Real.log (N + 1) + 11 / 10) / (N + 1) -
      Real.log (N + 1) / ((N + 1) * N) =
      ((N + 1) * (Real.log N + 11 / 10) - N * (Real.log (N + 1) + 11 / 10) - Real.log (N + 1)) /
        (N * (N + 1)) := by
    field_simp
  have key : 0 ≤ ((N + 1) * (Real.log N + 11 / 10) - N * (Real.log (N + 1) + 11 / 10) -
      Real.log (N + 1)) / (N * (N + 1)) := by
    apply div_nonneg _ (by positivity)
    have h2 : ((N : ℝ) + 1) * Real.log (N + 1) ≤ (N + 1) * (Real.log N + 1 / N) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have h3 : ((N : ℝ) + 1) * (1 / N) ≤ 1 + 1 / 19 := by
      rw [mul_one_div, add_div, div_self hpos.ne']
      have : 1 / (N : ℝ) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) hN'
      linarith
    nlinarith
  linarith

/-- The tail `∑_{19 < m ≤ N} log m / (m (m - 1))` is at most `tailBound 19 - tailBound N`. -/
lemma sum_tail_le (N : ℕ) (hN : 19 ≤ N) :
    ∑ m ∈ Ioc 19 N, Real.log m / (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1)) ≤
      tailBound 19 - tailBound N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (by omega : 19 ≤ N) (by omega : N ≤ N + 1),
      sum_union (Finset.disjoint_left.2 fun a ha hb => by
        simp only [mem_Ioc] at ha hb; omega)]
    have : Ioc N (N + 1) = {N + 1} := by
      ext a; simp only [mem_Ioc, mem_singleton]; omega
    rw [this, sum_singleton]
    have := log_div_le_tailBound_sub hN
    linarith

/-- `tailBound m` is nonnegative for `m ≥ 1`. -/
lemma tailBound_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ tailBound m := by
  unfold tailBound
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := Real.log_nonneg this
  positivity

/-- Each summand `log m / (m (m - 1))` of the tail is nonnegative. -/
lemma term_nonneg (m : ℕ) : 0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have := Real.log_nonneg this
    apply div_nonneg this
    nlinarith

/-- The primes `p` with `0 < p ≤ 19` are `2, 3, 5, 7, 11, 13, 17, 19`. -/
lemma primes_le_nineteen :
    (Ioc 0 19).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19} := by
  ext p
  simp only [mem_filter, mem_Ioc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h0, h19⟩, hp⟩
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- `∑_{p ≤ 19} log p / (p (p - 1)) + tailBound 19 ≤ 1`, the explicit numerical part of the
bound `∑_p log p / (p (p - 1)) ≤ 1`. -/
lemma explicit_sum_le :
    ∑ p ∈ Ioc (0 : ℕ) 19 with p.Prime, Real.log p / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) +
      tailBound 19 ≤ 1 := by
  rw [primes_le_nineteen]
  unfold tailBound
  norm_num
  have l2 := Real.log_two_lt_d9
  have l3 := Real.log_three_lt_d9
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l5 := log_le_log_add (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l7 := log_le_log_add (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) ≤ 7)
  have l12 : Real.log 12 = Real.log 4 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l11 : Real.log 11 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
  have l13 := log_le_log_add (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 13)
  have l16 : Real.log 16 = Real.log 4 + Real.log 4 := by
    rw [show (16 : ℝ) = 4 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l17 := log_le_log_add (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) ≤ 17)
  have l18 : Real.log 18 = Real.log 6 + Real.log 3 := by
    rw [show (18 : ℝ) = 6 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have l19 := log_le_log_add (by norm_num : (0 : ℝ) < 18) (by norm_num : (18 : ℝ) ≤ 19)
  norm_num at l5 l7 l13 l17 l19
  linarith

/-- `∑_{p ≤ n} log p / (p (p - 1)) ≤ 1`. -/
lemma sum_log_div_mul_pred_le_one (n : ℕ) :
    ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤ 1 := by
  set g : ℕ → ℝ := fun m => Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
  set N := max n 19
  have hnN : n ≤ N := le_max_left _ _
  have h19N : 19 ≤ N := le_max_right _ _
  have h1 : ∑ p ∈ Ioc 0 n with p.Prime, g p ≤ ∑ p ∈ Ioc 0 N with p.Prime, g p := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (Ioc_subset_Ioc_right hnN)
    · intro i _ _; exact term_nonneg i
  have h2 : ∑ p ∈ Ioc 0 N with p.Prime, g p =
      ∑ p ∈ Ioc 0 19 with p.Prime, g p + ∑ p ∈ Ioc 19 N with p.Prime, g p := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (by norm_num : 0 ≤ 19) h19N, filter_union, sum_union]
    exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  have h3 : ∑ p ∈ Ioc 19 N with p.Prime, g p ≤ ∑ m ∈ Ioc 19 N, g m :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => term_nonneg i)
  have h4 := sum_tail_le N (le_max_right _ _)
  have h5 := tailBound_nonneg (by omega : 1 ≤ N)
  have h6 := explicit_sum_le
  simp only [g] at *
  linarith

/-- **Mertens' first theorem.** For every real `x ≥ 2`,
`|∑_{p ≤ x} log p / p - log x| ≤ 2`. -/
theorem abs_sum_log_div_sub_log_le_two {x : ℝ} (hx : 2 ≤ x) :
    |Mertens.primeLogDivSum x - Real.log x| ≤ 2 := by
  rw [Mertens.primeLogDivSum]
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 < x := by linarith
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set P := (Ioc 0 n).filter Nat.Prime with hP
  set S := ∑ p ∈ P, Real.log p / p with hS
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hppos : ∀ p ∈ P, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hprime p hp).two_le
  have hlogp : ∀ p ∈ P, 0 ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by linarith [hppos p hp])
  have hfact := log_factorial_eq_sum n
  rw [abs_le]
  constructor
  · -- lower bound
    have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hT := sum_log_div_mul_pred_le_one n
    have hup : ∑ p ∈ P, ((n !).factorization p : ℝ) * Real.log p ≤
        n * S + n * ∑ p ∈ P, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hS, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have h2 := hppos p hp
      have hv : ((n !).factorization p : ℝ) ≤ n / ((p : ℝ) - 1) := by
        have h := factorization_factorial_le_div_pred (hprime p hp) n
        calc ((n !).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h
          _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
          _ = n / ((p : ℝ) - 1) := by
            rw [Nat.cast_sub (hprime p hp).one_le]; simp
      have e : (n : ℝ) * (Real.log p / p) + n * (Real.log p / (p * (p - 1))) =
          n / ((p : ℝ) - 1) * Real.log p := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hv (hlogp p hp)
    have hlog2pi : 2 ≤ Real.log n + Real.log (2 * π) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have hpi := Real.two_le_pi
      have : (8 : ℝ) ≤ n * (2 * π) := by nlinarith
      nlinarith [Real.exp_pos 1]
    -- n log n - n + 1 ≤ n (S + T) ≤ n S + n
    have hmain : (n : ℝ) * Real.log n - n + 1 ≤ n * S + n := by
      have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ n)
      have hfact' : Real.log ((n ! : ℕ) : ℝ) = Real.log (n ! : ℝ) := by norm_cast
      linarith
    have hS' : Real.log n - 2 + 1 / n ≤ S := by
      have hnpos : (0 : ℝ) < n := by linarith
      have : (n : ℝ) * (Real.log n - 2 + 1 / n) ≤ n * S := by
        rw [mul_add, mul_sub, mul_one_div_cancel hnpos.ne']; linarith
      exact le_of_mul_le_mul_left this hnpos
    have hlx : Real.log x ≤ Real.log n + 1 / n := by
      have := log_le_log_add (by linarith : (0 : ℝ) < n) hnx
      have h' : (x - n) / n ≤ 1 / n := div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith
  · -- upper bound
    have hsl : Real.log ((n ! : ℕ) : ℝ) ≤ x * Real.log x := by
      have hpos : (0 : ℝ) < n := by linarith
      calc Real.log ((n ! : ℕ) : ℝ) ≤ Real.log (((n ^ n : ℕ)) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
              (by exact_mod_cast Nat.factorial_le_pow n)
        _ = n * Real.log n := by push_cast; rw [Real.log_pow]
        _ ≤ x * Real.log x := by
            have h1 : Real.log n ≤ Real.log x := Real.log_le_log hpos hnx
            have h2 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
            nlinarith
    have htheta : ∑ p ∈ P, Real.log p ≤ x * Real.log 4 := by
      have h := Chebyshev.theta_le_log4_mul_x hx0.le
      rw [Chebyshev.theta_eq_sum_Icc] at h
      have : ∑ p ∈ P, Real.log p = ∑ p ∈ Icc 0 ⌊x⌋₊ with p.Prime, Real.log p := by
        rw [hP]
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
        · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨hp.pos, h⟩, hp⟩
      linarith
    have hlow : x * S - ∑ p ∈ P, Real.log p ≤
        ∑ p ∈ P, ((n !).factorization p : ℝ) * Real.log p := by
      rw [hS, mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro p hp
      have h2 := hppos p hp
      have hv : x / p - 1 ≤ ((n !).factorization p : ℝ) := by
        have h := div_le_factorization_factorial (hprime p hp) n
        have hlt : n < p * (n / p + 1) := by
          rw [mul_comm]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (hprime p hp).pos
        have hlt' : (n : ℝ) + 1 ≤ p * ((n / p : ℕ) + 1) := by exact_mod_cast hlt
        have : x / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
          rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
          nlinarith
        calc x / p - 1 ≤ ((n / p : ℕ) : ℝ) := this
          _ ≤ _ := by exact_mod_cast h
      have e : x * (Real.log p / p) - Real.log p = (x / p - 1) * Real.log p := by
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hv (hlogp p hp)
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have : x * (S - Real.log x) ≤ x * 2 := by
      have := mul_le_mul_of_nonneg_left hl4 hx0.le
      nlinarith
    exact le_of_mul_le_mul_left this hx0

  

end AnalyticRankExpDecay.Mertens
