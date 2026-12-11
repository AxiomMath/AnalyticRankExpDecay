module

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.DirichletSeries
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.LocalExact
import AnalyticRankExpDecay.SymmetricSquare.LocalGood
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The pole of `ζ(s) L(s, sym² g)` at `s = 1` (Shimura's positivity argument)

For a parameter system `Φ` whose symmetric-square Euler products have entire continuations and
whose symmetric-square local polynomials at primes `p² ∣ q_g` have no zero in the open unit disc,
`(s - 1) ζ(s) L(s, sym² g)` tends to `L(1, sym² g) ≠ 0` as `s → 1`; for the chosen parameter
system this is the Rankin–Selberg pole `RamanujanPetersson.exists_tendsto_sub_one_mul_rankinL`.

The limit is `L(1)` since `(s - 1) ζ(s) → 1`. If `L(1) = 0`, then
`F(s) = ζ(s) L(s) ∏_{p ∣ q} (1 - p^{-s}) P_p(p^{-s})` is entire (`P_p` the local polynomial), and
for `Re s > 3` it equals the `L`-series of `b ⍟ e`, where `b(n) = λ_g(n)² 1_{(n,q)=1}` and
`e(n) = 1_{n = □, (n,q)=1}` have nonnegative coefficients: at a good prime
`ζ_p L_p(sym² g) = (∑ λ(p^k)² X^k)(∑ X^{2k})`, by the local Rankin identity
`∑ λ(p^k)² X^k = (1 + X)/((1 - X)(1 - α² X)(1 - β² X))`. Then `F(-2) > 0`
(`LSeries.positive_of_differentiable_of_eqOn`), but `ζ(-2) = 0` gives `F(-2) = 0`.

## Main results

* `AnalyticRankExpDecay.local_rankin_tsum`: the local Rankin identity for `∑ λ(p^k)² X^k`.
* `AnalyticRankExpDecay.euler_identity`:
  `ζ(s) L(s, sym² g) ∏_{p ∣ q} (1 - p^{-s}) P_p(p^{-s}) = L(s, b) L(s, e)` for `Re s > 3`.
* `AnalyticRankExpDecay.rankinPole_of_entire`: the pole, from the entire continuation and the bad-prime root
  bounds.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
-/

@[expose] public section

open Filter Topology Polynomial

open scoped ComplexOrder

namespace AnalyticRankExpDecay

/-! ### The local Rankin identity -/

section LocalRankin

/-- Squares of a sequence satisfying `u_{k+2} = λ u_{k+1} - u_k` satisfy a linear recurrence of
order three. -/
private theorem sq_recurrence {u : ℕ → ℂ} {lam : ℂ} (hrec : ∀ k, u (k + 2) = lam * u (k + 1) - u k)
    (k : ℕ) : u (k + 3) ^ 2 = (lam ^ 2 - 1) * u (k + 2) ^ 2 - (lam ^ 2 - 1) * u (k + 1) ^ 2 +
      u k ^ 2 := by
  have h2 := hrec k
  have h3 := hrec (k + 1)
  rw [h3, h2]
  ring

/-- **The local Rankin identity.** If `u_0 = 1`, `u_1 = λ`, `u_{k+2} = λ u_{k+1} - u_k` and
`∑ u_k² x^k` converges, then `(1 - (λ²-1)x + (λ²-1)x² - x³) ∑ u_k² x^k = 1 + x`. -/
theorem local_rankin_tsum {u : ℕ → ℂ} {lam x : ℂ} (h0 : u 0 = 1) (h1 : u 1 = lam)
    (hrec : ∀ k, u (k + 2) = lam * u (k + 1) - u k)
    (hsum : Summable fun k => u k ^ 2 * x ^ k) :
    (1 - (lam ^ 2 - 1) * x + (lam ^ 2 - 1) * x ^ 2 - x ^ 3) * ∑' k, u k ^ 2 * x ^ k = 1 + x := by
  set f : ℕ → ℂ := fun k => u k ^ 2 * x ^ k with hf
  set T := ∑' k, f k
  have hs1 : Summable fun k => f (k + 1) := (summable_nat_add_iff 1).mpr hsum
  have hs2 : Summable fun k => f (k + 2) := (summable_nat_add_iff 2).mpr hsum
  have hs3 : Summable fun k => f (k + 3) := (summable_nat_add_iff 3).mpr hsum
  have e1 : ∑' k, f (k + 1) = T - f 0 := by
    have := hsum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at this
    linear_combination this
  have e2 : ∑' k, f (k + 2) = T - f 0 - f 1 := by
    have := hsum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    linear_combination this
  have e3 : ∑' k, f (k + 3) = T - f 0 - f 1 - f 2 := by
    have := hsum.sum_add_tsum_nat_add 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at this
    linear_combination this
  have hrec' : (fun k => f (k + 3)) = fun k =>
      (lam ^ 2 - 1) * x * f (k + 2) - (lam ^ 2 - 1) * x ^ 2 * f (k + 1) + x ^ 3 * f k := by
    funext k
    simp only [hf]
    rw [sq_recurrence hrec k]
    ring
  have e3' : ∑' k, f (k + 3) =
      (lam ^ 2 - 1) * x * (T - f 0 - f 1) - (lam ^ 2 - 1) * x ^ 2 * (T - f 0) + x ^ 3 * T := by
    have hA : Summable fun k => (lam ^ 2 - 1) * x * f (k + 2) := hs2.mul_left _
    have hB : Summable fun k => (lam ^ 2 - 1) * x ^ 2 * f (k + 1) := hs1.mul_left _
    have hRP' : Summable fun k => x ^ 3 * f k := hsum.mul_left _
    rw [hrec', (hA.sub hB).tsum_add hRP', hA.tsum_sub hB, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, e2, e1]
  have hf0 : f 0 = 1 := by simp [hf, h0]
  have hf1 : f 1 = lam ^ 2 * x := by simp [hf, h1]
  have hf2 : f 2 = (lam ^ 2 - 1) ^ 2 * x ^ 2 := by
    have := hrec 0
    simp only [zero_add] at this
    simp only [hf, this, h0, h1]
    ring
  rw [e3, hf0, hf1, hf2] at e3'
  linear_combination e3'

/-- With `α + β = λ` and `α β = 1`, the cubic is `(1 - x)(1 - α² x)(1 - β² x)`. -/
theorem rankin_cubic_eq {α β x : ℂ} (hprod : α * β = 1) :
    1 - ((α + β) ^ 2 - 1) * x + ((α + β) ^ 2 - 1) * x ^ 2 - x ^ 3 =
      (1 - x) * (1 - α ^ 2 * x) * (1 - β ^ 2 * x) := by
  linear_combination (-2 * x - (α * β - 1) * x ^ 2 + (α * β + 1) * x ^ 3) * hprod

end LocalRankin

/-! ### The nonnegative coefficients -/

section Arith

open Classical in
/-- `b(n) = λ_g(n)² 1_{(n, q_g) = 1}`. -/
noncomputable def rankinB (g : HolomorphicNewform) (n : ℕ) : ℂ :=
  if Nat.Coprime n (level g) then (((normalizedHeckeCoeff g n) ^ 2 : ℝ) : ℂ) else 0

open Classical in
/-- `e(n) = 1` if `n` is a nonzero square coprime to `q_g`, and `0` otherwise. -/
noncomputable def rankinE (g : HolomorphicNewform) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ Nat.Coprime n (level g) ∧ ∀ p, Even (n.factorization p) then 1 else 0

variable (g : HolomorphicNewform)

theorem rankinB_zero : rankinB g 0 = 0 := by
  unfold rankinB; split_ifs <;> simp [normalizedHeckeCoeff_zero]

theorem rankinB_one : rankinB g 1 = 1 := by
  simp [rankinB, normalizedHeckeCoeff_one]

theorem rankinB_nonneg (n : ℕ) : 0 ≤ rankinB g n := by
  unfold rankinB
  split_ifs
  · exact Complex.zero_le_real.mpr (sq_nonneg _)
  · exact le_rfl

theorem rankinB_mul {m n : ℕ} (h : Nat.Coprime m n) :
    rankinB g (m * n) = rankinB g m * rankinB g n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rankinB_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rankinB_zero]
  by_cases hmq : Nat.Coprime m (level g)
  · by_cases hnq : Nat.Coprime n (level g)
    · have hmn : Nat.Coprime (m * n) (level g) := Nat.coprime_mul_iff_left.mpr ⟨hmq, hnq⟩
      simp only [rankinB, ite_eq_left hmn, ite_eq_left hmq, ite_eq_left hnq]
      have h1 := ofReal_normalizedHeckeCoeff_mul_of_coprime g hm hn h
      have hr : normalizedHeckeCoeff g (m * n) =
          normalizedHeckeCoeff g m * normalizedHeckeCoeff g n := by exact_mod_cast h1
      rw [hr]; push_cast; ring
    · have hmn : ¬ Nat.Coprime (m * n) (level g) := fun h' => hnq (Nat.Coprime.coprime_mul_left h')
      simp [rankinB, hmn, hnq]
  · have hmn : ¬ Nat.Coprime (m * n) (level g) := fun h' => hmq (Nat.Coprime.coprime_mul_right h')
    simp [rankinB, hmn, hmq]

theorem rankinB_norm_le (hRP : RamanujanPetersson) (n : ℕ) (hn : n ≠ 0) :
    ‖rankinB g n‖ ≤ 1 * (n : ℝ) ^ ((3 : ℝ) - 1) := by
  have h1 := abs_normalizedHeckeCoeff_le_card_divisors hRP g (n := n) (by omega)
  have h2 : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h3 : (normalizedHeckeCoeff g n) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have := h1.trans h2
    nlinarith [abs_nonneg (normalizedHeckeCoeff g n), sq_abs (normalizedHeckeCoeff g n)]
  rw [one_mul, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold rankinB
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h3
  · simp

theorem rankinB_prime_pow_good {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) (k : ℕ) :
    rankinB g (p ^ k) = (((normalizedHeckeCoeff g (p ^ k) : ℝ) : ℂ)) ^ 2 := by
  have hcop : Nat.Coprime (p ^ k) (level g) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq)
  simp [rankinB, hcop]

theorem rankinB_prime_pow_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) {k : ℕ} (hk : 0 < k) :
    rankinB g (p ^ k) = 0 := by
  have hcop : ¬ Nat.Coprime (p ^ k) (level g) :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_pow_self p hk.ne') hpq
  simp [rankinB, hcop]

theorem rankinE_zero : rankinE g 0 = 0 := by simp [rankinE]

theorem rankinE_one : rankinE g 1 = 1 := by simp [rankinE]

theorem rankinE_nonneg (n : ℕ) : 0 ≤ rankinE g n := by
  unfold rankinE; split_ifs <;> norm_num

theorem rankinE_norm_le (n : ℕ) : ‖rankinE g n‖ ≤ 1 := by
  unfold rankinE; split_ifs <;> simp

theorem rankinE_mul {m n : ℕ} (h : Nat.Coprime m n) :
    rankinE g (m * n) = rankinE g m * rankinE g n := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rankinE_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rankinE_zero]
  have hfac : (m * n).factorization = m.factorization + n.factorization :=
    Nat.factorization_mul hm.ne' hn.ne'
  have hdisj : ∀ p, m.factorization p = 0 ∨ n.factorization p = 0 := by
    intro p
    by_contra hcon
    push Not at hcon
    have hpm : p ∣ m := Nat.dvd_of_factorization_pos hcon.1
    have hpn : p ∣ n := Nat.dvd_of_factorization_pos hcon.2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors
      (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hcon.1)
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpm hpn
      rwa [Nat.Coprime.gcd_eq_one h] at this
    exact hpp.ne_one (Nat.dvd_one.mp h1)
  have key : (m * n ≠ 0 ∧ Nat.Coprime (m * n) (level g) ∧ ∀ p, Even ((m * n).factorization p)) ↔
      ((m ≠ 0 ∧ Nat.Coprime m (level g) ∧ ∀ p, Even (m.factorization p)) ∧
        (n ≠ 0 ∧ Nat.Coprime n (level g) ∧ ∀ p, Even (n.factorization p))) := by
    rw [hfac, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨-, ⟨hmq, hnq⟩, hev⟩
      refine ⟨⟨hm.ne', hmq, fun p => ?_⟩, ⟨hn.ne', hnq, fun p => ?_⟩⟩
      · rcases hdisj p with h0 | h0
        · rw [h0]; exact ⟨0, rfl⟩
        · simpa [h0] using hev p
      · rcases hdisj p with h0 | h0
        · simpa [h0] using hev p
        · rw [h0]; exact ⟨0, rfl⟩
    · rintro ⟨⟨-, hmq, hevm⟩, ⟨-, hnq, hevn⟩⟩
      exact ⟨Nat.mul_ne_zero hm.ne' hn.ne', ⟨hmq, hnq⟩, fun p => by
        simpa using (hevm p).add (hevn p)⟩
  unfold rankinE
  by_cases h1 : (m ≠ 0 ∧ Nat.Coprime m (level g) ∧ ∀ p, Even (m.factorization p))
  · by_cases h2 : (n ≠ 0 ∧ Nat.Coprime n (level g) ∧ ∀ p, Even (n.factorization p))
    · rw [ite_eq_left (key.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h' => h2 (key.mp h').2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h' => h1 (key.mp h').1), ite_eq_right h1, zero_mul]

theorem rankinE_prime_pow_good {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) (k : ℕ) :
    rankinE g (p ^ k) = if Even k then 1 else 0 := by
  have hcop : Nat.Coprime (p ^ k) (level g) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq)
  have hne : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hev : (∀ r, Even ((p ^ k).factorization r)) ↔ Even k := by
    rw [hp.factorization_pow]
    constructor
    · intro h; simpa using h p
    · intro h r
      by_cases hr : r = p
      · subst hr; simpa using h
      · simp [Ne.symm hr]
  unfold rankinE
  by_cases hk : Even k
  · rw [ite_eq_left ⟨hne, hcop, hev.mpr hk⟩, ite_eq_left hk]
  · rw [ite_eq_right (fun h' => hk (hev.mp h'.2.2)), ite_eq_right hk]

theorem rankinE_prime_pow_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) {k : ℕ} (hk : 0 < k) :
    rankinE g (p ^ k) = 0 := by
  have hcop : ¬ Nat.Coprime (p ^ k) (level g) :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt (dvd_pow_self p hk.ne') hpq
  simp [rankinE, hcop]

end Arith

/-! ### Local factors at `Re s > 3` -/

section Local

theorem term_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) (s : ℂ) :
    LSeries.term F s (p ^ k) = F (p ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), natCast_pow_cpow, Complex.cpow_neg,
    inv_pow, div_eq_mul_inv]

theorem norm_prime_cpow_neg_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 3 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 8 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 8 := by norm_num

/-- `1 - c x ≠ 0` when `‖c‖ ≤ 1` and `‖x‖ < 1`. -/
theorem one_sub_mul_ne_zero_of_norm_le_one {c x : ℂ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ < 1) : 1 - c * x ≠
    0 := by
  intro h
  have h1 : c * x = 1 := by linear_combination -h
  have : ‖c * x‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hx
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

variable (g : HolomorphicNewform)

/-- The Euler factor of `b` at a good prime. -/
theorem tsum_rankinB_good (hRP : RamanujanPetersson) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g)
    {s : ℂ} (hs : 3 < s.re) :
    ∑' k, LSeries.term (rankinB g) s (p ^ k) =
      (1 + (p : ℂ) ^ (-s)) / ((1 - (p : ℂ) ^ (-s)) * (1 - satakeAlpha g p ^ 2 * (p : ℂ) ^ (-s)) *
        (1 - satakeBeta g p ^ 2 * (p : ℂ) ^ (-s))) := by
  set x : ℂ := (p : ℂ) ^ (-s) with hx
  have hx8 := norm_prime_cpow_neg_le hp hs
  set u : ℕ → ℂ := fun k => ((normalizedHeckeCoeff g (p ^ k) : ℝ) : ℂ) with hu
  have hterm : ∀ k, LSeries.term (rankinB g) s (p ^ k) = u k ^ 2 * x ^ k := by
    intro k
    rw [term_prime_pow _ hp, rankinB_prime_pow_good g hp hpq]
  simp_rw [hterm]
  have h0 : u 0 = 1 := by simp [hu, normalizedHeckeCoeff_one]
  have h1 : u 1 = ((normalizedHeckeCoeff g p : ℝ) : ℂ) := by simp [hu]
  have hrec : ∀ k, u (k + 2) = ((normalizedHeckeCoeff g p : ℝ) : ℂ) * u (k + 1) - u k := by
    intro k
    have h := ofReal_normalizedHeckeCoeff_prime_mul g hp (Nat.one_le_pow (k + 1) p hp.pos)
    rw [ite_eq_right hpq, one_mul, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k))] at h
    have e1 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
    have e2 : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [e1, e2] at h
    simpa [hu] using h
  have hsum : Summable fun k => u k ^ 2 * x ^ k := by
    refine Summable.of_norm_bounded (g := fun k => (4 * ‖x‖) ^ k)
      (summable_geometric_of_lt_one (by positivity) (by linarith)) (fun k => ?_)
    have hb := abs_normalizedHeckeCoeff_prime_pow_le hRP g p hp k
    have h2k : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hu' : ‖u k‖ ≤ 2 ^ k := by
      simp only [hu, Complex.norm_real, Real.norm_eq_abs]; linarith
    rw [norm_mul, norm_pow, norm_pow, mul_pow]
    have : ‖u k‖ ^ 2 ≤ (4 : ℝ) ^ k := by
      calc ‖u k‖ ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
        _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    gcongr
  have key := local_rankin_tsum h0 h1 hrec hsum
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  rw [← satakeAlpha_add_satakeBeta_eq g p, rankin_cubic_eq hprod] at key
  obtain ⟨ha, hb⟩ := (hRP.norm_satake_le_one) g p hp
  have hx1 : ‖x‖ < 1 := by linarith
  have hne : (1 - x) * (1 - satakeAlpha g p ^ 2 * x) * (1 - satakeBeta g p ^ 2 * x) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · simpa using one_sub_mul_ne_zero_of_norm_le_one (c := 1) (by simp) hx1
    · exact one_sub_mul_ne_zero_of_norm_le_one
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha) hx1
    · exact one_sub_mul_ne_zero_of_norm_le_one
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) hx1
  rw [eq_div_iff hne, mul_comm]
  exact key

/-- The Euler factor of `b` at a bad prime is `1`. -/
theorem tsum_rankinB_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) (s : ℂ) :
    ∑' k, LSeries.term (rankinB g) s (p ^ k) = 1 := by
  rw [tsum_eq_single 0 (fun k hk => by
    rw [term_prime_pow _ hp, rankinB_prime_pow_bad g hp hpq (Nat.pos_of_ne_zero hk), zero_mul])]
  rw [term_prime_pow _ hp, pow_zero, rankinB_one]; simp

/-- The Euler factor of `e` at a good prime. -/
theorem tsum_rankinE_good {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) {s : ℂ} (hs : 3 < s.re) :
    ∑' k, LSeries.term (rankinE g) s (p ^ k) = (1 - ((p : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  set x : ℂ := (p : ℂ) ^ (-s) with hx
  have hx8 := norm_prime_cpow_neg_le hp hs
  have hterm : ∀ k, LSeries.term (rankinE g) s (p ^ k) = (if Even k then 1 else 0) * x ^ k := by
    intro k
    rw [term_prime_pow _ hp, rankinE_prime_pow_good g hp hpq]
  simp_rw [hterm]
  have hgeom : HasSum (fun j : ℕ => (x ^ 2) ^ j) (1 - x ^ 2)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg x])
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  have hzero : ∀ k ∉ Set.range (fun j : ℕ => 2 * j),
      (if Even k then (1 : ℂ) else 0) * x ^ k = 0 := by
    intro k hk
    have : ¬ Even k := fun ⟨r, hr⟩ => hk ⟨r, show 2 * r = k by omega⟩
    simp [this]
  have hcomp : ((fun k : ℕ => (if Even k then (1 : ℂ) else 0) * x ^ k) ∘ fun j : ℕ => 2 * j) =
      fun j => (x ^ 2) ^ j := by
    funext j
    simp [pow_mul]
  have := (hinj.hasSum_iff hzero).mp (hcomp ▸ hgeom)
  exact this.tsum_eq

/-- The Euler factor of `e` at a bad prime is `1`. -/
theorem tsum_rankinE_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) (s : ℂ) :
    ∑' k, LSeries.term (rankinE g) s (p ^ k) = 1 := by
  rw [tsum_eq_single 0 (fun k hk => by
    rw [term_prime_pow _ hp, rankinE_prime_pow_bad g hp hpq (Nat.pos_of_ne_zero hk), zero_mul])]
  rw [term_prime_pow _ hp, pow_zero, rankinE_one]; simp

end Local

/-! ### The Euler product identity -/

section Assembly

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-- No zero of the symmetric-square local polynomial in the open unit disc at the primes
`p² ∣ q_g`; this is the root condition `HasSymSquareProperties.localRoots`. -/
def SymSquareBadRoots (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2) :
    Prop :=
  ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (z : ℂ), ‖z‖ < 1 →
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0

/-- The local factor of a parameter system at a good prime. -/
theorem localFactorOf_good (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) (s : ℂ) :
    symmetricSquareLocalFactorOf Φ g p s =
      ((1 - satakeAlpha g p ^ 2 * (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s)) *
        (1 - satakeBeta g p ^ 2 * (p : ℂ) ^ (-s)))⁻¹ := by
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  unfold symmetricSquareLocalFactorOf
  rw [dite_eq_left hp, symSquareLocalPolynomial_good hΦ g hp hpq]
  simp [hprod]

/-- The inverse of the local factor is the local polynomial at `p^{-s}`. -/
theorem inv_localFactorOf (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (symmetricSquareLocalFactorOf Φ g p s)⁻¹ =
      haveI : Fact p.Prime := ⟨hp⟩
      ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval ((p : ℂ) ^ (-s)) := by
  unfold symmetricSquareLocalFactorOf
  rw [dite_eq_left hp, inv_inv]

/-- At a bad prime the local polynomial does not vanish in the open unit disc. -/
theorem bad_eval_ne_zero (hΦ : IsFormParameterSystem Φ) (hR : SymSquareBadRoots Φ)
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) {z : ℂ} (hz : ‖z‖ < 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0 := by
  by_cases h2 : p ^ 2 ∣ level g
  · exact hR g p hp h2 z hz
  · exact symSquareLocalRoots_exact hΦ g hp hpq h2 z hz

/-- The bad primes, as a finite set of primes. -/
noncomputable def badPrimeSet (g : HolomorphicNewform) : Finset Nat.Primes :=
  (level g).primeFactors.subtype Nat.Prime

theorem mem_badPrimeSet {g : HolomorphicNewform} {p : Nat.Primes} :
    p ∈ badPrimeSet g ↔ (p : ℕ) ∣ level g := by
  have hq : level g ≠ 0 := by have := g.one_le_q; simp only [level]; omega
  unfold badPrimeSet
  constructor
  · intro h
    exact (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp h)).2.1
  · intro h
    exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, h, hq⟩)

/-- The correction factor `∏_{p ∣ q} (1 - p^{-s}) P_p(p^{-s})`. -/
noncomputable def rankinCorr (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  ∏ p ∈ badPrimeSet g, (1 - ((p : ℕ) : ℂ) ^ (-s)) * (symmetricSquareLocalFactorOf Φ g p s)⁻¹

theorem rankinCorr_differentiable (g : HolomorphicNewform) :
    Differentiable ℂ (rankinCorr Φ g) := by
  unfold rankinCorr
  refine Differentiable.fun_finsetProd fun p _ => ?_
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have hc : Differentiable ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) := fun s =>
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  have he : (fun s => (symmetricSquareLocalFactorOf Φ g p s)⁻¹) = fun s =>
      haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
      ((Φ g (.prime p p.2) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval (((p : ℕ) : ℂ) ^ (-s)) := by
    funext s; exact inv_localFactorOf g p.2 s
  have hd2 : Differentiable ℂ (fun s => (symmetricSquareLocalFactorOf Φ g p s)⁻¹) := by
    rw [he]; exact (Polynomial.differentiable _).comp hc
  exact ((differentiable_const _).sub hc).mul hd2

theorem lseriesSummable_rankinB (hRP : RamanujanPetersson) (g : HolomorphicNewform) {s : ℂ}
    (hs : 3 < s.re) : LSeriesSummable (rankinB g) s :=
  LSeriesSummable_of_le_const_mul_rpow (x := 3) hs ⟨1, fun n hn => rankinB_norm_le g hRP n hn⟩

theorem lseriesSummable_rankinE (g : HolomorphicNewform) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (rankinE g) s :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨1, fun n _ => by
    simpa using rankinE_norm_le g n⟩

private theorem term_one_of_map_one {F : ℕ → ℂ} (h1 : F 1 = 1) (s : ℂ) :
    LSeries.term F s 1 = 1 := by
  rw [LSeries.term_of_ne_zero one_ne_zero, h1, Nat.cast_one, Complex.one_cpow, div_one]

theorem LSeries.term_mul_of_coprime {F : ℕ → ℂ}
    (hF : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'), LSeries.term_of_ne_zero hm.ne',
    LSeries.term_of_ne_zero hn.ne', hF h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    mul_div_mul_comm]

/-- **The Euler product identity**: for `Re s > 3`,
`ζ(s) L(s, sym² g) ∏_{p ∣ q} (1 - p^{-s}) P_p(p^{-s}) = L(s, b) L(s, e)`. -/
theorem euler_identity (hRP : RamanujanPetersson) (hΦ : IsFormParameterSystem Φ)
    (hR : SymSquareBadRoots Φ) (g : HolomorphicNewform) {s : ℂ} (hs : 3 < s.re) :
    riemannZeta s * symmetricSquareEulerProductOf Φ g s * rankinCorr Φ g s =
      LSeries (rankinB g) s * LSeries (rankinE g) s := by
  have hs1 : 1 < s.re := by linarith
  have hB := EulerProduct.eulerProduct_hasProd (f := LSeries.term (rankinB g) s)
    (term_one_of_map_one (rankinB_one g) s)
        (fun h => LSeries.term_mul_of_coprime (rankinB_mul g) s h)
    (lseriesSummable_rankinB hRP g hs).norm (LSeries.term_zero _ _)
  have hE := EulerProduct.eulerProduct_hasProd (f := LSeries.term (rankinE g) s)
    (term_one_of_map_one (rankinE_one g) s)
        (fun h => LSeries.term_mul_of_coprime (rankinE_mul g) s h)
    (lseriesSummable_rankinE g hs1).norm (LSeries.term_zero _ _)
  have hζ := riemannZeta_eulerProduct_hasProd hs1
  have hζ0 := riemannZeta_ne_zero_of_one_lt_re hs1
  set LF : Nat.Primes → ℂ := fun p => symmetricSquareLocalFactorOf Φ g p s with hLF
  set x : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hx
  have hx1 : ∀ p : Nat.Primes, ‖x p‖ < 1 := fun p => by
    have := norm_prime_cpow_neg_le p.2 hs; simp only [hx]; linarith
  have h1x : ∀ p : Nat.Primes, 1 - x p ≠ 0 := fun p => by
    simpa using one_sub_mul_ne_zero_of_norm_le_one (c := 1) (by simp) (hx1 p)
  set c : Nat.Primes → ℂ := fun p => if (p : ℕ) ∣ level g then LF p / (1 - x p) else 1 with hc
  have hcp : HasProd c (∏ p ∈ badPrimeSet g, c p) :=
    hasProd_prod_of_ne_finset_one fun p hp => by
      simp only [hc]; rw [ite_eq_right (fun h => hp (mem_badPrimeSet.mpr h))]
  have htot := ((hB.mul hE).mul (hζ.inv₀ hζ0)).mul hcp
  have hpt : ∀ p : Nat.Primes, (∑' e, LSeries.term (rankinB g) s ((p : ℕ) ^ e)) *
      (∑' e, LSeries.term (rankinE g) s ((p : ℕ) ^ e)) * ((1 - x p)⁻¹)⁻¹ * c p = LF p := by
    intro p
    by_cases hpq : (p : ℕ) ∣ level g
    · rw [tsum_rankinB_bad g p.2 hpq, tsum_rankinE_bad g p.2 hpq, inv_inv]
      simp only [hc, ite_eq_left hpq]
      field_simp [h1x p]
    · rw [tsum_rankinB_good g hRP p.2 hpq hs, tsum_rankinE_good g p.2 hpq hs, inv_inv]
      simp only [hc, ite_eq_right hpq, mul_one, hLF]
      rw [localFactorOf_good hΦ g p.2 hpq]
      obtain ⟨ha, hb⟩ := (hRP.norm_satake_le_one) g p p.2
      have hA : 1 - satakeAlpha g p ^ 2 * x p ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
            (hx1 p)
      have hB' : 1 - satakeBeta g p ^ 2 * x p ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb)
            (hx1 p)
      have hP : 1 + x p ≠ 0 := by
        simpa using one_sub_mul_ne_zero_of_norm_le_one (c := -1) (by simp) (hx1 p)
      have hsq : 1 - x p ^ 2 = (1 - x p) * (1 + x p) := by ring
      simp only [hx] at hA hB' hP hsq h1x ⊢
      rw [hsq]
      field_simp [h1x p, hA, hB', hP]
  have hfun : (fun p : Nat.Primes => (∑' e, LSeries.term (rankinB g) s ((p : ℕ) ^ e)) *
      (∑' e, LSeries.term (rankinE g) s ((p : ℕ) ^ e)) * ((1 - x p)⁻¹)⁻¹ * c p) = LF :=
    funext hpt
  rw [hfun] at htot
  have heul : symmetricSquareEulerProductOf Φ g s =
      LSeries (rankinB g) s * LSeries (rankinE g) s * (riemannZeta s)⁻¹ *
        ∏ p ∈ badPrimeSet g, c p := htot.tprod_eq
  have hCc : (∏ p ∈ badPrimeSet g, c p) * rankinCorr Φ g s = 1 := by
    unfold rankinCorr
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpq := mem_badPrimeSet.mp hp
    have hLF0 : LF p ≠ 0 := by
      intro h0
      have := bad_eval_ne_zero hΦ hR g p.2 hpq (hx1 p)
      rw [← inv_localFactorOf (Φ := Φ) g p.2 s] at this
      exact this (by simp only [hLF] at h0; rw [h0, inv_zero])
    have h1x' : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := h1x p
    have hLF0' : symmetricSquareLocalFactorOf Φ g p s ≠ 0 := hLF0
    simp only [hc, ite_eq_left hpq, hLF, hx]
    field_simp [h1x', hLF0']
  rw [heul]
  calc riemannZeta s * (LSeries (rankinB g) s * LSeries (rankinE g) s * (riemannZeta s)⁻¹ *
        ∏ p ∈ badPrimeSet g, c p) * rankinCorr Φ g s
      = LSeries (rankinB g) s * LSeries (rankinE g) s * (riemannZeta s * (riemannZeta s)⁻¹) *
        ((∏ p ∈ badPrimeSet g, c p) * rankinCorr Φ g s) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hζ0, hCc, mul_one, mul_one]

end Assembly

/-! ### The pole -/

section Pole

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-- `Z(s) = (s - 1) ζ(s)`, extended by `1` at `s = 1`, is entire. -/
theorem zetaResidueFun_differentiable :
    Differentiable ℂ (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) := by
  have hd : DifferentiableOn ℂ (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1)
      (Set.univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hev : (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) =ᶠ[𝓝 s]
        fun s => (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with t ht
      exact Function.update_of_ne ht _ _
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hc : ContinuousAt (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) 1 :=
    continuousAt_update_same.mpr riemannZeta_residue_one
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hd, hc⟩)

/-- **The Rankin–Selberg pole** (Shimura's positivity argument): for every parameter system `Φ`
with entire symmetric-square `L`-functions and no zero of the local polynomials in the open unit
disc at primes `p² ∣ q_g`,
`(s - 1) ζ(s) L(s, sym² Φ g) → L(1, sym² Φ g) ≠ 0` as `s → 1`. -/
theorem rankinPole_of_entire (hRP : RamanujanPetersson) (hΦ : IsFormParameterSystem Φ)
    (hR : SymSquareBadRoots Φ)
    (hEnt : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f)
    (g : HolomorphicNewform) : ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun s : ℂ => (s - 1) * (riemannZeta s * symmetricSquareLOf Φ g s)) (𝓝[≠] 1)
        (𝓝 c) := by
  obtain hex := hEnt g
  set f := symmetricSquareLOf Φ g with hf
  have hfspec : IsSymmetricSquareContinuationOf Φ g f := by
    simp only [hf, symmetricSquareLOf, dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨hfd, hfE⟩ := hfspec
  refine ⟨f 1, ?_, ?_⟩
  · intro h1
    set Z := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 with hZ
    have hZd : Differentiable ℂ Z := zetaResidueFun_differentiable
    set M := dslope f 1 with hM
    have hMd : Differentiable ℂ M := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
    set F : ℂ → ℂ := fun s => Z s * M s * rankinCorr Φ g s with hF
    have hFd : Differentiable ℂ F := (hZd.mul hMd).mul (rankinCorr_differentiable g)
    set a : ℕ → ℂ := LSeries.convolution (rankinB g) (rankinE g) with ha
    have ha0 : 0 ≤ a := by
      intro n
      simp only [ha, LSeries.convolution_def, Pi.zero_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (rankinB_nonneg g _) (rankinE_nonneg g _)
    have ha1 : 0 < a 1 := by
      simp [ha, LSeries.convolution_def, rankinB_one, rankinE_one]
    have habs : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
        (lseriesSummable_rankinB hRP g (s := (y : ℂ)) (by simpa using hy)).convolution
          (lseriesSummable_rankinE g (s := (y : ℂ)) (by simp; linarith))
    have hEq : Set.EqOn F (LSeries a) {s : ℂ | 3 < s.re} := by
      intro s hs
      have hs3 : 3 < s.re := hs
      have hs1 : s ≠ 1 := by intro h; rw [h] at hs3; norm_num at hs3
      have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hZs : Z s = (s - 1) * riemannZeta s := Function.update_of_ne hs1 _ _
      have hMs : M s = (f s - f 1) / (s - 1) := by
        rw [hM, dslope_of_ne _ hs1, slope_def_field]
      rw [ha, LSeries_convolution' (lseriesSummable_rankinB hRP g hs3)
        (lseriesSummable_rankinE g (by linarith)), ← euler_identity hRP hΦ hR g hs3,
        ← hfE s (by linarith)]
      simp only [hF, hZs, hMs, h1, sub_zero]
      field_simp
    have hpos := LSeries.positive_of_differentiable_of_eqOn ha0 ha1 hFd habs hEq (-2)
    have hζ : riemannZeta (-2) = 0 := by
      have := riemannZeta_neg_two_mul_nat_add_one 0
      norm_num at this
      exact this
    have hF2 : F ((-2 : ℝ) : ℂ) = 0 := by
      have hne : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
      simp only [hF, hZ, Function.update_of_ne hne]
      push_cast
      rw [hζ]
      ring
    rw [hF2] at hpos
    exact lt_irrefl _ hpos
  · have hcont : Tendsto f (𝓝[≠] (1 : ℂ)) (𝓝 (f 1)) :=
      (hfd.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
    have := riemannZeta_residue_one.mul hcont
    rw [one_mul] at this
    refine this.congr fun s => ?_
    ring

end Pole

end AnalyticRankExpDecay

end
