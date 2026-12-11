module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.RingTheory.Binomial

public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.Analysis.Complex.Elementary
import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.FullSquare.LogCutoff
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState

/-!
# The finite polynomial of the reciprocal half power as a contour integral

Let `S = badPrimes f`. The finite polynomial `P_X(σ)` (`halfReciprocalPolynomial`) has the
coefficients `μ(n) n^{-σ} Φ(log n / log X)` of the reciprocal half power `L_S(s)^{-1/2}`, cut off
by the logarithmic cutoff `Φ = logCutoff`. This file shows that `P_X(σ)`, evaluated at a
completely multiplicative state `ξ` (`multiplicativeState`), is the integral of the cutoff kernel
`𝒦_X` against the Euler half power of the good primes `H` along a vertical line.

The proof expands each local factor `(1 - α_p u)^{1/2} (1 - β_p u)^{1/2}` by the binomial series
(`hasSum_halfReciprocalLocalCoeff_mul_pow`), multiplies the local expansions into the Dirichlet
series of the coefficients `contourCoeff` (`hasSum_contourCoeff_mul_cpow`, using the Euler product
for multiplicative functions supported on `H`-factored numbers), and then integrates term by term
against the cutoff kernel, whose inversion formula `logCutoff_eq_integral_cutoffKernel` recovers
`Φ(log n / log X)` for each `n`.

## Main results

* `hasSum_contourCoeff_mul_cpow`: the Dirichlet series of `μ(m) ξ_H(m)` sums to
  `exp(-½ log L_H(ξ, w))` for `Re w > 0`.
* `cutoffKernel_line_integrable`: the cutoff kernel is integrable on every line `Re w = a > 0`.
* `halfPolynomial_eval_eq_integral`: `P_X(σ)(ξ)` as `E_S(σ)^{1/2}` times the cutoff integral of
  the reciprocal half power over `H`.
* `halfReciprocalPolynomial_positive_contour`: the exact finite positive-contour identity for
  `P_X(σ)(ξ) · L_H(s)_E^{1/2}`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### Local expansions of the Euler half powers -/

theorem localEulerLogSeries_eq_neg_log_add (f : HolomorphicNewform) (p : ℕ) (z w : ℂ)
    (hα : ‖satakeAlpha f p * (z * (p : ℂ) ^ (-w))‖ < 1)
    (hβ : ‖satakeBeta f p * (z * (p : ℂ) ^ (-w))‖ < 1) :
    localEulerLogSeries f p z w =
      -Complex.log (1 - satakeAlpha f p * (z * (p : ℂ) ^ (-w))) +
        -Complex.log (1 - satakeBeta f p * (z * (p : ℂ) ^ (-w))) := by
  have h := (Complex.hasSum_taylorSeries_neg_log' hα).add (Complex.hasSum_taylorSeries_neg_log' hβ)
  unfold localEulerLogSeries
  rw [← h.tsum_eq]
  congr 1
  funext h
  have hp : (p : ℂ) ^ (-(((h : ℂ) + 1) * w)) = ((p : ℂ) ^ (-w)) ^ (h + 1) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  rw [hp]
  ring

theorem halfBinomial_eq_choose (j : ℕ) : halfBinomial j = Ring.choose (1 / 2 : ℂ) j := by
  rw [Ring.choose_eq_smul, halfBinomial, smul_eq_mul, ← descPochhammer_eval_eq_prod_range,
    div_eq_inv_mul, ← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap,
    descPochhammer_map]

private theorem mem_eball_one {x : ℂ} (hx : ‖x‖ < 1) : x ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ENNReal.ofReal_lt_one.mpr hx

theorem halfBinomial_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j => halfBinomial j * x ^ j) ((1 + x) ^ (1 / 2 : ℂ)) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum
    (y := x) (mem_eball_one hx)
  simp only [zero_add] at h
  convert h using 1
  funext j
  simp [binomialSeries, halfBinomial_eq_choose, mul_comm]

theorem summable_norm_halfBinomial_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun j => ‖halfBinomial j * x ^ j‖) := by
  have hr : x ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (1 / 2 : ℂ)).radius := by
    exact Metric.eball_subset_eball binomialSeries_radius_ge_one (mem_eball_one hx)
  have := (binomialSeries ℂ (1 / 2 : ℂ)).summable_norm_apply hr
  convert this using 2 with j
  simp [binomialSeries, halfBinomial_eq_choose, mul_comm]

theorem exp_neg_half_localEulerLogSeries (f : HolomorphicNewform) (p : ℕ) (z w : ℂ)
    (hα : ‖satakeAlpha f p * (z * (p : ℂ) ^ (-w))‖ < 1)
    (hβ : ‖satakeBeta f p * (z * (p : ℂ) ^ (-w))‖ < 1) :
    Complex.exp (-(1 / 2 : ℂ) * localEulerLogSeries f p z w) =
      (1 - satakeAlpha f p * (z * (p : ℂ) ^ (-w))) ^ (1 / 2 : ℂ) *
        (1 - satakeBeta f p * (z * (p : ℂ) ^ (-w))) ^ (1 / 2 : ℂ) := by
  rw [localEulerLogSeries_eq_neg_log_add f p z w hα hβ,
    Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hα),
    Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hβ), ← Complex.exp_add]
  congr 1
  ring

theorem exp_neg_localEulerLogSeries (f : HolomorphicNewform) (p : ℕ) (z w : ℂ)
    (hα : ‖satakeAlpha f p * (z * (p : ℂ) ^ (-w))‖ < 1)
    (hβ : ‖satakeBeta f p * (z * (p : ℂ) ^ (-w))‖ < 1) :
    Complex.exp (-localEulerLogSeries f p z w) =
      (1 - satakeAlpha f p * (z * (p : ℂ) ^ (-w))) *
        (1 - satakeBeta f p * (z * (p : ℂ) ^ (-w))) := by
  rw [localEulerLogSeries_eq_neg_log_add f p z w hα hβ, neg_add, neg_neg, neg_neg, Complex.exp_add,
    Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hα), Complex.exp_log
        (one_sub_ne_zero_of_norm_lt_one hβ)]

theorem halfReciprocalLocalCoeff_mul_pow (f : HolomorphicNewform) (p j : ℕ) (u : ℂ) :
    halfReciprocalLocalCoeff f p j * u ^ j =
      ∑ ik ∈ Finset.HasAntidiagonal.antidiagonal j,
        (halfBinomial ik.1 * (-(satakeAlpha f p * u)) ^ ik.1) *
          (halfBinomial ik.2 * (-(satakeBeta f p * u)) ^ ik.2) := by
  rw [halfReciprocalLocalCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ik hik => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hik
  rw [← hik, pow_add]
  simp only [neg_mul_eq_neg_mul, mul_pow]
  ring

theorem hasSum_halfReciprocalLocalCoeff_mul_pow (f : HolomorphicNewform) (p : ℕ) (u : ℂ)
    (hα : ‖satakeAlpha f p * u‖ < 1) (hβ : ‖satakeBeta f p * u‖ < 1) :
    HasSum (fun j => halfReciprocalLocalCoeff f p j * u ^ j)
        ((1 - satakeAlpha f p * u) ^ (1 / 2 : ℂ) * (1 - satakeBeta f p * u) ^ (1 / 2 : ℂ)) ∧
      Summable (fun j => ‖halfReciprocalLocalCoeff f p j * u ^ j‖) := by
  have hα' : ‖-(satakeAlpha f p * u)‖ < 1 := by rwa [norm_neg]
  have hβ' : ‖-(satakeBeta f p * u)‖ < 1 := by rwa [norm_neg]
  have h1 := halfBinomial_hasSum hα'
  have h2 := halfBinomial_hasSum hβ'
  have n1 := summable_norm_halfBinomial_mul_pow hα'
  have n2 := summable_norm_halfBinomial_mul_pow hβ'
  simp only [← sub_eq_add_neg] at h1 h2
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm n1 n2
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2
  rw [h1.tsum_eq, h2.tsum_eq] at ht
  simp only [halfReciprocalLocalCoeff_mul_pow]
  refine ⟨?_, hn⟩
  rw [ht]
  exact hn.of_norm.hasSum

/-! ### Multiplicativity -/

theorem halfReciprocalCoeff_zero (f : HolomorphicNewform)
    (S : Finset ℕ) : halfReciprocalCoeff f S 0 = 0 := by
  simp [halfReciprocalCoeff]

theorem halfReciprocalCoeff_one (f : HolomorphicNewform)
    (S : Finset ℕ) : halfReciprocalCoeff f S 1 = 1 := by
  simp [halfReciprocalCoeff]

theorem halfReciprocalLocalCoeff_zero (f : HolomorphicNewform) (p : ℕ) :
    halfReciprocalLocalCoeff f p 0 = 1 := by
  simp [halfReciprocalLocalCoeff, halfBinomial]

private theorem coprime_prod_of_not_mem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) (j : ℕ) : Nat.Coprime (p ^ j) (∏ q ∈ S, q) := by
  refine Nat.Coprime.pow_left j (Nat.Coprime.prod_right fun q hq => ?_)
  exact (Nat.coprime_primes hp (hS q hq)).mpr (fun h => hpS (h ▸ hq))

theorem halfReciprocalCoeff_prime_pow (f : HolomorphicNewform) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (j : ℕ) :
    halfReciprocalCoeff f S (p ^ j) = halfReciprocalLocalCoeff f p j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, halfReciprocalCoeff_one, halfReciprocalLocalCoeff_zero]
  · unfold halfReciprocalCoeff
    rw [ite_eq_left ⟨pow_ne_zero _ hp.ne_zero, coprime_prod_of_not_mem hS hp hpS j⟩,
      Nat.primeFactors_prime_pow hj.ne' hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]

theorem halfReciprocalCoeff_mul (f : HolomorphicNewform) (S : Finset ℕ) {m n : ℕ}
    (hmn : m.Coprime n) :
    halfReciprocalCoeff f S (m * n) = halfReciprocalCoeff f S m * halfReciprocalCoeff f S n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simp [halfReciprocalCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simp [halfReciprocalCoeff_zero]
  have hm' := hm.ne'
  have hn' := hn.ne'
  unfold halfReciprocalCoeff
  by_cases hcm : Nat.Coprime m (∏ p ∈ S, p)
  · by_cases hcn : Nat.Coprime n (∏ p ∈ S, p)
    · have h1 : m ≠ 0 ∧ Nat.Coprime m (∏ p ∈ S, p) := ⟨hm', hcm⟩
      have h2 : n ≠ 0 ∧ Nat.Coprime n (∏ p ∈ S, p) := ⟨hn', hcn⟩
      have h3 : m * n ≠ 0 ∧ Nat.Coprime (m * n) (∏ p ∈ S, p) :=
        ⟨mul_ne_zero hm' hn', Nat.coprime_mul_iff_left.mpr ⟨hcm, hcn⟩⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, Nat.primeFactors_mul hm' hn',
          Finset.prod_union]
      · congr 1
        · apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.factorization_eq_of_coprime_left hmn (by simpa using hp)]
        · apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.factorization_eq_of_coprime_right hmn (by simpa using hp)]
      · exact Nat.Coprime.disjoint_primeFactors hmn
    · have h2 : ¬ (n ≠ 0 ∧ Nat.Coprime n (∏ p ∈ S, p)) := fun h => hcn h.2
      have h3 : ¬ (m * n ≠ 0 ∧ Nat.Coprime (m * n) (∏ p ∈ S, p)) :=
        fun h => hcn (Nat.coprime_mul_iff_left.mp h.2).2
      rw [ite_eq_right h2, mul_zero, ite_eq_right h3]
  · have h1 : ¬ (m ≠ 0 ∧ Nat.Coprime m (∏ p ∈ S, p)) := fun h => hcm h.2
    have h3 : ¬ (m * n ≠ 0 ∧ Nat.Coprime (m * n) (∏ p ∈ S, p)) :=
      fun h => hcm (Nat.coprime_mul_iff_left.mp h.2).1
    rw [ite_eq_right h1, zero_mul, ite_eq_right h3]

/-! ### The finite Euler expansion of the reciprocal half power -/

/-- The state `ξ` restricted to `H` (and `0` off `H`). -/
noncomputable def restrictState (H : Finset ℕ) (xi : ℕ → ℂ) : ℕ → ℂ :=
  fun p => if p ∈ H then xi p else 0

/-- The Dirichlet coefficient `μ(m) ξ_H(m)` of the reciprocal half power over `H`. -/
noncomputable def contourCoeff (f : HolomorphicNewform) (S H : Finset ℕ) (xi : ℕ → ℂ)
    (m : ℕ) : ℂ :=
  halfReciprocalCoeff f S m * multiplicativeState (restrictState H xi) m

theorem norm_satake_mul_lt_one (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : 0 < w.re) :
    ‖satakeAlpha f p * (z * (p : ℂ) ^ (-w))‖ < 1 ∧ ‖satakeBeta f p * (z * (p : ℂ) ^ (-w))‖ < 1 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hu : ‖z * (p : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖(p : ℂ) ^ (-w)‖ ≤ 1 * ‖(p : ℂ) ^ (-w)‖ :=
          mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_natCast_cpow_neg_lt_one hp hw
  constructor
  · rw [norm_mul]
    calc ‖satakeAlpha f p‖ * ‖z * (p : ℂ) ^ (-w)‖ ≤ 1 * ‖z * (p : ℂ) ^ (-w)‖ :=
          mul_le_mul_of_nonneg_right hα (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  · rw [norm_mul]
    calc ‖satakeBeta f p‖ * ‖z * (p : ℂ) ^ (-w)‖ ≤ 1 * ‖z * (p : ℂ) ^ (-w)‖ :=
          mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem contourCoeff_mul (f : HolomorphicNewform) (S H : Finset ℕ) (xi : ℕ → ℂ) (w : ℂ)
    {m n : ℕ} (hmn : m.Coprime n) :
    contourCoeff f S H xi (m * n) * ((m * n : ℕ) : ℂ) ^ (-w) =
      (contourCoeff f S H xi m * (m : ℂ) ^ (-w)) * (contourCoeff f S H xi n * (n : ℂ) ^ (-w)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simp [contourCoeff, halfReciprocalCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simp [contourCoeff, halfReciprocalCoeff_zero]
  unfold contourCoeff
  rw [halfReciprocalCoeff_mul f S hmn, multiplicativeState_mul _ hm.ne' hn.ne', Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
  ring

theorem contourCoeff_prime_pow_mem (f : HolomorphicNewform) {S H : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (xi : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (hpH : p ∈ H)
    (w : ℂ) (j : ℕ) :
    contourCoeff f S H xi (p ^ j) * ((p ^ j : ℕ) : ℂ) ^ (-w) =
      halfReciprocalLocalCoeff f p j * (xi p * (p : ℂ) ^ (-w)) ^ j := by
  unfold contourCoeff
  rw [halfReciprocalCoeff_prime_pow f hS hp hpS, multiplicativeState_prime_pow _ hp, restrictState,
      ite_eq_left hpH, natCast_pow_cpow,
    mul_pow]
  ring

theorem contourCoeff_prime_pow_not_mem (f : HolomorphicNewform) {S H : Finset ℕ}
    (xi : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hpH : p ∉ H) (w : ℂ) {j : ℕ} (hj : j ≠ 0) :
    contourCoeff f S H xi (p ^ j) * ((p ^ j : ℕ) : ℂ) ^ (-w) = 0 := by
  unfold contourCoeff
  rw [multiplicativeState_prime_pow _ hp, restrictState, ite_eq_right hpH, zero_pow hj, mul_zero,
      zero_mul]

theorem contourCoeff_eq_zero_of_not_mem (f : HolomorphicNewform) (S H : Finset ℕ)
    (xi : ℕ → ℂ) {m : ℕ} (hm : m ∉ Nat.factoredNumbers H) : contourCoeff f S H xi m = 0 := by
  unfold contourCoeff
  by_cases h0 : m = 0
  · rw [h0, halfReciprocalCoeff_zero, zero_mul]
  rw [Nat.mem_factoredNumbers] at hm
  push Not at hm
  obtain ⟨q, hq, hqH⟩ := hm h0
  have hqf : q ∈ m.factorization.support := by
    rw [Nat.support_factorization]
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq
  have : multiplicativeState (restrictState H xi) m = 0 := by
    unfold multiplicativeState Finsupp.prod
    apply Finset.prod_eq_zero hqf
    change restrictState H xi q ^ m.factorization q = 0
    rw [restrictState, ite_eq_right hqH]
    exact zero_pow (Finsupp.mem_support_iff.mp hqf)
  rw [this, mul_zero]

theorem hasSum_contourCoeff_mul_cpow (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S H : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ S) (xi : ℕ → ℂ)
    (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun m : ℕ => contourCoeff f S H xi m * (m : ℂ) ^ (-w))
        (Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi w)) ∧
      Summable (fun m : ℕ => ‖contourCoeff f S H xi m * (m : ℂ) ^ (-w)‖) := by
  set F : ℕ → ℂ := fun m => contourCoeff f S H xi m * (m : ℂ) ^ (-w) with hF
  have hF1 : F 1 = 1 := by simp [F, contourCoeff, halfReciprocalCoeff_one, multiplicativeState_one]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n := fun hmn =>
    contourCoeff_mul f S H xi w hmn
  have hloc : ∀ p ∈ H, HasSum (fun n => F (p ^ n))
      (Complex.exp (-(1 / 2 : ℂ) * localEulerLogSeries f p (xi p) w)) ∧
      Summable (fun n => ‖F (p ^ n)‖) := by
    intro p hpH
    obtain ⟨hp, hpS⟩ := hH p hpH
    obtain ⟨hα, hβ⟩ := norm_satake_mul_lt_one hRP f hp (hxi p hpH) hw
    have he : (fun n => F (p ^ n)) =
        fun n => halfReciprocalLocalCoeff f p n * (xi p * (p : ℂ) ^ (-w)) ^ n := by
      funext n
      exact contourCoeff_prime_pow_mem f hS xi hp hpS hpH w n
    have hn : (fun n => ‖F (p ^ n)‖) =
        fun n => ‖halfReciprocalLocalCoeff f p n * (xi p * (p : ℂ) ^ (-w)) ^ n‖ := by
      funext n
      rw [congrFun he n]
    rw [hn, he, exp_neg_half_localEulerLogSeries f p (xi p) w hα hβ]
    exact hasSum_halfReciprocalLocalCoeff_mul_pow f p _ hα hβ
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖F (p ^ n)‖) := by
    intro p hp
    by_cases hpH : p ∈ H
    · exact (hloc p hpH).2
    · apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      rw [Finset.mem_singleton] at hn
      simp only [F]
      rw [contourCoeff_prime_pow_not_mem f xi hp hpH w hn, norm_zero]
  obtain ⟨hs, hh⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hF1 hmul hsum H
  have hprod : ∏ p ∈ H with p.Prime, ∑' n : ℕ, F (p ^ n) =
      Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi w) := by
    rw [Finset.filter_true_of_mem
        (fun p hp => (hH p hp).1), goodEulerLog, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun p hp => (hloc p hp).1.tsum_eq
  rw [hprod] at hh
  have hsupp : Function.support F ⊆ (Nat.factoredNumbers H) := by
    intro m hm
    by_contra hmH
    apply hm
    simp only [F]
    rw [contourCoeff_eq_zero_of_not_mem f S H xi hmH, zero_mul]
  have hsupp' : Function.support (fun m => ‖F m‖) ⊆ (Nat.factoredNumbers H) := by
    intro m hm
    apply hsupp
    intro h
    apply hm
    simp [h]
  refine ⟨(hasSum_subtype_iff_of_support_subset hsupp).mp hh, ?_⟩
  exact ((hasSum_subtype_iff_of_support_subset hsupp').mp hs.hasSum).summable

/-! ### The cutoff kernel on vertical lines -/

private theorem line_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private theorem cutoffKernel_line_continuous (X : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold cutoffKernel
  exact (cutoffTransform_continuous.comp (by fun_prop)).div (by fun_prop) (line_ne_zero ha)

private theorem cutoffKernel_line_bound {X a : ℝ} (hX : 1 < X) (ha : 0 < a) :
    ∃ B : ℝ, ∀ t : ℝ, ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B * (1 + (Real.log X * t) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := cutoffTransform_decay 2
  have hL : 0 < Real.log X := Real.log_pos hX
  refine ⟨|C| * Real.exp (a * Real.log X) / a, fun t => ?_⟩
  set L := Real.log X
  set w : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := w * (L : ℂ)
  have hzre : z.re = a * L := by simp [z, w]
  have hzim : z.im = t * L := by simp [z, w]
  have hmax : max (z.re / 2) z.re = a * L := by
    rw [hzre]; exact max_eq_right (by nlinarith)
  have hw : a ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    have hre : w.re = a := by simp [w]
    rw [hre, abs_of_pos ha] at this
    exact this
  have hz : |L * t| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rwa [hzim, mul_comm] at this
  have hpow : (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) ≤ (1 + (L * t) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    apply inv_anti₀ (by positivity)
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    have : (L * t) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    nlinarith
  have hF : ‖cutoffTransform z‖ ≤ |C| * Real.exp (a * L) * (1 + (L * t) ^ 2)⁻¹ := by
    calc ‖cutoffTransform z‖ ≤ C * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) :=
          hC z
      _ ≤ |C| * Real.exp (a * L) * (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) := by
          rw [hmax]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (a * L) * (1 + (L * t) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  change ‖cutoffTransform z / w‖ ≤ _
  rw [norm_div]
  calc ‖cutoffTransform z‖ / ‖w‖ ≤ ‖cutoffTransform z‖ / a :=
        div_le_div_of_nonneg_left (norm_nonneg _) ha hw
    _ ≤ (|C| * Real.exp (a * L) * (1 + (L * t) ^ 2)⁻¹) / a :=
        div_le_div_of_nonneg_right hF ha.le
    _ = |C| * Real.exp (a * L) / a * (1 + (L * t) ^ 2)⁻¹ := by ring

theorem cutoffKernel_line_integrable {X a : ℝ} (hX : 1 < X) (ha : 0 < a) :
    Integrable (fun t : ℝ => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨B, hB⟩ := cutoffKernel_line_bound hX ha
  have hL : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  exact Integrable.mono' ((integrable_inv_one_add_sq.comp_mul_left' hL).const_mul B)
    (cutoffKernel_line_continuous X ha).aestronglyMeasurable (ae_of_all _ hB)

/-! ### The finite polynomial as a contour integral -/

/-- Every prime factor of `n < X` with `μ(n) ≠ 0` lies in `H`. -/
private theorem primeFactors_mem_of_halfReciprocalCoeff_ne_zero (f : HolomorphicNewform)
    {H : Finset ℕ} {X : ℝ}
    (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H) {n : ℕ} (hnX : (n : ℝ) < X)
    (hn : halfReciprocalCoeff f (badPrimes f) n ≠ 0) : ∀ q ∈ n.primeFactors, q ∈ H := by
  intro q hq
  have hcond : n ≠ 0 ∧ Nat.Coprime n (∏ p ∈ badPrimes f, p) := by
    by_contra h
    exact hn (by rw [halfReciprocalCoeff, ite_eq_right h])
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  apply hXH
  unfold goodPrimePrefix
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hqp.two_le, ?_⟩, hqp, ?_⟩
  · apply Nat.le_floor
    have : (q : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hcond.1) hqn
    linarith
  · intro hqS
    have h1 : q ∣ ∏ p ∈ badPrimes f, p := Finset.dvd_prod_of_mem _ hqS
    have h2 := Nat.dvd_one.mp (hcond.2 ▸ Nat.dvd_gcd hqn h1)
    exact hqp.one_lt.ne' h2

theorem halfReciprocalCoeff_mul_multiplicativeState_eq (f : HolomorphicNewform) {H : Finset ℕ}
    {X : ℝ} (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H) (xi : ℕ → ℂ) {n : ℕ}
    (hnX : (n : ℝ) < X) :
    halfReciprocalCoeff f (badPrimes f) n * multiplicativeState xi n =
      contourCoeff f (badPrimes f) H xi n := by
  unfold contourCoeff
  by_cases hn : halfReciprocalCoeff f (badPrimes f) n = 0
  · rw [hn, zero_mul, zero_mul]
  congr 1
  unfold multiplicativeState
  apply Finsupp.prod_congr
  intro q hq
  rw [Nat.support_factorization] at hq
  rw [restrictState, ite_eq_left
      (primeFactors_mem_of_halfReciprocalCoeff_ne_zero f hXH hnX hn q hq)]

/-- The index set of `P_X(σ)`. -/
noncomputable def halfIndex (X : ℝ) : Finset ℕ :=
  (Finset.Ico 1 (Nat.ceil X)).filter (fun n : ℕ => (n : ℝ) < X)

theorem finitePolynomialEval_halfReciprocalPolynomial (f : HolomorphicNewform)
    (S : Finset ℕ) (eta : ℕ → ℂ) (σ X : ℝ) (xi : ℕ → ℂ) :
    finitePolynomialEval (halfReciprocalPolynomial f S eta σ X) xi =
      ∑ n ∈ halfIndex X, ((Real.sqrt (fixedReciprocal f S eta σ) : ℝ) : ℂ) *
        halfReciprocalCoeff f S n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) * xi n := by
  classical
  set v : ℕ → ℂ := fun n => ((Real.sqrt (fixedReciprocal f S eta σ) : ℝ) : ℂ) *
    halfReciprocalCoeff f S n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
    ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) with hv
  have hP : halfReciprocalPolynomial f S eta σ X = ∑ n ∈ halfIndex X, Finsupp.single n (v n) := by
    rfl
  have happ : ∀ m, halfReciprocalPolynomial f S eta σ X m = if m ∈ halfIndex X then v m else 0 := by
    intro m
    rw [hP, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hsupp : (halfReciprocalPolynomial f S eta σ X).support ⊆ halfIndex X := by
    intro m hm
    rw [Finsupp.mem_support_iff, happ] at hm
    by_contra h
    exact hm (ite_eq_right h)
  unfold finitePolynomialEval
  rw [Finset.sum_subset hsupp]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [happ, ite_eq_left hn]
  · intro n _ hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

theorem contourCoeff_zero (f : HolomorphicNewform) (S H : Finset ℕ) (xi : ℕ → ℂ) :
    contourCoeff f S H xi 0 = 0 := by
  rw [contourCoeff, halfReciprocalCoeff_zero, zero_mul]

theorem logCutoff_eq_zero_of_le {X : ℝ} (hX : 1 < X) {m : ℕ} (hm : X ≤ (m : ℝ)) :
    logCutoff (Real.log m / Real.log X) = 0 := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have h1 : 1 ≤ Real.log m / Real.log X := by
    rw [le_div_iff₀ hL, one_mul]
    exact Real.log_le_log (by linarith) hm
  unfold logCutoff
  rw [ite_eq_right (not_lt.mpr h1)]

private theorem contour_integral_eq (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S H : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ S) (xi : ℕ → ℂ)
    (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) {X a σ : ℝ} (hX : 1 < X) (ha : 0 < a) (hσ : 0 < σ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) *
          goodEulerLog f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ halfIndex X, contourCoeff f S H xi n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) := by
  set K : ℝ → ℂ := fun t => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) with hK
  set w : ℝ → ℂ := fun t => (σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I with hw
  set c : ℕ → ℂ := contourCoeff f S H xi with hc
  have hwre : ∀ t, 0 < (w t).re := fun t => by simp [w]; linarith
  have hw0 : ∀ t, -(w t) ≠ 0 := fun t h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.zero_re] at this
    linarith [hwre t]
  have hexp : ∀ t, Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t)) =
      ∑' m : ℕ, c m * (m : ℂ) ^ (-(w t)) := fun t =>
    ((hasSum_contourCoeff_mul_cpow hRP f hS hH xi hxi (hwre t)).1.tsum_eq).symm
  set w0 : ℂ := ((σ + a : ℝ) : ℂ) with hw0def
  have hw0re : 0 < w0.re := by simp [w0]; linarith
  have hs0 := (hasSum_contourCoeff_mul_cpow hRP f hS hH xi hxi hw0re).2
  set G : ℕ → ℝ → ℂ := fun m t => K t * (c m * (m : ℂ) ^ (-(w t))) with hG
  have hnorm : ∀ m t, ‖G m t‖ = ‖K t‖ * ‖c m * (m : ℂ) ^ (-w0)‖ := by
    intro m t
    simp only [G, norm_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c, contourCoeff_zero]
    · rw [Complex.norm_natCast_cpow_of_pos hm, Complex.norm_natCast_cpow_of_pos hm]
      simp [w, w0]
  have hKint : Integrable K := cutoffKernel_line_integrable hX ha
  have hKcont : Continuous K := cutoffKernel_line_continuous X ha
  have hcont : ∀ m, Continuous (G m) := by
    intro m
    refine hKcont.mul (continuous_const.mul ?_)
    exact Continuous.const_cpow (by fun_prop) (Or.inr hw0)
  have hint : ∀ m, Integrable (G m) := fun m =>
    Integrable.mono' (hKint.norm.mul_const _) (hcont m).aestronglyMeasurable
      (ae_of_all _ fun t => (hnorm m t).le)
  have hsum : Summable fun m => ∫ t, ‖G m t‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact hs0.mul_left _
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hinteg : (fun t => K t * Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t))) =
      fun t => ∑' m, G m t := by
    funext t
    rw [hexp t, ← tsum_mul_left]
  have hterm : ∀ m, ∫ t, G m t = (2 * (Real.pi : ℂ)) *
      (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [G, c, contourCoeff_zero]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hsplit : ∀ t, G m t = (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ)) *
        (K t * (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) := by
      intro t
      have h1 : -(w t) = -(σ : ℂ) + -((a : ℂ) + (t : ℂ) * Complex.I) := by simp [w]; ring
      have h2 : (((m : ℝ) ^ (-σ) : ℝ) : ℂ) = (m : ℂ) ^ (-(σ : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg m)]
        push_cast
        rfl
      simp only [G]
      rw [h1, Complex.cpow_add _ _ hm0, h2]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hinv := logCutoff_eq_integral_cutoffKernel hX ha hm
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    simp only [K]
    calc c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        = c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * ((2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ)) *
          ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)))) := by
          rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel hpi, one_mul]
      _ = _ := by rw [← hinv]; ring
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, K t * Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t)) = _
  rw [hinteg, ← hswap]
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hfin : ∀ m ∉ halfIndex X, c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ) = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [c, contourCoeff_zero]
    have hXm : X ≤ (m : ℝ) := by
      by_contra hlt
      push Not at hlt
      apply hm
      unfold halfIndex
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hm1, Nat.lt_ceil.mpr hlt⟩, hlt⟩
    rw [logCutoff_eq_zero_of_le hX hXm]
    simp
  rw [tsum_eq_sum hfin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The finite polynomial `P_X(σ)` at a state, as the cutoff integral of the reciprocal half
power over `H`. -/
theorem halfPolynomial_eval_eq_integral (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ badPrimes f)
    (X a : ℝ) (hX : 1 < X) (ha : 0 < a) (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H)
    (σ : ℝ) (hσ : 0 < σ) (xi : ℕ → ℂ) (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) :
    finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState xi) =
      ((Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) : ℝ) : ℂ) *
        ((((1 / (2 * Real.pi) : ℝ)) : ℂ) *
          ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (-(1 / 2 : ℂ) *
              goodEulerLog f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I))) := by
  rw [contour_integral_eq hRP f (fun _ => f.prime_of_mem_badPrimes) hH xi hxi hX ha hσ,
    finitePolynomialEval_halfReciprocalPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnX : (n : ℝ) < X := (Finset.mem_filter.mp hn).2
  rw [← halfReciprocalCoeff_mul_multiplicativeState_eq f hXH xi hnX]
  ring

/-- Exact finite positive-contour identity: let `X > 1`, `a > 0`, and let `H` be a finite set of
primes outside `S` containing every good prime `≤ X` (`goodPrimePrefix S X`). For `σ > 0`,
`Re s > 0` and every state `ξ` with values in `{-1, 0, 1}` at the primes of `H`,
`P_X(σ)(ξ) · L_H(s)_E^{1/2} = E_S(σ)^{1/2} L_S(s)_E^{1/2} · (1/2π) ∫_ℝ 𝒦_X(a + it)
  (L_H^∘(s) / L_H^∘(σ + a + it))_E^{1/2} dt`,
where the Euler half power of the ratio is the quotient of the Euler half powers
(`eulerHalfPower`). The fixed class state `eta` is arbitrary (it enters both sides through the
common factors only). -/
theorem halfReciprocalPolynomial_positive_contour (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (eta : ℕ → ℂ) (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ badPrimes f)
    (X a : ℝ) (hX : 1 < X) (ha : 0 < a) (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H)
    (σ : ℝ) (hσ : 0 < σ) (s : ℂ)
    (xi : ℕ → ℂ) (hxi : ∀ p ∈ H, xi p ∈ ({-1, 0, 1} : Set ℂ)) :
    finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState xi) * finiteEulerHalf f (badPrimes f) H eta xi s =
      ((Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) : ℝ) : ℂ) *
        fixedEulerHalf f (badPrimes f) eta s *
        (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
        ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
          (eulerHalfPower f H xi s /
            eulerHalfPower f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [halfPolynomial_eval_eq_integral hRP f eta H hH X a hX ha hXH σ hσ xi
    (fun p hp => norm_le_one_of_mem_states (hxi p hp))]
  have hint : (fun t : ℝ => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
      (eulerHalfPower f H xi s /
        eulerHalfPower f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I))) =
      fun t : ℝ => eulerHalfPower f H xi s * (cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) *
          goodEulerLog f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I))) := by
    funext t
    rw [eulerHalfPower, eulerHalfPower, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
    ring
  rw [hint, integral_const_mul, finiteEulerHalf]
  ring

end AnalyticRankExpDecay

end
