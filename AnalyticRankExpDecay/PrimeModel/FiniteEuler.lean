module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.Divisors.Basic
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Finite Euler products: the fixed reciprocal, the small numerator and the logarithmic remainder

Three estimates of the prime model at a newform `f` with bad primes `S`. The fixed reciprocal
`E_S(σ) = ∏_{p ∈ S} Q_{f,p}(η_p p^{-σ})` is a positive real number for `σ > 0`. For a state `ξ`
and `y ≥ 5`, the truncated numerator `N_y` (the coefficients `λ_f(n) n^{-σ} ξ(n)` over
`y`-smooth `n` with `Ω(n) ≤ n_y`) times the truncated reciprocal product is `1 + O(e^{-c n_y})`:
both are the truncations of the finite Euler product `∏_{p ≤ y} Q_{f,p} Q_{f,p}⁻¹ = 1`, written
over exponent vectors of smooth numbers. Finally the product `T_n(x) T_n(-x)` of Taylor
polynomials of `exp` is computed exactly for even `n`, and the local logarithmic remainder beyond
the quadratic terms is `O(1/y)` on `y < p ≤ z`.

## Main results

* `fixedReciprocal_pos`, `sqrt_fixedReciprocal_mul_fixedEulerHalf`: `E_S(σ) > 0` and
  `√E_S(σ) · L_S(σ)^{1/2} = 1`.
* `smallNumerator_mul_smallReciprocalProduct_sub_one_le`: the small numerator error
  `|N_y Q_{≤y} - 1| ≤ (4/5) exp(-(log(5/4) - 3/16) n_y)`.
* `taylorSum_mul_taylorSum_neg`: `T_n(x) T_n(-x) = 1 + ∑_{n/2 < l ≤ n} x^{2l} / (l n! (2l-n-1)!)`
  for even `n`.
* `localLogRemainder_norm_le`: the logarithmic remainder is `O(1/y)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The fixed reciprocal factor is a positive real -/

/-- A finite product of positive reals, given as complex numbers, is a positive real. -/
private theorem prod_eq_ofReal_pos {S : Finset ℕ} {v : ℕ → ℂ}
    (hv : ∀ p ∈ S, ∃ r : ℝ, 0 < r ∧ v p = (r : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ ∏ p ∈ S, v p = (r : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨r, hr, hra⟩ := hv a (Finset.mem_insert_self a S)
    obtain ⟨t, ht, htS⟩ := ih (fun p hp => hv p (Finset.mem_insert_of_mem hp))
    refine ⟨r * t, mul_pos hr ht, ?_⟩
    rw [Finset.prod_insert ha, hra, htS, Complex.ofReal_mul]

/-- `L_S(σ)⁻¹ = ∏_{p ∈ S} Q_{f,p}(η_p p^{-σ})` is a positive real number. -/
private theorem fixedEulerFactor_inv_eq_pos (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 0 < sigma) :
    ∃ r : ℝ, 0 < r ∧ (fixedEulerFactor f S eta (sigma : ℂ))⁻¹ = (r : ℂ) := by
  rw [fixedEulerFactor, ← Finset.prod_inv_distrib]
  simp only [inv_inv]
  exact prod_eq_ofReal_pos fun p hp =>
    reciprocalLocalPolynomial_eval_pos hRP f (hS p hp) hsigma (heta p hp)

/-- For a finite set `S` of primes, prescribed states `η_p ∈ {-1, 0, 1}` for `p ∈ S`, and real
`σ > 0`, the fixed reciprocal factor satisfies `E_S(σ) > 0`. -/
theorem fixedReciprocal_pos (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    {sigma : ℝ} (hsigma : 0 < sigma) :
    0 < fixedReciprocal f S eta sigma := by
  obtain ⟨r, hr, hrS⟩ := fixedEulerFactor_inv_eq_pos hRP f S hS eta heta hsigma
  rw [fixedReciprocal, hrS, Complex.ofReal_re]
  exact hr

/-- For a finite set `S` of primes, prescribed states `η_p ∈ {-1, 0, 1}` for `p ∈ S`, and real
`σ > 0`, `(√E_S(σ) : ℂ) · L_S(σ)_E^{1/2} = 1`, where the square root is `Real.sqrt`. -/
theorem sqrt_fixedReciprocal_mul_fixedEulerHalf (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 0 < sigma) :
    ((Real.sqrt (fixedReciprocal f S eta sigma) : ℝ) : ℂ) * fixedEulerHalf f S eta (sigma : ℂ) =
      1 := by
  obtain ⟨r, hr, hrS⟩ := fixedEulerFactor_inv_eq_pos hRP f S hS eta heta hsigma
  have hE : fixedReciprocal f S eta sigma = r := by
    rw [fixedReciprocal, hrS, Complex.ofReal_re]
  set T := ∑ p ∈ S, localEulerLogSeries f p (eta p) (sigma : ℂ) with hT
  have hTim : T.im = 0 := by
    rw [hT, Complex.im_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases heta p hp with h | h | h <;> rw [h]
    · simpa using localEulerLogSeries_im f p (-1) sigma
    · simpa using localEulerLogSeries_im f p 0 sigma
    · simpa using localEulerLogSeries_im f p 1 sigma
  have hTre : T = (T.re : ℂ) := Complex.ext (by simp) (by simp [hTim])
  have hexpT : Complex.exp T = fixedEulerFactor f S eta (sigma : ℂ) := by
    rw [hT, Complex.exp_sum, fixedEulerFactor]
    exact Finset.prod_congr rfl fun p hp =>
      exp_localEulerLogSeries_state hRP f (hS p hp) (heta p hp) hsigma
  have hL : fixedEulerFactor f S eta (sigma : ℂ) = ((r : ℂ))⁻¹ := inv_eq_iff_eq_inv.mp hrS
  have hexpre : Real.exp T.re = r⁻¹ := by
    rw [hL, hTre, ← Complex.ofReal_exp, ← Complex.ofReal_inv] at hexpT
    exact_mod_cast hexpT
  rw [hE, fixedEulerHalf, ← hT, hTre,
    show (1 / 2 : ℂ) * (T.re : ℂ) = ((T.re / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.exp_half, hexpre,
    ← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one, Complex.ofReal_one]

/-! ### The small numerator error -/

/-- `∑_{i < K} (i + 1) r^i ≤ (1 - r)^{-2}` for `0 ≤ r < 1`. -/
private theorem sum_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ i ∈ Finset.range K, ((i : ℝ) + 1) * r ^ i ≤ ((1 - r) ^ 2)⁻¹ := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one hr0 hr1)
  have heq : r / (1 - r) ^ 2 + (1 - r)⁻¹ = ((1 - r) ^ 2)⁻¹ := by
    have : (1 - r) ≠ 0 := by linarith
    field_simp
    ring
  rw [heq] at h
  refine le_trans (le_of_eq ?_) (sum_le_hasSum (Finset.range K) (fun i _ => by positivity) h)
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑_{n=1}^{N} n^{-1/2} ≤ 2 √N`. -/
private theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Real.sqrt n)⁻¹ ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have ht0 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
    have ht2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = N + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hst : Real.sqrt N ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have key : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt N := by
      rw [inv_eq_one_div, div_le_iff₀ ht0]
      nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hst)]
    linarith

/-- `(1 + q)² (1 - 5q/4)^{-2} ≤ e^{12 q}` for `0 ≤ q`, `q² ≤ 1/2`. -/
private theorem one_add_sq_mul_inv_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ^ 2 ≤ 1 / 2) :
    (1 + q) ^ 2 * ((1 - 5 / 4 * q) ^ 2)⁻¹ ≤ Real.exp (12 * q) := by
  have hq1 : q ≤ 3 / 4 := by nlinarith
  have hpos : 0 < 1 - 5 / 4 * q := by linarith
  have h3 : q ^ 3 ≤ q / 2 := by
    have := mul_le_mul_of_nonneg_left hq2 hq0; nlinarith
  have h4 : q ^ 4 ≤ 1 / 4 := by
    have := mul_le_mul hq2 hq2 (sq_nonneg q) (by norm_num); nlinarith
  have h5 : q ^ 5 ≤ q / 4 := by
    have := mul_le_mul_of_nonneg_left h4 hq0; nlinarith
  have hg : 0 ≤ 15 / 4 + 15 / 4 * q - 5 / 2 * q ^ 2 - 15 / 2 * q ^ 3 - 21 / 4 * q ^ 4 -
      5 / 4 * q ^ 5 := by linarith
  have hpoly : 1 ≤ (1 - 5 / 4 * q) * (1 + q) ^ 5 := by
    nlinarith [mul_nonneg hq0 hg]
  have hexp : (1 + q) ^ 6 ≤ Real.exp (6 * q) := by
    rw [show 6 * q = ((6 : ℕ) : ℝ) * q by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) 6
  have h1 : (1 + q) * (1 - 5 / 4 * q)⁻¹ ≤ Real.exp (6 * q) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    calc 1 + q ≤ (1 + q) * ((1 - 5 / 4 * q) * (1 + q) ^ 5) :=
          le_mul_of_one_le_right (by linarith) hpoly
      _ = (1 + q) ^ 6 * (1 - 5 / 4 * q) := by ring
      _ ≤ Real.exp (6 * q) * (1 - 5 / 4 * q) := by gcongr
  have h0 : 0 ≤ (1 + q) * (1 - 5 / 4 * q)⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 hpos.le)
  calc (1 + q) ^ 2 * ((1 - 5 / 4 * q) ^ 2)⁻¹ = ((1 + q) * (1 - 5 / 4 * q)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow]
    _ ≤ Real.exp (6 * q) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = Real.exp (12 * q) := by rw [← Real.exp_nat_mul]; ring_nf

/-! #### Smooth numbers from exponent vectors -/

/-- `∏_{p ∈ P} p^{e_p}` for an exponent vector `e` on `P`. -/
private def smoothOf (P : Finset ℕ) (e : P → ℕ) : ℕ := ∏ p : P, (p : ℕ) ^ e p

private theorem smoothOf_factorization_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (e : P → ℕ) :
    (smoothOf P e).factorization = ∑ p : P, Finsupp.single (p : ℕ) (e p) := by
  rw [smoothOf, Nat.factorization_prod (S := Finset.univ) (g := fun p : P => (p : ℕ) ^ e p)
    (fun p _ => pow_ne_zero _ (hP p p.2).ne_zero)]
  exact Finset.sum_congr rfl fun p _ => (hP p p.2).factorization_pow

private theorem smoothOf_factorization_apply {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (e : P → ℕ)
    (p : P) : (smoothOf P e).factorization p = e p := by
  classical
  rw [smoothOf_factorization_eq hP, Finset.sum_apply', Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, ite_eq_right]
    exact fun h => hb (Subtype.ext h)
  · simp

private theorem totalPrimeDegree_smoothOf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (e : P → ℕ) :
    totalPrimeDegree (smoothOf P e) = ∑ p : P, e p := by
  rw [totalPrimeDegree, smoothOf_factorization_eq hP,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Finset.sum_congr rfl fun p _ => Finsupp.sum_single_index rfl

private theorem mem_of_prime_dvd_smoothOf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (e : P → ℕ)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ smoothOf P e) : q ∈ P := by
  obtain ⟨p, _, hp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  have := (Nat.prime_dvd_prime_iff_eq hq (hP p p.2)).mp (hq.dvd_of_dvd_pow hp)
  rw [this]
  exact p.2

private theorem smoothOf_le {P : Finset ℕ} {b : ℕ} (hPle : ∀ p ∈ P, p ≤ b) (e : P → ℕ) :
    smoothOf P e ≤ b ^ ∑ p : P, e p := by
  rw [smoothOf, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p _ => Nat.pow_le_pow_left (hPle p p.2) _

private theorem prod_pow_factorization_eq {P : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ P) : ∏ p ∈ P, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hsub fun p _ hp => by rw [factorization_eq_zero_of_notMem hp, pow_zero]]
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private theorem sum_factorization_eq {P : Finset ℕ} {n : ℕ} (hsub : n.primeFactors ⊆ P) :
    ∑ p ∈ P, n.factorization p = totalPrimeDegree n := by
  rw [← Finset.sum_subset hsub fun p _ hp => factorization_eq_zero_of_notMem hp, totalPrimeDegree,
    Finsupp.sum, Nat.support_factorization]

private theorem factorization_le_totalPrimeDegree (n p : ℕ) :
    n.factorization p ≤ totalPrimeDegree n := by
  by_cases hp : p ∈ n.primeFactors
  · rw [← sum_factorization_eq (subset_refl _)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
  · rw [factorization_eq_zero_of_notMem hp]
    exact Nat.zero_le _

/-- The local coefficient `λ_f(p^i) (ξ_p p^{-σ})^i`. -/
private noncomputable def localCoeff (f : HolomorphicNewform) (xi : ℕ → ℂ) (sigma : ℝ) (p i : ℕ) :
    ℂ :=
  ((normalizedHeckeCoeff f (p ^ i) : ℝ) : ℂ) * (xi p * (p : ℂ) ^ (-(sigma : ℂ))) ^ i

private theorem localCoeff_zero (f : HolomorphicNewform) (xi : ℕ → ℂ) (sigma : ℝ) (p : ℕ) :
    localCoeff f xi sigma p 0 = 1 := by
  simp [localCoeff, normalizedHeckeCoeff_one]

/-- Multiplicativity of the numerator coefficient over a set of primes containing the prime
factors. -/
private theorem coeff_eq_prod_localCoeff (f : HolomorphicNewform)
    (xi : ℕ → ℂ) (sigma : ℝ) {P : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hsub : n.primeFactors ⊆ P) :
    (normalizedHeckeCoeff f n : ℂ) * (((n : ℝ) ^ (-sigma) : ℝ) : ℂ) * multiplicativeState xi n =
      ∏ p ∈ P, localCoeff f xi sigma p (n.factorization p) := by
  have hext : ∀ p ∈ P, p ∉ n.primeFactors → localCoeff f xi sigma p (n.factorization p) = 1 :=
    fun p _ hp => by rw [factorization_eq_zero_of_notMem hp, localCoeff_zero]
  rw [← Finset.prod_subset hsub hext]
  have hlam : (normalizedHeckeCoeff f n : ℂ) =
      ∏ p ∈ n.primeFactors, ((normalizedHeckeCoeff f (p ^ n.factorization p) : ℝ) : ℂ) := by
    rw [normalizedHeckeCoeff_eq_prod_primeFactors f
      (Nat.one_le_iff_ne_zero.mpr hn), Complex.ofReal_prod]
  have hr : (((n : ℝ) ^ (-sigma) : ℝ) : ℂ) =
      ∏ p ∈ n.primeFactors, ((p : ℂ) ^ (-(sigma : ℂ))) ^ n.factorization p := by
    have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [← prod_pow_factorization_eq hn (subset_refl _)]
      push_cast
      rfl
    rw [hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0, Real.rpow_natCast,
      Complex.ofReal_pow, Complex.ofReal_cpow hp0]
    push_cast
    rfl
  have hxi : multiplicativeState xi n = ∏ p ∈ n.primeFactors, xi p ^ n.factorization p := by
    rw [multiplicativeState, Finsupp.prod, Nat.support_factorization]
  rw [hlam, hr, hxi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [localCoeff, mul_pow]
  ring

/-! #### The finite Euler product identity and the tail estimate -/

private theorem prod_sum_localCoeff_eq (f : HolomorphicNewform) (xi : ℕ → ℂ) (sigma : ℝ)
    (P : Finset ℕ) (K : ℕ) :
    ∏ p ∈ P, ∑ i ∈ Finset.range (K + 1), localCoeff f xi sigma p i =
      ∑ e ∈ Fintype.piFinset (fun _ : P => Finset.range (K + 1)),
        ∏ p : P, localCoeff f xi sigma p (e p) := by
  classical
  rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]

private theorem numerator_eq_box (f : HolomorphicNewform) (xi : ℕ → ℂ)
    (sigma : ℝ) (P F : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {b ny K : ℕ} (hb : 1 ≤ b)
    (hPle : ∀ p ∈ P, p ≤ b) (hK : ny ≤ K)
    (hFmem : ∀ n, n ∈ F ↔ n < (max 1 b) ^ ny + 1 ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∈ P) ∧
      totalPrimeDegree n ≤ ny) :
    ∑ n ∈ F, (normalizedHeckeCoeff f n : ℂ) * (((n : ℝ) ^ (-sigma) : ℝ) : ℂ) *
        multiplicativeState xi n =
      ∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
          (fun e => ∑ p : P, e p ≤ ny), ∏ p : P, localCoeff f xi sigma p (e p) := by
  classical
  have hn0 : ∀ n ∈ F, n ≠ 0 := by
    intro n hn h0
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (b + 1)
    have := hPle q (((hFmem n).mp hn).2.1 q hq (by rw [h0]; exact dvd_zero q))
    omega
  have hsub : ∀ n ∈ F, n.primeFactors ⊆ P := fun n hn p hp =>
    ((hFmem n).mp hn).2.1 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  refine Finset.sum_nbij' (fun n => fun p : P => n.factorization p) (smoothOf P) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hΩ := ((hFmem n).mp hn).2.2
    refine ⟨fun p => ?_, ?_⟩
    · have := factorization_le_totalPrimeDegree n p
      omega
    · rw [Finset.sum_coe_sort P (fun p => n.factorization p), sum_factorization_eq (hsub n hn)]
      exact hΩ
  · intro e he
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
    rw [hFmem]
    refine ⟨?_, fun q hq hd => mem_of_prime_dvd_smoothOf hP e hq hd, ?_⟩
    · have h1 := smoothOf_le hPle e
      have h2 : b ^ (∑ p : P, e p) ≤ (max 1 b) ^ ny :=
        le_trans (Nat.pow_le_pow_right hb he.2) (Nat.pow_le_pow_left (le_max_right 1 b) ny)
      omega
    · rw [totalPrimeDegree_smoothOf hP]
      exact he.2
  · intro n hn
    rw [smoothOf, Finset.prod_coe_sort P (fun p => p ^ n.factorization p)]
    exact prod_pow_factorization_eq (hn0 n hn) (hsub n hn)
  · intro e _
    funext p
    exact smoothOf_factorization_apply hP e p
  · intro n hn
    rw [coeff_eq_prod_localCoeff f xi sigma (hn0 n hn) (hsub n hn), ← Finset.prod_coe_sort P]

/-- `p^{-σ} ≥ 0`, `(p^{-σ})² ≤ 1/2` and `p^{-σ} ≤ p^{-1/2}` for a prime `p` and `σ ≥ 1/2`. -/
private theorem rpow_neg_bounds {p : ℕ} (hp : p.Prime) {sigma : ℝ} (hsigma : 1 / 2 ≤ sigma) :
    0 ≤ (p : ℝ) ^ (-sigma) ∧ ((p : ℝ) ^ (-sigma)) ^ 2 ≤ 1 / 2 ∧
      (p : ℝ) ^ (-sigma) ≤ (Real.sqrt p)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hle : (p : ℝ) ^ (-sigma) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨Real.rpow_nonneg hp0.le _, ?_, ?_⟩
  · have h0 : 0 ≤ (p : ℝ) ^ (-sigma) := Real.rpow_nonneg hp0.le _
    have hsq : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num [Real.rpow_neg_one]
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    calc ((p : ℝ) ^ (-sigma)) ^ 2 ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ ≤ 1 / 2 := by rw [hsq]; exact this
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp0.le]
    exact hle

private theorem norm_localCoeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (xi : ℕ → ℂ)
    (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) (sigma : ℝ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ‖localCoeff f xi sigma p i‖ ≤ ((i : ℝ) + 1) * ((p : ℝ) ^ (-sigma)) ^ i := by
  rw [localCoeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_normalizedHeckeCoeff_prime_pow_le hRP f p hp i
  have h2 : ‖xi p * (p : ℂ) ^ (-(sigma : ℂ))‖ ≤ (p : ℝ) ^ (-sigma) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have := norm_le_one_of_mem_states (hxi p)
    have h0 : 0 ≤ (p : ℝ) ^ (-sigma) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    nlinarith
  gcongr

private theorem sum_weighted_localCoeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (xi : ℕ → ℂ) (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 1 / 2 ≤ sigma)
    {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), (5 / 4 : ℝ) ^ i * ‖localCoeff f xi sigma p i‖ ≤
      ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹ := by
  obtain ⟨hq0, hq2, -⟩ := rpow_neg_bounds hp hsigma
  have hq1 : (p : ℝ) ^ (-sigma) ≤ 3 / 4 := by nlinarith
  calc ∑ i ∈ Finset.range (K + 1), (5 / 4 : ℝ) ^ i * ‖localCoeff f xi sigma p i‖
      ≤ ∑ i ∈ Finset.range (K + 1), ((i : ℝ) + 1) * (5 / 4 * (p : ℝ) ^ (-sigma)) ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_pow]
        have := norm_localCoeff_le hRP f xi hxi sigma hp i
        have h54 : (0 : ℝ) ≤ (5 / 4) ^ i := by positivity
        nlinarith
    _ ≤ ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹ :=
        sum_succ_mul_pow_le (by positivity) (by linarith) _

private theorem norm_tail_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (xi : ℕ → ℂ)
    (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 1 / 2 ≤ sigma)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (ny K : ℕ) :
    ‖∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
        (fun e => ¬ ∑ p : P, e p ≤ ny), ∏ p : P, localCoeff f xi sigma p (e p)‖ ≤
      (4 / 5 : ℝ) ^ (ny + 1) * ∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹ := by
  classical
  calc _ ≤ ∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
          (fun e => ¬ ∑ p : P, e p ≤ ny), ‖∏ p : P, localCoeff f xi sigma p (e p)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
          (fun e => ¬ ∑ p : P, e p ≤ ny),
          (4 / 5 : ℝ) ^ (ny + 1) * ∏ p : P, ((5 / 4 : ℝ) ^ (e p) *
            ‖localCoeff f xi sigma p (e p)‖) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [Finset.mem_filter] at he
        rw [norm_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc]
        have hge : 1 ≤ (4 / 5 : ℝ) ^ (ny + 1) * (5 / 4) ^ (∑ p : P, e p) := by
          obtain ⟨m, hm⟩ : ∃ m, ∑ p : P, e p = ny + 1 + m :=
            ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
          rw [hm, pow_add (5 / 4 : ℝ) (ny + 1) m, ← mul_assoc, ← mul_pow]
          norm_num
          exact one_le_pow₀ (by norm_num)
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) hge
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : P => Finset.range (K + 1)),
          (4 / 5 : ℝ) ^ (ny + 1) * ∏ p : P, ((5 / 4 : ℝ) ^ (e p) *
            ‖localCoeff f xi sigma p (e p)‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _))
    _ = (4 / 5 : ℝ) ^ (ny + 1) * ∏ p ∈ P, ∑ i ∈ Finset.range (K + 1),
          (5 / 4 : ℝ) ^ i * ‖localCoeff f xi sigma p i‖ := by
        rw [← Finset.mul_sum, ← Finset.prod_coe_sort P, Finset.prod_univ_sum]
    _ ≤ (4 / 5 : ℝ) ^ (ny + 1) * ∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹ := by
        gcongr with p hp
        exact sum_weighted_localCoeff_le hRP f xi hxi hsigma (hP p hp) K

private theorem norm_reciprocal_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (xi : ℕ → ℂ)
    (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) (sigma : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖(reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-(sigma : ℂ)))‖ ≤
      (1 + (p : ℝ) ^ (-sigma)) ^ 2 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hz : ‖xi p * (p : ℂ) ^ (-(sigma : ℂ))‖ ≤ (p : ℝ) ^ (-sigma) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have := norm_le_one_of_mem_states (hxi p)
    have h0 : 0 ≤ (p : ℝ) ^ (-sigma) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    nlinarith
  rw [reciprocalLocalPolynomial_eval_eq_satake, norm_mul, sq]
  have key : ∀ a : ℂ, ‖a‖ ≤ 1 →
      ‖1 - a * (xi p * (p : ℂ) ^ (-(sigma : ℂ)))‖ ≤ 1 + (p : ℝ) ^ (-sigma) := by
    intro a ha
    calc _ ≤ ‖(1 : ℂ)‖ + ‖a * (xi p * (p : ℂ) ^ (-(sigma : ℂ)))‖ := norm_sub_le _ _
      _ ≤ 1 + (p : ℝ) ^ (-sigma) := by
          rw [norm_one, norm_mul]
          have := norm_nonneg (xi p * (p : ℂ) ^ (-(sigma : ℂ)))
          nlinarith [norm_nonneg a]
  exact mul_le_mul (key _ hα) (key _ hβ) (norm_nonneg _) (by positivity)

private theorem reciprocal_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform) (xi : ℕ → ℂ)
    (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 0 < sigma) {p : ℕ}
    (hp : p.Prime) :
    (reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-(sigma : ℂ))) ≠ 0 := by
  have hz := norm_state_mul_cpow_neg_lt_one hp (hxi p) hsigma
  rw [reciprocalLocalPolynomial_eval_eq_satake]
  refine mul_ne_zero ?_ ?_
  · intro h
    have h1 : satakeAlpha f p * (xi p * (p : ℂ) ^ (-(sigma : ℂ))) = 1 := by linear_combination -h
    have := norm_satakeAlpha_mul_lt_one hRP f hp hz
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  · intro h
    have h1 : satakeBeta f p * (xi p * (p : ℂ) ^ (-(sigma : ℂ))) = 1 := by linear_combination -h
    have := norm_satakeBeta_mul_lt_one hRP f hp hz
    rw [h1, norm_one] at this
    exact lt_irrefl _ this

private theorem tendsto_prod_sum_localCoeff (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (xi : ℕ → ℂ) (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 0 < sigma)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Filter.Tendsto (fun K : ℕ => (∏ p ∈ P, ∑ i ∈ Finset.range (K + 1),
        localCoeff f xi sigma p i) *
          ∏ p ∈ P, (reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-(sigma : ℂ))))
      Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun K : ℕ => ∏ p ∈ P, ∑ i ∈ Finset.range (K + 1),
      localCoeff f xi sigma p i) Filter.atTop
      (nhds (∏ p ∈ P, ((reciprocalLocalPolynomial f p).eval
        (xi p * (p : ℂ) ^ (-(sigma : ℂ))))⁻¹)) := by
    refine tendsto_finsetProd P fun p hp => ?_
    have hs := hasSum_local_coefficients hRP f (hP p hp) (xi p * (p : ℂ) ^ (-(sigma : ℂ)))
      (norm_state_mul_cpow_neg_lt_one (hP p hp) (hxi p) hsigma)
    exact (hs.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : (∏ p ∈ P, ((reciprocalLocalPolynomial f p).eval
        (xi p * (p : ℂ) ^ (-(sigma : ℂ))))⁻¹) *
      ∏ p ∈ P, (reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-(sigma : ℂ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp =>
      inv_mul_cancel₀ (reciprocal_ne_zero hRP f xi hxi hsigma (hP p hp))
  rw [← h1]
  exact hlim.mul_const _

/-- `(4/5)^{n+1} e^{24 √y} ≤ (4/5) e^{-(log(5/4) - 3/16) n}` when `n ≥ 128 √y`. -/
private theorem final_numeric {y : ℝ} {ny : ℕ} (hny : 128 * Real.sqrt y ≤ (ny : ℝ)) :
    (4 / 5 : ℝ) ^ (ny + 1) * Real.exp (24 * Real.sqrt y) ≤
      4 / 5 * Real.exp (-(Real.log (5 / 4) - 3 / 16) * (ny : ℝ)) := by
  have h45 : (4 / 5 : ℝ) ^ ny = Real.exp (-(Real.log (5 / 4)) * ny) := by
    rw [show -(Real.log (5 / 4)) * (ny : ℝ) = (ny : ℝ) * Real.log (4 / 5) by
      rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [pow_succ, h45, mul_comm _ (4 / 5 : ℝ), mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith

/-- If `y ≥ 5`, `σ ≥ 1/2` and `n_y ≥ 128 √y`, then in every allowed state `ξ` (all
`ξ_p ∈ {-1,0,1}`) `|N_y(ξ) Q_{≤y}(ξ) - 1| ≤ (4/5) exp(-(log(5/4) - 3/16) n_y)`, where `N_y(ξ)`
is the evaluation of the finite polynomial `smallNumerator` at the multiplicative state `ξ`
and `Q_{≤y}(ξ)` is `smallReciprocalProduct f S ξ σ y`. -/
theorem smallNumerator_mul_smallReciprocalProduct_sub_one_le (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (S : Finset ℕ) (xi : ℕ → ℂ)
    (hxi : ∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) {sigma y : ℝ} (ny : ℕ) (hy : 5 ≤ y)
    (hsigma : 1 / 2 ≤ sigma) (hny : 128 * Real.sqrt y ≤ (ny : ℝ)) :
    ‖finitePolynomialEval (smallNumerator f S sigma y ny) (multiplicativeState xi) *
        smallReciprocalProduct f S xi (sigma : ℂ) y - 1‖ ≤
      4 / 5 * Real.exp (-(Real.log (5 / 4) - 3 / 16) * (ny : ℝ)) := by
  classical
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < sigma := by linarith
  set b := Nat.floor y with hbdef
  have hb5 : 5 ≤ b := Nat.le_floor (by exact_mod_cast hy)
  have hb1 : 1 ≤ b := by omega
  set P := (Finset.range (b + 1)).filter (fun p => p.Prime ∧ p ∉ S ∧ (p : ℝ) ≤ y) with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPle : ∀ p ∈ P, p ≤ b := fun p hp => Nat.le_floor (Finset.mem_filter.mp hp).2.2.2
  have hPmem : ∀ p : ℕ, p.Prime → (p ∈ P ↔ p ∉ S ∧ (p : ℝ) ≤ y) := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2), hp, h⟩
  set F := (Finset.range ((max 1 b) ^ ny + 1)).filter
    (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ S ∧ (p : ℝ) ≤ y) ∧ totalPrimeDegree n ≤ ny)
    with hFdef
  have hFmem : ∀ n, n ∈ F ↔ n < (max 1 b) ^ ny + 1 ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∈ P) ∧
      totalPrimeDegree n ≤ ny := by
    intro n
    rw [hFdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => ⟨h.1, fun p hp hd => (hPmem p hp).mpr (h.2.1 p hp hd), h.2.2⟩
    · exact fun h => ⟨h.1, fun p hp hd => (hPmem p hp).mp (h.2.1 p hp hd), h.2.2⟩
  -- the numerator as a sum over exponent vectors
  set N := finitePolynomialEval (smallNumerator f S sigma y ny) (multiplicativeState xi) with hN
  set Q := smallReciprocalProduct f S xi (sigma : ℂ) y with hQ
  have hQP : Q = ∏ p ∈ P, (reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-(sigma : ℂ))) :=
    rfl
  have hNbox : ∀ K, ny ≤ K → N = ∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
      (fun e => ∑ p : P, e p ≤ ny), ∏ p : P, localCoeff f xi sigma p (e p) := by
    intro K hK
    rw [hN, smallNumerator, finitePolynomialEval_sum_single, ← hbdef, ← hFdef]
    exact numerator_eq_box f xi sigma P F hP hb1 hPle hK hFmem
  set T : ℕ → ℂ := fun K => ∑ e ∈ (Fintype.piFinset (fun _ : P => Finset.range (K + 1))).filter
      (fun e => ¬ ∑ p : P, e p ≤ ny), ∏ p : P, localCoeff f xi sigma p (e p) with hT
  set B : ℕ → ℂ := fun K => ∏ p ∈ P, ∑ i ∈ Finset.range (K + 1), localCoeff f xi sigma p i
    with hB
  have hNB : ∀ K, ny ≤ K → N = B K - T K := by
    intro K hK
    rw [hNbox K hK, hB, hT]
    simp only
    rw [prod_sum_localCoeff_eq, eq_sub_iff_add_eq, Finset.sum_filter_add_sum_filter_not]
  -- the size of the omitted part
  set M : ℝ := (4 / 5 : ℝ) ^ (ny + 1) * (∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹) *
      ∏ p ∈ P, (1 + (p : ℝ) ^ (-sigma)) ^ 2 with hM
  have hQle : ‖Q‖ ≤ ∏ p ∈ P, (1 + (p : ℝ) ^ (-sigma)) ^ 2 := by
    rw [hQP, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun p hp => norm_reciprocal_le hRP f xi hxi sigma (hP p hp)
  have hTQ : ∀ K, ‖T K * Q‖ ≤ M := by
    intro K
    rw [norm_mul, hM]
    exact mul_le_mul (norm_tail_le hRP f xi hxi hsigma P hP ny K) hQle (norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)))
  have hlim := tendsto_prod_sum_localCoeff hRP f xi hxi hs0 P hP
  have hlim' : Filter.Tendsto (fun K => ‖B K * Q - 1‖ + M) Filter.atTop
      (nhds (‖(1 : ℂ) - 1‖ + M)) :=
    ((hlim.sub_const 1).norm).add_const M
  rw [sub_self, norm_zero, zero_add] at hlim'
  have hmain : ‖N * Q - 1‖ ≤ M := by
    refine ge_of_tendsto hlim' (Filter.eventually_atTop.2 ⟨ny, fun K hK => ?_⟩)
    calc ‖N * Q - 1‖ = ‖(B K * Q - 1) - T K * Q‖ := by rw [hNB K hK]; ring_nf
      _ ≤ ‖B K * Q - 1‖ + ‖T K * Q‖ := norm_sub_le _ _
      _ ≤ ‖B K * Q - 1‖ + M := add_le_add_right (hTQ K) _
  -- the numerical bound
  have hsumq : ∑ p ∈ P, (p : ℝ) ^ (-sigma) ≤ 2 * Real.sqrt y := by
    calc ∑ p ∈ P, (p : ℝ) ^ (-sigma) ≤ ∑ p ∈ P, (Real.sqrt p)⁻¹ :=
          Finset.sum_le_sum fun p hp => (rpow_neg_bounds (hP p hp) hsigma).2.2
      _ ≤ ∑ n ∈ Finset.Icc 1 b, (Real.sqrt n)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => Finset.mem_Icc.2 ⟨(hP p hp).one_lt.le, hPle p hp⟩)
            (fun _ _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))
      _ ≤ 2 * Real.sqrt b := sum_inv_sqrt_le b
      _ ≤ 2 * Real.sqrt y := by
          gcongr
          exact Nat.floor_le hy0.le
  have hprod : (∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹) *
      ∏ p ∈ P, (1 + (p : ℝ) ^ (-sigma)) ^ 2 ≤ Real.exp (24 * Real.sqrt y) := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹ * (1 + (p : ℝ) ^ (-sigma)) ^ 2
        ≤ ∏ p ∈ P, Real.exp (12 * (p : ℝ) ^ (-sigma)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (inv_nonneg.2 (sq_nonneg _))
            (sq_nonneg _)) fun p hp => ?_
          obtain ⟨h0, h2, -⟩ := rpow_neg_bounds (hP p hp) hsigma
          rw [mul_comm]
          exact one_add_sq_mul_inv_le_exp h0 h2
      _ = Real.exp (12 * ∑ p ∈ P, (p : ℝ) ^ (-sigma)) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp (24 * Real.sqrt y) := Real.exp_le_exp.2 (by linarith)
  calc ‖N * Q - 1‖ ≤ M := hmain
    _ = (4 / 5 : ℝ) ^ (ny + 1) * ((∏ p ∈ P, ((1 - 5 / 4 * (p : ℝ) ^ (-sigma)) ^ 2)⁻¹) *
          ∏ p ∈ P, (1 + (p : ℝ) ^ (-sigma)) ^ 2) := by rw [hM]; ring
    _ ≤ (4 / 5 : ℝ) ^ (ny + 1) * Real.exp (24 * Real.sqrt y) := by gcongr
    _ ≤ 4 / 5 * Real.exp (-(Real.log (5 / 4) - 3 / 16) * (ny : ℝ)) := final_numeric hny

/-! ### The even Taylor product -/

@[simp] private theorem taylorSum_zero (x : ℝ) : taylorSum 0 x = 1 := by simp [taylorSum]

@[simp] private theorem taylorSum_at_zero (n : ℕ) : taylorSum n 0 = 1 := by
  rw [taylorSum, Finset.sum_eq_single 0]
  · norm_num
  · intro b hb hb0
    simp [hb0]
  · simp

private theorem taylorSum_succ (n : ℕ) (x : ℝ) :
    taylorSum (n + 1) x = taylorSum n x + x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  exact Finset.sum_range_succ _ (n + 1)

private theorem hasDerivAt_taylorSum (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorSum n) (taylorSum n x - x ^ n / (Nat.factorial n : ℝ)) x := by
  induction n with
  | zero =>
    have hf : taylorSum 0 = fun _ => 1 := funext taylorSum_zero
    rw [hf]
    norm_num
    exact hasDerivAt_const x 1
  | succ n ih =>
    have hh := ih.add (((hasDerivAt_id x).pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ))
    have he : taylorSum (n + 1) =
        fun t => taylorSum n t + t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
      funext (taylorSum_succ n)
    rw [he]
    convert hh using 1 <;> try rfl
    simp only [Nat.add_sub_cancel, mul_one, id_eq]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private theorem taylorSum_even_difference (m : ℕ) (x : ℝ) :
    taylorSum (2 * m) x - taylorSum (2 * m) (-x) =
      2 * ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [he, taylorSum_succ, taylorSum_succ, taylorSum_succ, taylorSum_succ,
      Finset.sum_range_succ]
    have hodd : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by simp [pow_succ, pow_mul]
    have heven : (-x) ^ (2 * m + 1 + 1) = x ^ (2 * m + 1 + 1) := by simp [pow_succ, pow_mul]
    rw [hodd, heven, neg_div]
    linarith

private theorem hasDerivAt_taylorProduct (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => taylorSum (2 * m) t * taylorSum (2 * m) (-t))
      (2 * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
        ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) x := by
  have hh := (hasDerivAt_taylorSum (2 * m) x).mul
    ((hasDerivAt_taylorSum (2 * m) (-x)).comp x (hasDerivAt_neg x))
  convert hh using 1 <;> try rfl
  have he : (-x) ^ (2 * m) = x ^ (2 * m) := by simp [pow_mul]
  rw [he]
  simp only [Function.comp_apply]
  have hd := taylorSum_even_difference m x
  nlinarith [show (2 * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
      (∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) =
      (x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
        (taylorSum (2 * m) x - taylorSum (2 * m) (-x)) by rw [hd]; ring]

private theorem hasDerivAt_taylorCorrectionTerm (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (2 * m + 2 * k + 2) /
      ((m + k + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)))
      (2 * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
        (x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))) x := by
  have hh := ((hasDerivAt_id x).pow (2 * m + 2 * k + 2)).div_const
    ((m + k + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ))
  convert hh using 1 <;> try rfl
  simp only [id_eq, mul_one, show 2 * m + 2 * k + 2 - 1 = 2 * m + (2 * k + 1) by omega, pow_add]
  push_cast
  have hmk : (m + k + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private theorem hasDerivAt_taylorCorrection (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + ∑ k ∈ Finset.range m,
      t ^ (2 * m + 2 * k + 2) /
        ((m + k + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)))
      (2 * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) *
        ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)) x := by
  have hh := (HasDerivAt.sum (u := Finset.range m)
    (fun k _ => hasDerivAt_taylorCorrectionTerm m k x)).const_add 1
  simpa only [Finset.mul_sum, Finset.sum_apply] using hh

private theorem taylor_product_even (m : ℕ) (x : ℝ) :
    taylorSum (2 * m) x * taylorSum (2 * m) (-x) =
      1 + ∑ k ∈ Finset.range m, x ^ (2 * m + 2 * k + 2) /
        ((m + k + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)) := by
  let f : ℝ → ℝ := fun t => taylorSum (2 * m) t * taylorSum (2 * m) (-t) -
    (1 + ∑ k ∈ Finset.range m, t ^ (2 * m + 2 * k + 2) /
      ((m + k + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)))
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    convert (hasDerivAt_taylorProduct m t).sub (hasDerivAt_taylorCorrection m t) using 1
    simp only [sub_self]
  have hh :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) x 0
  have hz : f 0 = 0 := by
    dsimp [f]
    simp
  rw [hz] at hh
  exact sub_eq_zero.mp hh

private theorem taylor_product {n : ℕ} (hn : Even n) (x : ℝ) :
    taylorSum n x * taylorSum n (-x) =
      1 + ∑ l ∈ Finset.Ioc (n / 2) n,
        x ^ (2 * l) / ((l : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial (2 * l - n - 1) : ℝ)) := by
  obtain ⟨m, hm⟩ := hn
  have hn' : n = 2 * m := by omega
  rw [hn']
  rw [taylor_product_even]
  congr 1
  have he : (2 * m) / 2 = m := by omega
  rw [he]
  symm
  apply Finset.sum_bij (fun l _ => l - m - 1)
  · intro l hl
    simp only [Finset.mem_Ioc] at hl
    simp only [Finset.mem_range]
    omega
  · intro l hl r hr heq
    simp only [Finset.mem_Ioc] at hl hr
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨m + k + 1, ?_, by omega⟩
    simp only [Finset.mem_Ioc]
    omega
  · intro l hl
    simp only [Finset.mem_Ioc] at hl
    have hidx : m + (l - m - 1) + 1 = l := by omega
    have hcast : (m : ℝ) + (l - m - 1 : ℕ) + 1 = (l : ℝ) := by exact_mod_cast hidx
    rw [hcast, show 2 * m + 2 * (l - m - 1) + 2 = 2 * l by omega,
      show 2 * (l - m - 1) + 1 = 2 * l - 2 * m - 1 by omega]

/-- For even `n ≥ 0` and real `x`,
`E_n(x) E_n(-x) = 1 + ∑_{n/2 < l ≤ n} x^{2l} / (l · n! · (2l - n - 1)!)`. -/
theorem taylorSum_mul_taylorSum_neg {n : ℕ} (hn : Even n) (x : ℝ) :
    taylorSum n x * taylorSum n (-x) =
      1 + ∑ l ∈ Finset.Ioc (n / 2) n,
        x ^ (2 * l) / ((l : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial (2 * l - n - 1) : ℝ)) :=
  taylor_product hn x

/-! ### The logarithmic remainder -/

/-- The local tail `∑_{h ≥ 4} (α^h + β^h) ξ^h p^{-hσ} / h` at a prime `p` has norm at most
`2 / p²` when `σ ≥ 1/2`. -/
private theorem localLogTail_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {ξ : ℂ} (hξ : ξ ∈ ({-1, 0, 1} : Set ℂ)) {sigma : ℝ} (hsigma : 1 / 2 ≤ sigma) :
    ‖∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) * ξ ^ (h + 4) *
        (p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ))) / ((h : ℂ) + 4)‖ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set q : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
  have hq2 : q ^ 2 = (p : ℝ)⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num [Real.rpow_neg_one]
  have hq34 : q ≤ 3 / 4 := by
    have : q ^ 2 ≤ 1 / 2 := by
      rw [hq2]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    nlinarith
  have hq4 : q ^ 4 = ((p : ℝ) ^ 2)⁻¹ := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, inv_pow]
  have hb : ∀ h : ℕ, ‖(satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) * ξ ^ (h + 4) *
      (p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ))) / ((h : ℂ) + 4)‖ ≤ q ^ 4 / 2 * q ^ h := by
    intro h
    have hcast : ((h : ℂ) + 4) = ((h + 4 : ℕ) : ℂ) := by push_cast; ring
    have hpow : ‖(p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ)))‖ ≤ q ^ (h + 4) := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos]
      have hre : (-(((h : ℂ) + 4) * (sigma : ℂ))).re = -(((h : ℝ) + 4) * sigma) := by
        simp
      rw [hre, hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      nlinarith
    have hsum : ‖satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)‖ ≤ 2 := by
      calc _ ≤ ‖satakeAlpha f p ^ (h + 4)‖ + ‖satakeBeta f p ^ (h + 4)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_pow, norm_pow]
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hα
            · exact pow_le_one₀ (norm_nonneg _) hβ
        _ = 2 := by norm_num
    have hxi : ‖ξ ^ (h + 4)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_mem_states hξ)
    have hn : ‖((h : ℂ) + 4)‖ = ((h + 4 : ℕ) : ℝ) := by rw [hcast, Complex.norm_natCast]
    rw [norm_div, norm_mul, norm_mul, hn]
    have hden : (4 : ℝ) ≤ ((h + 4 : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    calc ‖satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)‖ * ‖ξ ^ (h + 4)‖ *
          ‖(p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ)))‖ / ((h + 4 : ℕ) : ℝ)
        ≤ 2 * 1 * q ^ (h + 4) / 4 := by
          gcongr
      _ = q ^ 4 / 2 * q ^ h := by ring
  have hg := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (q ^ 4 / 2)
  calc _ ≤ q ^ 4 / 2 * (1 - q)⁻¹ := tsum_of_norm_bounded hg hb
    _ ≤ q ^ 4 / 2 * 4 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 2 * ((p : ℝ) ^ 2)⁻¹ := by rw [← hq4]; ring

/-- There is an absolute constant `C` such that for all `z ≥ y ≥ 5`, `σ ≥ 1/2`, every newform `f`,
every finite set `S` and every allowed state `ξ` (all `ξ_p ∈ {-1,0,1}`), the local logarithm error
satisfies `|e₁| ≤ C / y`. -/
theorem localLogRemainder_norm_le (hRP : RamanujanPetersson) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : HolomorphicNewform) (S : Finset ℕ) (xi : ℕ → ℂ),
      (∀ p, xi p ∈ ({-1, 0, 1} : Set ℂ)) → ∀ sigma y z : ℝ, 5 ≤ y → y ≤ z → 1 / 2 ≤ sigma →
        ‖localLogRemainder f S xi sigma y z‖ ≤ C / y := by
  refine ⟨4, by norm_num, ?_⟩
  intro f S xi hxi sigma y z hy hyz hsigma
  classical
  have hy0 : 0 < y := by linarith
  set F := (Finset.range (Nat.floor z + 1)).filter
    (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) with hF
  have hsub : F ⊆ Finset.Ioo (Nat.floor y) (Nat.floor z + 1) := by
    intro p hp
    rw [hF, Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Ioo]
    refine ⟨?_, hp.1⟩
    have h1 : (Nat.floor y : ℝ) < p := lt_of_le_of_lt (Nat.floor_le hy0.le) hp.2.2.2.1
    exact_mod_cast h1
  rw [localLogRemainder, norm_neg]
  calc ‖∑ p ∈ F, ∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) *
          xi p ^ (h + 4) * (p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ))) / ((h : ℂ) + 4)‖
      ≤ ∑ p ∈ F, ‖∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) *
          xi p ^ (h + 4) * (p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ))) / ((h : ℂ) + 4)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ F, 2 * ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [hF, Finset.mem_filter] at hp
        exact localLogTail_norm_le hRP f hp.2.1 (hxi p) hsigma
    _ ≤ ∑ p ∈ Finset.Ioo (Nat.floor y) (Nat.floor z + 1), 2 * ((p : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 2 * ∑ p ∈ Finset.Ioo (Nat.floor y) (Nat.floor z + 1), ((p : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (2 / ((Nat.floor y : ℝ) + 1)) := by
        gcongr
        exact sum_Ioo_inv_sq_le _ _
    _ ≤ 4 / y := by
        have h1 : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
        rw [show 2 * (2 / ((Nat.floor y : ℝ) + 1)) = 4 / ((Nat.floor y : ℝ) + 1) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) hy0 h1.le

end AnalyticRankExpDecay
