module

public import AnalyticRankExpDecay.SymmetricSquare.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Li.GoodEuler
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.Bounds
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.EulerProduct
import Mathlib.Tactic.Lemma

/-!
# The Euler product of the square-pair series

The square-pair series `𝒟_h(u,v) = ∑_{a, b} w_g(ab) λ_h(a) a^{-1/2-u} λ_h(b) b^{-1/2-v}`, with
the square/density weight `w_g(N) = 𝟙_{N = □, (N, P_g) = 1} ∏_{p ∣ N} (1 - p⁻¹)`, is the sum of
the multiplicative function `N ↦ ∑_{ab = N} w_g(N) λ_h(a) a^{-1/2-u} λ_h(b) b^{-1/2-v}`, which
converges absolutely for `Re u, Re v > 0` (`|λ_h(n)| ≤ d(n)` and `N` runs over squares); hence it
has an Euler product over the good primes, whose factors are the local square-pair series.
Comparing with the Euler products of `ζ(1 + u + v)` and of `L(z, sym² h)` at
`z = 1 + 2u, 1 + u + v, 1 + 2v`, each with the bad primes deleted, identifies the remaining
product with the square-pair residual:
`𝒟_h(u,v) = ζ^S(1+u+v) L^S(1+2u, sym² h) L^S(1+u+v, sym² h) L^S(1+2v, sym² h) 𝒟_h^res(u,v)`.

## Main results

* `squarePairSeries_eq_squarePairContinuation`: `𝒟_h(u,v) = 𝒟_h^mer(u,v)` for `Re u, Re v > 0`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open SquarePair

/-- Coprime multiplicativity of `λ_h` in `ℂ`, also when `m = 0` or `n = 0`. -/
private theorem heckeCoeff_mul_of_coprime (h : HolomorphicNewform) {m n : ℕ}
    (hmn : m.Coprime n) :
    ((normalizedHeckeCoeff h (m * n) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff h m : ℝ) : ℂ) * ((normalizedHeckeCoeff h n : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [normalizedHeckeCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff_zero]
  exact ofReal_normalizedHeckeCoeff_mul_of_coprime h hm hn hmn

/-- The weighted coefficient `λ_h(n) n^{-1/2-s}`. -/
private noncomputable def squarePairCoeff (h : HolomorphicNewform) (s : ℂ) (n : ℕ) : ℂ :=
  ((normalizedHeckeCoeff h n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - s)

open Classical in
/-- The square/density weight `𝟙_{N = □, (N, P_g) = 1} ∏_{p ∣ N} (1 - p⁻¹)`. -/
private noncomputable def squarePairWeight (g : HolomorphicNewform) (N : ℕ) : ℂ :=
  if IsSquare N ∧ N.Coprime (badProduct g) then ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℂ)) else 0

private theorem squarePairCoeff_zero (h : HolomorphicNewform) (s : ℂ) : squarePairCoeff h s 0
    = 0 := by
  simp [squarePairCoeff, normalizedHeckeCoeff_zero]

private theorem squarePairCoeff_one (h : HolomorphicNewform) (s : ℂ) : squarePairCoeff h s 1
    = 1 := by
  simp [squarePairCoeff, normalizedHeckeCoeff_one]

private theorem squarePairCoeff_mul (h : HolomorphicNewform) (s : ℂ)
    {m n : ℕ}
    (hmn : m.Coprime n) : squarePairCoeff h s (m * n) = squarePairCoeff h s m *
        squarePairCoeff h s n := by
  simp only [squarePairCoeff]
  rw [heckeCoeff_mul_of_coprime h hmn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

private theorem isSquare_mul_iff_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨r, hr⟩
    have hu : IsUnit (gcd m n) := by
      rw [Nat.isUnit_iff]; exact hmn
    have hu' : IsUnit (gcd n m) := by
      rw [Nat.isUnit_iff]; exact hmn.symm
    have h1 : m * n = r ^ 2 := by rw [hr, sq]
    have h2 : n * m = r ^ 2 := by rw [mul_comm, h1]
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hu h1
    obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow hu' h2
    exact ⟨⟨d, by rw [hd, sq]⟩, ⟨e, by rw [he, sq]⟩⟩
  · rintro ⟨hm, hn⟩
    exact hm.mul hn

private theorem squarePairWeight_one (g : HolomorphicNewform) : squarePairWeight g 1 = 1 := by
  simp [squarePairWeight]

private theorem squarePairWeight_mul (g : HolomorphicNewform) {m n : ℕ} (hmn : m.Coprime n) :
    squarePairWeight g (m * n) = squarePairWeight g m * squarePairWeight g n := by
  have key : (IsSquare (m * n) ∧ (m * n).Coprime (badProduct g)) ↔
      ((IsSquare m ∧ m.Coprime (badProduct g)) ∧ (IsSquare n ∧ n.Coprime (badProduct g))) := by
    rw [isSquare_mul_iff_of_coprime hmn, Nat.coprime_mul_iff_left]; tauto
  simp only [squarePairWeight]
  by_cases hm : IsSquare m ∧ m.Coprime (badProduct g)
  · by_cases hn : IsSquare n ∧ n.Coprime (badProduct g)
    · rw [ite_eq_left (key.mpr ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn, hmn.primeFactors_mul,
        Finset.prod_union hmn.disjoint_primeFactors]
    · rw [ite_eq_right (fun h => hn (key.mp h).2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm (key.mp h).1), ite_eq_right hm, zero_mul]

/-- The term of the square-pair series as weight times coefficients. -/
private theorem squarePairSeries_eq_tsum_weight (g h : HolomorphicNewform) (u v : ℂ) (hu : 0 < u.re)
    (hv : 0 < v.re) :
    squarePairSeries g h u v =
      ∑' x : ℕ × ℕ, squarePairWeight g (x.1 * x.2) * (squarePairCoeff h u x.1 *
          squarePairCoeff h v x.2) := by
  rw [squarePairSeries, ite_eq_left ⟨hu, hv⟩]
  congr 1 with x
  simp only [squarePairWeight, squarePairCoeff]
  by_cases h1 : 0 < x.1
  · by_cases h2 : 0 < x.2
    · by_cases h3 : IsSquare (x.1 * x.2) ∧ (x.1 * x.2).Coprime (badProduct g)
      · rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left h3]; ring
      · rw [ite_eq_right (fun h => h3 ⟨h.2.2.1, h.2.2.2⟩), ite_eq_right h3, zero_mul]
    · have : x.2 = 0 := by omega
      rw [ite_eq_right (fun h => by omega), this]; simp [normalizedHeckeCoeff_zero]
  · have : x.1 = 0 := by omega
    rw [ite_eq_right (fun h => by omega), this]; simp [normalizedHeckeCoeff_zero]

/-- The divisor bound `‖λ_h(n)‖ ≤ d(n)` in `ℂ`, also at `n = 0`. -/
lemma norm_normalizedHeckeCoeff_le_card_divisors (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (n : ℕ) :
    ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ ≤ (n.divisors.card : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff]
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := abs_normalizedHeckeCoeff_le_divisorFunction hRP h n hn
  rwa [divisorFunction_two_eq_card_divisors n hn.ne'] at this

private theorem norm_squarePairCoeff_le (hRP : RamanujanPetersson) (h : HolomorphicNewform) (s : ℂ)
    (n : ℕ) :
    ‖squarePairCoeff h s n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - s.re) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [squarePairCoeff_zero]
  rw [squarePairCoeff, norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  have : (-(1 / 2 : ℂ) - s).re = -(1 / 2 : ℝ) - s.re := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (norm_normalizedHeckeCoeff_le_card_divisors hRP h n)
      (by positivity)

private theorem norm_squarePairWeight_le (g : HolomorphicNewform) (N : ℕ) :
    ‖squarePairWeight g N‖ ≤ if IsSquare N then 1 else 0 := by
  simp only [squarePairWeight]
  split_ifs with h1 h2 h2
  · rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
  · exact absurd h1.1 h2
  · simp
  · simp

/-- The pair bound on the factor pairs of `N`. -/
private theorem norm_squarePairFiber_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (u v : ℂ)
    (δ : ℝ) (hδu : δ ≤ u.re) (hδv : δ ≤ v.re) (N : ℕ) :
    ∑ x ∈ N.divisorsAntidiagonal,
        ‖squarePairWeight g (x.1 * x.2) * (squarePairCoeff h u x.1 * squarePairCoeff h v x.2)‖ ≤
      if IsSquare N then (N.divisors.card : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hcard : N.divisorsAntidiagonal.card = N.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  have hterm : ∀ x ∈ N.divisorsAntidiagonal,
      ‖squarePairWeight g (x.1 * x.2) * (squarePairCoeff h u x.1 * squarePairCoeff h v x.2)‖ ≤
        (if IsSquare N then 1 else 0) *
          ((N.divisors.card : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ)) := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hxN, -⟩ := hx
    have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hxN; omega)
    have hx2 : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hxN; omega)
    rw [norm_mul, norm_mul, hxN]
    have hw := norm_squarePairWeight_le g N
    have hd1 : (x.1.divisors.card : ℝ) ≤ N.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' ⟨x.2, hxN.symm⟩)
    have hd2 : (x.2.divisors.card : ℝ) ≤ N.divisors.card := by
      exact_mod_cast Finset.card_le_card
        (Nat.divisors_subset_of_dvd hN.ne' ⟨x.1, by rw [← hxN, mul_comm]⟩)
    have h1 := norm_squarePairCoeff_le hRP h u x.1
    have h2 := norm_squarePairCoeff_le hRP h v x.2
    have hx1r : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx1
    have hx2r : (1 : ℝ) ≤ x.2 := by exact_mod_cast hx2
    have e1 : (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - u.re) ≤ (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx1r (by linarith)
    have e2 : (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - v.re) ≤ (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ) :=
      Real.rpow_le_rpow_of_exponent_le hx2r (by linarith)
    have hNe : (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) =
        (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hxN]
    have hA : ‖squarePairCoeff h u x.1‖ * ‖squarePairCoeff h v x.2‖ ≤
        (N.divisors.card : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
      rw [hNe]
      calc ‖squarePairCoeff h u x.1‖ * ‖squarePairCoeff h v x.2‖
          ≤ ((x.1.divisors.card : ℝ) * (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - u.re)) *
            ((x.2.divisors.card : ℝ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - v.re)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ ((N.divisors.card : ℝ) * (x.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ)) *
            ((N.divisors.card : ℝ) * (x.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ)) := by gcongr
        _ = _ := by ring
    calc ‖squarePairWeight g N‖ * (‖squarePairCoeff h u x.1‖ * ‖squarePairCoeff h v x.2‖)
        ≤ (if IsSquare N then 1 else 0) * (‖squarePairCoeff h u x.1‖ * ‖squarePairCoeff h v x.2‖) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  split_ifs <;> ring

/-- The weighted convolution `w(N) ∑_{n₁ n₂ = N} λ_h(n₁) λ_h(n₂) n₁^{-1/2-u} n₂^{-1/2-v}`. -/
private noncomputable def squarePairTerm (g h : HolomorphicNewform) (u v : ℂ) (N : ℕ) : ℂ :=
  squarePairWeight g N * LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) N

private theorem squarePairConv_mul (h : HolomorphicNewform) (u v : ℂ)
    {m n : ℕ}
    (hmn : m.Coprime n) :
    LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) (m * n) =
      LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) m *
        LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) n := by
  let A : ArithmeticFunction ℂ := ⟨squarePairCoeff h u, squarePairCoeff_zero h u⟩
  let B : ArithmeticFunction ℂ := ⟨squarePairCoeff h v, squarePairCoeff_zero h v⟩
  have hA : A.IsMultiplicative := ⟨squarePairCoeff_one h u, fun hmn =>
      squarePairCoeff_mul h u hmn⟩
  have hB : B.IsMultiplicative := ⟨squarePairCoeff_one h v, fun hmn =>
      squarePairCoeff_mul h v hmn⟩
  have hc : ∀ k, LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) k = (A * B) k := by
    intro k
    rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]
    rfl
  rw [hc, hc, hc]
  exact (hA.mul hB).map_mul_of_coprime hmn

private theorem squarePairTerm_one (g h : HolomorphicNewform) (u v : ℂ) : squarePairTerm g h u v 1
    = 1 := by
  simp [squarePairTerm, squarePairWeight_one, LSeries.convolution_def, squarePairCoeff_one]

private theorem squarePairTerm_zero (g h : HolomorphicNewform) (u v : ℂ) :
    squarePairTerm g h u v 0 = 0 := by
  simp [squarePairTerm]

private theorem squarePairTerm_mul (g h : HolomorphicNewform) (u v : ℂ)
    {m n : ℕ}
    (hmn : m.Coprime n) : squarePairTerm g h u v (m * n) = squarePairTerm g h u v m *
        squarePairTerm g h u v n := by
  simp only [squarePairTerm]
  rw [squarePairWeight_mul g hmn, squarePairConv_mul h u v hmn]
  ring

private theorem norm_squarePairTerm_le (g h : HolomorphicNewform) (u v : ℂ) (N : ℕ) :
    ‖squarePairTerm g h u v N‖ ≤ ∑ x ∈ N.divisorsAntidiagonal,
      ‖squarePairWeight g (x.1 * x.2) * (squarePairCoeff h u x.1 * squarePairCoeff h v x.2)‖ := by
  rw [squarePairTerm, LSeries.convolution_def]
  simp only
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
  rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]

private theorem summable_squarePairTerm (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (u v : ℂ)
    (hu : 0 < u.re) (hv : 0 < v.re) :
    Summable (fun x : ℕ × ℕ => ‖squarePairWeight g (x.1 * x.2) *
        (squarePairCoeff h u x.1 * squarePairCoeff h v x.2)‖) ∧
      Summable (fun N => ‖squarePairTerm g h u v N‖) := by
  set δ := min u.re v.re
  have hδ : 0 < δ := lt_min hu hv
  have hH := SquarePair.summable_isSquare_divisor_weight δ hδ
  have hfib := fun N => norm_squarePairFiber_le hRP g h u v δ (min_le_left _ _) (min_le_right _ _) N
  refine ⟨?_, ?_⟩
  · refine summable_pair_of_fiber _ (fun x => norm_nonneg _)
      (fun k => by simp [squarePairCoeff_zero])
      (fun k => by simp [squarePairCoeff_zero]) ?_
    exact Summable.of_nonneg_of_le (fun N => Finset.sum_nonneg fun _ _ => norm_nonneg _) hfib hH
  · exact Summable.of_nonneg_of_le (fun N => norm_nonneg _)
      (fun N => (norm_squarePairTerm_le g h u v N).trans (hfib N)) hH

/-- The Euler product of the square-pair series. -/
private theorem squarePairSeries_hasProd (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, squarePairTerm g h u v ((p : ℕ) ^ e))
      (squarePairSeries g h u v) := by
  obtain ⟨hpair, hnorm⟩ := summable_squarePairTerm hRP g h u v hu hv
  have hser : HasSum (squarePairTerm g h u v) (squarePairSeries g h u v) := by
    rw [squarePairSeries_eq_tsum_weight g h u v hu hv]
    exact hasSum_pair_convolution (squarePairWeight g) (squarePairCoeff h u) (squarePairCoeff h v)
        (squarePairCoeff_zero h u)
      (squarePairCoeff_zero h v) hpair.of_norm
  rw [← hser.tsum_eq]
  exact EulerProduct.eulerProduct_hasProd (squarePairTerm_one g h u v)
    (fun hmn => squarePairTerm_mul g h u v hmn) hnorm (squarePairTerm_zero g h u v)

private theorem isSquare_prime_pow_iff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    IsSquare (p ^ e) ↔ Even e := by
  constructor
  · rintro ⟨r, hr⟩
    have hdvd : r ∣ p ^ e := ⟨r, hr⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [← pow_add] at hr
    have := Nat.pow_right_injective hp.two_le hr
    exact ⟨j, this⟩
  · rintro ⟨j, rfl⟩
    exact ⟨p ^ j, pow_add p j j⟩

private theorem squarePairCoeff_prime_pow (h : HolomorphicNewform) (s : ℂ) (p i : ℕ) :
    squarePairCoeff h s (p ^ i) =
      ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ) * ((p : ℂ) ^ (-((1 / 2 : ℂ) + s))) ^ i := by
  rw [squarePairCoeff, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  congr 2
  ring_nf

private theorem squarePairConv_prime_pow (h : HolomorphicNewform) (u v : ℂ) {p : ℕ} (hp : p.Prime)
    (e : ℕ) :
    LSeries.convolution (squarePairCoeff h u) (squarePairCoeff h v) (p ^ e) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e,
        (((normalizedHeckeCoeff h (p ^ ij.1) : ℝ) : ℂ) * ((p : ℂ) ^ (-((1 / 2 : ℂ) + u))) ^ ij.1) *
        (((normalizedHeckeCoeff h (p ^ ij.2) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-((1 / 2 : ℂ) + v))) ^ ij.2) := by
  rw [LSeries.convolution_def]
  simp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b => squarePairCoeff h u a * squarePairCoeff h v b),
    Nat.divisors_prime_pow hp, Finset.sum_map, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hi' hp.pos, squarePairCoeff_prime_pow, squarePairCoeff_prime_pow]

private theorem coprime_badProduct_of_not_mem {g : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes g) : p.Coprime (badProduct g) := by
  rw [badProduct]
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  exact (Nat.coprime_primes hp hq').mpr (fun h => hpS (h ▸ hq))

private theorem squarePairWeight_prime_pow_of_not_mem (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime)
    (hpS : p ∉ badPrimes g) (e : ℕ) :
    squarePairWeight g (p ^ e) = if Even e then (if e = 0 then 1 else 1 - 1 / (p : ℂ)) else 0 := by
  have hcop : (p ^ e).Coprime (badProduct g) := (coprime_badProduct_of_not_mem hp hpS).pow_left e
  simp only [squarePairWeight]
  by_cases he : Even e
  · rw [ite_eq_left ⟨(isSquare_prime_pow_iff hp e).mpr he, hcop⟩, ite_eq_left he]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [ite_eq_right h0, Nat.primeFactors_prime_pow h0 hp, Finset.prod_singleton]
  · rw [ite_eq_right (fun h => he ((isSquare_prime_pow_iff hp e).mp h.1)), ite_eq_right he]

private theorem squarePairWeight_prime_pow_of_mem (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpS : p ∈ badPrimes g) {e : ℕ} (he : e ≠ 0) : squarePairWeight g (p ^ e) = 0 := by
  have hnc : ¬ (p ^ e).Coprime (badProduct g) := by
    intro hc
    have hdvd : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hpS
    exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left (dvd_pow_self p he) hc)) hdvd
  simp [squarePairWeight, hnc]

private theorem norm_prime_cpow_neg_lt_one {q : ℕ} (hq : q.Prime) (s : ℂ) (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-((1 / 2 : ℂ) + s))‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hq.pos]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt)
  simp; linarith

private theorem squarePairTerm_local (hRP : RamanujanPetersson) (g h : HolomorphicNewform) (u v : ℂ)
    (hu : 0 < u.re) (hv : 0 < v.re) (p : Nat.Primes) :
    ∑' e : ℕ, squarePairTerm g h u v ((p : ℕ) ^ e) =
      if (p : ℕ) ∈ badPrimes g then 1 else squarePairLocalSeries h p u v := by
  have hp : (p : ℕ).Prime := p.2
  by_cases hS : (p : ℕ) ∈ badPrimes g
  · rw [ite_eq_left hS, tsum_eq_single 0]
    · simp [squarePairTerm_one]
    · intro e he
      simp [squarePairTerm, squarePairWeight_prime_pow_of_mem g hp hS he]
  rw [ite_eq_right hS]
  set q : ℕ := (p : ℕ)
  set x : ℂ := (q : ℂ) ^ (-((1 / 2 : ℂ) + u))
  set y : ℂ := (q : ℂ) ^ (-((1 / 2 : ℂ) + v))
  set α : ℕ → ℂ := fun i => ((normalizedHeckeCoeff h (q ^ i) : ℝ) : ℂ)
  set l : ℂ := ((normalizedHeckeCoeff h q : ℝ) : ℂ)
  set ε : ℂ := if q ∣ level h then (0 : ℂ) else 1
  have hα0 : α 0 = 1 := by simp [α, normalizedHeckeCoeff_one]
  have hα1 : α 1 = l := by simp [α, l]
  have hrec : ∀ i, α (i + 2) = l * α (i + 1) - ε * α i := fun i =>
      normalizedHeckeCoeff_prime_pow_rec h hp i
  have hαb : ∀ i, ‖α i‖ ≤ i + 1 := fun i => norm_normalizedHeckeCoeff_prime_pow_le hRP h hp i
  have hx : ‖x‖ < 1 := norm_prime_cpow_neg_lt_one hp u hu
  have hy : ‖y‖ < 1 := norm_prime_cpow_neg_lt_one hp v hv
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  have hy' : ‖-y‖ < 1 := by rwa [norm_neg]
  obtain ⟨-, hA⟩ := hasSum_recurrence α l ε hα0 hα1 hrec hαb hx
  obtain ⟨-, hB⟩ := hasSum_recurrence α l ε hα0 hα1 hrec hαb hy
  obtain ⟨-, hA'⟩ := hasSum_recurrence α l ε hα0 hα1 hrec hαb hx'
  obtain ⟨-, hB'⟩ := hasSum_recurrence α l ε hα0 hα1 hrec hαb hy'
  have hE := hasSum_even_part α α x y _ _ _ _ (summable_norm_coeff_pow α hαb hx)
    (summable_norm_coeff_pow α hαb hy) hA hB hA' hB'
  set T : ℕ → ℂ := fun e => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal e,
    (α ij.1 * x ^ ij.1) * (α ij.2 * y ^ ij.2)
  have hT0 : T 0 = 1 := by simp [T, hα0]
  have hW := hasSum_density_weight T _ (1 / (q : ℂ)) hT0 hE
  have hfun : (fun e : ℕ => squarePairTerm g h u v (q ^ e)) =
      fun e => if Even e then (if e = 0 then 1 else (1 - 1 / (q : ℂ))) * T e else 0 := by
    funext e
    rw [squarePairTerm, squarePairWeight_prime_pow_of_not_mem g hp hS e,
        squarePairConv_prime_pow h u v hp e]
    split_ifs <;> simp [T, α, x, y]
  rw [hfun, hW.tsum_eq]
  simp only [squarePairLocalSeries, localPairGenerating,
    reciprocalLocalPolynomial_eval_eq_quadratic, mul_one, mul_neg_one]
  rw [mul_inv, mul_inv]

/-- A finite set of primes as a `Finset` of `Nat.Primes`. -/
private noncomputable def primesFinset (S : Finset ℕ) : Finset Nat.Primes :=
  S.preimage (fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn

private theorem mem_primesFinset (S : Finset ℕ) (p : Nat.Primes) :
    p ∈ primesFinset S ↔ (p : ℕ) ∈ S := Finset.mem_preimage

private theorem prod_primesFinset (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (F : ℕ → ℂ) :
    ∏ p ∈ primesFinset S, F (p : ℕ) = ∏ q ∈ S, F q :=
  Finset.prod_preimage _ S _ F (fun x hx hx' => absurd ⟨⟨x, hS x hx⟩, rfl⟩ hx')

/-- Deleting finitely many primes from an Euler product with invertible factors. -/
private theorem hasProd_deleted (f : Nat.Primes → ℂ) (a : ℂ) (ha : HasProd f a)
    (hinv : Multipliable (fun p => (f p)⁻¹)) (hf : ∀ p, f p ≠ 0) (S : Finset ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ S then 1 else f p)
        (a * (∏ p ∈ primesFinset S, f p)⁻¹) ∧
      ∃ b, HasProd (fun p : Nat.Primes => (if (p : ℕ) ∈ S then 1 else f p)⁻¹) b ∧
        (a * (∏ p ∈ primesFinset S, f p)⁻¹) * b = 1 := by
  classical
  have h1 := hasProd_ite_finset ha (primesFinset S) (fun p _ => hf p)
  have h1' : HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ S then 1 else f p)
      (a * (∏ p ∈ primesFinset S, f p)⁻¹) :=
    h1.congr_fun fun p => by simp only [mem_primesFinset]
  have h2 := hasProd_ite_finset hinv.hasProd (primesFinset S) (fun p _ => inv_ne_zero (hf p))
  have h2' : HasProd (fun p : Nat.Primes => (if (p : ℕ) ∈ S then 1 else f p)⁻¹)
      ((∏' p, (f p)⁻¹) * (∏ p ∈ primesFinset S, (f p)⁻¹)⁻¹) :=
    h2.congr_fun fun p => by simp only [mem_primesFinset]; split_ifs <;> simp
  refine ⟨h1', _, h2', hasProd_mul_inv_eq_one h1' h2' fun p => ?_⟩
  split_ifs
  · exact one_ne_zero
  · exact hf p

/-- The chosen local polynomial of `L(·, sym² h)` at a prime. -/
private noncomputable def symmetricSquarePoly (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (p : Nat.Primes) :
    Polynomial ℂ :=
  Classical.choose (SquarePair.exists_symmetricSquareLocalFactor_eq_inv_eval hRP h p p.2)

private theorem symmetricSquarePoly_spec (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (p : Nat.Primes) :
    (symmetricSquarePoly hRP h p).natDegree ≤ 4 ∧ (symmetricSquarePoly hRP h p).eval 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → (symmetricSquarePoly hRP h p).eval z ≠ 0) ∧
      ∀ s : ℂ, symmetricSquareLocalFactor h p s =
          ((symmetricSquarePoly hRP h p).eval (((p : ℕ) : ℂ) ^ (-s)))⁻¹ :=
  Classical.choose_spec (SquarePair.exists_symmetricSquareLocalFactor_eq_inv_eval hRP h p p.2)

private theorem symmetricSquareL_hasProd (hRP : RamanujanPetersson) (h : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => symmetricSquareLocalFactor h p z) (symmetricSquareL h z) ∧
      Multipliable (fun p : Nat.Primes => (symmetricSquareLocalFactor h p z)⁻¹) ∧
      ∀ p : Nat.Primes, symmetricSquareLocalFactor h p z ≠ 0 := by
  obtain ⟨hm1, hm2⟩ := multipliable_poly_primes (symmetricSquarePoly hRP h)
      (fun p => (symmetricSquarePoly_spec hRP h p).1)
    (fun p => (symmetricSquarePoly_spec hRP h p).2.1) (fun p =>
        (symmetricSquarePoly_spec hRP h p).2.2.1) z hz
  have heq : ∀ p : Nat.Primes, symmetricSquareLocalFactor h p z =
      ((symmetricSquarePoly hRP h p).eval (((p : ℕ) : ℂ) ^ (-z)))⁻¹ := fun p =>
          (symmetricSquarePoly_spec hRP h p).2.2.2 z
  have hne : ∀ p : Nat.Primes, symmetricSquareLocalFactor h p z ≠ 0 := by
    intro p
    rw [heq]
    refine inv_ne_zero ((symmetricSquarePoly_spec hRP h p).2.2.1 _ ?_)
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by simp; linarith)
  refine ⟨?_, ?_, hne⟩
  · have hmul : Multipliable (fun p : Nat.Primes => symmetricSquareLocalFactor h p z) := by
      simp_rw [heq]; exact hm2
    convert hmul.hasProd using 1
    unfold symmetricSquareL symmetricSquareLOf
    split_ifs with hex
    · rw [hex.choose_spec.2 z hz]; rfl
    · rfl
  · simp_rw [heq, inv_inv]; exact hm1

private theorem deletedSymmetricSquareL_hasProd (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ badPrimes g then 1 else
        symmetricSquareLocalFactor h p z) (deletedSymmetricSquareL h (badPrimes g) z) ∧
      ∃ b, HasProd (fun p : Nat.Primes => (if (p : ℕ) ∈ badPrimes g then 1 else
        symmetricSquareLocalFactor h p z)⁻¹) b ∧ deletedSymmetricSquareL h (badPrimes g) z *
            b = 1 := by
  obtain ⟨ha, hinv, hne⟩ := symmetricSquareL_hasProd hRP h z hz
  have hval : deletedSymmetricSquareL h (badPrimes g) z = symmetricSquareL h z *
      (∏ p ∈ primesFinset (badPrimes g), symmetricSquareLocalFactor h p z)⁻¹ := by
    rw [deletedSymmetricSquareL, ← Finset.prod_inv_distrib]
    congr 1
    exact (prod_primesFinset _ (fun q hq => Nat.prime_of_mem_primeFactors hq)
      (fun q => (symmetricSquareLocalFactor h q z)⁻¹)).symm
  rw [hval]
  exact hasProd_deleted _ _ ha hinv hne (badPrimes g)

private theorem deletedZeta_hasProd (g : HolomorphicNewform) (w : ℂ) (hw : 1 < w.re) :
    HasProd (fun p : Nat.Primes => if (p : ℕ) ∈ badPrimes g then 1 else
        (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹) (deletedZeta g w) ∧
      ∃ b, HasProd (fun p : Nat.Primes => (if (p : ℕ) ∈ badPrimes g then 1 else
        (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹)⁻¹) b ∧ deletedZeta g w * b = 1 := by
  have ha := riemannZeta_eulerProduct_hasProd hw
  have hlt : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-w)‖ < 1 := by
    intro p
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by simp; linarith)
  have hne1 : ∀ p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-w)) ≠ 0 := by
    intro p h0
    have h1 : ((p : ℕ) : ℂ) ^ (-w) = 1 := (sub_eq_zero.mp h0).symm
    have := hlt p
    rw [h1] at this
    simp at this
  have hne : ∀ p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹ ≠ 0 := fun p => inv_ne_zero (hne1 p)
  obtain ⟨hm1, -⟩ := multipliable_poly_primes (fun _ => 1 - Polynomial.X)
    (fun _ => by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp)
    (fun _ => by simp)
    (fun _ z hz => by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      intro h0
      rw [← sub_eq_zero.mp h0] at hz
      simp at hz) w hw
  have hinv : Multipliable (fun p : Nat.Primes => ((1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹)⁻¹) := by
    simp_rw [inv_inv]
    simpa using hm1
  have hval : deletedZeta g w = riemannZeta w *
      (∏ p ∈ primesFinset (badPrimes g), (1 - ((p : ℕ) : ℂ) ^ (-w))⁻¹)⁻¹ := by
    rw [deletedZeta, ← Finset.prod_inv_distrib]
    simp only [inv_inv]
    congr 1
    exact (prod_primesFinset _ (fun q hq => Nat.prime_of_mem_primeFactors hq)
      (fun q => 1 - (q : ℂ) ^ (-w))).symm
  rw [hval]
  exact hasProd_deleted _ _ ha hinv hne (badPrimes g)


/-- **Factorization of the square-pair series.** For `Re u, Re v > 0`,
`𝒟_h(u,v) = 𝒟_h^mer(u,v)`. -/
theorem squarePairSeries_eq_squarePairContinuation (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (u v : ℂ)
    (hu : 0 < u.re) (hv : 0 < v.re) :
    squarePairSeries g h u v = squarePairContinuation g h u v := by
  have hw : 1 < (1 + u + v).re := by simp; linarith
  have hz1 : 1 < (1 + 2 * u).re := by simp; linarith
  have hz3 : 1 < (1 + 2 * v).re := by simp; linarith
  have hser : HasProd (fun p : Nat.Primes =>
      if (p : ℕ) ∈ badPrimes g then 1 else squarePairLocalSeries h p u v)
      (squarePairSeries g h u v) := by
    refine (squarePairSeries_hasProd hRP g h u v hu hv).congr_fun fun p => ?_
    rw [squarePairTerm_local hRP g h u v hu hv p]
  obtain ⟨-, bZ, hbZ, hZb⟩ := deletedZeta_hasProd g (1 + u + v) hw
  obtain ⟨-, b1, hb1, hL1b⟩ := deletedSymmetricSquareL_hasProd hRP g h (1 + 2 * u) hz1
  obtain ⟨-, b2, hb2, hL2b⟩ := deletedSymmetricSquareL_hasProd hRP g h (1 + u + v) hw
  obtain ⟨-, b3, hb3, hL3b⟩ := deletedSymmetricSquareL_hasProd hRP g h (1 + 2 * v) hz3
  have hR : HasProd (fun p : Nat.Primes => squarePairLocalFactor g h p u v)
      (squarePairSeries g h u v * bZ * b1 * b2 * b3) := by
    refine ((((hser.mul hbZ).mul hb1).mul hb2).mul hb3).congr_fun fun p => ?_
    simp only [squarePairLocalFactor]
    split_ifs <;> simp
  have hres : squarePairResidual g h u v = squarePairSeries g h u v * bZ * b1 * b2 * b3 :=
    hR.tprod_eq
  have huv : u + v ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  rw [squarePairContinuation, ite_eq_right huv, hres]
  have e : deletedZeta g (1 + u + v) * deletedSymmetricSquareL h (badPrimes g) (1 + 2 * u) *
      deletedSymmetricSquareL h (badPrimes g) (1 + u + v) *
      deletedSymmetricSquareL h (badPrimes g) (1 + 2 * v) *
      (squarePairSeries g h u v * bZ * b1 * b2 * b3) =
      squarePairSeries g h u v * (deletedZeta g (1 + u + v) * bZ) *
        (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * u) * b1) *
        (deletedSymmetricSquareL h (badPrimes g) (1 + u + v) * b2) *
        (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * v) * b3) := by ring
  rw [e, hZb, hL1b, hL2b, hL3b]
  ring


end AnalyticRankExpDecay
