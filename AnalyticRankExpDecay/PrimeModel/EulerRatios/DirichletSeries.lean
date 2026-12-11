module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.DirichletSeries
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.PrimeModel.BlockMoments.EulerLimit
import AnalyticRankExpDecay.PrimeModel.EulerRatios.BlockPolynomials
import AnalyticRankExpDecay.PrimeModel.EulerRatios.RandomMultiplicative
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Euler products as Dirichlet series in the prime model

For `Re s > 1/2` the finite Euler products of the model, evaluated at the random state `ξ`, are
the partial products of the random Dirichlet series `∑ λ_f(n) ξ(n) n^{-s}`. This file proves that
the partial sums of this series converge to `modelL` in every model `L^r` with `r ≥ 1`
(`modelL_partialSum_tendsto`): the restricted Dirichlet series of each finite Euler product is
summed by multiplicativity, the moment majorant of `RandomMultiplicative` is summable for
`σ > 1/2`, and the Euler-product limit of `BlockMoments.EulerLimit` identifies the limit. From the
finite tail bound it then deduces the auxiliary outside-prime norm of the model Euler tail.

## Main results

* `modelL_partialSum_tendsto`: the partial sums `∑_{n ≤ N} λ_f(n) ξ(n) n^{-s}` converge to
  `L(s, f; ξ)` in `L^r(ν)`, for either law `ν`.
* `modelEulerTail_modelNorm_le`: `‖L^∘_{>Z}(s)‖_{2,ν} ≤ C [1 + (δ log D · θ)⁻¹]⁵` for
  `s = 1/2 + δ/2 + it`, `Z = D^θ`.
-/
@[expose] public section

open Filter Topology MeasureTheory

namespace AnalyticRankExpDecay

/-! ### Summability of the moment majorant -/

private theorem momentMajorant_one (S : Finset ℕ) (K : ℕ) (σ : ℝ) :
    momentMajorant S K σ 1 = 1 := by
  unfold momentMajorant
  rw [ite_eq_left (show EvenAt S 1 from fun p _ _ => by simp)]
  simp

private theorem momentMajorant_mul (S : Finset ℕ) (K : ℕ) {σ : ℝ} {m n : ℕ}
    (hmn : m.Coprime n) :
    momentMajorant S K σ (m * n) = momentMajorant S K σ m * momentMajorant S K σ n := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp hmn]; simp [momentMajorant_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hmn]; simp [momentMajorant_one]
  unfold momentMajorant
  rw [Nat.Coprime.card_divisors_mul hmn]
  have hE := evenAt_mul (S := S) hm.ne' hn.ne' hmn
  by_cases h1 : EvenAt S m <;> by_cases h2 : EvenAt S n
  · rw [ite_eq_left (hE.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_pow]
    ring
  · rw [ite_eq_right (fun h => h2 (hE.mp h).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hE.mp h).1), ite_eq_right h1, zero_mul]
  · rw [ite_eq_right (fun h => h1 (hE.mp h).1), ite_eq_right h1, zero_mul]

private theorem momentMajorant_prime_pow (S : Finset ℕ) (K : ℕ) (σ : ℝ) {p : ℕ} (hp : p.Prime)
    (e : ℕ) :
    momentMajorant S K σ (p ^ e) =
      if p ∉ S → Even e then ((e : ℝ) + 1) ^ K * ((p : ℝ) ^ (-σ)) ^ e else 0 := by
  classical
  unfold momentMajorant
  have hE : EvenAt S (p ^ e) ↔ (p ∉ S → Even e) := by
    unfold EvenAt
    rw [hp.factorization_pow]
    constructor
    · intro h hpS
      have := h p hp hpS
      simpa using this
    · intro h q hq hqS
      by_cases hqp : q = p
      · subst hqp; simpa using h hqS
      · simp [Ne.symm hqp]
  have hcard : (p ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hpow : ((p ^ e : ℕ) : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ e := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  by_cases h : p ∉ S → Even e
  · rw [ite_eq_left (hE.mpr h), ite_eq_left h, hcard, hpow]; push_cast; ring
  · rw [ite_eq_right (fun h' => h (hE.mp h')), ite_eq_right h]

/-- The moment majorant is summable for `σ > 1/2`. -/
private theorem summable_momentMajorant (S : Finset ℕ) (K : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (momentMajorant S K σ) := by
  classical
  have hσ0 : σ ≠ 0 := by linarith
  set x₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hx₀0 : 0 < x₀ := by positivity
  have hx₀1 : x₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeom : ∀ j : ℕ, Summable (fun e : ℕ => ((e : ℝ) + j) ^ K * x₀ ^ e) := by
    intro j
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) K
      (by rw [Real.norm_of_nonneg hx₀0.le]; exact hx₀1)
    have h2 := (summable_nat_add_iff j).mpr h1
    have h3 : Summable (fun e : ℕ => (x₀ ^ j)⁻¹ * ((((e + j : ℕ) : ℝ)) ^ K * x₀ ^ (e + j))) :=
      h2.mul_left _
    refine h3.congr fun e => ?_
    rw [pow_add]; push_cast; field_simp
  have hgeom1 : Summable (fun e : ℕ => ((e : ℝ) + 1) ^ K * x₀ ^ e) := by simpa using hgeom 1
  have hgeom3 : Summable (fun e : ℕ => ((e : ℝ) + 3) ^ K * x₀ ^ e) := by simpa using hgeom 3
  set M := ∑' e : ℕ, ((e : ℝ) + 1) ^ K * x₀ ^ e
  set M₂ := ∑' e : ℕ, ((e : ℝ) + 3) ^ K * x₀ ^ e
  set M' := max M 1
  set ζ := ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))
  have hζs : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) := Real.summable_nat_rpow.mpr (by
      linarith)
  have hM₂ : 0 ≤ M₂ := tsum_nonneg fun e => by positivity
  -- the local factors
  have hxp : ∀ p : ℕ, p.Prime → 0 < (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ x₀ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    refine ⟨by positivity, ?_⟩
    calc (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by
        linarith)
      _ ≤ x₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hloc_le : ∀ p : ℕ, p.Prime → ∀ e : ℕ,
      momentMajorant S K σ (p ^ e) ≤ ((e : ℝ) + 1) ^ K * ((p : ℝ) ^ (-σ)) ^ e := by
    intro p hp e
    rw [momentMajorant_prime_pow S K σ hp e]
    split_ifs
    · exact le_rfl
    · have := (hxp p hp).1; positivity
  have hloc_summ : ∀ p : ℕ, p.Prime → Summable (fun e : ℕ => ((e : ℝ) + 1) ^ K * ((p : ℝ) ^ (-σ)) ^
      e) := by
    intro p hp
    refine Summable.of_nonneg_of_le (fun e => by have := (hxp p hp).1; positivity)
      (fun e => ?_) hgeom1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hxp p hp).1.le (hxp p hp).2 e) (by
        positivity)
  have hloc_summ' : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖momentMajorant S K σ (p ^ e)‖) :=
      by
    intro p hp
    refine Summable.of_nonneg_of_le (fun e => norm_nonneg _) (fun e => ?_) (hloc_summ p hp)
    rw [Real.norm_of_nonneg (momentMajorant_nonneg _ _ _ _)]
    exact hloc_le p hp e
  have hT : ∀ p : ℕ, p.Prime → ∑' e : ℕ, momentMajorant S K σ (p ^ e) ≤
      (if p ∈ S then M' else 1) * Real.exp (M₂ * (p : ℝ) ^ (-(2 * σ))) := by
    intro p hp
    obtain ⟨hx0, hx1⟩ := hxp p hp
    set x := (p : ℝ) ^ (-σ)
    have hsum : Summable (fun e : ℕ => momentMajorant S K σ (p ^ e)) :=
      (hloc_summ' hp).of_norm
    by_cases hpS : p ∈ S
    · rw [ite_eq_left hpS]
      have h1 : ∑' e : ℕ, momentMajorant S K σ (p ^ e) ≤ M := by
        refine hsum.tsum_le_tsum (fun e => (hloc_le p hp e).trans ?_) hgeom1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx1 e) (by positivity)
      have h2 : 1 ≤ Real.exp (M₂ * (p : ℝ) ^ (-(2 * σ))) :=
        Real.one_le_exp (by positivity)
      calc _ ≤ M := h1
        _ ≤ M' := le_max_left _ _
        _ ≤ M' * Real.exp (M₂ * (p : ℝ) ^ (-(2 * σ))) :=
            le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _)) h2
    · rw [ite_eq_right hpS, one_mul]
      have hx2 : x ^ 2 = (p : ℝ) ^ (-(2 * σ)) := by
        simp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg
            _)]; congr 1; push_cast; ring
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
      have h0 : momentMajorant S K σ (p ^ 0) = 1 := by rw [pow_zero, momentMajorant_one]
      have h1 : momentMajorant S K σ (p ^ (0 + 1)) = 0 := by
        rw [momentMajorant_prime_pow S K σ hp, ite_eq_right]
        intro h; exact absurd (h hpS) (by decide)
      rw [h0, h1, zero_add]
      have h2 : ∑' e : ℕ, momentMajorant S K σ (p ^ (e + 1 + 1)) ≤ x ^ 2 * M₂ := by
        rw [← tsum_mul_left]
        refine ((summable_nat_add_iff 2).mpr hsum).tsum_le_tsum (fun e => ?_)
          (hgeom3.mul_left _)
        refine (hloc_le p hp _).trans ?_
        rw [show e + 1 + 1 = e + 2 by ring, pow_add]
        push_cast
        have : x ^ e ≤ x₀ ^ e := pow_le_pow_left₀ hx0.le hx1 e
        have h3 : ((e : ℝ) + 2 + 1) ^ K = ((e : ℝ) + 3) ^ K := by ring_nf
        rw [h3]
        calc _ = x ^ 2 * (((e : ℝ) + 3) ^ K * x ^ e) := by ring
          _ ≤ x ^ 2 * (((e : ℝ) + 3) ^ K * x₀ ^ e) := by gcongr
      rw [hx2] at h2
      have := Real.add_one_le_exp (M₂ * (p : ℝ) ^ (-(2 * σ)))
      have h3 : (p : ℝ) ^ (-(2 * σ)) * M₂ = M₂ * (p : ℝ) ^ (-(2 * σ)) := mul_comm _ _
      linarith
  -- partial sums
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, momentMajorant S K σ k ≤
      M' ^ S.card * Real.exp (M₂ * ζ) := by
    intro N
    obtain ⟨hsm, hhas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := momentMajorant S K σ) (momentMajorant_one S K σ)
      (fun hmn => momentMajorant_mul S K hmn) (fun hp => hloc_summ' hp) N
    have hsm' : Summable (fun m : N.smoothNumbers => momentMajorant S K σ m) := hsm.of_norm
    have h1 : ∑ k ∈ Finset.range N, momentMajorant S K σ k ≤
        ∑' m : N.smoothNumbers, momentMajorant S K σ m := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => k = 0)]
      have hz : ∑ k ∈ (Finset.range N).filter (fun k => k = 0), momentMajorant S K σ k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [(Finset.mem_filter.mp hk).2, momentMajorant_zero S K hσ0]
      rw [hz, zero_add]
      have hmem : ∀ k ∈ (Finset.range N).filter (fun k => ¬ k = 0), k ∈ N.smoothNumbers := by
        intro k hk
        obtain ⟨hkN, hk0⟩ := Finset.mem_filter.mp hk
        rw [Nat.mem_smoothNumbers']
        intro p hp hpk
        exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk) (Finset.mem_range.mp hkN)
      rw [← Finset.sum_subtype_of_mem (f := momentMajorant S K σ) hmem]
      exact hsm'.sum_le_tsum _ (fun _ _ => momentMajorant_nonneg _ _ _ _)
    have h2 := hhas.tsum_eq
    refine h1.trans ?_
    rw [h2]
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, momentMajorant S K σ (p ^ e)
        ≤ ∏ p ∈ N.primesBelow, ((if p ∈ S then M' else 1) * Real.exp (M₂ * (p : ℝ) ^ (-(2 * σ)))) :=
          Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun e => momentMajorant_nonneg _ _ _ _)
            (fun p hp => hT p (Nat.mem_primesBelow.mp hp).2)
      _ = (∏ p ∈ N.primesBelow, (if p ∈ S then M' else 1)) *
            Real.exp (M₂ * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(2 * σ))) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ M' ^ S.card * Real.exp (M₂ * ζ) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            apply pow_le_pow_right₀ (le_max_right _ _)
            exact Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
          · apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ hM₂
            exact hζs.sum_le_tsum _ (fun _ _ => by positivity)
  exact summable_of_sum_range_le (fun k => momentMajorant_nonneg _ _ _ _) hbound

/-! ### Euler products as Dirichlet series -/

private theorem natCast_pow_cpow_neg {p : ℕ} (hp : 0 < p) (e : ℕ) (s : ℂ) :
    (((p ^ e : ℕ) : ℂ)) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e := by
  rw [natCast_cpow_eq_exp (pow_pos hp e), natCast_cpow_eq_exp hp, ← Complex.exp_nat_mul]
  congr 1
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

/-- The terms of the restricted Dirichlet series. -/
private noncomputable def dirTerm (f : HolomorphicNewform) (s : ℂ) (ζ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ζ n * (n : ℂ) ^ (-s)

private theorem dirTerm_one (f : HolomorphicNewform) (s : ℂ) (ζ : ℕ → ℂ) : dirTerm f s ζ 1 = 1 := by
  simp [dirTerm, normalizedHeckeCoeff_one, multiplicativeState]

private theorem dirTerm_mul (f : HolomorphicNewform) (s : ℂ) (ζ : ℕ → ℂ)
    {m n : ℕ} (hmn : m.Coprime n) : dirTerm f s ζ (m * n) = dirTerm f s ζ m * dirTerm f s ζ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp hmn]; simp [dirTerm_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hmn]; simp [dirTerm_one]
  unfold dirTerm
  rw [ofReal_normalizedHeckeCoeff_mul_of_coprime f hm hn hmn,
    multiplicativeState_mul ζ hm.ne' hn.ne', Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

private theorem dirTerm_prime_pow (f : HolomorphicNewform) (s : ℂ) (ζ : ℕ → ℂ) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    dirTerm f s ζ (p ^ e) = ((normalizedHeckeCoeff f (p ^ e) : ℝ) : ℂ) * (ζ p * (p : ℂ) ^ (-s)) ^
        e := by
  unfold dirTerm
  have hms : multiplicativeState ζ (p ^ e) = ζ p ^ e := by
    unfold multiplicativeState
    rw [hp.factorization_pow, Finsupp.prod_single_index (by simp)]
  rw [natCast_pow_cpow_neg hp.pos, mul_pow, hms]
  ring

private theorem norm_dirTerm_prime_pow_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s : ℂ} {ζ : ℕ → ℂ} (hζ : ∀ p, ‖ζ p‖ ≤ 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ‖dirTerm f s ζ (p ^ e)‖ ≤ ((e : ℝ) + 1) * ((p : ℝ) ^ (-s.re)) ^ e := by
  rw [dirTerm_prime_pow f s ζ hp e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_mul,
    Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h1 := abs_normalizedHeckeCoeff_prime_pow_le hRP f p hp e
  have h2 : ‖ζ p‖ * (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-s.re) :=
    mul_le_of_le_one_left (by positivity) (hζ p)
  exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 e) (by positivity) (by positivity)

private theorem summable_local_dirTerm (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 0 < s.re) {ζ : ℕ → ℂ} (hζ : ∀ p, ‖ζ p‖ ≤ 1) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖dirTerm f s ζ (p ^ e)‖) := by
  have hx : ‖(p : ℝ) ^ (-s.re)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hx).add
    (summable_geometric_of_norm_lt_one hx)
  refine Summable.of_nonneg_of_le (fun e => norm_nonneg _) (fun e => ?_) h1
  refine (norm_dirTerm_prime_pow_le hRP f hζ hp e).trans (le_of_eq ?_)
  ring

/-- An Euler product over a finite set of primes is the corresponding Dirichlet series. -/
private theorem dirTerm_hasSum (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 0 < s.re) (ζ : ℕ → ℂ) (hζ : ∀ p, ‖ζ p‖ ≤ 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Summable (fun n => ‖dirTerm f s (fun p => if p ∈ P then ζ p else 0) n‖) ∧
      HasSum (dirTerm f s (fun p => if p ∈ P then ζ p else 0))
        (∏ p ∈ P, ((reciprocalLocalPolynomial f p).eval (ζ p * (p : ℂ) ^ (-s)))⁻¹) := by
  classical
  set ζP : ℕ → ℂ := fun p => if p ∈ P then ζ p else 0
  have hζP : ∀ p, ‖ζP p‖ ≤ 1 := fun p => by
    simp only [ζP]; split_ifs
    · exact hζ p
    · simp
  set N := P.sup id + 1
  obtain ⟨hsm, hhas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := dirTerm f s ζP) (dirTerm_one f s ζP) (fun hmn => dirTerm_mul f s ζP hmn)
    (fun hp => summable_local_dirTerm hRP f hs hζP hp) N
  have hsupp : Function.support (dirTerm f s ζP) ⊆ N.smoothNumbers := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Nat.mem_smoothNumbers']
    intro q hq hqn
    have hn0 : n ≠ 0 := by
      rintro rfl; apply hn; simp [dirTerm, normalizedHeckeCoeff]
    by_contra hqN
    apply hn
    have hqP : q ∉ P := fun hqP => hqN (Nat.lt_succ_of_le (Finset.le_sup (f := id) hqP))
    have : multiplicativeState ζP n = 0 := by
      unfold multiplicativeState Finsupp.prod
      apply Finset.prod_eq_zero (i := q)
      · rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
      · simp only [ζP, ite_eq_right hqP]
        exact zero_pow (Nat.pos_of_ne_zero (by
          have := Nat.Prime.factorization_pos_of_dvd hq hn0 hqn; omega)).ne'
    simp [dirTerm, this]
  have hloc : ∀ p ∈ N.primesBelow, ∑' e : ℕ, dirTerm f s ζP (p ^ e) =
      if p ∈ P then ((reciprocalLocalPolynomial f p).eval (ζ p * (p : ℂ) ^ (-s)))⁻¹ else 1 := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    simp_rw [dirTerm_prime_pow f s ζP hpp]
    have hz : ‖ζP p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
      have : (p : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
      calc ‖ζP p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hζP p) (by positivity)
        _ < 1 := by linarith
    rw [(hasSum_local_coefficients hRP f hpp _ hz).tsum_eq]
    simp only [ζP]
    split_ifs
    · rfl
    · simp only [zero_mul, reciprocalLocalPolynomial]
      split_ifs <;> simp
  have hprod : ∏ p ∈ N.primesBelow, ∑' e : ℕ, dirTerm f s ζP (p ^ e) =
      ∏ p ∈ P, ((reciprocalLocalPolynomial f p).eval (ζ p * (p : ℂ) ^ (-s)))⁻¹ := by
    rw [Finset.prod_congr rfl hloc, Finset.prod_ite, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · exact fun h => h.2
    · intro hp
      exact ⟨⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hp), hP p hp⟩, hp⟩
  refine ⟨?_, ?_⟩
  · have hsupp' : Function.support (fun n => ‖dirTerm f s ζP n‖) ⊆ N.smoothNumbers := by
      intro n hn; apply hsupp; rw [Function.mem_support] at hn ⊢; intro h; apply hn; simp [h]
    have := (summable_subtype_iff_indicator (f := fun n => ‖dirTerm f s ζP n‖)
      (s := N.smoothNumbers)).mp hsm
    rwa [Set.indicator_eq_self.mpr hsupp'] at this
  · rw [← hprod]
    exact (hasSum_subtype_iff_of_support_subset hsupp).mp hhas

open scoped Classical in
private theorem multiplicativeState_restrict (ζ : ℕ → ℂ) (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    multiplicativeState (fun p => if p ∈ P then ζ p else 0) n =
      if (∃ p, p.Prime ∧ p ∣ n ∧ p ∉ P) then 0 else multiplicativeState ζ n := by
  unfold multiplicativeState Finsupp.prod
  split_ifs with h
  · obtain ⟨q, hq, hqn, hqP⟩ := h
    apply Finset.prod_eq_zero (i := q)
    · rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
    · simp only [ite_eq_right hqP]
      exact zero_pow (by have := Nat.Prime.factorization_pos_of_dvd hq hn hqn; omega)
  · push Not at h
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.support_factorization] at hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    simp only [ite_eq_left (h p hpp hpn)]

private theorem norm_multiplicativeState_restrict_le (ζ : ℕ → ℂ) (hζ : ∀ p, ‖ζ p‖ ≤ 1)
    (P : Finset ℕ) (n : ℕ) :
    ‖multiplicativeState (fun p => if p ∈ P then ζ p else 0) n‖ ≤
      ‖multiplicativeState (fun p => if p ∈ P then (1 : ℂ) else 0) n‖ := by
  unfold multiplicativeState Finsupp.prod
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖if p ∈ P then ζ p else 0‖ ≤ ‖if p ∈ P then (1 : ℂ) else 0‖
  split_ifs
  · rw [norm_one]; exact hζ p
  · exact le_rfl

private theorem measurable_decode_mult (n : ℕ) :
    Measurable (fun ω => multiplicativeState (decodePrimeState ω) n) := by
  unfold multiplicativeState Finsupp.prod
  exact Finset.measurable_prod _ fun p _ =>
    ((measurable_pi_apply p).comp measurable_decodePrimeState).pow_const _

/-- The finite Euler prefix in terms of the prescribed state. -/
private theorem prefixEuler_eq_prod (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (ω : ℕ → Fin 3) (x : ℝ) (s : ℂ) :
    prefixEuler f S eta (decodePrimeState ω) x s =
      ∏ p ∈ S ∪ goodPrimePrefix S x,
        ((reciprocalLocalPolynomial f p).eval (fixedState S eta ω p * (p : ℂ) ^ (-s)))⁻¹ := by
  classical
  have hdisj : Disjoint S (goodPrimePrefix S x) := by
    rw [Finset.disjoint_left]
    intro p hpS hpH
    exact (Finset.mem_filter.mp hpH).2.2 hpS
  rw [Finset.prod_union hdisj]
  simp only [prefixEuler, finiteEuler, fixedEulerFactor, finiteGoodEuler]
  congr 1
  · exact Finset.prod_congr rfl fun p hp => by simp [fixedState, hp]
  · exact Finset.prod_congr rfl fun p hp => by
      simp [fixedState, (Finset.mem_filter.mp hp).2.2]

/-- Dirichlet-series identification: for fixed `s` with `Re s > 1/2`, fixed `r ≥ 1` and either law
`ν`, the partial sums `∑_{1 ≤ n ≤ N} λ_f(n) ξ(n) n^{-s}` (all `n`, the coordinates of `ξ` at `S`
being the prescribed `eta`) converge to `L(s, f; ξ)` (`modelL`) in the model `L^r`: the differences
are in `L^r` and their `L^r` norm tends to `0`. -/
theorem modelL_partialSum_tendsto (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (s : ℂ) (hs : 1 / 2 < s.re) (r : ℝ) (hr : 1 ≤ r)
    (nu : ℕ → ℝ)
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ N : ℕ, Integrable
      (fun ω : ℕ → Fin 3 =>
        ‖(∑ n ∈ Finset.Icc 1 N, (normalizedHeckeCoeff f n : ℂ) *
            multiplicativeState (decodePrimeState ω) n * (n : ℂ) ^ (-s)) -
          modelL f (badPrimes f) eta (decodePrimeState ω) s‖ ^ r)
      (primeModelMeasure nu (badPrimes f) eta hnu heta)) ∧
    Tendsto
      (fun N : ℕ => modelNorm nu (badPrimes f) eta hnu heta r
        (fun xi : ℕ → ℂ =>
          (∑ n ∈ Finset.Icc 1 N, (normalizedHeckeCoeff f n : ℂ) *
              multiplicativeState xi n * (n : ℂ) ^ (-s)) - modelL f (badPrimes f) eta xi s))
      atTop (𝓝 0) := by
  classical
  set S := badPrimes f
  set μ := primeModelMeasure nu S eta hnu heta
  set σ := s.re
  have hσ0 : 0 < σ := by linarith
  set m : ℕ := ⌈r / 2⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h; have := Nat.ceil_eq_zero.mp h; linarith)
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  have hrq : r ≤ q := by
    have := Nat.le_ceil (r / 2); simp only [q]; push_cast; linarith
  have hq1 : 1 ≤ q := le_trans hr hrq
  have hq0 : 0 < q := by linarith
  set qE := ENNReal.ofReal q
  -- the functions
  set ζ : (ℕ → Fin 3) → ℕ → ℂ := fun ω => fixedState S eta ω
  have hζ : ∀ ω p, ‖ζ ω p‖ ≤ 1 := fun ω p => fixedState_norm_le heta ω p
  set SN : ℕ → (ℕ → Fin 3) → ℂ := fun N ω => ∑ n ∈ Finset.Icc 1 N,
    (normalizedHeckeCoeff f n : ℂ) * multiplicativeState (decodePrimeState ω) n * (n : ℂ) ^ (-s)
  set ML : (ℕ → Fin 3) → ℂ := fun ω => modelL f S eta (decodePrimeState ω) s
  set Pr : ℕ → (ℕ → Fin 3) → ℂ := fun T ω => prefixEuler f S eta (decodePrimeState ω) T s
  set PT : ℕ → Finset ℕ := fun T => S ∪ goodPrimePrefix S (T : ℝ)
  have hPTp : ∀ T, ∀ p ∈ PT T, p.Prime := by
    intro T p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Finset.mem_filter.mp h).2.1
  set ζP : ℕ → (ℕ → Fin 3) → ℕ → ℂ := fun T ω p => if p ∈ PT T then ζ ω p else 0
  set G : ℕ → ℕ → ℝ := fun T n => ‖dirTerm f s (fun p => if p ∈ PT T then (1 : ℂ) else 0) n‖
  have hGs : ∀ T, Summable (G T) := fun T =>
    (dirTerm_hasSum hRP f hσ0 (fun _ => 1) (fun _ => by simp) (PT T) (hPTp T)).1
  set mm := momentMajorant S (4 * m) σ
  have hmm : Summable mm := summable_momentMajorant S (4 * m) hs
  set τ : ℕ → ℝ := fun T => ∑' j : ℕ, mm (j + (T + 1))
  set ρ : ℕ → ℕ → ℝ := fun T N => ∑' j : ℕ, G T (j + (N + 1))
  set e : ℕ → ENNReal := fun T => eLpNorm (fun ω => Pr T ω - ML ω) qE μ
  -- measurability
  have hPm : ∀ x : ℝ, Measurable (fun ω => prefixEuler f S eta (decodePrimeState ω) x s) := by
    intro x
    have hdep : DependsOnFin (goodPrimePrefix S x) (fun ξ => prefixEuler f S eta ξ x s) := by
      intro ξ ξ' hξ
      simp only [prefixEuler, finiteEuler, finiteGoodEuler]
      congr 1
      exact Finset.prod_congr rfl fun p hp => by rw [hξ p hp]
    exact (dependsOnFin_measurable_bounded hdep).1
  have hMLm : StronglyMeasurable ML := by
    simp only [ML]
    unfold modelL
    exact StronglyMeasurable.ite
      (StronglyMeasurable.measurableSet_exists_tendsto (fun T : ℕ => (hPm T).stronglyMeasurable))
      (StronglyMeasurable.limUnder (fun T : ℕ => (hPm T).stronglyMeasurable))
      stronglyMeasurable_const
  have hSNm : ∀ N, Measurable (SN N) := fun N =>
    Finset.measurable_sum _ fun n _ =>
      (measurable_const.mul (measurable_decode_mult n)).mul measurable_const
  have hFm : ∀ N, AEStronglyMeasurable (fun ω => SN N ω - ML ω) μ := fun N =>
    ((hSNm N).stronglyMeasurable.sub hMLm).aestronglyMeasurable
  -- the prefix as a Dirichlet series
  have hPrsum : ∀ T ω, Pr T ω = ∑' n : ℕ, dirTerm f s (ζP T ω) n := by
    intro T ω
    have h := (dirTerm_hasSum hRP f hσ0 (ζ ω) (hζ ω) (PT T) (hPTp T)).2
    rw [h.tsum_eq]
    exact prefixEuler_eq_prod f S eta ω T s
  -- the decomposition
  set AN : ℕ → ℕ → Finset ℕ := fun N T =>
    (Finset.Icc 1 N).filter (fun n => ∃ p, p.Prime ∧ p ∣ n ∧ p ∉ PT T)
  set b : ℕ → ℂ := fun n => (normalizedHeckeCoeff f n : ℂ) * (n : ℂ) ^ (-s)
  set Y1 : ℕ → ℕ → (ℕ → Fin 3) → ℂ := fun N T ω =>
    ∑ n ∈ AN N T, b n * multiplicativeState (fixedState S eta ω) n
  set Y2 : ℕ → ℕ → (ℕ → Fin 3) → ℂ := fun N T ω => ∑' j : ℕ, dirTerm f s (ζP T ω) (j + (N + 1))
  have hdecomp : ∀ N T ω, (∑ n ∈ Finset.Icc 1 N, dirTerm f s (ζ ω) n) - Pr T ω =
      Y1 N T ω - Y2 N T ω := by
    intro N T ω
    have hsumm : Summable (dirTerm f s (ζP T ω)) :=
      (dirTerm_hasSum hRP f hσ0 (ζ ω) (hζ ω) (PT T) (hPTp T)).1.of_norm
    rw [hPrsum, ← hsumm.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∀ ζ' : ℕ → ℂ, dirTerm f s ζ' 0 = 0 := fun ζ' => by
      simp [dirTerm, normalizedHeckeCoeff]
    have hrange : ∑ i ∈ Finset.range (N + 1), dirTerm f s (ζP T ω) i =
        ∑ i ∈ Finset.Icc 1 N, dirTerm f s (ζP T ω) i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hzero, zero_add,
        Nat.succ_eq_add_one, zero_add, Finset.Ico_add_one_right_eq_Icc]
    rw [hrange]
    have hdiff : ∑ n ∈ Finset.Icc 1 N, dirTerm f s (ζ ω) n -
        ∑ n ∈ Finset.Icc 1 N, dirTerm f s (ζP T ω) n = Y1 N T ω := by
      rw [← Finset.sum_sub_distrib]
      simp only [Y1, AN]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [ζP, dirTerm]
      rw [multiplicativeState_restrict (ζ ω) (PT T) hn0]
      split_ifs
      · simp only [b, ζ]; ring
      · ring
    rw [← hdiff]
    simp only [Y2]
    ring
  -- the tail of the prefix series
  have hdirle : ∀ T ω n, ‖dirTerm f s (ζP T ω) n‖ ≤ G T n := by
    intro T ω n
    simp only [G, dirTerm, norm_mul]
    gcongr
    exact norm_multiplicativeState_restrict_le (ζ ω) (hζ ω) (PT T) n
  have hY2bound : ∀ N T ω, ‖Y2 N T ω‖ ≤ ρ T N := by
    intro N T ω
    have hs1 : Summable (fun j => ‖dirTerm f s (ζP T ω) (j + (N + 1))‖) :=
      (summable_nat_add_iff (N + 1)).mpr
        (dirTerm_hasSum hRP f hσ0 (ζ ω) (hζ ω) (PT T) (hPTp T)).1
    have hs2 : Summable (fun j => G T (j + (N + 1))) := (summable_nat_add_iff (N + 1)).mpr (hGs T)
    exact (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun j => hdirle T ω _) hs2)
  have hρ : ∀ T, Filter.Tendsto (ρ T) Filter.atTop (𝓝 0) := fun T =>
    (tendsto_sum_nat_add (G T)).comp (Filter.tendsto_add_atTop_nat 1)
  have hτ : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
    (tendsto_sum_nat_add mm).comp (Filter.tendsto_add_atTop_nat 1)
  -- the moment bound for the non-smooth part
  have hAN : ∀ N T, ∀ n ∈ AN N T, n ≠ 0 := fun N T n hn => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
  have hbn : ∀ n, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n hn
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (abs_normalizedHeckeCoeff_le_card_divisors hRP f
        (Nat.one_le_iff_ne_zero.mpr hn)) (by positivity)
  have hY1mom : ∀ N T, ∫ ω, ‖Y1 N T ω‖ ^ (2 * m) ∂μ ≤ τ T := by
    intro N T
    refine (integral_norm_sum_pow_le hnu heta (AN N T) (hAN N T) b m).trans ?_
    refine (tuple_sum_le_majorant S (AN N T) (hAN N T) b
      (fun n hn => hbn n (hAN N T n hn)) m).trans ?_
    set K := ((Fintype.piFinset (fun _ : Fin m => AN N T)) ×ˢ
      (Fintype.piFinset (fun _ : Fin m => AN N T))).image (fun z => (∏ i, z.1 i) * ∏ j, z.2 j)
    have hK : ∀ k ∈ K, T + 1 ≤ k := by
      intro k hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
      have hx0 := Fintype.mem_piFinset.mp h1 ⟨0, hm1⟩
      obtain ⟨p, hp, hpd, hpP⟩ := (Finset.mem_filter.mp hx0).2
      have hpS : p ∉ S := fun h => hpP (Finset.mem_union_left _ h)
      have hpT : T < p := by
        by_contra hle
        push Not at hle
        apply hpP
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩,
          hp, hpS⟩)
        rw [Nat.floor_natCast]; exact hle
      have hk0 : (∏ i, z.1 i) * ∏ j, z.2 j ≠ 0 :=
        Nat.mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
          hAN N T _ (Fintype.mem_piFinset.mp h1 i))
          (Finset.prod_ne_zero_iff.mpr fun i _ => hAN N T _ (Fintype.mem_piFinset.mp h2 i))
      have hdvd : p ∣ (∏ i, z.1 i) * ∏ j, z.2 j :=
        hpd.trans (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) _)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
      omega
    have hinj : Set.InjOn (fun k => k - (T + 1)) (K : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      have := hK k₁ hk₁; have := hK k₂ hk₂
      simp only at h; omega
    calc ∑ k ∈ K, mm k = ∑ k ∈ K, mm (k - (T + 1) + (T + 1)) :=
          Finset.sum_congr rfl fun k hk => by rw [Nat.sub_add_cancel (hK k hk)]
      _ = ∑ j ∈ K.image (fun k => k - (T + 1)), mm (j + (T + 1)) :=
          (Finset.sum_image (f := fun j => mm (j + (T + 1))) hinj).symm
      _ ≤ τ T := ((summable_nat_add_iff (T + 1)).mpr hmm).sum_le_tsum _
          (fun _ _ => momentMajorant_nonneg _ _ _ _)
  -- membership in L^q
  have hY1m : ∀ N T, Measurable (Y1 N T) := fun N T =>
    Finset.measurable_sum _ fun n _ => measurable_const.mul (measurable_fixedState_mult S eta n)
  have hY1mem : ∀ N T, MemLp (Y1 N T) qE μ := by
    intro N T
    refine MemLp.of_bound (hY1m N T).aestronglyMeasurable (∑ n ∈ AN N T, ‖b n‖)
      (Filter.Eventually.of_forall fun ω => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_multiplicativeState_le_one (fixedState_norm_le heta ω) n)
  have hY1norm : ∀ N T, eLpNorm (Y1 N T) qE μ ≤ ENNReal.ofReal (τ T ^ (1 / q)) := by
    intro N T
    rw [(hY1mem N T).eLpNorm_eq_integral_rpow_norm (by simp [hq0]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div]
    have hint : ∫ ω, ‖Y1 N T ω‖ ^ q ∂μ = ∫ ω, ‖Y1 N T ω‖ ^ (2 * m) ∂μ := by
      congr 1; funext ω; simp only [q]; rw [Real.rpow_natCast]
    rw [hint]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hY1mom N T) (by positivity)
  have hY2m : ∀ N T, Measurable (Y2 N T) := by
    intro N T
    set A : (ℕ → ℂ) → ℂ := fun ξ => ∑' j : ℕ, dirTerm f s
      (fun p => if p ∈ PT T then (if p ∈ S then eta p else ξ p) else 0) (j + (N + 1))
    have hdep : DependsOnFin (PT T) A := by
      intro ξ ξ' hξ
      simp only [A]
      congr 1; funext j
      congr 1; funext p
      split_ifs with h1 h2 <;> first | rfl | exact hξ p h1
    have hfun : Y2 N T = fun ω => A (decodePrimeState ω) := by
      funext ω; rfl
    rw [hfun]; exact (dependsOnFin_measurable_bounded hdep).1
  have hY2norm : ∀ N T, eLpNorm (Y2 N T) qE μ ≤ ENNReal.ofReal (ρ T N) := by
    intro N T
    refine (eLpNorm_le_of_ae_bound (hY2m N T).aestronglyMeasurable
      (Filter.Eventually.of_forall (hY2bound N T))).trans ?_
    simp [measure_univ]
  -- the comparison
  have hae := ae_decode_eq_fixedState hnu heta
  have hmain : ∀ N T, eLpNorm (fun ω => SN N ω - ML ω) qE μ ≤
      ENNReal.ofReal (τ T ^ (1 / q)) + ENNReal.ofReal (ρ T N) + e T := by
    intro N T
    have hcongr : (fun ω => SN N ω - ML ω) =ᵐ[μ]
        ((Y1 N T + -Y2 N T) + fun ω => Pr T ω - ML ω) := by
      filter_upwards [hae] with ω hω
      have h1 : SN N ω = ∑ n ∈ Finset.Icc 1 N, dirTerm f s (ζ ω) n := by
        simp only [SN, dirTerm, hω, ζ]
      have h2 := hdecomp N T ω
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [h1]
      linear_combination h2
    rw [eLpNorm_congr_ae hcongr]
    refine (eLpNorm_add_le (by simp [qE, hq1])).trans ?_
    refine add_le_add ((eLpNorm_add_le (by simp [qE, hq1])).trans ?_) le_rfl
    rw [eLpNorm_neg]
    exact add_le_add (hY1norm N T) (hY2norm N T)
  have hlim := prefixEuler_tendsto_modelL hRP f hs (r := q) hq1 nu eta hnu heta
  have hfinite : ∀ N, eLpNorm (fun ω => SN N ω - ML ω) qE μ < ⊤ := by
    intro N
    obtain ⟨T, hT⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 by norm_num))).exists
    exact lt_of_le_of_lt (hmain N T) (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, hT.trans ENNReal.one_lt_top⟩)
  have hmn : ∀ N, modelNorm nu S eta hnu heta r (fun ξ =>
      (∑ n ∈ Finset.Icc 1 N, (normalizedHeckeCoeff f n : ℂ) *
        multiplicativeState ξ n * (n : ℂ) ^ (-s)) - modelL f S eta ξ s) ≤
      (eLpNorm (fun ω => SN N ω - ML ω) qE μ).toReal := by
    intro N
    rw [modelNorm_eq_toReal_eLpNorm (by linarith) (hFm N)]
    exact ENNReal.toReal_mono (hfinite N).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hrq))
  refine ⟨fun N => ?_, ?_⟩
  · have hmem : MemLp (fun ω => SN N ω - ML ω) (ENNReal.ofReal r) μ :=
      lt_of_le_of_lt (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hrq)) (hfinite N)
    exact (modelNorm_memLp_iff_integrable (A := fun ξ =>
      (∑ n ∈ Finset.Icc 1 N, (normalizedHeckeCoeff f n : ℂ) *
        multiplicativeState ξ n * (n : ℂ) ^ (-s)) - modelL f S eta ξ s) (by linarith)
            (hFm N)).mp hmem
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have hτ' : ∀ᶠ T in Filter.atTop, τ T < (ε / 3) ^ q :=
      hτ.eventually (gt_mem_nhds (by positivity))
    have he' : ∀ᶠ T : ℕ in Filter.atTop, e T < ENNReal.ofReal (ε / 3) :=
      hlim.eventually (gt_mem_nhds (by simp [hε3]))
    obtain ⟨T, hT1, hT2⟩ := (hτ'.and he').exists
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hρ T) (ε / 3) hε3
    refine ⟨N₀, fun N hN => ?_⟩
    have hρN : ρ T N < ε / 3 := by
      have := hN₀ N hN
      rw [Real.dist_eq, sub_zero] at this
      exact lt_of_abs_lt this
    have hτT : τ T ^ (1 / q) < ε / 3 := by
      have hτ0 : 0 ≤ τ T := tsum_nonneg fun _ => momentMajorant_nonneg _ _ _ _
      calc τ T ^ (1 / q) < ((ε / 3) ^ q) ^ (1 / q) :=
            Real.rpow_lt_rpow hτ0 hT1 (by positivity)
        _ = ε / 3 := by
            rw [← Real.rpow_mul hε3.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    have hsum : ENNReal.ofReal (τ T ^ (1 / q)) + ENNReal.ofReal (ρ T N) + e T <
        ENNReal.ofReal ε := by
      have h3 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) +
          ENNReal.ofReal (ε / 3) := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        congr 1; ring
      rw [h3]
      refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ ?_) hT2
      · exact (ENNReal.ofReal_lt_ofReal_iff hε3).mpr hτT
      · exact (ENNReal.ofReal_lt_ofReal_iff hε3).mpr hρN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modelNorm_nonneg _ _)]
    exact lt_of_le_of_lt (hmn N) (ENNReal.toReal_lt_of_lt_ofReal ((hmain N T).trans_lt hsum))

/-- Auxiliary outside-prime norm: for fixed `f` and class state `eta` there is `C = C_f` such that
for `D > 1`, `δ > 0`, real `t`, `s = 1/2 + δ/2 + it`, `Z = D^θ ≥ 3`, `j = δ L ≥ 1` (`L = log D`) and
either law `ν`, `L^∘_{>Z}(s)` (`modelEulerTail`) has `r`-th power with `r = 2` integrable and
`‖L^∘_{>Z}(s)‖_{2,ν} ≤ C [1 + (j θ)^{-1}]^5`. -/
theorem modelEulerTail_modelNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D θ δ t : ℝ), 1 < D → 0 < δ → 3 ≤ D ^ θ → 1 ≤ δ * logScale D →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
          Integrable
            (fun ω : ℕ → Fin 3 =>
              ‖modelEulerTail f (badPrimes f) eta (decodePrimeState ω) (D ^ θ)
                ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 : ℝ))
            (primeModelMeasure nu (badPrimes f) eta hnu heta) ∧
          modelNorm nu (badPrimes f) eta hnu heta 2
              (fun xi : ℕ → ℂ =>
                modelEulerTail f (badPrimes f) eta xi (D ^ θ)
                  ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) ≤
            C * (1 + (δ * logScale D * θ)⁻¹) ^ (5 : ℕ) := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_modelNorm_prefixEuler_div_le hRP f eta heta
  refine ⟨K, hK0, fun D θ δ t hD hδ h3 hj nu hν hnu => ?_⟩
  set S := badPrimes f
  set s : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 + δ / 2 := by simp [s]
  have hs : 1 / 2 ≤ s.re := by rw [hsre]; linarith
  have hs' : 1 / 2 < s.re := by rw [hsre]; linarith
  set Z := D ^ θ
  set μ := primeModelMeasure nu S eta hnu heta
  set B := K * (1 + (δ * logScale D * θ)⁻¹) ^ (5 : ℕ)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ (δ * logScale D * θ)⁻¹ := by
      have hL := Real.log_pos hD
      have hθ : 0 < θ := by
        by_contra hθ; push Not at hθ
        have : D ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD.le hθ
        linarith
      unfold logScale; positivity
    positivity
  -- measurability of the prefixes
  have hPdep : ∀ x : ℝ, DependsOnFin (goodPrimePrefix S x)
      (fun ξ => prefixEuler f S eta ξ x s) := by
    intro x ξ ξ' hξ
    simp only [prefixEuler, finiteEuler, finiteGoodEuler]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hξ p hp]
  have hPm : ∀ x : ℝ, Measurable (fun ω => prefixEuler f S eta (decodePrimeState ω) x s) :=
    fun x => (dependsOnFin_measurable_bounded (hPdep x)).1
  have hMm : StronglyMeasurable (fun ω => modelL f S eta (decodePrimeState ω) s) := by
    unfold modelL
    exact StronglyMeasurable.ite
      (StronglyMeasurable.measurableSet_exists_tendsto (fun T : ℕ => (hPm T).stronglyMeasurable))
      (StronglyMeasurable.limUnder (fun T : ℕ => (hPm T).stronglyMeasurable))
      stronglyMeasurable_const
  have hLm : AEStronglyMeasurable (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s) μ := by
    unfold modelEulerTail
    exact (hMm.measurable.div (hPm Z)).aestronglyMeasurable
  -- the lower bound for the fixed prefix
  set c : ℝ := (1 / 4 : ℝ) ^ (S.card + (goodPrimePrefix S Z).card)
  have hc0 : 0 < c := by positivity
  have hcZ : ∀ ω, c ≤ ‖prefixEuler f S eta (decodePrimeState ω) Z s‖ := fun ω =>
    prefixEuler_norm_ge hRP f eta heta (decodePrimeState ω) (norm_decodePrimeState_le_one ω) Z hs
  -- the approximants
  set F : ℕ → (ℕ → Fin 3) → ℂ := fun T ω =>
    prefixEuler f S eta (decodePrimeState ω) T s / prefixEuler f S eta (decodePrimeState ω) Z s
  have hFmem : ∀ T : ℕ, MemLp (F T) (ENNReal.ofReal 2) μ := by
    intro T
    have hdep : DependsOnFin (goodPrimePrefix S (T : ℝ) ∪ goodPrimePrefix S Z)
        (fun ξ => prefixEuler f S eta ξ T s / prefixEuler f S eta ξ Z s) := by
      intro ξ ξ' hξ
      change prefixEuler f S eta ξ T s / prefixEuler f S eta ξ Z s =
        prefixEuler f S eta ξ' T s / prefixEuler f S eta ξ' Z s
      have h1 := hPdep T ξ ξ' (fun p hp => hξ p (Finset.mem_union_left _ hp))
      have h2 := hPdep Z ξ ξ' (fun p hp => hξ p (Finset.mem_union_right _ hp))
      simp only at h1 h2
      rw [h1, h2]
    exact dependsOnFin_memLp hdep _
  have hFle : ∀ T : ℕ, Z ≤ T → eLpNorm (F T) (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal B := by
    intro T hT
    have hmn := hK D θ δ t hD hδ h3 hj nu hnu T hT
    rw [modelNorm_eq_toReal_eLpNorm (by norm_num) (hFmem T).aestronglyMeasurable] at hmn
    rw [← ENNReal.ofReal_toReal (hFmem T).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hmn
  -- the Euler limit
  have hlim := prefixEuler_tendsto_modelL hRP f hs' (r := 2) (by norm_num) nu eta hnu heta
  set e : ℕ → ENNReal := fun T => eLpNorm (fun ω =>
    prefixEuler f S eta (decodePrimeState ω) T s - modelL f S eta (decodePrimeState ω) s)
    (ENNReal.ofReal 2) μ
  have hdiff : ∀ T : ℕ, eLpNorm (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s - F T ω)
      (ENNReal.ofReal 2) μ ≤ ‖c⁻¹‖ₑ * e T := by
    intro T
    rw [← eLpNorm_const_smul]
    refine eLpNorm_mono (hLm.sub (hFmem T).aestronglyMeasurable) fun ω => ?_
    have hPZ := hcZ ω
    have hne : prefixEuler f S eta (decodePrimeState ω) Z s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hPZ; linarith
    simp only [F, modelEulerTail, Pi.smul_apply]
    rw [← sub_div, norm_div, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc0).le,
      norm_sub_rev, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 hPZ) (norm_nonneg _)
  have hdiff0 : Filter.Tendsto (fun T : ℕ => ‖c⁻¹‖ₑ * e T) Filter.atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ‖c⁻¹‖ₑ) hlim (Or.inr eNorm_ne_top)
    simpa using this
  -- the norm of the tail
  have hbound : ∀ T : ℕ, Z ≤ T → eLpNorm (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s)
      (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal B + ‖c⁻¹‖ₑ * e T := by
    intro T hT
    have hsplit : (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s) =
        F T + fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s - F T ω := by
      funext ω; simp
    rw [hsplit]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    exact add_le_add (hFle T hT) (hdiff T)
  have hev : ∀ᶠ T : ℕ in Filter.atTop, eLpNorm
      (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal B + ‖c⁻¹‖ₑ * e T := by
    filter_upwards [Filter.eventually_ge_atTop ⌈Z⌉₊] with T hT
    exact hbound T ((Nat.le_ceil Z).trans (by exact_mod_cast hT))
  have hlimB : Filter.Tendsto (fun T : ℕ => ENNReal.ofReal B + ‖c⁻¹‖ₑ * e T) Filter.atTop
      (𝓝 (ENNReal.ofReal B)) := by
    have := tendsto_const_nhds.add hdiff0 (a := ENNReal.ofReal B)
    simpa using this
  have hLle : eLpNorm (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s)
      (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal B := ge_of_tendsto hlimB hev
  have hLmem : MemLp (fun ω => modelEulerTail f S eta (decodePrimeState ω) Z s)
      (ENNReal.ofReal 2) μ := lt_of_le_of_lt hLle ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · exact (modelNorm_memLp_iff_integrable (A := fun ξ => modelEulerTail f S eta ξ Z s)
      (by norm_num) hLm).mp hLmem
  · rw [modelNorm_eq_toReal_eLpNorm (A := fun ξ => modelEulerTail f S eta ξ Z s) (by norm_num) hLm]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hLle


end AnalyticRankExpDecay

end
