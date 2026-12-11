module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Data.Finsupp.Pointwise

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NumberTheory.Divisors.Basic
import AnalyticRankExpDecay.NumberTheory.Divisors.Convolution
import AnalyticRankExpDecay.PrimeModel.BandControls
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import Mathlib.CategoryTheory.Category.Init

/-!
# Literal supports of the auxiliary and companion polynomials

The auxiliary polynomial `B_i` (`auxiliaryPolynomial`) and its companion `V_i`
(`companionPolynomial`) are scaled triple literal convolutions of the small reciprocal (resp.
small numerator) polynomial, a correction Taylor factor `E₂[∓W]` and the retained block Taylor
product `∏*_{s < R_i} E_{k_s}[∓P_s]`. Bounding the support of each factor (`n ≤ y^{n_y}`,
`n ≤ Z_i^6`, `n ≤ ∏ z_s^{k_s}`) and using the reciprocal degree budget gives the length budget
`y^{n_y} Z_i^6 ∏_{s < R_i} z_s^{k_s} ≤ D^{w_i/64}`. The last part shows that the literal
convolution is associative and commutative (through arithmetic functions) and that two `d₂`
coefficient majorants convolve to a `d₄` majorant.

## Main results

* `cutoff_le_finalEndpoint`: `y ≤ Z_i` once `y < z₀` and `R_i ≥ 1`.
* `auxiliaryPolynomial_support_length`, `companionPolynomial_support_length`: the supports of
  `B_i` and `V_i` lie in `[1, y^{n_y} Z_i^6 ∏ z_s^{k_s}]`.
* `support_subset_of_budget`: that range lies in `[1, D^{w_i/64}]` under the small-prime budget.
* `dirichletConvolution_assoc_swap`: `(A * B) * C = B * (A * C)`.
* `norm_dirichletConvolution_le_divisorFunction_four`: `d₂ * d₂`-majorants convolve to a
  `d₄`-majorant.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Supports of the factors -/

/-- The `a`-fold literal convolution power `A^{*a}` has support length bound `U^a`. -/
private theorem literalPower_support_le (A : ℕ →₀ ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hA : ∀ n ∈ A.support, (n : ℝ) ≤ U) (k : ℕ) :
    ∀ n ∈ (literalPower A k).support, (n : ℝ) ≤ U^k := by
  induction k with
  | zero =>
    intro n hn
    have hn' : n = 1 := by simpa [literalPower] using hn
    simp [hn']
  | succ k ih =>
    simpa only [literalPower, pow_succ] using
      dirichletConvolution_support_le (literalPower A k) A (pow_nonneg hU k) ih hA

/-- The Taylor truncation `E_k[A]` has support length bound `U^k`. -/
private theorem literalTaylor_support_le (k : ℕ) (A : ℕ →₀ ℂ) {U : ℝ} (hU : 1 ≤ U)
    (hA : ∀ n ∈ A.support, (n : ℝ) ≤ U) :
    ∀ n ∈ (literalTaylor k A).support, (n : ℝ) ≤ U^k := by
  intro n hn
  have hne := Finsupp.mem_support_iff.mp hn
  simp only [literalTaylor, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hne
  obtain ⟨a, ha, hna⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : n ∈ (literalPower A a).support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    simp [hz] at hna
  exact (literalPower_support_le A (by linarith) hA a n hmem).trans
    (pow_le_pow_right₀ hU (by simpa using ha))

/-- A sum of singletons over `{n ≤ (max 1 ⌊y⌋)^{n_y} : P n}` is supported on `n ≤ y^{n_y}`. -/
private theorem sum_single_support_le {y : ℝ} (hy : 1 ≤ y) (ny : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (c : ℕ → ℂ) :
    ∀ n ∈ (∑ n ∈ (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter P,
        Finsupp.single n (c n)).support, (n : ℝ) ≤ y ^ (ny : ℝ) := by
  classical
  intro n hn
  have hcoef := Finsupp.mem_support_iff.mp hn
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hcoef
  have hnS : n ∈ (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter P := by
    by_contra h
    simp [h] at hcoef
  have hnle : n ≤ (max 1 (Nat.floor y)) ^ ny :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hnS).1)
  have hmy : ((max 1 (Nat.floor y) : ℕ) : ℝ) ≤ y := by
    rcases le_total 1 (Nat.floor y) with hlf | hlf
    · rw [max_eq_right hlf]
      exact Nat.floor_le (by linarith)
    · rw [max_eq_left hlf]
      exact_mod_cast hy
  rw [Real.rpow_natCast]
  calc (n : ℝ) ≤ (((max 1 (Nat.floor y)) ^ ny : ℕ) : ℝ) := by exact_mod_cast hnle
    _ = ((max 1 (Nat.floor y) : ℕ) : ℝ) ^ ny := by push_cast; rfl
    _ ≤ y ^ ny := pow_le_pow_left₀ (Nat.cast_nonneg _) hmy ny

/-- Coefficients of `smallReciprocal` are supported on `n ≤ y^{n_y}`. -/
private theorem smallReciprocal_support_le (f : HolomorphicNewform) (S : Finset ℕ) (sigma y : ℝ)
    (ny : ℕ) (hy : 1 ≤ y) :
    ∀ n ∈ (smallReciprocal f S sigma y ny).support, (n : ℝ) ≤ y ^ (ny : ℝ) := by
  classical
  exact sum_single_support_le hy ny _ _

/-- Coefficients of `smallNumerator` are supported on `n ≤ y^{n_y}`. -/
private theorem smallNumerator_support_le (f : HolomorphicNewform) (S : Finset ℕ) (sigma y : ℝ)
    (ny : ℕ) (hy : 1 ≤ y) :
    ∀ n ∈ (smallNumerator f S sigma y ny).support, (n : ℝ) ≤ y ^ (ny : ℝ) := by
  classical
  exact sum_single_support_le hy ny _ _

/-- The correction polynomial `E₂[W]` has indices at most `z^6`, where `z` is the endpoint. -/
private theorem correctionPolynomial_support_le (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y z : ℝ) (h1 : 1 ≤ z) :
    ∀ n ∈ (correctionPolynomial f S sigma y z).support, n = 0 ∨ (n : ℝ) ≤ z ^ (3 : ℝ) := by
  classical
  intro n hn
  have hcoefa : (correctionPolynomial f S sigma y z) n ≠ 0 := Finsupp.mem_support_iff.mp hn
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  · right
    have hzpos : 0 ≤ z := le_trans (by norm_num) h1
    let s : Finset ℕ := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
    let F : ℕ → ℕ →₀ ℂ := fun p =>
      Finsupp.single (p ^ 2) (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma)) : ℝ)) : ℂ) +
        Finsupp.single (p ^ 3) (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * sigma)) : ℝ)) : ℂ)
    have hzero : Finsupp.single 0 (-((quadraticDrift f S sigma y z : ℝ) : ℂ)) n = 0 := by
      simp [hn0]
    have hsame : correctionPolynomial f S sigma y z =
        Finsupp.single 0 (-((quadraticDrift f S sigma y z : ℝ) : ℂ)) + (∑ p ∈ s, F p) := by
      simp [correctionPolynomial, s, F]
    have hsumne : (∑ p ∈ s, (F p) n) ≠ 0 := by
      intro hz
      apply hcoefa
      rw [hsame, Finsupp.add_apply, hzero, Finsupp.finsetSum_apply]
      simpa using hz
    obtain ⟨p, hp, hpn⟩ := (Finset.exists_ne_zero_of_sum_ne_zero hsumne)
    have hpN : p ∈ Finset.range (Nat.floor z + 1) ∧
        (p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
      simpa [s] using Finset.mem_filter.mp hp
    have hppos : 0 ≤ (p : ℝ) := by exact_mod_cast (Nat.zero_le p)
    have hle3 : (p : ℝ) ≤ z := hpN.2.2.2.2
    have hsingle : F p n ≠ 0 := hpn
    by_cases hn2 : n = p ^ 2
    · rw [hn2]
      calc
        ((p ^ 2 : ℕ) : ℝ) = ((p : ℝ) ^ 2) := by norm_num
        _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le _)) hle3 2
        _ ≤ (z : ℝ) ^ 3 := by
          have hz2 : 0 ≤ (z : ℝ) ^ 2 := sq_nonneg z
          calc
            (z : ℝ) ^ 2 = (z : ℝ) ^ 2 * 1 := by ring
            _ ≤ (z : ℝ) ^ 2 * z := mul_le_mul_of_nonneg_left h1 hz2
            _ = (z : ℝ) ^ 3 := by ring
        _ ≤ z ^ (3 : ℝ) := by simp
    · have hn3 : n = p ^ 3 := by
        by_contra hnn3
        simp [F, hn2, hnn3] at hsingle
      rw [hn3]
      calc
        ((p ^ 3 : ℕ) : ℝ) = ((p : ℝ) ^ 3) := by norm_num
        _ ≤ z ^ 3 := pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le _)) hle3 3
        _ = z ^ (3 : ℝ) := by simp

/-- The unit-index correction polynomial has indices at most `z^3`. -/
private theorem constantAtUnit_correction_support_le (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y z : ℝ) (h1 : 1 ≤ z) :
    ∀ m ∈ (constantAtUnit (correctionPolynomial f S sigma y z)).support,
      (m : ℝ) ≤ (z : ℝ) ^ 3 := by
  classical
  have hU : (1 : ℝ) ≤ (z : ℝ) ^ 3 := one_le_pow₀ h1
  intro m hm
  by_cases hm1 : m = 1
  · rw [hm1]; simpa using hU
  · by_cases hm0 : m = 0
    · exfalso
      rw [hm0] at hm
      simp [constantAtUnit] at hm
    have hne : (correctionPolynomial f S sigma y z) m ≠ 0 := by
      intro he
      have hmem := Finsupp.mem_support_iff.mp hm
      apply hmem
      simp [constantAtUnit, hm1, hm0, he]
    rcases (correctionPolynomial_support_le f S sigma y z h1 m
      (Finsupp.mem_support_iff.mpr hne)) with h0 | hle3
    · exact absurd h0 hm0
    · simpa [Real.rpow_natCast] using hle3

/-- The correction Taylor factors `E₂[±W]` have indices at most `z^6`. -/
private theorem correctionTaylor_support_le (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y z : ℝ) (h1 : 1 ≤ z) (A : ℕ →₀ ℂ)
    (hA : A = constantAtUnit (correctionPolynomial f S sigma y z) ∨
      A = -constantAtUnit (correctionPolynomial f S sigma y z)) :
    ∀ n ∈ (literalTaylor 2 A).support, (n : ℝ) ≤ z ^ 6 := by
  have hU : (1 : ℝ) ≤ (z : ℝ) ^ 3 := one_le_pow₀ h1
  have hprim : ∀ m ∈ A.support, (m : ℝ) ≤ (z : ℝ) ^ 3 := by
    rcases hA with rfl | rfl
    · exact constantAtUnit_correction_support_le f S sigma y z h1
    · rw [Finsupp.support_neg]
      exact constantAtUnit_correction_support_le f S sigma y z h1
  intro n hn
  have hle := literalTaylor_support_le 2 A hU hprim n hn
  calc (n : ℝ) ≤ ((z : ℝ) ^ 3) ^ 2 := hle
    _ = z ^ 6 := by ring

/-- The `s`-th block polynomial is supported on primes `≤ upper`. -/
private theorem blockPolynomial_support_le {f : HolomorphicNewform} {S : Finset ℕ}
    {sigma y lower upper : ℝ} :
    ∀ p ∈ (blockPolynomial f S sigma y lower upper).support, (p : ℝ) ≤ upper := by
  classical
  intro p hp
  have hcoef : blockPolynomial f S sigma y lower upper p ≠ 0 := Finsupp.mem_support_iff.mp hp
  dsimp [blockPolynomial] at hcoef
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hcoef
  have hpS : p ∈ (Finset.range (Nat.floor upper + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper) := by
    by_contra h
    simp [h] at hcoef
  exact (Finset.mem_filter.mp hpS).2.2.2.2.2

/-- The `s`-th block Taylor factor has indices at most `blockEndpoint^blockDegree`. -/
private theorem blockTaylor_support_le (f : HolomorphicNewform) (S : Finset ℕ) {D : ℝ} {J j i : ℕ}
    (s : ℕ) (ε : ℂ) (hbl : 1 ≤ blockEndpoint D J i s) :
    ∀ n ∈ (literalTaylor (blockDegree D s) (ε • blockPolynomial f S (modelSigma D j)
          (smallPrimeCutoff D J i) (blockLowerEndpoint D J i s) (blockEndpoint D J i s))).support,
      (n : ℝ) ≤ (blockEndpoint D J i s) ^ (blockDegree D s : ℝ) := by
  classical
  intro n hn
  have hBl : (1 : ℝ) ≤ blockEndpoint D J i s := hbl
  have hprim : ∀ m ∈ (ε • blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s)).support,
      (m : ℝ) ≤ blockEndpoint D J i s := by
    intro m hm
    have hms : m ∈ (blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s)).support := by
      apply Finsupp.mem_support_iff.mpr
      intro he
      have := Finsupp.mem_support_iff.mp hm
      simp [he] at this
    exact blockPolynomial_support_le m hms
  have hle := literalTaylor_support_le (blockDegree D s)
      (ε • blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s)) hBl hprim n hn
  simpa [Real.rpow_natCast] using hle

/-! ### The final endpoint -/

private theorem finalEndpoint_eq_blockEndpoint (D : ℝ) (J j i : ℕ) :
    finalEndpoint D J j i = blockEndpoint D J i (retainedCount D j i - 1) := rfl

private theorem endpointExponent_le_budget {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    endpointExponent D J j i ≤ primeBudget * bandLower D J i := by
  unfold endpointExponent
  have hn : 0 ≤ primeBudget * bandLower D J i :=
    mul_nonneg primeBudget_pos.le h.bandLower_pos.le
  rcases Nat.eq_zero_or_pos (blockDegree D (retainedCount D j i - 1)) with h0 | h0
  · rw [h0]; simp [hn]
  · apply div_le_self hn
    have : (1 : ℝ) ≤ (blockDegree D (retainedCount D j i - 1) : ℝ) := by exact_mod_cast h0
    nlinarith

/-- `y ≤ Z_i` once `y < z₀` and the retained list is nonempty. -/
theorem cutoff_le_finalEndpoint {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) (hy : smallPrimeCutoff D J i < blockEndpoint D J i 0) :
    smallPrimeCutoff D J i ≤ finalEndpoint D J j i := by
  rw [finalEndpoint_eq_blockEndpoint]
  rcases Nat.eq_zero_or_pos (retainedCount D j i - 1) with h0 | h0
  · rw [h0]; exact hy.le
  · exact (hy.trans (block_endpoints_strict D J j i h 0 _ h0 (by omega))).le

/-! ### The length budget -/

private theorem dirichletConvolutionProd_support_le (F : ℕ → ℕ →₀ ℂ) (U : ℕ → ℝ) (R : ℕ)
    (hU : ∀ s < R, 0 ≤ U s) (hF : ∀ s < R, ∀ n ∈ (F s).support, (n : ℝ) ≤ U s) :
    ∀ n ∈ (dirichletConvolutionProd R F).support, (n : ℝ) ≤ ∏ s ∈ Finset.range R, U s := by
  induction R with
  | zero =>
    intro n hn
    have : n = 1 := by simpa [dirichletConvolutionProd_zero] using hn
    simp [this]
  | succ R ih =>
    rw [dirichletConvolutionProd_succ, Finset.prod_range_succ]
    exact dirichletConvolution_support_le _ _
      (Finset.prod_nonneg fun s hs => hU s (by have := Finset.mem_range.mp hs; omega))
      (ih (fun s hs => hU s (by omega)) (fun s hs => hF s (by omega)))
      (hF R (by omega))

private theorem one_le_of_mem_support_convolution {a b : ℕ →₀ ℂ} {n : ℕ}
    (hn : n ∈ (dirichletConvolution a b).support) : 1 ≤ n := by
  obtain ⟨m, -, k, -, hm, hk, rfl⟩ := dirichletConvolution_mem_support hn
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm.ne' hk.ne')

/-- The block product has indices at most `∏_{s < R_i} z_s^{k_s}`. -/
private theorem retainedBlockTaylorProduct_support_le (f : HolomorphicNewform) (S : Finset ℕ)
    {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) (ε : ℂ) :
    ∀ n ∈ (retainedBlockTaylorProduct f S D J j i ε).support,
      (n : ℝ) ≤ ∏ s ∈ Finset.range (retainedCount D j i),
        (blockEndpoint D J i s) ^ (blockDegree D s) := by
  apply dirichletConvolutionProd_support_le
  · intro s _
    exact pow_nonneg (le_trans zero_le_one (h.one_le_blockEndpoint s)) _
  · intro s _ n hn
    have := blockTaylor_support_le f S s ε (h.one_le_blockEndpoint s) n hn
    simpa [Real.rpow_natCast] using this

/-- The physical length budget `y^{n_y} Z_i^6 ∏ z_s^{k_s} ≤ D^{w_i/64}`. -/
private theorem auxiliary_length_budget {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) (hy : 1 ≤ smallPrimeCutoff D J i)
    (hsmall : (smallPrimeDegree D J i : ℝ) * Real.log (smallPrimeCutoff D J i) ≤
      smallPrimeBudget D J i * logScale D) :
    (smallPrimeCutoff D J i) ^ (smallPrimeDegree D J i) * (finalEndpoint D J j i) ^ 6 *
      (∏ s ∈ Finset.range (retainedCount D j i), (blockEndpoint D J i s) ^ (blockDegree D s)) ≤
      D ^ (bandLower D J i / 64) := by
  have hD : 0 < D := one_pos.trans h.one_lt
  have hL : 0 < logScale D := h.logScale_pos
  have hw := h.bandLower_pos
  have hε := primeBudget_pos
  have hε' := primeBudget_lt.le
  have hy0 : 0 < smallPrimeCutoff D J i := lt_of_lt_of_le one_pos hy
  have hZ0 : 0 < finalEndpoint D J j i := lt_of_lt_of_le one_pos h.one_le_finalEndpoint
  have hz0 : ∀ s, 0 < blockEndpoint D J i s :=
    fun s => lt_of_lt_of_le one_pos (h.one_le_blockEndpoint s)
  have hlogz : ∀ s, Real.log (blockEndpoint D J i s) =
      primeBudget * bandLower D J i / (blockDegree D s : ℝ) ^ 2 * logScale D := by
    intro s
    unfold blockEndpoint logScale
    rw [Real.rpow_eq_pow, Real.log_rpow hD]
  have hlogZ : Real.log (finalEndpoint D J j i) = endpointExponent D J j i * logScale D := by
    unfold finalEndpoint logScale
    rw [Real.rpow_eq_pow, Real.log_rpow hD]
  have hblock : ∀ s, ((blockDegree D s : ℕ) : ℝ) * Real.log (blockEndpoint D J i s) =
      primeBudget * bandLower D J i * logScale D * (1 / (blockDegree D s : ℝ)) := by
    intro s
    rw [hlogz]
    rcases Nat.eq_zero_or_pos (blockDegree D s) with h0 | h0
    · rw [h0]; simp
    · have : (blockDegree D s : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have hbudget := degree_budget D j i hR
  have hK : 2 / (stopDegree j i : ℝ) ≤ 2 := by
    rcases Nat.eq_zero_or_pos (stopDegree j i) with h0 | h0
    · rw [h0]; norm_num
    · have : (1 : ℝ) ≤ (stopDegree j i : ℝ) := by exact_mod_cast h0
      exact div_le_self (by norm_num) this
  have hsum : ∑ s ∈ Finset.range (retainedCount D j i), 1 / (blockDegree D s : ℝ) ≤ 2 :=
    hbudget.trans hK
  have hθ := endpointExponent_le_budget h
  have hpos : 0 < (smallPrimeCutoff D J i) ^ (smallPrimeDegree D J i) *
      (finalEndpoint D J j i) ^ 6 *
      (∏ s ∈ Finset.range (retainedCount D j i), (blockEndpoint D J i s) ^ (blockDegree D s)) := by
    have : 0 < ∏ s ∈ Finset.range (retainedCount D j i),
        (blockEndpoint D J i s) ^ (blockDegree D s) :=
      Finset.prod_pos fun s _ => pow_pos (hz0 s) _
    exact mul_pos (mul_pos (pow_pos hy0 _) (pow_pos hZ0 _)) this
  rw [← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hD _), Real.log_rpow hD,
    Real.log_mul (mul_pos (pow_pos hy0 _) (pow_pos hZ0 _)).ne'
      (Finset.prod_pos fun s _ => pow_pos (hz0 s) _).ne',
    Real.log_mul (pow_pos hy0 _).ne' (pow_pos hZ0 _).ne',
    Real.log_pow, Real.log_pow, Real.log_prod (fun s _ => (pow_pos (hz0 s) _).ne')]
  simp_rw [Real.log_pow, hblock, hlogZ]
  rw [← Finset.mul_sum]
  have hη : smallPrimeBudget D J i = bandLower D J i / 1024 := rfl
  rw [hη] at hsmall
  have h1 : primeBudget * bandLower D J i * logScale D *
      ∑ s ∈ Finset.range (retainedCount D j i), 1 / (blockDegree D s : ℝ) ≤
      primeBudget * bandLower D J i * logScale D * 2 :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 : (6 : ℕ) * (endpointExponent D J j i * logScale D) ≤
      6 * (primeBudget * bandLower D J i * logScale D) := by
    push_cast
    have := mul_le_mul_of_nonneg_right hθ hL.le
    nlinarith
  have h3 : primeBudget * bandLower D J i * logScale D ≤ bandLower D J i * logScale D / 1024 := by
    have := mul_le_mul_of_nonneg_right hε' (mul_nonneg hw.le hL.le)
    nlinarith
  unfold logScale at *
  nlinarith [mul_pos hw hL]

/-- The literal support of `B_i` or `V_i` (as a scaled triple convolution) is bounded by the
product of the three support lengths. -/
private theorem scaled_triple_support_le (c : ℂ) (A E P : ℕ →₀ ℂ) {U V W : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hA : ∀ n ∈ A.support, (n : ℝ) ≤ U)
    (hE : ∀ n ∈ E.support, (n : ℝ) ≤ V) (hP : ∀ n ∈ P.support, (n : ℝ) ≤ W) :
    ∀ n ∈ (c • dirichletConvolution (dirichletConvolution A E) P).support,
      1 ≤ n ∧ (n : ℝ) ≤ U * V * W := by
  intro n hn
  have hn' := Finsupp.support_smul hn
  exact ⟨one_le_of_mem_support_convolution hn',
    dirichletConvolution_support_le _ _ (mul_nonneg hU hV)
      (dirichletConvolution_support_le _ _ hU hA hE) hP n hn'⟩

theorem support_subset_of_budget {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) (hy : 1 ≤ smallPrimeCutoff D J i)
    (hsmall : (smallPrimeDegree D J i : ℝ) * Real.log (smallPrimeCutoff D J i) ≤
      smallPrimeBudget D J i * logScale D)
    (X : ℕ →₀ ℂ)
    (hX : ∀ n ∈ X.support, 1 ≤ n ∧ (n : ℝ) ≤
      (smallPrimeCutoff D J i) ^ (smallPrimeDegree D J i) * (finalEndpoint D J j i) ^ 6 *
      (∏ s ∈ Finset.range (retainedCount D j i), (blockEndpoint D J i s) ^ (blockDegree D s))) :
    ∀ n ∈ X.support, 1 ≤ n ∧ (n : ℝ) ≤ D ^ (bandLower D J i / 64) := fun n hn =>
  ⟨(hX n hn).1, (hX n hn).2.trans (auxiliary_length_budget h hR hy hsmall)⟩

theorem auxiliaryPolynomial_support_length (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (hy : 1 ≤ smallPrimeCutoff D J i) :
    ∀ n ∈ (auxiliaryPolynomial f S eta D J j i).support, 1 ≤ n ∧ (n : ℝ) ≤
      (smallPrimeCutoff D J i) ^ (smallPrimeDegree D J i) * (finalEndpoint D J j i) ^ 6 *
      (∏ s ∈ Finset.range (retainedCount D j i), (blockEndpoint D J i s) ^ (blockDegree D s)) := by
  apply scaled_triple_support_le
  · exact pow_nonneg (le_trans zero_le_one hy) _
  · exact pow_nonneg (le_trans zero_le_one h.one_le_finalEndpoint) _
  · intro n hn
    simpa [Real.rpow_natCast] using smallReciprocal_support_le f S _ _ _ hy n hn
  · exact correctionTaylor_support_le f S _ _ _ h.one_le_finalEndpoint _ (Or.inl rfl)
  · exact retainedBlockTaylorProduct_support_le f S h (-1)

theorem companionPolynomial_support_length (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (hy : 1 ≤ smallPrimeCutoff D J i) :
    ∀ n ∈ (companionPolynomial f S eta D J j i).support, 1 ≤ n ∧ (n : ℝ) ≤
      (smallPrimeCutoff D J i) ^ (smallPrimeDegree D J i) * (finalEndpoint D J j i) ^ 6 *
      (∏ s ∈ Finset.range (retainedCount D j i), (blockEndpoint D J i s) ^ (blockDegree D s)) := by
  apply scaled_triple_support_le
  · exact pow_nonneg (le_trans zero_le_one hy) _
  · exact pow_nonneg (le_trans zero_le_one h.one_le_finalEndpoint) _
  · intro n hn
    simpa [Real.rpow_natCast] using smallNumerator_support_le f S _ _ _ hy n hn
  · exact correctionTaylor_support_le f S _ _ _ h.one_le_finalEndpoint _ (Or.inr rfl)
  · exact retainedBlockTaylorProduct_support_le f S h 1

/-! ### Associativity and divisor majorants -/

private noncomputable def toAF (A : ℕ →₀ ℂ) : ArithmeticFunction ℂ :=
  (⟨fun n => if n = 0 then 0 else A n, by simp⟩ : ZeroHom ℕ ℂ)

private theorem toAF_apply (A : ℕ →₀ ℂ) {n : ℕ} (hn : n ≠ 0) : toAF A n = A n := by
  simp [toAF, hn]

private theorem dirichletConvolution_apply_divisors (A B : ℕ →₀ ℂ) (n : ℕ) :
    dirichletConvolution A B n = ∑ u ∈ n.divisors, A u * B (n / u) := by
  rw [← filter_Icc_dvd_eq_divisors]
  rfl

private theorem toAF_dirichletConvolution (A B : ℕ →₀ ℂ) :
    toAF (dirichletConvolution A B) = toAF A * toAF B := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  rw [toAF_apply _ hn, dirichletConvolution_apply_divisors, ArithmeticFunction.mul_apply,
    ← Nat.sum_divisorsAntidiagonal (fun a b => A a * B b)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := fun h => hn (by rw [← hx'.1, h, zero_mul])
  have h2 : x.2 ≠ 0 := fun h => hn (by rw [← hx'.1, h, mul_zero])
  rw [toAF_apply _ h1, toAF_apply _ h2]

private theorem finsupp_ext_of_toAF {X Y : ℕ →₀ ℂ} (h0 : X 0 = Y 0) (h : toAF X = toAF Y) :
    X = Y := by
  ext n
  by_cases hn : n = 0
  · subst hn; exact h0
  have := congrArg (fun F : ArithmeticFunction ℂ => F n) h
  simpa [toAF_apply _ hn] using this

theorem dirichletConvolution_assoc_swap (A B C : ℕ →₀ ℂ) :
    dirichletConvolution (dirichletConvolution A B) C =
      dirichletConvolution B (dirichletConvolution A C) := by
  apply finsupp_ext_of_toAF (by rw [dirichletConvolution_zero, dirichletConvolution_zero])
  simp only [toAF_dirichletConvolution]
  ring

private theorem divisor_two_conv_le (n : ℕ) :
    (∑ u ∈ n.divisors, (divisorFunction 2 u : ℝ) * (divisorFunction 2 (n / u) : ℝ)) ≤
      (divisorFunction 4 n : ℝ) := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => (divisorFunction 2 a : ℝ) *
    (divisorFunction 2 b : ℝ))]
  exact (divisorFunction_convolution_real 2 2 n).le

/-- Two `d₂` coefficient majorants convolve to a `d₄` majorant. -/
theorem norm_dirichletConvolution_le_divisorFunction_four (A B : ℕ →₀ ℂ) (α β σ : ℝ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β)
    (hA : ∀ n, ‖A n‖ ≤ α * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ))
    (hB : ∀ n, ‖B n‖ ≤ β * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ)) (n : ℕ) :
    ‖dirichletConvolution A B n‖ ≤ α * β * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ) := by
  rw [dirichletConvolution_apply_divisors]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ u ∈ n.divisors, ‖A u * B (n / u)‖ ≤
      α * β * (n : ℝ) ^ (-σ) *
        ((divisorFunction 2 u : ℝ) * (divisorFunction 2 (n / u) : ℝ)) := by
    intro u hu
    have hun := Nat.dvd_of_mem_divisors hu
    have hmul : ((u : ℝ) ^ (-σ)) * (((n / u : ℕ) : ℝ) ^ (-σ)) = (n : ℝ) ^ (-σ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      congr 1
      exact_mod_cast Nat.mul_div_cancel' hun
    rw [norm_mul]
    calc ‖A u‖ * ‖B (n / u)‖
        ≤ (α * (divisorFunction 2 u : ℝ) * (u : ℝ) ^ (-σ)) *
          (β * (divisorFunction 2 (n / u) : ℝ) * ((n / u : ℕ) : ℝ) ^ (-σ)) :=
          mul_le_mul (hA u) (hB _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hα (Nat.cast_nonneg _))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = α * β * (((u : ℝ) ^ (-σ)) * (((n / u : ℕ) : ℝ) ^ (-σ))) *
          ((divisorFunction 2 u : ℝ) * (divisorFunction 2 (n / u) : ℝ)) := by ring
      _ = _ := by rw [hmul]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hc : 0 ≤ α * β * (n : ℝ) ^ (-σ) :=
    mul_nonneg (mul_nonneg hα hβ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc α * β * (n : ℝ) ^ (-σ) *
        ∑ u ∈ n.divisors, (divisorFunction 2 u : ℝ) * (divisorFunction 2 (n / u) : ℝ)
      ≤ α * β * (n : ℝ) ^ (-σ) * (divisorFunction 4 n : ℝ) :=
        mul_le_mul_of_nonneg_left (divisor_two_conv_le n) hc
    _ = _ := by ring

end AnalyticRankExpDecay
