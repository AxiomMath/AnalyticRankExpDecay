module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.PrimeModel.SmallReciprocalError
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The exact auxiliary comparison and the local relative model error

For admissible band data, the auxiliary polynomial `B_i` evaluated at an allowed multiplicative
state factors exactly as `E_S Q_{≤ Z_i} ℛ_i`, where `ℛ_i = 𝒯_i 𝒞_i` is the product of the block
Taylor relatives `𝒯_i` and the local relative factor `𝒞_i = (M_y / Q_{≤ y}) E₂(W) e^{-W - e₁}`.
The identity follows by evaluating the literal convolution products factor by factor and
splitting each local Euler logarithm into its linear, quadratic, cubic and tail parts. We then
bound `𝒞 - 1` in the model norm: the small reciprocal ratio `M_y / Q_{≤ y}` is close to `1`
by the small reciprocal relative error, and `E₂(W) e^{-W - e₁}` by the second-order Taylor
remainder and the exponential moments of the correction polynomial `W`.

## Main results

* `auxiliaryPolynomial_eval_eq`: the exact auxiliary comparison `B_i(ξ) = E_S Q_{≤ Z_i} ℛ_i`.
* `modelNorm_localRelative_sub_one_le`: `‖𝒞 - 1‖_{r,ν} ≤ C_r (y⁻¹ + e^{-(log 2 - 9/64) n_y})`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### Evaluation of literal polynomials at a multiplicative state -/

theorem finitePolynomialEval_literalTaylor_smul_blockPolynomial (k : ℕ) (c : ℂ)
    (f : HolomorphicNewform) (S : Finset ℕ) (σ y lower upper : ℝ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (literalTaylor k (c • blockPolynomial f S σ y lower upper))
        (multiplicativeState ξ) =
      ∑ a ∈ Finset.range (k + 1), ((Nat.factorial a : ℂ))⁻¹ *
        (c * finitePolynomialEval (blockPolynomial f S σ y lower upper)
          (multiplicativeState ξ)) ^ a := by
  rw [finitePolynomialEval_literalTaylor (multiplicativeState_one ξ)
    (fun m n hm hn => multiplicativeState_mul ξ hm hn) _ _
    (by rw [Finsupp.smul_apply, blockPolynomial_apply_zero, smul_zero]),
    finitePolynomialEval_smul]

theorem smallReciprocalProduct_split (f : HolomorphicNewform) (S : Finset ℕ) (ξ : ℕ → ℂ)
    (s : ℂ) {y Z : ℝ} (hyZ : y ≤ Z) :
    smallReciprocalProduct f S ξ s Z = smallReciprocalProduct f S ξ s y *
      ∏ p ∈ (Finset.range (Nat.floor Z + 1)).filter
          (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ Z),
        (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s)) := by
  classical
  unfold smallReciprocalProduct
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p : ℕ => (p : ℝ) ≤ y)]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hp, hS, _⟩, hpy⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpy), hp, hS, hpy⟩
    · rintro ⟨_, hp, hS, hpy⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor (hpy.trans hyZ)), hp, hS, hpy.trans hyZ⟩, hpy⟩
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, not_le]
    tauto

theorem localEulerLogSeries_split (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (hpl : ¬ p ∣ level f) {η : ℂ} (hη : η ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ}
    (hσ : 0 < σ) :
    localEulerLogSeries f p η (σ : ℂ) =
      ((normalizedHeckeCoeff f p : ℝ) : ℂ) * η * (((p : ℝ) ^ (-σ) : ℝ) : ℂ) -
      (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) * η ^ 2 -
      (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * σ)) : ℝ)) : ℂ) * η ^ 3 +
      ∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) * η ^ (h + 4) *
        (p : ℂ) ^ (-(((h : ℂ) + 4) * (σ : ℂ))) / ((h : ℂ) + 4) := by
  have hw := norm_state_mul_cpow_neg_lt_one hp hη hσ
  have hs := (hasSum_localEulerLogSeries f p (norm_satakeAlpha_mul_lt_one hRP f hp hw)
    (norm_satakeBeta_mul_lt_one hRP f hp hw)).summable
  set α := satakeAlpha f p with hα
  set β := satakeBeta f p with hβ
  set lam : ℂ := ((normalizedHeckeCoeff f p : ℝ) : ℂ) with hlam
  set x : ℂ := (((p : ℝ) ^ (-σ) : ℝ) : ℂ) with hx
  set g : ℕ → ℂ := fun h => (α ^ (h + 1) + β ^ (h + 1)) * η ^ (h + 1) *
    (p : ℂ) ^ (-(((h : ℂ) + 1) * (σ : ℂ))) / ((h : ℂ) + 1) with hg
  have hcp : ∀ h : ℕ, (p : ℂ) ^ (-(((h : ℂ) + 1) * (σ : ℂ))) = x ^ (h + 1) := by
    intro h
    rw [show -(((h : ℂ) + 1) * (σ : ℂ)) = ((h + 1 : ℕ) : ℂ) * (-(σ : ℂ)) by push_cast; ring,
      Complex.cpow_nat_mul, hx, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hsum : α + β = lam := satakeAlpha_add_satakeBeta_eq f p
  have hprod : α * β = 1 := by
    rw [hα, hβ, satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpl]
  have hx2 : (((p : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) = x ^ 2 := by
    rw [hx, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  have hx3 : (((p : ℝ) ^ (-(3 * σ)) : ℝ) : ℂ) = x ^ 3 := by
    rw [hx, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  have htail : (fun i => g (i + 3)) = fun h : ℕ => (α ^ (h + 4) + β ^ (h + 4)) * η ^ (h + 4) *
      (p : ℂ) ^ (-(((h : ℂ) + 4) * (σ : ℂ))) / ((h : ℂ) + 4) := by
    funext h
    simp only [hg]
    rw [show ((h + 3 : ℕ) : ℂ) + 1 = (h : ℂ) + 4 by push_cast; ring]
  have hL : localEulerLogSeries f p η (σ : ℂ) = ∑' h, g h := rfl
  rw [hL, ← hs.sum_add_tsum_nat_add 3, htail]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg, hcp]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hx2, hx3]
  simp only [quadraticLogCoeff, cubicLogCoeff]
  push_cast
  rw [← hlam]
  have h2 : α ^ (1 + 1) + β ^ (1 + 1) = lam ^ 2 - 2 := by
    linear_combination (α + β + lam) * hsum - 2 * hprod
  have h3 : α ^ (2 + 1) + β ^ (2 + 1) = lam ^ 3 - 3 * lam := by
    linear_combination ((α + β) ^ 2 + (α + β) * lam + lam ^ 2 - 3) * hsum - 3 * (α + β) * hprod
  rw [h2, h3]
  simp only [pow_one] at hsum ⊢
  rw [hsum]
  ring

/-- Exact auxiliary comparison: for admissible band data with `5 ≤ y ≤ Z_i` and `R_i ≥ 1`,
`B_i = E_S Q_{≤ Z_i} ℛ_i` in every allowed state `ξ` (a state with every `ξ_p ∈ {-1, 0, 1}`).
Here `B_i` is evaluated at the multiplicative state `ξ(n)`, `ℛ_i = 𝒯_i 𝒞_i` with
`𝒯_i = ∏_{s < R_i} e^{P_s} E_{k_s}(-P_s)` (the real number `P_s(ξ)`),
`𝒞_i = (M_y / Q_{≤ y}) E₂(W) e^{-W - e₁}`, `W = W(σ; y, Z_i)` read with its constant term
`-A₂` at the unit index (`constantAtUnit`) and `e₁ = e₁(σ; y, Z_i)`. The fixed prime set `S`
contains the bad primes of `f` (`S = S_f` in §6 of *Exponential tails for analytic ranks of
quadratic twists*). -/
theorem auxiliaryPolynomial_eval_eq (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : badPrimes f ⊆ S) (eta : ℕ → ℂ) {D : ℝ} {J j i : ℕ}
    (hband : ModelBandData D J j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) (hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i)
    (hR : 1 ≤ retainedCount D j i)
    (ξ : ℕ → ℂ) (hξ : ∀ p, ξ p = -1 ∨ ξ p = 0 ∨ ξ p = 1) :
    finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) =
      (fixedReciprocal f S eta (modelSigma D j) : ℂ) *
        smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (finalEndpoint D J j i) *
        auxiliaryRelative
          ((blockRelative (retainedCount D j i) (blockDegree D)
            (fun s => (finitePolynomialEval
              (blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
                (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
              (multiplicativeState ξ)).re) : ℝ) : ℂ)
          (localRelative
            (finitePolynomialEval
              (smallReciprocal f S (modelSigma D j) (smallPrimeCutoff D J i)
                (smallPrimeDegree D J i))
              (multiplicativeState ξ))
            (smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (smallPrimeCutoff D J i))
            (finitePolynomialEval
              (constantAtUnit
                (correctionPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
                  (finalEndpoint D J j i)))
              (multiplicativeState ξ))
            (localLogRemainder f S ξ (modelSigma D j) (smallPrimeCutoff D J i)
              (finalEndpoint D J j i))) := by
  classical
  have hmul : ∀ m n, m ≠ 0 → n ≠ 0 → multiplicativeState ξ (m * n) =
      multiplicativeState ξ m * multiplicativeState ξ n :=
    fun m n hm hn => multiplicativeState_mul ξ hm hn
  rw [auxiliaryPolynomial, retainedBlockTaylorProduct, finitePolynomialEval_smul,
    finitePolynomialEval_dirichletConvolution _ _ (dirichletConvolution_zero _ _)
      (dirichletConvolutionProd_apply_zero _ _) _ hmul,
    finitePolynomialEval_dirichletConvolution _ _ (smallReciprocal_apply_zero _ _ _ _ _)
      (literalTaylor_apply_zero _ _) _ hmul,
    finitePolynomialEval_literalTaylor (multiplicativeState_one ξ) hmul _ _
      (constantAtUnit_apply_zero _),
    finitePolynomialEval_dirichletConvolutionProd (multiplicativeState_one ξ) hmul _ _
      (fun s => literalTaylor_apply_zero _ _)]
  simp only [finitePolynomialEval_literalTaylor_smul_blockPolynomial]
  set σ := modelSigma D j with hσdef
  set y := smallPrimeCutoff D J i with hydef
  set Z := finalEndpoint D J j i with hZdef
  set R := retainedCount D j i with hRdef
  set P : ℕ → ℂ := fun s => finitePolynomialEval (blockPolynomial f S σ y
    (blockLowerEndpoint D J i s) (blockEndpoint D J i s)) (multiplicativeState ξ) with hP
  set M := finitePolynomialEval (smallReciprocal f S σ y (smallPrimeDegree D J i))
    (multiplicativeState ξ) with hM
  set W := finitePolynomialEval (constantAtUnit (correctionPolynomial f S σ y Z))
    (multiplicativeState ξ) with hW
  set Qy := smallReciprocalProduct f S ξ (σ : ℂ) y with hQydef
  set QZ := smallReciprocalProduct f S ξ (σ : ℂ) Z with hQZdef
  set e1 := localLogRemainder f S ξ σ y Z with he1def
  set E := fixedReciprocal f S eta σ with hE
  set A2 := quadraticDrift f S σ y Z with hA2
  set F := (Finset.range (Nat.floor Z + 1)).filter
    (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ Z) with hF
  set L : ℕ → ℂ := fun p => localEulerLogSeries f p (ξ p) (σ : ℂ) with hLdef
  -- basic facts
  have hσpos : 0 < σ := by
    have hj := hband.2.2.2.1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hls : 0 ≤ logScale D := by linarith
    rw [hσdef, modelSigma, modelShift]
    have := div_nonneg hj0 hls
    linarith
  have hξset : ∀ p, ξ p ∈ ({-1, 0, 1} : Set ℂ) := by
    intro p
    rcases hξ p with h | h | h <;> simp [h]
  have hξim : ∀ p, (ξ p).im = 0 := by
    intro p
    rcases hξ p with h | h | h <;> simp [h]
  have hQp : ∀ p, p.Prime → (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-(σ : ℂ))) =
      Complex.exp (-L p) := by
    intro p hp
    rw [Complex.exp_neg, hLdef, exp_localEulerLogSeries_state hRP f hp (hξset p) hσpos, inv_inv]
  have hQy : Qy ≠ 0 := by
    rw [hQydef, smallReciprocalProduct]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => by
      rw [hQp p (Finset.mem_filter.1 hp).2.1]
      exact Complex.exp_ne_zero _
  have hPreal : ∀ s, (((P s).re : ℝ) : ℂ) = P s := fun s =>
    Complex.ext (by simp) (by
      rw [Complex.ofReal_im]
      exact (finitePolynomialEval_im_eq_zero (blockPolynomial_im_eq_zero _ _ _ _ _ _)
        (multiplicativeState_im_eq_zero hξim)).symm)
  have hpl : ∀ p ∈ F, ¬ p ∣ level f := by
    intro p hp hdvd
    have hpF := (Finset.mem_filter.1 hp).2
    apply hpF.2.1
    apply hS
    have h1 := f.one_le_q
    rw [badPrimes, Nat.mem_primeFactors]
    refine ⟨hpF.1, dvd_mul_of_dvd_right hdvd 2, ?_⟩
    unfold level
    omega
  have hPsum : ∑ s ∈ Finset.range R, P s = ∑ p ∈ F,
      ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ξ p * (((p : ℝ) ^ (-σ) : ℝ) : ℂ) :=
    blockPolynomial_sum_eq_prime_sum f S D J j i hband hR hy hyZ ξ
  have hWeval : W = -((A2 : ℝ) : ℂ) + ∑ p ∈ F,
      ((((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) * ξ p ^ 2 +
        (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * σ)) : ℝ)) : ℂ) * ξ p ^ 3) := by
    rw [hW, finitePolynomialEval_constantAtUnit, correctionPolynomial, finitePolynomialEval_add,
      finitePolynomialEval_single,
      multiplicativeState_apply_zero, mul_one, finitePolynomialEval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.1 hp).2.1
    rw [finitePolynomialEval_add, finitePolynomialEval_single, finitePolynomialEval_single,
      multiplicativeState_prime_pow ξ hpp,
      multiplicativeState_prime_pow ξ hpp]
  have hLF : ∀ p ∈ F, L p =
      ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ξ p * (((p : ℝ) ^ (-σ) : ℝ) : ℂ) -
      (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ) * ξ p ^ 2 -
      (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * σ)) : ℝ)) : ℂ) * ξ p ^ 3 +
      ∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) * ξ p ^ (h + 4) *
        (p : ℂ) ^ (-(((h : ℂ) + 4) * (σ : ℂ))) / ((h : ℂ) + 4) := fun p hp =>
    localEulerLogSeries_split hRP f (Finset.mem_filter.1 hp).2.1 (hpl p hp) (hξset p) hσpos
  have harg : ∑ s ∈ Finset.range R, P s - W - e1 = (A2 : ℂ) + ∑ p ∈ F, L p := by
    rw [hPsum, hWeval, he1def, localLogRemainder, Finset.sum_congr rfl hLF]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hkey : QZ * Complex.exp (∑ s ∈ Finset.range R, P s) * Complex.exp (-W - e1) =
      Qy * Complex.exp (A2 : ℂ) := by
    have hprod1 : (∏ p ∈ F, Complex.exp (-L p)) * ∏ p ∈ F, Complex.exp (L p) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun p _ => by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hQZdef, smallReciprocalProduct_split f S ξ (σ : ℂ) hyZ, ← hQydef, ← hF,
      Finset.prod_congr rfl (fun p hp => hQp p (Finset.mem_filter.1 hp).2.1), mul_assoc,
      ← Complex.exp_add, show ∑ s ∈ Finset.range R, P s + (-W - e1) =
        ∑ s ∈ Finset.range R, P s - W - e1 by ring, harg, Complex.exp_add, Complex.exp_sum]
    linear_combination (Qy * Complex.exp (A2 : ℂ)) * hprod1
  -- assemble
  have hT : ((blockRelative R (blockDegree D) (fun s => (P s).re) : ℝ) : ℂ) =
      Complex.exp (∑ s ∈ Finset.range R, P s) * ∏ s ∈ Finset.range R,
        ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ * (-1 * P s) ^ a := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib, blockRelative, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_exp, hPreal s, taylorSum, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    rw [hPreal s]
    ring
  have hE2 : ∑ a ∈ Finset.range (2 + 1), ((Nat.factorial a : ℂ))⁻¹ * W ^ a = 1 + W + W ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [auxiliaryRelative, localRelative, hT, hE2, driftScalar, Complex.ofReal_mul,
    Complex.ofReal_exp]
  have hinv : Qy * Qy⁻¹ = 1 := mul_inv_cancel₀ hQy
  rw [div_eq_mul_inv]
  linear_combination (-((E : ℂ) * M * (1 + W + W ^ 2 / 2) * (∏ s ∈ Finset.range R,
        ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ * (-1 * P s) ^ a) *
        Qy⁻¹)) * hkey -
    ((E : ℂ) * Complex.exp (A2 : ℂ) * M * (1 + W + W ^ 2 / 2) * (∏ s ∈ Finset.range R,
        ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ * (-1 * P s) ^ a)) *
      hinv

/-! ### The local relative model error -/

private theorem norm_exp_neg_le_exp_norm (w : ℂ) : ‖Complex.exp (-w)‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (by
    rw [Complex.neg_re]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm w))

private theorem norm_taylor_two_mul_exp_neg_sub_one_le (w : ℂ) :
    ‖(1 + w + w ^ 2 / 2) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 3 * Real.exp (2 * ‖w‖) := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  have hsum : ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) = 1 + w + w ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  have hid : (1 + w + w ^ 2 / 2) * Complex.exp (-w) - 1 =
      -(Complex.exp (-w) * (Complex.exp w - (1 + w + w ^ 2 / 2))) := by
    have : Complex.exp (-w) * Complex.exp w = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination this
  rw [hid, norm_neg, norm_mul]
  calc ‖Complex.exp (-w)‖ * ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖
      ≤ Real.exp ‖w‖ * (‖w‖ ^ 3 * Real.exp ‖w‖) :=
        mul_le_mul (norm_exp_neg_le_exp_norm w) h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = ‖w‖ ^ 3 * Real.exp (2 * ‖w‖) := by
        rw [show 2 * ‖w‖ = ‖w‖ + ‖w‖ by ring, Real.exp_add]; ring

private theorem norm_exp_neg_sub_one_le (e : ℂ) :
    ‖Complex.exp (-e) - 1‖ ≤ ‖e‖ * Real.exp ‖e‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-e) 1
  simpa using h1

private theorem norm_mul_mul_sub_one_le {A B Cc : ℂ} {ε K V γ : ℝ} (hA : ‖A - 1‖ ≤ ε / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : ‖B - 1‖ ≤ V) (hC : ‖Cc‖ ≤ K) (hCc : ‖Cc - 1‖ ≤ γ) :
    ‖A * B * Cc - 1‖ ≤ K * ε + 2 * K * V + γ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hB
  have hK : 0 ≤ K := (norm_nonneg _).trans hC
  have hBn : ‖B‖ ≤ 1 + V := by
    calc ‖B‖ = ‖(B - 1) + 1‖ := by ring_nf
      _ ≤ ‖B - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + V := by rw [norm_one]; linarith
  have e : A * B * Cc - 1 = (A - 1) * B * Cc + (B - 1) * Cc + (Cc - 1) := by ring
  rw [e]
  calc ‖(A - 1) * B * Cc + (B - 1) * Cc + (Cc - 1)‖
      ≤ ‖(A - 1) * B * Cc‖ + ‖(B - 1) * Cc‖ + ‖Cc - 1‖ := norm_add₃_le
    _ = ‖A - 1‖ * ‖B‖ * ‖Cc‖ + ‖B - 1‖ * ‖Cc‖ + ‖Cc - 1‖ := by simp
    _ ≤ (ε / 2) * (1 + V) * K + V * K + γ := by gcongr
    _ ≤ K * ε + 2 * K * V + γ := by
        nlinarith [mul_nonneg hK hV, mul_le_mul_of_nonneg_right hε1 (mul_nonneg hK hV)]

private theorem add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow a.toNNReal b.toNNReal hr
  have h' := NNReal.coe_le_coe.mpr h
  push_cast [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at h'
  exact h'

private theorem ne_zero_of_primes_le {n : ℕ} {y : ℝ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y) : n ≠ 0 := by
  rintro rfl
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (Nat.floor y + 1)
  have h1 := h q hqp (dvd_zero q)
  have h2 : ((Nat.floor y + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
  have h3 := Nat.lt_floor_add_one y
  push_cast at h2
  linarith

/-- The small reciprocal relative error for an arbitrary set `S ⊇ S_f` of primes, reduced to the
case `S = S_f` by zeroing the state on `S`. -/
private theorem smallReciprocal_ratio_error (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : badPrimes f ⊆ S) (hSp : ∀ p ∈ S, p.Prime) (ξ : ℕ → ℂ)
    (hξ : ∀ p, ξ p ∈ ({-1, 0, 1} : Set ℂ)) (y σ : ℝ) (ny : ℕ) (hy : 5 ≤ y) (hσ : 1 / 2 ≤ σ)
    (hny : 128 * Real.sqrt y ≤ (ny : ℝ)) :
    ‖finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ) /
        smallReciprocalProduct f S ξ (σ : ℂ) y - 1‖ ≤
      1 / 2 * Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) := by
  classical
  set ξ' : ℕ → ℂ := fun p => if p ∈ S then 0 else ξ p with hξ'
  have hms_zero : ∀ n p, p.Prime → p ∣ n → n ≠ 0 → p ∈ S → multiplicativeState ξ' n = 0 := by
    intro n p hp hpn hn hpS
    unfold multiplicativeState Finsupp.prod
    refine Finset.prod_eq_zero (i := p) ?_ ?_
    · rw [Nat.support_factorization, Nat.mem_primeFactors]; exact ⟨hp, hpn, hn⟩
    · have hk := hp.factorization_pos_of_dvd hn hpn
      simp only [hξ', ite_eq_left hpS]
      exact zero_pow (Nat.pos_iff_ne_zero.mp hk)
  have hms_eq : ∀ n, (∀ p, p.Prime → p ∣ n → p ∉ S) →
      multiplicativeState ξ n = multiplicativeState ξ' n := by
    intro n hn
    unfold multiplicativeState
    refine Finsupp.prod_congr fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [hξ', ite_eq_right (hn p hp.1 hp.2.1)]
  have h1 : finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ) =
      finitePolynomialEval (smallReciprocal f (badPrimes f) σ y ny) (multiplicativeState ξ') := by
    rw [smallReciprocal, smallReciprocal, finitePolynomialEval_finsetSum,
      finitePolynomialEval_finsetSum]
    simp only [finitePolynomialEval_single]
    have hsub : (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter
        (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ S ∧ (p : ℝ) ≤ y) ∧ totalPrimeDegree n ≤ ny) ⊆
        (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter
        (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ badPrimes f ∧ (p : ℝ) ≤ y) ∧
          totalPrimeDegree n ≤ ny) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun p hp hpn => ⟨fun hb => (hn.2.1 p hp hpn).1 (hS hb),
        (hn.2.1 p hp hpn).2⟩, hn.2.2⟩
    rw [← Finset.sum_subset hsub ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_filter] at hn
      have hn0 : n ≠ 0 := ne_zero_of_primes_le fun p hp hpn => (hn.2.1 p hp hpn).2
      have hnS : ¬ ∃ p ∈ S, p ∣ n := fun ⟨p, hpS, hpn⟩ => (hn.2.1 p (hSp p hpS) hpn).1 hpS
      have hnB : ¬ ∃ p ∈ badPrimes f, p ∣ n := fun ⟨p, hpS, hpn⟩ => hnS ⟨p, hS hpS, hpn⟩
      rw [reciprocalCoeff, reciprocalCoeff, ite_eq_right (not_or.mpr ⟨hn0, hnS⟩),
        ite_eq_right (not_or.mpr ⟨hn0, hnB⟩),
        hms_eq n fun p hp hpn => (hn.2.1 p hp hpn).1]
    · intro n hn hnS
      simp only [Finset.mem_filter] at hn hnS
      have hn0 : n ≠ 0 := ne_zero_of_primes_le fun p hp hpn => (hn.2.1 p hp hpn).2
      have : ∃ p, p.Prime ∧ p ∣ n ∧ p ∈ S := by
        by_contra hcon
        push Not at hcon
        exact hnS ⟨hn.1, fun p hp hpn => ⟨hcon p hp hpn, (hn.2.1 p hp hpn).2⟩, hn.2.2⟩
      obtain ⟨p, hp, hpn, hpS⟩ := this
      rw [hms_zero n p hp hpn hn0 hpS, mul_zero]
  have h2 : smallReciprocalProduct f S ξ (σ : ℂ) y =
      smallReciprocalProduct f (badPrimes f) ξ' (σ : ℂ) y := by
    unfold smallReciprocalProduct
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p : ℕ => p ∈ S)]
    rw [Finset.prod_eq_one (fun p hp => by
      rw [Finset.mem_filter] at hp
      rw [reciprocalLocalPolynomial_eval_expand]
      simp [hξ', hp.2]), one_mul]
    refine Finset.prod_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr, hp, _, hpy⟩, hpS⟩
        exact ⟨hr, hp, hpS, hpy⟩
      · rintro ⟨hr, hp, hpS, hpy⟩
        exact ⟨⟨hr, hp, fun hb => hpS (hS hb), hpy⟩, hpS⟩
    · rw [Finset.mem_filter] at hp
      simp [hξ', hp.2.2.1]
  rw [h1, h2]
  refine small_reciprocal_relative_error hRP f ξ' (fun p _ _ => ?_) y σ ny hy hσ hny
  by_cases h : p ∈ S
  · simp [hξ', h]
  · simp only [hξ', ite_eq_right h]; exact hξ p

/-- The local relative error bound `‖𝒞 - 1‖_{r,ν} ≤ C_r (y⁻¹ + e^{-(log 2 - 9/64) n_y})` for a
set `S ⊇ S_f` of primes. -/
private theorem localRelative_error_bound (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : badPrimes f ⊆ S) (hSp : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ (nu : ℕ → ℝ), (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ hnu : (∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1),
      ∀ (σ y z : ℝ) (ny : ℕ), 1 / 2 ≤ σ → 5 ≤ y → y ≤ z → 128 * Real.sqrt y ≤ (ny : ℝ) →
        modelNorm nu S eta hnu heta r
            (fun ξ => localRelative
              (finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ))
              (smallReciprocalProduct f S ξ (σ : ℂ) y)
              (finitePolynomialEval (constantAtUnit (correctionPolynomial f S σ y z))
                (multiplicativeState ξ))
              (localLogRemainder f S ξ σ y z) - 1) ≤
          C * (y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := localLogRemainder_norm_le hRP
  obtain ⟨C₂, hC₂⟩ := correctionPolynomial_exp_moment hRP (2 * r) (3 * r) (by linarith)
    (by linarith)
  have hr0 : 0 < r := by linarith
  set K₁ := Real.exp (C₁ / 5) with hK₁
  have hK₁0 : 0 ≤ K₁ := (Real.exp_pos _).le
  set K₃ := K₁ * max 1 C₁ with hK₃
  have hK₃0 : 0 ≤ K₃ := mul_nonneg hK₁0 (le_trans zero_le_one (le_max_left _ _))
  set C₂' := max C₂ 0 with hC₂'
  have hC₂'0 : 0 ≤ C₂' := le_max_right _ _
  set K := 2 ^ (r - 1) * (K₃ ^ r + (2 * K₁) ^ r * C₂') with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg (Real.rpow_nonneg hK₃0 _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) hC₂'0))
  refine ⟨K ^ (1 / r), ?_⟩
  intro nu hlaw hnu σ y z ny hσ hy hyz hny
  have hy0 : 0 < y := by linarith
  set ε := Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) with hε
  have hκ : 0 < Real.log 2 - 9 / 64 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (Nat.cast_nonneg _))
  set s := y⁻¹ + ε with hs
  have hs0 : 0 ≤ s := add_nonneg (inv_nonneg.mpr hy0.le) hε0
  set Wc := correctionPolynomial f S σ y z with hWc
  set t : (ℕ → Fin 3) → ℝ := fun ω =>
    ‖finitePolynomialEval Wc (multiplicativeState (decodePrimeState ω))‖ with ht
  set V : (ℕ → Fin 3) → ℝ := fun ω => t ω ^ 3 * Real.exp (2 * t ω) with hV
  set u := K₁ * ε + K₁ * (C₁ / y) with hu
  have hu0 : 0 ≤ u := add_nonneg (mul_nonneg hK₁0 hε0) (mul_nonneg hK₁0 (div_nonneg hC₁0 hy0.le))
  have hV0 : ∀ ω, 0 ≤ V ω := fun ω =>
    mul_nonneg (pow_nonneg (norm_nonneg _) 3) (Real.exp_pos _).le
  -- the pointwise bound
  have hpt : ∀ ω : ℕ → Fin 3, ‖localRelative
      (finitePolynomialEval (smallReciprocal f S σ y ny)
        (multiplicativeState (decodePrimeState ω)))
      (smallReciprocalProduct f S (decodePrimeState ω) (σ : ℂ) y)
      (finitePolynomialEval (constantAtUnit Wc) (multiplicativeState (decodePrimeState ω)))
      (localLogRemainder f S (decodePrimeState ω) σ y z) - 1‖ ≤ u + 2 * K₁ * V ω := by
    intro ω
    have hξ := decodePrimeState_mem_states ω
    set ξ := decodePrimeState ω with hξdef
    set e1 := localLogRemainder f S ξ σ y z with he1def
    set W := finitePolynomialEval Wc (multiplicativeState ξ) with hWdef
    have he1 : ‖e1‖ ≤ C₁ / y := hC₁ f S ξ hξ σ y z hy hyz hσ
    have he1' : ‖e1‖ ≤ C₁ / 5 := he1.trans (div_le_div_of_nonneg_left hC₁0 (by norm_num) hy)
    have hA := smallReciprocal_ratio_error hRP f S hS hSp ξ hξ y σ ny hy hσ hny
    have hB := norm_taylor_two_mul_exp_neg_sub_one_le W
    have hCn : ‖Complex.exp (-e1)‖ ≤ K₁ :=
      (norm_exp_neg_le_exp_norm e1).trans (Real.exp_le_exp.mpr he1')
    have hCc : ‖Complex.exp (-e1) - 1‖ ≤ C₁ / y * K₁ :=
      (norm_exp_neg_sub_one_le e1).trans (mul_le_mul he1 (Real.exp_le_exp.mpr he1')
        (Real.exp_pos _).le (div_nonneg hC₁0 hy0.le))
    rw [← hε] at hA
    have hA' : ‖finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ) /
        smallReciprocalProduct f S ξ (σ : ℂ) y - 1‖ ≤ ε / 2 := le_of_le_of_eq hA (by ring)
    have key := norm_mul_mul_sub_one_le hA' hε0 hε1 hB hCn hCc
    have hrel : localRelative
        (finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ))
        (smallReciprocalProduct f S ξ (σ : ℂ) y)
        (finitePolynomialEval (constantAtUnit Wc) (multiplicativeState ξ)) e1 =
        finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ) /
          smallReciprocalProduct f S ξ (σ : ℂ) y *
          ((1 + W + W ^ 2 / 2) * Complex.exp (-W)) * Complex.exp (-e1) := by
      rw [localRelative, finitePolynomialEval_constantAtUnit, ← hWdef,
        show -W - e1 = -W + -e1 by ring, Complex.exp_add]
      ring
    rw [hrel]
    have hVω : V ω = ‖W‖ ^ 3 * Real.exp (2 * ‖W‖) := rfl
    rw [hVω]
    linarith
  -- integrability of the moment
  have hVmeas : Measurable V := by
    have htm : Measurable t := (measurable_finitePolynomialEval_decodePrimeState Wc).norm
    exact (htm.pow_const 3).mul (Real.measurable_exp.comp (htm.const_mul 2))
  set T := ∑ n ∈ Wc.support, ‖Wc n‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htle : ∀ ω, t ω ≤ T := fun ω =>
    norm_finitePolynomialEval_le_sum Wc (norm_decodePrimeState_le_one ω)
  have hVle : ∀ ω, V ω ≤ T ^ 3 * Real.exp (2 * T) := fun ω =>
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (htle ω) 3)
      (Real.exp_le_exp.mpr (by linarith [htle ω])) (Real.exp_pos _).le (pow_nonneg hT0 3)
  have hVrint : Integrable (fun ω => V ω ^ r) (primeModelMeasure nu S eta hnu heta) := by
    refine Integrable.mono' (integrable_const ((T ^ 3 * Real.exp (2 * T)) ^ r))
      (hVmeas.pow_const r).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hV0 ω) r)]
    exact Real.rpow_le_rpow (hV0 ω) (hVle ω) hr0.le
  have hmom : ∫ ω, V ω ^ r ∂(primeModelMeasure nu S eta hnu heta) ≤ C₂ * y ^ (-(3 * r)) := by
    have h := hC₂ f S eta nu hnu heta hlaw σ y z hy hyz hσ
    unfold modelNorm at h
    rw [div_one, Real.rpow_one] at h
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) h
    change V ω ^ r = _
    rw [Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)),
      hV, Real.mul_rpow (pow_nonneg (norm_nonneg _) 3) (Real.exp_pos _).le, ← Real.exp_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
    push_cast
    simp only [ht, hWc]
    ring_nf
  -- the integral bound
  unfold modelNorm
  have hint : ∫ ω, ‖localRelative
      (finitePolynomialEval (smallReciprocal f S σ y ny)
        (multiplicativeState (decodePrimeState ω)))
      (smallReciprocalProduct f S (decodePrimeState ω) (σ : ℂ) y)
      (finitePolynomialEval (constantAtUnit Wc) (multiplicativeState (decodePrimeState ω)))
      (localLogRemainder f S (decodePrimeState ω) σ y z) - 1‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta) ≤
      2 ^ (r - 1) * (u ^ r + (2 * K₁) ^ r *
        ∫ ω, V ω ^ r ∂(primeModelMeasure nu S eta hnu heta)) := by
    calc _ ≤ ∫ ω, 2 ^ (r - 1) * (u ^ r + (2 * K₁) ^ r * V ω ^ r)
          ∂(primeModelMeasure nu S eta hnu heta) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
            (((integrable_const _).add (hVrint.const_mul _)).const_mul _)
            (ae_of_all _ fun ω => ?_)
          calc _ ≤ (u + 2 * K₁ * V ω) ^ r :=
                Real.rpow_le_rpow (norm_nonneg _) (hpt ω) hr0.le
            _ ≤ 2 ^ (r - 1) * (u ^ r + (2 * K₁ * V ω) ^ r) :=
                add_rpow_le_two_rpow_mul hu0 (mul_nonneg (by positivity) (hV0 ω)) hr
            _ = 2 ^ (r - 1) * (u ^ r + (2 * K₁) ^ r * V ω ^ r) := by
                rw [Real.mul_rpow (by positivity) (hV0 ω)]
      _ = _ := by
          rw [integral_const_mul, integral_add (integrable_const _) (hVrint.const_mul _),
            integral_const, integral_const_mul]
          simp
  have hus : u ≤ K₃ * s := by
    have hm1 : 1 ≤ max 1 C₁ := le_max_left _ _
    have hm2 : C₁ ≤ max 1 C₁ := le_max_right _ _
    have hyi : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
    rw [hu, hK₃, hs, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hm1 (mul_nonneg hK₁0 hε0),
      mul_le_mul_of_nonneg_left hm2 (mul_nonneg hK₁0 hyi)]
  have hys : y ^ (-(3 * r)) ≤ s ^ r := by
    have hyi0 : 0 < y⁻¹ := inv_pos.mpr hy0
    have hyi1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [Real.rpow_neg hy0.le, ← Real.inv_rpow hy0.le]
    calc y⁻¹ ^ (3 * r) ≤ y⁻¹ ^ r :=
          Real.rpow_le_rpow_of_exponent_ge hyi0 hyi1 (by linarith)
      _ ≤ s ^ r := Real.rpow_le_rpow hyi0.le (by linarith) hr0.le
  have hbound : ∫ ω, ‖localRelative
      (finitePolynomialEval (smallReciprocal f S σ y ny)
        (multiplicativeState (decodePrimeState ω)))
      (smallReciprocalProduct f S (decodePrimeState ω) (σ : ℂ) y)
      (finitePolynomialEval (constantAtUnit Wc) (multiplicativeState (decodePrimeState ω)))
      (localLogRemainder f S (decodePrimeState ω) σ y z) - 1‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta) ≤ K * s ^ r := by
    have h1 : u ^ r ≤ K₃ ^ r * s ^ r := by
      rw [← Real.mul_rpow hK₃0 hs0]; exact Real.rpow_le_rpow hu0 hus hr0.le
    have h2 : ∫ ω, V ω ^ r ∂(primeModelMeasure nu S eta hnu heta) ≤ C₂' * s ^ r :=
      hmom.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hy0.le _)).trans (mul_le_mul_of_nonneg_left hys hC₂'0))
    calc _ ≤ _ := hint
      _ ≤ 2 ^ (r - 1) * (K₃ ^ r * s ^ r + (2 * K₁) ^ r * (C₂' * s ^ r)) := by
          gcongr
      _ = K * s ^ r := by rw [hK]; ring
  calc _ ≤ (K * s ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) hbound
          (by positivity)
    _ = K ^ (1 / r) * s := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg hs0 _), ← Real.rpow_mul hs0,
          mul_one_div_cancel hr0.ne', Real.rpow_one]


/-- Local relative model error: for fixed `r ≥ 1` (and fixed `f`, `S ⊇ S_f`, prescribed states
`η`), there is a constant `C_r` such that for all `z ≥ y ≥ 5`, `σ ≥ 1/2` and `n_y ≥ 128 √y`,
`‖𝒞 - 1‖_{r,ν} ≤ C_r (y⁻¹ + e^{-(log 2 - 9/64) n_y})` under either law `ν`
(`ν^int` or `ν^sf`). Here `𝒞 = (M_y / Q_{≤ y}) E₂(W) e^{-W - e₁}` with `W = W(σ; y, z)`
(constant term at the unit index) and `e₁ = e₁(σ; y, z)` is evaluated at the decoded state
of the model measure. -/
theorem modelNorm_localRelative_sub_one_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : badPrimes f ⊆ S) (hSp : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ (nu : ℕ → ℝ), (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ hnu : (∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1),
      ∀ (σ y z : ℝ) (ny : ℕ), 1 / 2 ≤ σ → 5 ≤ y → y ≤ z → 128 * Real.sqrt y ≤ (ny : ℝ) →
        modelNorm nu S eta hnu heta r
            (fun ξ => localRelative
              (finitePolynomialEval (smallReciprocal f S σ y ny) (multiplicativeState ξ))
              (smallReciprocalProduct f S ξ (σ : ℂ) y)
              (finitePolynomialEval (constantAtUnit (correctionPolynomial f S σ y z))
                (multiplicativeState ξ))
              (localLogRemainder f S ξ σ y z) - 1) ≤
          C * (y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ))) :=
  localRelative_error_bound hRP f S hS hSp eta heta r hr

end AnalyticRankExpDecay
