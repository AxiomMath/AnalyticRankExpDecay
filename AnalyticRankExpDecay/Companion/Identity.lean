module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.CompanionProduct
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.RelativeError
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.PrimeModel.SmallReciprocalError
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The exact companion identity

Fix a band `(D, J, j, i)` with cutoffs `y = y_i ≤ Z = Z_i` and `σ = 1/2 + j/L`. The companion
polynomial `V_i` of *Exponential tails for analytic ranks of quadratic twists*, §8.2, is built
from literal (Dirichlet-convolution) polynomials, so its value at a multiplicative state
`ξ(n) = ∏ ξ(p)^{v_p(n)}` is a product of evaluations. Unfolding the definitions and splitting
the local Euler logarithms at `y` gives, for every state `ξ` with values in `{-1, 0, 1}`,
`V_i(ξ) / L_{≤Z}(σ, ξ) = 2 (N_y Q_{≤y})(ξ) E₂(-W) e^{W + e₁} ∏_{s < R_i} e^{-P_s} E_{k_s}(P_s)`,
where `E_k` is the Taylor polynomial of `exp` of degree `k`, `P_s` are the block polynomials, `W`
the correction polynomial and `e₁` the local logarithmic remainder. The file also proves the
reality and norm lemmas for finite polynomials evaluated at multiplicative states, and the parity
symmetry of the prime model: negating the states outside `S` preserves the model measure and
negates every block polynomial.

## Main definitions

* `companionOverPrefixAt`: the quotient `V_i(ξ) / L_{≤Z_i}(σ, ξ)`.
* `paritySwap`: the coordinate map negating the states outside `S`.

## Main results

* `companion_eval_identity`: the exact companion identity above.
* `multiplicativeState_im`, `finitePolynomialEval_im`, `norm_finitePolynomialEval_le`: reality
  and the trivial norm bound for finite polynomials at multiplicative states.
* `map_paritySwap`, `blockPolynomial_eval_paritySwap`: the parity symmetry `ξ ↦ -ξ` off `S`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §8.1–8.2 (the small-prime numerator
  and the exact relative factor of the companion).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-- The companion polynomial divided by the prefix Euler product,
`V_i(ξ) / L_{≤Z_i}(σ, ξ)`, as a function of the prime state `ξ`: the finite polynomial
`V_i = companionPolynomial f S η D J j i` evaluated at the multiplicative state `ξ(n)`, divided
by `L_{≤Z_i}(σ, ξ) = prefixEuler f S η ξ Z_i σ` (which includes the fixed factor `L_S(σ)`), with
`σ = 1/2 + j/L` and `Z_i = D^{θ_i}` the final endpoint. -/
noncomputable def companionOverPrefixAt (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (J j i : ℕ) (xi : ℕ → ℂ) : ℂ :=
  finitePolynomialEval (companionPolynomial f S eta D J j i) (multiplicativeState xi) /
    prefixEuler f S eta xi (finalEndpoint D J j i) (modelSigma D j : ℂ)

/-- A multiplicative state built from real prime values is real. -/
theorem multiplicativeState_im (ξ : ℕ → ℂ) (hξ : ∀ p, (ξ p).im = 0) (n : ℕ) :
    (multiplicativeState ξ n).im = 0 := by
  unfold multiplicativeState Finsupp.prod
  refine Finset.prod_induction _ (fun z : ℂ => z.im = 0) (fun a b ha hb => by
    simp [Complex.mul_im, ha, hb]) (by simp) fun p _ => ?_
  change (ξ p ^ n.factorization p).im = 0
  rw [show ξ p = ((ξ p).re : ℂ) from Complex.ext (by simp) (by simp [hξ p]), ← Complex.ofReal_pow,
    Complex.ofReal_im]

/-- A finite polynomial with real coefficients is real at a real state. -/
theorem finitePolynomialEval_im (A : ℕ →₀ ℂ) (hA : ∀ n, (A n).im = 0) (xi : ℕ → ℂ)
    (hxi : ∀ n, (xi n).im = 0) : (finitePolynomialEval A xi).im = 0 := by
  rw [finitePolynomialEval, Complex.im_sum]
  exact Finset.sum_eq_zero fun n _ => by simp [Complex.mul_im, hA n, hxi n]

/-- At a multiplicative state with values in the closed unit disc, a finite polynomial is bounded
by the sum of the norms of its coefficients. -/
theorem norm_finitePolynomialEval_le (A : ℕ →₀ ℂ) (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) :
    ‖finitePolynomialEval A (multiplicativeState ξ)‖ ≤ ∑ n ∈ A.support, ‖A n‖ := by
  unfold finitePolynomialEval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_multiplicativeState_le_one hξ n)

/-! ### The exact companion identity -/

private theorem finiteGoodEuler_goodPrimePrefix (f : HolomorphicNewform) (S : Finset ℕ) (ξ : ℕ → ℂ)
    (s : ℂ) {Z : ℝ} (hZ : 0 ≤ Z) :
    finiteGoodEuler f (goodPrimePrefix S Z) ξ s = (smallReciprocalProduct f S ξ s Z)⁻¹ := by
  classical
  unfold finiteGoodEuler smallReciprocalProduct goodPrimePrefix
  rw [Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpZ⟩, hp, hS⟩
    exact ⟨Nat.lt_succ_of_le hpZ, hp, hS, (Nat.le_floor_iff hZ).mp hpZ⟩
  · rintro ⟨_, hp, hS, hpZ⟩
    exact ⟨⟨hp.two_le, (Nat.le_floor_iff hZ).mpr hpZ⟩, hp, hS⟩

/-- The exact companion identity:
`V_i / L_{≤Z_i}(σ) = 2 (N_y Q_{≤y}) E₂(-W) e^{W+e₁} ∏_{s<R_i} e^{-P_s} E_{k_s}(P_s)`. -/
theorem companion_eval_identity (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : badPrimes f ⊆ S) (hSp : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {D : ℝ} {J j i : ℕ}
    (hband : ModelBandData D J j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) (hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i)
    (hR : 1 ≤ retainedCount D j i)
    (ξ : ℕ → ℂ) (hξ : ∀ p, ξ p = -1 ∨ ξ p = 0 ∨ ξ p = 1) :
    finitePolynomialEval (companionPolynomial f S eta D J j i) (multiplicativeState ξ) /
        prefixEuler f S eta ξ (finalEndpoint D J j i) (modelSigma D j : ℂ) =
      2 * (finitePolynomialEval (smallNumerator f S (modelSigma D j) (smallPrimeCutoff D J i)
            (smallPrimeDegree D J i)) (multiplicativeState ξ) *
          smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (smallPrimeCutoff D J i)) *
        (1 - finitePolynomialEval (constantAtUnit (correctionPolynomial f S (modelSigma D j)
              (smallPrimeCutoff D J i) (finalEndpoint D J j i))) (multiplicativeState ξ) +
          finitePolynomialEval (constantAtUnit (correctionPolynomial f S (modelSigma D j)
              (smallPrimeCutoff D J i) (finalEndpoint D J j i))) (multiplicativeState ξ) ^ 2 / 2) *
        Complex.exp (finitePolynomialEval (constantAtUnit (correctionPolynomial f S
              (modelSigma D j) (smallPrimeCutoff D J i) (finalEndpoint D J j i)))
              (multiplicativeState ξ) +
          localLogRemainder f S ξ (modelSigma D j) (smallPrimeCutoff D J i)
            (finalEndpoint D J j i)) *
        ∏ s ∈ Finset.range (retainedCount D j i),
          (Complex.exp (-finitePolynomialEval (blockPolynomial f S (modelSigma D j)
              (smallPrimeCutoff D J i) (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
              (multiplicativeState ξ)) *
            ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ *
              finitePolynomialEval (blockPolynomial f S (modelSigma D j)
                (smallPrimeCutoff D J i) (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
                (multiplicativeState ξ) ^ a) := by
  classical
  have hmul : ∀ m n, m ≠ 0 → n ≠ 0 → multiplicativeState ξ (m * n) =
      multiplicativeState ξ m * multiplicativeState ξ n :=
    fun m n hm hn => multiplicativeState_mul ξ hm hn
  rw [companionPolynomial, retainedBlockTaylorProduct, finitePolynomialEval_smul,
    finitePolynomialEval_dirichletConvolution _ _ (dirichletConvolution_zero _ _)
      (dirichletConvolutionProd_apply_zero _ _) _ hmul,
    finitePolynomialEval_dirichletConvolution _ _ (smallNumerator_apply_zero _ _ _ _ _)
      (literalTaylor_apply_zero _ _) _ hmul,
    finitePolynomialEval_literalTaylor (multiplicativeState_one ξ) hmul _ _
        (by rw [Finsupp.neg_apply, constantAtUnit_apply_zero, neg_zero]),
    finitePolynomialEval_dirichletConvolutionProd (multiplicativeState_one ξ) hmul _ _
        (fun s => literalTaylor_apply_zero _ _), finitePolynomialEval_neg]
  simp only [finitePolynomialEval_literalTaylor_smul_blockPolynomial, one_mul]
  set σ := modelSigma D j with hσdef
  set y := smallPrimeCutoff D J i with hydef
  set Z := finalEndpoint D J j i with hZdef
  set R := retainedCount D j i with hRdef
  set P : ℕ → ℂ := fun s => finitePolynomialEval (blockPolynomial f S σ y
    (blockLowerEndpoint D J i s) (blockEndpoint D J i s)) (multiplicativeState ξ) with hP
  set N := finitePolynomialEval (smallNumerator f S σ y (smallPrimeDegree D J i))
    (multiplicativeState ξ) with hN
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
  have hQp : ∀ p, p.Prime → (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-(σ : ℂ))) =
      Complex.exp (-L p) := by
    intro p hp
    rw [Complex.exp_neg, hLdef, exp_localEulerLogSeries_state hRP f hp (hξset p) hσpos, inv_inv]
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
  have hQZ : QZ = Qy * Complex.exp (A2 : ℂ) * Complex.exp (-∑ s ∈ Finset.range R, P s) *
      Complex.exp (W + e1) := by
    have h1 : Complex.exp (∑ s ∈ Finset.range R, P s) *
        Complex.exp (-∑ s ∈ Finset.range R, P s) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp (-W - e1) * Complex.exp (W + e1) = 1 := by
      rw [← Complex.exp_add, show -W - e1 + (W + e1) = 0 by ring, Complex.exp_zero]
    linear_combination (Complex.exp (-∑ s ∈ Finset.range R, P s) * Complex.exp (W + e1)) * hkey -
      QZ * Complex.exp (-W - e1) * Complex.exp (W + e1) * h1 - QZ * h2
  have hEpos : 0 < E := fixedReciprocal_pos hRP f S hSp eta heta hσpos
  have hEfix : fixedEulerFactor f S eta (σ : ℂ) = ((E : ℝ) : ℂ)⁻¹ := by
    rw [hE, fixedReciprocal_eq_inv_fixedEulerFactor hRP f S hSp eta heta σ hσpos, inv_inv]
  have hZ0 : 0 ≤ Z := by linarith
  have hpre : prefixEuler f S eta ξ Z (σ : ℂ) = ((E : ℝ) : ℂ)⁻¹ * QZ⁻¹ := by
    rw [prefixEuler, finiteEuler, hEfix, finiteGoodEuler_goodPrimePrefix f S ξ _ hZ0]
  have hE2 : ∑ a ∈ Finset.range (2 + 1), ((Nat.factorial a : ℂ))⁻¹ * (-W) ^ a =
      1 - W + W ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have hprodE : ∏ s ∈ Finset.range R, (Complex.exp (-P s) *
      ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ * P s ^ a) =
      Complex.exp (-∑ s ∈ Finset.range R, P s) * ∏ s ∈ Finset.range R,
        ∑ a ∈ Finset.range (blockDegree D s + 1), ((Nat.factorial a : ℂ))⁻¹ * P s ^ a := by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib]
  rw [hpre, hE2, hprodE, hQZ, driftScalar]
  have hE0 : ((E : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hEpos.ne'
  have hA0 : Complex.exp (A2 : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hQy0 : Qy ≠ 0 := by
    rw [hQydef, smallReciprocalProduct]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => by
      rw [hQp p (Finset.mem_filter.1 hp).2.1]
      exact Complex.exp_ne_zero _
  push_cast
  field_simp
  ring

/-! ### The parity symmetry of the model measure -/

/-- The coordinate map negating every state outside `S`. -/
def paritySwap (S : Finset ℕ) (p : ℕ) : Fin 3 → Fin 3 :=
  if p ∈ S then id else Fin.rev

private lemma decode_paritySwap (S : Finset ℕ) (ω : ℕ → Fin 3) (p : ℕ) :
    decodePrimeState (fun q => paritySwap S q (ω q)) p =
      if p ∈ S then decodePrimeState ω p else -decodePrimeState ω p := by
  unfold paritySwap decodePrimeState
  by_cases hp : p ∈ S
  · simp [hp]
  · simp only [hp, ite_false]
    generalize ω p = i
    fin_cases i <;> norm_num

private lemma map_paritySwap_coordinate (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ) (p : ℕ) :
    (primeModelCoordinate nu S eta p).map (paritySwap S p) = primeModelCoordinate nu S eta p := by
  unfold paritySwap
  by_cases hS : p ∈ S
  · simp [hS, Measure.map_id]
  · simp only [hS, ite_false]
    have hm : Measurable (Fin.rev : Fin 3 → Fin 3) := measurable_of_finite _
    unfold primeModelCoordinate
    simp only [hS, ite_false]
    by_cases hp : p.Prime
    · simp only [hp, ite_true]
      unfold primeStateMeasure
      simp only [Fin.sum_univ_three]
      rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm,
        Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
        Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
        Measure.map_dirac' hm]
      have h0 : Fin.rev (0 : Fin 3) = 2 := rfl
      have h1 : Fin.rev (1 : Fin 3) = 1 := rfl
      have h2 : Fin.rev (2 : Fin 3) = 0 := rfl
      rw [h0, h1, h2]
      have hl : primeStateLaw nu p 0 = primeStateLaw nu p 2 := by simp [primeStateLaw]
      rw [hl]
      abel
    · simp only [hp, ite_false, Measure.map_dirac' hm]
      rfl

/-- The prime model measure is invariant under the parity swap. -/
lemma map_paritySwap (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    (primeModelMeasure nu S eta hnu heta).map (fun ω q => paritySwap S q (ω q)) =
      primeModelMeasure nu S eta hnu heta := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  unfold primeModelMeasure
  rw [Measure.infinitePi_map_pi _ (fun p => measurable_of_finite (paritySwap S p))]
  congr 1
  funext p
  exact map_paritySwap_coordinate nu S eta p

/-- The parity swap is measurable. -/
lemma measurable_paritySwap (S : Finset ℕ) :
    Measurable (fun (ω : ℕ → Fin 3) q => paritySwap S q (ω q)) := by
  rw [measurable_pi_iff]
  intro q
  exact (measurable_of_finite (paritySwap S q)).comp (measurable_pi_apply q)

/-- The block polynomials are odd under the parity swap. -/
lemma blockPolynomial_eval_paritySwap (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y lower upper : ℝ) (ω : ℕ → Fin 3) :
    finitePolynomialEval (blockPolynomial f S sigma y lower upper)
        (multiplicativeState (decodePrimeState (fun q => paritySwap S q (ω q)))) =
      -finitePolynomialEval (blockPolynomial f S sigma y lower upper)
        (multiplicativeState (decodePrimeState ω)) := by
  classical
  rw [blockPolynomial, finitePolynomialEval_finsetSum, finitePolynomialEval_finsetSum,
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (Finset.mem_filter.1 hp).2
  rw [finitePolynomialEval_single, finitePolynomialEval_single]
  have h1 := multiplicativeState_prime_pow
    (decodePrimeState (fun q => paritySwap S q (ω q))) hpp.1 1
  have h2 := multiplicativeState_prime_pow (decodePrimeState ω) hpp.1 1
  rw [pow_one, pow_one] at h1 h2
  rw [h1, h2, decode_paritySwap, ite_eq_right hpp.2.1]
  ring

end AnalyticRankExpDecay
