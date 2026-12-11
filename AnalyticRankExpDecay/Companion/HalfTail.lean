module

public import AnalyticRankExpDecay.Companion.Identity
public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.FullSquare.CharacterValues
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.Mollifier.SquarepartMass
import AnalyticRankExpDecay.NumberTheory.Divisors.Convolution
import AnalyticRankExpDecay.PrimeModel.BandControls
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.CompanionProduct
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.DriftBounds
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.HalfRatioNorm
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init

/-!
# Companion norms, the reciprocal half-tail moment and the product polynomial

Four estimates on the companion polynomials `V_i`, uniform in the band `(D, J, j, i)` for a fixed
newform `f` and admissible class `(s₀, a)`:

* the fourth norm of `V_i / L_{≤Z_i}(σ)` under the prime model is bounded, by the exact companion
  identity (`Companion/Identity`), Hölder, and the moment bounds of its factors;
* the sixteenth norm of the reciprocal half power of the tail Euler product `L°_{H,>Z_i}(σ)` is
  `≪ (W_i^*)^8`: by independence it factors over the primes of `H`, and each local sixteenth
  moment is `≤ 1 + 120 x² + 32647 x⁴` with `x = p^{-σ}`;
* the literal convolution `M_full * V_i` is supported in `1 ≤ n ≤ D^{9/1024}`, and its
  coefficients are `≪ d₆(n) n^{-σ}`;
* `∑_{n ≤ V} d₆(n) n^{-1/4} ≪ V^{3/4} (log 2V)^5`.

## Main results

* `companion_relative_fourth_norm`: `‖V_i / L_{≤Z_i}(σ)‖_{4,ν} ≤ C`.
* `companion_tail_sixteenth_norm`: `‖(L°_{H,>Z_i}(σ))_E^{-1/2}‖_{16,ν} ≤ C (W_i^*)^8`.
* `product_polynomial_support`,
  `exists_norm_dirichletConvolution_fullSquare_companionPolynomial_le`: support and coefficients of
  `M_full * V_i`.
* `exists_sum_divisorFunction_six_mul_rpow_le`: the weighted divisor sum.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §8.2–8.4.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### Bounds and measurability for the companion fourth norm -/

private lemma abs_taylorSum_le_exp_abs (k : ℕ) (t : ℝ) : |taylorSum k t| ≤ Real.exp |t| := by
  unfold taylorSum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (le_of_eq ?_)
    (Real.sum_le_exp_of_nonneg (abs_nonneg t) (k + 1)))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [abs_div, abs_pow, Nat.abs_cast]

private lemma continuous_taylorSum (k : ℕ) : Continuous (taylorSum k) := by
  unfold taylorSum
  fun_prop

private lemma abs_blockRelative_le (R : ℕ) (k : ℕ → ℕ) (x : ℕ → ℝ) :
    |blockRelative R k x| ≤ ∏ s ∈ Finset.range R, Real.exp (2 * |x s|) := by
  unfold blockRelative
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => ?_
  rw [abs_mul, Real.abs_exp]
  have h1 := abs_taylorSum_le_exp_abs (k s) (-x s)
  rw [abs_neg] at h1
  calc Real.exp (x s) * |taylorSum (k s) (-x s)| ≤ Real.exp |x s| * Real.exp |x s| :=
        mul_le_mul (Real.exp_le_exp.mpr (le_abs_self _)) h1 (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * |x s|) := by rw [← Real.exp_add]; ring_nf

private lemma measurable_blockRelative (R : ℕ) (k : ℕ → ℕ) {Q : ℕ → (ℕ → Fin 3) → ℝ}
    (hQ : ∀ s, Measurable (Q s)) : Measurable (fun ω => blockRelative R k (fun s => Q s ω)) := by
  unfold blockRelative
  exact Finset.measurable_prod _ fun s _ =>
    (Real.measurable_exp.comp (hQ s)).mul ((continuous_taylorSum (k s)).measurable.comp (hQ s).neg)

/-- **Relative companion fourth norm.** Fix a newform `f`, an admissible class `(s₀, a)` with
states `η = fixedClassState f s₀ a` on `S = S_f`, and the integer `J`. There are constants `C`
and `D₀` such that for every `D ≥ D₀` and all `j, i` with `Band(D, J, j, i)`, under either
zero-mass law, `‖V_i / L_{≤Z_i}(σ)‖_{4,ν} ≤ C`. -/
theorem companion_relative_fourth_norm (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) (J : ℕ) :
    ∃ C D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
        (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s₀ a) hnu heta 4
          (companionOverPrefixAt f (badPrimes f) (fixedClassState f s₀ a) D J j i) ≤ C := by
  classical
  set S := badPrimes f with hSdef
  set eta := fixedClassState f s₀ a with hetadef
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hetaS : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ) :=
    fun p hp => fixedClassState_mem_neg_one_zero_one f s₀ a hp
  obtain ⟨Ce, hCe0, hCe⟩ := localLogRemainder_norm_le hRP
  obtain ⟨CW, hCW⟩ := correctionPolynomial_exp_moment hRP 16 0 (by norm_num) le_rfl
  obtain ⟨CB, hCB0, hCB⟩ := blockRelative_modelNorm_le hRP 8 (by norm_num)
  obtain ⟨DB, hDB⟩ := hCB f eta hetaS J
  obtain ⟨D1, hD1⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D2, hD2⟩ := smallPrimeCutoff_lt_blockEndpoint_zero_of_large J
  obtain ⟨D3, hD3⟩ := smallPrimeDegree_ge_sqrt_cutoff J
  obtain ⟨D4, hD4⟩ := retainedCount_pos_of_large J
  set K₀ : ℝ := 4 * Real.exp (Ce / 5) with hK₀
  refine ⟨K₀ * (CW ^ (1 / 8 : ℝ) * CB), max (max DB D1) (max (max D2 D3) D4), ?_⟩
  intro D hD j i hband nu hnu_law hnu heta
  have hDB' : DB ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD1' : D1 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD2' : D2 ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hD
  have hD3' : D3 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hD
  have hD4' : D4 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hy5 : 5 ≤ smallPrimeCutoff D J i := hD1 D j i hD1' hband
  have hyb : smallPrimeCutoff D J i < blockEndpoint D J i 0 := hD2 D j i hD2' hband
  have hny : 128 * Real.sqrt (smallPrimeCutoff D J i) ≤ (smallPrimeDegree D J i : ℝ) :=
    hD3 D hD3' j i hband
  have hR : 1 ≤ retainedCount D j i := hD4 D j i hD4' hband
  have hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i := by
    have hz0 : blockEndpoint D J i 0 ≤ finalEndpoint D J j i := by
      change blockEndpoint D J i 0 ≤ blockEndpoint D J i (retainedCount D j i - 1)
      rcases Nat.eq_zero_or_pos (retainedCount D j i - 1) with h0 | hpos
      · rw [h0]
      · exact (block_endpoints_strict D J j i hband 0 _ hpos (by omega)).le
    linarith
  have hD1lt : 1 < D := ModelBandData.one_lt hband
  have hL : 0 < logScale D := by unfold logScale; exact Real.log_pos hD1lt
  have hσ1 : 1 / 2 ≤ modelSigma D j := by
    unfold modelSigma modelShift
    have : 0 ≤ (j : ℝ) / logScale D := div_nonneg (Nat.cast_nonneg j) hL.le
    linarith
  set σ := modelSigma D j with hσdef
  set y := smallPrimeCutoff D J i with hydef
  set Z := finalEndpoint D J j i with hZdef
  set R := retainedCount D j i with hRdef
  set k := blockDegree D with hkdef
  set μ := primeModelMeasure nu S eta hnu heta with hμ
  set Wc := correctionPolynomial f S σ y Z with hWc
  set Pc : ℕ → ℕ →₀ ℂ := fun s => blockPolynomial f S σ y
    (blockLowerEndpoint D J i s) (blockEndpoint D J i s) with hPc
  set Wf : (ℕ → ℂ) → ℂ := fun ξ => finitePolynomialEval Wc (multiplicativeState ξ) with hWf
  set Pf : ℕ → (ℕ → ℂ) → ℂ := fun s ξ => finitePolynomialEval (Pc s) (multiplicativeState ξ)
    with hPf
  set G : (ℕ → ℂ) → ℂ := fun ξ => ((Real.exp (2 * ‖Wf ξ‖) : ℝ) : ℂ) with hG
  set T : (ℕ → ℂ) → ℂ := fun ξ => ((blockRelative R k (fun s => (Pf s ξ).re) : ℝ) : ℂ) with hT
  set Tm : (ℕ → ℂ) → ℂ := fun ξ => ((blockRelative R k (fun s => -(Pf s ξ).re) : ℝ) : ℂ)
    with hTm
  -- bounds on the model support
  set BW : ℝ := ∑ n ∈ Wc.support, ‖Wc n‖ with hBW
  set BP : ℕ → ℝ := fun s => ∑ n ∈ (Pc s).support, ‖Pc s n‖ with hBP
  have hdec : ∀ ω : ℕ → Fin 3, ∀ p, ‖decodePrimeState ω p‖ ≤ 1 := norm_decodePrimeState_le_one
  have hWb : ∀ ω, ‖Wf (decodePrimeState ω)‖ ≤ BW := fun ω => norm_finitePolynomialEval_le _ _
      (hdec ω)
  have hPb : ∀ s ω, ‖Pf s (decodePrimeState ω)‖ ≤ BP s := fun s ω =>
      norm_finitePolynomialEval_le _ _ (hdec ω)
  -- measurability
  have hWm : Measurable fun ω => Wf (decodePrimeState ω) :=
      measurable_finitePolynomialEval_decodePrimeState Wc
  have hPm : ∀ s, Measurable fun ω => Pf s (decodePrimeState ω) := fun s =>
      measurable_finitePolynomialEval_decodePrimeState _
  have hGm : Measurable fun ω => G (decodePrimeState ω) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hWm.norm.const_mul 2))
  have hTm_m : Measurable fun ω => Tm (decodePrimeState ω) :=
    Complex.measurable_ofReal.comp (measurable_blockRelative R k fun s =>
      (Complex.measurable_re.comp (hPm s)).neg)
  have hT_m : Measurable fun ω => T (decodePrimeState ω) :=
    Complex.measurable_ofReal.comp (measurable_blockRelative R k fun s =>
      Complex.measurable_re.comp (hPm s))
  have hGb : ∀ ω, ‖G (decodePrimeState ω)‖ ≤ Real.exp (2 * BW) := by
    intro ω
    simp only [hG, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (by linarith [hWb ω])
  have hTmb : ∀ ω, ‖Tm (decodePrimeState ω)‖ ≤ ∏ s ∈ Finset.range R, Real.exp (2 * BP s) := by
    intro ω
    simp only [hTm, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans (abs_blockRelative_le R k _) (Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun s _ => Real.exp_le_exp.mpr ?_)
    rw [abs_neg]
    linarith [Complex.abs_re_le_norm (Pf s (decodePrimeState ω)), hPb s ω]
  have hGmem : MeasureTheory.MemLp (fun ω => G (decodePrimeState ω)) (ENNReal.ofReal 8) μ :=
    MeasureTheory.MemLp.of_bound hGm.aestronglyMeasurable _ (.of_forall hGb)
  have hTmmem : MeasureTheory.MemLp (fun ω => Tm (decodePrimeState ω)) (ENNReal.ofReal 8) μ :=
    MeasureTheory.MemLp.of_bound hTm_m.aestronglyMeasurable _ (.of_forall hTmb)
  have hBmem : MeasureTheory.MemLp (fun ω => (K₀ : ℂ) *
      (G (decodePrimeState ω) * Tm (decodePrimeState ω)))
      (ENNReal.ofReal 4) μ := by
    refine MeasureTheory.MemLp.of_bound ((hGm.mul hTm_m).const_mul _).aestronglyMeasurable
      (‖(K₀ : ℂ)‖ * (Real.exp (2 * BW) * ∏ s ∈ Finset.range R, Real.exp (2 * BP s)))
      (.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul]
    gcongr
    · exact hGb ω
    · exact hTmb ω
  -- pointwise domination
  have hpt : ∀ ω, ‖companionOverPrefixAt f S eta D J j i (decodePrimeState ω)‖ ≤
      ‖(K₀ : ℂ) * (G (decodePrimeState ω) * Tm (decodePrimeState ω))‖ := by
    intro ω
    set ξ := decodePrimeState ω with hξdef
    have hξ : ∀ p, ξ p = -1 ∨ ξ p = 0 ∨ ξ p = 1 := fun p => decodePrimeState_mem ω p
    have hxi : ∀ p, ξ p ∈ ({-1, 0, 1} : Set ℂ) := fun p => decodePrimeState_mem ω p
    have hξim : ∀ p, (ξ p).im = 0 := by
      intro p; rcases hξ p with h | h | h <;> simp [h]
    have hid := companion_eval_identity hRP f S (subset_refl _) hSp eta hetaS hband hy5 hyZ hR ξ hξ
    have hunf : companionOverPrefixAt f S eta D J j i ξ =
        finitePolynomialEval (companionPolynomial f S eta D J j i) (multiplicativeState ξ) /
          prefixEuler f S eta ξ (finalEndpoint D J j i) (modelSigma D j : ℂ) := rfl
    rw [hunf, hid, finitePolynomialEval_constantAtUnit]
    set N := finitePolynomialEval (smallNumerator f S σ y (smallPrimeDegree D J i))
      (multiplicativeState ξ) with hN
    set Qy := smallReciprocalProduct f S ξ (σ : ℂ) y with hQy
    set W := finitePolynomialEval Wc (multiplicativeState ξ) with hW
    set e1 := localLogRemainder f S ξ σ y Z with he1
    have hPreal : ∀ s, (((Pf s ξ).re : ℝ) : ℂ) = Pf s ξ := fun s =>
      Complex.ext (by simp) (by
        rw [Complex.ofReal_im]
        exact (finitePolynomialEval_im _ (blockPolynomial_im_eq_zero _ _ _ _ _ _) _
          (multiplicativeState_im ξ hξim)).symm)
    have hTmeq : ∏ s ∈ Finset.range R, (Complex.exp (-Pf s ξ) *
        ∑ a ∈ Finset.range (k s + 1), ((Nat.factorial a : ℂ))⁻¹ * Pf s ξ ^ a) = Tm ξ := by
      simp only [hTm, blockRelative, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp, taylorSum, Complex.ofReal_sum]
      congr 1
      · rw [Complex.ofReal_neg, hPreal]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [neg_neg]
        push_cast
        rw [hPreal]
        ring
    simp only [hPf, hPc] at hTmeq
    rw [hTmeq]
    -- the individual factors
    have hNQ : ‖N * Qy‖ ≤ 2 := by
      have h := smallNumerator_mul_smallReciprocalProduct_sub_one_le hRP f S ξ hxi
        (smallPrimeDegree D J i) hy5 hσ1 hny
      have hlog : 1 / 5 ≤ Real.log (5 / 4) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
        norm_num at this ⊢; linarith
      have hexp : Real.exp (-(Real.log (5 / 4) - 3 / 16) * (smallPrimeDegree D J i : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ (smallPrimeDegree D J i : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h1 : ‖N * Qy‖ ≤ ‖N * Qy - 1‖ + 1 := by
        have := norm_add_le (N * Qy - 1) 1
        rw [sub_add_cancel, norm_one] at this
        exact this
      linarith
    have hE2 : ‖1 - W + W ^ 2 / 2‖ ≤ Real.exp ‖W‖ := by
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (norm_nonneg W))
      calc ‖1 - W + W ^ 2 / 2‖ ≤ ‖1 - W‖ + ‖W ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ (1 + ‖W‖) + ‖W‖ ^ 2 / 2 := by
            gcongr
            · exact le_trans (norm_sub_le _ _) (by rw [norm_one])
            · rw [norm_div, norm_pow]; simp
    have he1b : ‖e1‖ ≤ Ce / 5 := by
      refine le_trans (hCe f S ξ hxi σ y Z hy5 hyZ hσ1) ?_
      exact div_le_div_of_nonneg_left hCe0 (by norm_num) hy5
    have hexpb : ‖Complex.exp (W + e1)‖ ≤ Real.exp ‖W‖ * Real.exp (Ce / 5) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := Complex.re_le_norm (W + e1)
      linarith [norm_add_le W e1]
    have hGξ : ‖G ξ‖ = Real.exp (2 * ‖W‖) := by
      simp only [hG, hWf, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      rfl
    have hK0' : 0 ≤ K₀ := by positivity
    have hRHS : ‖(K₀ : ℂ) * (G ξ * Tm ξ)‖ = K₀ * (Real.exp (2 * ‖W‖) * ‖Tm ξ‖) := by
      rw [norm_mul, norm_mul, hGξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0']
    have hLHS : ‖2 * (N * Qy) * (1 - W + W ^ 2 / 2) * Complex.exp (W + e1) * Tm ξ‖ =
        2 * ‖N * Qy‖ * ‖1 - W + W ^ 2 / 2‖ * ‖Complex.exp (W + e1)‖ * ‖Tm ξ‖ := by
      simp only [norm_mul]
      norm_num
    rw [hRHS, hLHS]
    have hT0 : 0 ≤ ‖Tm ξ‖ := norm_nonneg _
    calc 2 * ‖N * Qy‖ * ‖1 - W + W ^ 2 / 2‖ * ‖Complex.exp (W + e1)‖ * ‖Tm ξ‖
        ≤ 2 * 2 * Real.exp ‖W‖ * (Real.exp ‖W‖ * Real.exp (Ce / 5)) * ‖Tm ξ‖ := by
          gcongr
      _ = K₀ * (Real.exp (2 * ‖W‖) * ‖Tm ξ‖) := by
          rw [hK₀, show 2 * ‖W‖ = ‖W‖ + ‖W‖ by ring, Real.exp_add]
          ring
  -- the parity step
  have hpar : modelNorm nu S eta hnu heta 8 Tm = modelNorm nu S eta hnu heta 8 T := by
    rw [modelNorm_def, modelNorm_def]
    congr 1
    have hsw : ∀ ω, Tm (decodePrimeState ω) =
        T (decodePrimeState (fun q => paritySwap S q (ω q))) := by
      intro ω
      simp only [hTm, hT, hPf, hPc]
      congr 2
      funext s
      rw [blockPolynomial_eval_paritySwap, Complex.neg_re]
    have hFm : Measurable fun ω => ‖T (decodePrimeState ω)‖ ^ (8 : ℝ) :=
      hT_m.norm.pow_const _
    have hmap := map_paritySwap nu S eta hnu heta
    have hint := MeasureTheory.integral_map (μ := μ) (measurable_paritySwap S).aemeasurable
      (f := fun ω => ‖T (decodePrimeState ω)‖ ^ (8 : ℝ))
      (by rw [hμ, hmap]; exact hFm.aestronglyMeasurable)
    rw [hμ, hmap] at hint
    simp_rw [hsw]
    exact hint.symm
  -- the correction moment
  have hGnorm : modelNorm nu S eta hnu heta 8 G ≤ CW ^ (1 / 8 : ℝ) := by
    have hm := hCW f S eta nu hnu heta hnu_law σ y Z hy5 hyZ hσ1
    rw [modelNorm_def] at hm
    have hfun : (fun ω : ℕ → Fin 3 => ‖(((Real.exp (16 * ‖finitePolynomialEval Wc
        (multiplicativeState (decodePrimeState ω))‖) * ‖finitePolynomialEval Wc
        (multiplicativeState (decodePrimeState ω))‖ ^ (0 : ℝ) : ℝ)) : ℂ)‖ ^ (1 : ℝ)) =
        fun ω => ‖G (decodePrimeState ω)‖ ^ (8 : ℝ) := by
      funext ω
      simp only [hG, hWf, Complex.norm_real, Real.norm_eq_abs, Real.rpow_zero, mul_one,
        Real.rpow_one, Real.abs_exp]
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hfun] at hm
    simp only [neg_zero, Real.rpow_zero, mul_one, div_one, Real.rpow_one] at hm
    rw [modelNorm_def]
    exact Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _)
        _) hm
      (by norm_num)
  have hTnorm : modelNorm nu S eta hnu heta 8 T ≤ CB := hDB D hDB' j i hband nu hnu_law hnu
  -- assemble
  have hK₀ : 0 ≤ K₀ := by positivity
  calc modelNorm nu S eta hnu heta 4 (companionOverPrefixAt f S eta D J j i)
      ≤ modelNorm nu S eta hnu heta 4 (fun ξ => (K₀ : ℂ) * (G ξ * Tm ξ)) :=
        modelNorm_mono_of_memLp (by norm_num) hBmem (.of_forall hpt)
    _ = K₀ * modelNorm nu S eta hnu heta 4 (G * Tm) := by
        rw [modelNorm_const_mul (by norm_num), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hK₀]
        rfl
    _ ≤ K₀ * (modelNorm nu S eta hnu heta 8 G * modelNorm nu S eta hnu heta 8 Tm) :=
        mul_le_mul_of_nonneg_left (modelNorm_mul_le (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hGmem hTmmem) hK₀
    _ ≤ K₀ * (CW ^ (1 / 8 : ℝ) * CB) := by
        rw [hpar]
        gcongr
        · exact modelNorm_nonneg _ _
        · exact le_trans (modelNorm_nonneg _ _) hGnorm

/-! ### The reciprocal half-tail moment -/

private lemma tail_poly_bound (l x : ℝ) (hl : |l| ≤ 2) (hx : x ^ 2 ≤ 1) :
    ((1 - l * x + x ^ 2) ^ 8 + (1 + l * x + x ^ 2) ^ 8) / 2 ≤
      1 + 120 * x ^ 2 + 32647 * x ^ 4 := by
  set u := x ^ 2 with hu
  set B := (l * x) ^ 2 with hB
  have hu0 : 0 ≤ u := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hBu : B ≤ 4 * u := by
    rw [hB, hu, mul_pow]
    have : l ^ 2 ≤ 4 := by nlinarith [abs_nonneg l, sq_abs l]
    nlinarith [sq_nonneg x]
  have key : ((1 - l * x + x ^ 2) ^ 8 + (1 + l * x + x ^ 2) ^ 8) / 2 =
      (1 + u) ^ 8 + 28 * (1 + u) ^ 6 * B + 70 * (1 + u) ^ 4 * B ^ 2 +
        28 * (1 + u) ^ 2 * B ^ 3 + B ^ 4 := by
    rw [hu, hB]; ring
  rw [key]
  have h1 : (1 + u) ^ 8 + 28 * (1 + u) ^ 6 * B + 70 * (1 + u) ^ 4 * B ^ 2 +
        28 * (1 + u) ^ 2 * B ^ 3 + B ^ 4 ≤
      (1 + u) ^ 8 + 28 * (1 + u) ^ 6 * (4 * u) + 70 * (1 + u) ^ 4 * (4 * u) ^ 2 +
        28 * (1 + u) ^ 2 * (4 * u) ^ 3 + (4 * u) ^ 4 := by
    gcongr
  refine le_trans h1 ?_
  have hu1 : u ≤ 1 := hx
  have hx4 : x ^ 4 = u ^ 2 := by rw [hu]; ring
  rw [hx4]
  have hexp : (1 + u) ^ 8 + 28 * (1 + u) ^ 6 * (4 * u) + 70 * (1 + u) ^ 4 * (4 * u) ^ 2 +
        28 * (1 + u) ^ 2 * (4 * u) ^ 3 + (4 * u) ^ 4 =
      1 + 120 * u + u ^ 2 * (1820 + 8008 * u + 12870 * u ^ 2 + 8008 * u ^ 3 + 1820 * u ^ 4 +
        120 * u ^ 5 + u ^ 6) := by ring
  rw [hexp]
  have hh : 1820 + 8008 * u + 12870 * u ^ 2 + 8008 * u ^ 3 + 1820 * u ^ 4 + 120 * u ^ 5 + u ^ 6 ≤
      32647 := by
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
    have : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    have : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
    have : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1
    have : u ^ 6 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  nlinarith

section LocalMoments

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

private lemma coord_measurable (F : ℂ → ℂ) (q : ℕ) :
    Measurable (fun ω : ℕ → Fin 3 => F (decodePrimeState ω q)) :=
  (measurable_of_finite (fun i : Fin 3 => F (((i : ℕ) : ℂ) - 1))).comp (measurable_pi_apply q)

private lemma integral_prod_coord (F : ℕ → ℂ → ℂ) (r : ℝ) (s : Finset ℕ) :
    ∫ ω, ‖∏ p ∈ s, F p (decodePrimeState ω p)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta) =
      ∏ p ∈ s, ∫ ω, ‖F p (decodePrimeState ω p)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, ← ih]
    have h := modelNorm_integral_mul_eq_of_dependsOn (nu := nu) (S := S) (eta := eta) (hnu := hnu)
      (heta := heta) ({q} : Set ℕ) (A := fun ξ => F q (ξ q)) (B := fun ξ => ∏ p ∈ s, F p (ξ p))
      (coord_measurable (F q) q)
      (Finset.measurable_prod s (fun p _ => coord_measurable (F p) p))
      (fun ξ ξ' h => by simp [h q rfl])
      (fun ξ ξ' h => Finset.prod_congr rfl fun p hp => by
        rw [h p (by simp only [Set.mem_singleton_iff]; rintro rfl; exact hq hp)]) r
    simpa [Finset.prod_insert hq] using h

private lemma integral_coord_eq (q : ℕ) (hq : q.Prime) (hqS : q ∉ S) (φ : Fin 3 → ℝ) :
    ∫ ω, φ (ω q) ∂(primeModelMeasure nu S eta hnu heta) =
      (1 - nu q) / 2 * φ 0 + nu q * φ 1 + (1 - nu q) / 2 * φ 2 := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  unfold primeModelMeasure
  rw [← integral_map (measurable_pi_apply q).aemeasurable
    (measurable_of_finite φ).aestronglyMeasurable, Measure.infinitePi_map_eval]
  rw [integral_fintype (Integrable.of_finite)]
  simp only [primeModelCoordinate, hqS, hq, ite_false, ite_true, Fin.sum_univ_three, smul_eq_mul]
  obtain ⟨h0, h1⟩ := hnu q hq hqS
  simp only [primeStateMeasure, primeStateLaw, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, measureReal_def, add_apply,
    smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply', Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_ne_zero, not_false_eq_true,
    Set.indicator_of_notMem, mul_zero, add_zero, Fin.reduceEq, zero_ne_one, zero_add]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]

private lemma not_dvd_level_of_good {f : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes f) : ¬ p ∣ level f := by
  intro hd
  apply hpS
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  refine ⟨hp, dvd_mul_of_dvd_right hd 2, ?_⟩
  have := f.one_le_q
  unfold level
  omega

/-- The pointwise identity `|exp(-(1/2) log_E L_p)|^16 = |Q_{f,p}(z p^{-σ})|^8`. -/
private lemma norm_exp_half_log_rpow (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z : ℂ} (hz : z ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    ‖Complex.exp (-((1 / 2 : ℂ) * localEulerLogSeries f p z (σ : ℂ)))‖ ^ (16 : ℝ) =
      ‖(reciprocalLocalPolynomial f p).eval (z * (p : ℂ) ^ (-(σ : ℂ)))‖ ^ 8 := by
  have hE := exp_localEulerLogSeries_state hRP f hp hz hσ
  set L := localEulerLogSeries f p z (σ : ℂ)
  have hQ : ‖(reciprocalLocalPolynomial f p).eval (z * (p : ℂ) ^ (-(σ : ℂ)))‖ =
      (Real.exp L.re)⁻¹ := by
    have := congrArg norm hE
    rw [Complex.norm_exp, norm_inv] at this
    rw [this, inv_inv]
  rw [hQ, Complex.norm_exp, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← Real.exp_nat_mul, inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re]
  norm_num
  ring

/-- The local sixteenth moment of the reciprocal half factor. -/
private lemma local_moment_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {q : ℕ}
    (hq : q.Prime) (hqS : q ∉ badPrimes f) {σ : ℝ} (hσ : 0 < σ)
    {nu : ℕ → ℝ} {eta : ℕ → ℂ}
    {hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1}
    {heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)} :
    ∫ ω, ‖Complex.exp (-((1 / 2 : ℂ) * localEulerLogSeries f q (decodePrimeState ω q) (σ : ℂ)))‖
        ^ (16 : ℝ) ∂(primeModelMeasure nu (badPrimes f) eta hnu heta) ≤
      1 + 120 * ((q : ℝ) ^ (-σ)) ^ 2 + 32647 * ((q : ℝ) ^ (-σ)) ^ 4 := by
  set φ : Fin 3 → ℝ := fun i =>
    ‖(reciprocalLocalPolynomial f q).eval ((((i : ℕ) : ℂ) - 1) * (q : ℂ) ^ (-(σ : ℂ)))‖ ^ 8
  have hpt : (fun ω : ℕ → Fin 3 =>
      ‖Complex.exp (-((1 / 2 : ℂ) * localEulerLogSeries f q (decodePrimeState ω q) (σ : ℂ)))‖
        ^ (16 : ℝ)) = fun ω => φ (ω q) := by
    funext ω
    rw [norm_exp_half_log_rpow hRP f hq (decodePrimeState_mem ω q) hσ]
    rfl
  rw [hpt, integral_coord_eq q hq hqS φ]
  set x : ℝ := (q : ℝ) ^ (-σ) with hx
  set l : ℝ := normalizedHeckeCoeff f q with hl
  have hcp : (q : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [hx, Complex.ofReal_cpow (Nat.cast_nonneg q)]
    push_cast; rfl
  have hnd := not_dvd_level_of_good hq hqS
  have hQ : ∀ y : ℝ, (reciprocalLocalPolynomial f q).eval (y : ℂ) =
      ((1 - l * y + y ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [reciprocalLocalPolynomial_eval_expand, ite_eq_right hnd]
    push_cast; ring
  have hφ0 : φ 0 = (1 + l * x + x ^ 2) ^ 8 := by
    simp only [φ, hcp]
    have : ((((0 : Fin 3) : ℕ) : ℂ) - 1) * (x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; simp
    rw [this, hQ, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs ⟨4, rfl⟩]
    ring
  have hφ1 : φ 1 = 1 := by
    simp only [φ, hcp]
    have : ((((1 : Fin 3) : ℕ) : ℂ) - 1) * (x : ℂ) = ((0 : ℝ) : ℂ) := by push_cast; simp
    rw [this, hQ]
    simp
  have hφ2 : φ 2 = (1 - l * x + x ^ 2) ^ 8 := by
    simp only [φ, hcp]
    have : ((((2 : Fin 3) : ℕ) : ℂ) - 1) * (x : ℂ) = ((x : ℝ) : ℂ) := by
      norm_num
    rw [this, hQ, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs ⟨4, rfl⟩]
  rw [hφ0, hφ1, hφ2]
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq.one_lt.le)
    (by linarith)
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hpoly := tail_poly_bound l x (abs_normalizedHeckeCoeff_prime_le_two hRP f hq) hx2
  obtain ⟨h0, h1⟩ := hnu q hq hqS
  have hnn : 0 ≤ 120 * x ^ 2 + 32647 * x ^ 4 := by positivity
  nlinarith

end LocalMoments

/-- **Reciprocal half-tail sixteenth norm.** Fix a newform `f` and an admissible class
`(s₀, a)`. There is a constant `C` such that for all `D > 1` and `J, j, i` with
`Z_i = D^{θ_i} ≥ 3` and `δ = j / log D > 0`, every finite set `H` of good primes (primes outside
`S_f`), and either zero-mass law, the reciprocal half power of the tail Euler product
`‖(L°_{H,>Z_i}(σ))_E^{-1/2}‖_{16,ν} ≤ C (W_i^*)^8`. -/
theorem companion_tail_sixteenth_norm (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) :
    ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∀ J j i : ℕ,
      3 ≤ finalEndpoint D J j i → 0 < modelShift D j →
      ∀ H : Finset ℕ, (∀ p ∈ H, Nat.Prime p ∧ p ∉ badPrimes f) →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
        (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s₀ a) hnu heta 16
          (fun xi => (eulerHalfPower f (H.filter (fun p => finalEndpoint D J j i < (p : ℝ)))
            xi (modelSigma D j : ℂ))⁻¹) ≤ C * (tailLoss D J j i) ^ 8 := by
  classical
  obtain ⟨CT, hCT⟩ := exists_tsum_prime_rpow_le
  set Z2 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ2
  have hZ2s : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨Real.exp (15 / 2 * CT + 32647 / 16 * Z2), ?_⟩
  intro D hD J j i hZ hδ H hH nu _ hnu heta
  set θ := endpointExponent D J j i with hθ
  set σ := modelSigma D j with hσ
  set H' := H.filter (fun p : ℕ => finalEndpoint D J j i < (p : ℝ)) with hH'
  have hL : 0 < logScale D := by unfold logScale; exact Real.log_pos hD
  have hZθ : finalEndpoint D J j i = D ^ θ := rfl
  have hθ0 : 0 < θ := by
    by_contra hneg
    push Not at hneg
    have : D ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD.le hneg
    rw [hZθ] at hZ; linarith
  have hj1 : (1 : ℝ) ≤ j := by
    have hj0 : j ≠ 0 := by
      rintro rfl; simp [modelShift] at hδ
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have hσ0 : 1 / 2 ≤ σ := by
    rw [hσ]; unfold modelSigma modelShift
    have : 0 ≤ (j : ℝ) / logScale D := div_nonneg (by linarith) hL.le
    linarith
  have hσpos : 0 < σ := by linarith
  set aa : ℝ := 2 * (j : ℝ) with ha
  have ha1 : 1 ≤ aa := by linarith
  obtain ⟨hsum, htail⟩ := hCT D aa θ hD ha1 hθ0 (by rw [← hZθ]; exact hZ)
  have hH'p : ∀ p ∈ H', p.Prime ∧ p ∉ badPrimes f ∧ D ^ θ < (p : ℝ) := by
    intro p hp
    rw [hH', Finset.mem_filter] at hp
    exact ⟨(hH p hp.1).1, (hH p hp.1).2, by rw [← hZθ]; exact hp.2⟩
  -- the integrand is a product of coordinate functions
  set F : ℕ → ℂ → ℂ := fun p z => Complex.exp (-((1 / 2 : ℂ) * localEulerLogSeries f p z (σ : ℂ)))
  have hfun : (fun xi => (eulerHalfPower f H' xi (σ : ℂ))⁻¹) =
      fun xi => ∏ p ∈ H', F p (xi p) := by
    funext xi
    unfold eulerHalfPower goodEulerLog
    rw [← Complex.exp_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  rw [hfun, modelNorm_def, integral_prod_coord F 16 H']
  set u : ℕ → ℝ := fun p => ((p : ℝ) ^ (-σ)) ^ 2 with hu
  have hloc : ∀ p ∈ H', ∫ ω, ‖F p (decodePrimeState ω p)‖ ^ (16 : ℝ)
      ∂(primeModelMeasure nu (badPrimes f) (fixedClassState f s₀ a) hnu heta) ≤
        Real.exp (120 * u p + 32647 * u p ^ 2) := by
    intro p hp
    obtain ⟨hpp, hpS, _⟩ := hH'p p hp
    refine le_trans (local_moment_le hRP f hpp hpS hσpos) ?_
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    simp only [hu]; ring
  have hprod : ∏ p ∈ H', ∫ ω, ‖F p (decodePrimeState ω p)‖ ^ (16 : ℝ)
      ∂(primeModelMeasure nu (badPrimes f) (fixedClassState f s₀ a) hnu heta) ≤
        Real.exp (∑ p ∈ H', (120 * u p + 32647 * u p ^ 2)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    · exact hloc
  -- the two prime sums
  have hu_eq : ∀ p ∈ H', u p = ((p : ℝ)) ^ (-1 - aa / logScale D) := by
    intro p _
    simp only [hu]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    rw [hσ, ha]; unfold modelSigma modelShift; push_cast; ring
  have hsum1 : ∑ p ∈ H', u p ≤ Real.log (1 + (aa * θ)⁻¹) + CT := by
    refine le_trans (le_of_eq ?_) (le_trans (hsum.sum_le_tsum (H'.subtype _)
      (fun _ _ => by positivity)) htail)
    rw [Finset.sum_subtype_of_mem (fun p : ℕ => (p : ℝ) ^ (-1 - aa / logScale D))
      (fun p hp => ⟨(hH'p p hp).1, (hH'p p hp).2.2⟩)]
    exact Finset.sum_congr rfl hu_eq
  have hsum2 : ∑ p ∈ H', u p ^ 2 ≤ Z2 := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
        (hZ2s.sum_le_tsum H' (fun _ _ => by positivity))
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hH'p p hp).1.one_lt.le
    have hx : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := by positivity
    have h4 : ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = 1 / (p : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    simp only [hu]
    rw [← pow_mul, ← h4]
    exact pow_le_pow_left₀ hx0 hx 4
  set y : ℝ := (aa * θ)⁻¹ with hy
  have hjθ : 0 < (j : ℝ) * θ := mul_pos (by linarith) hθ0
  have hy0 : 0 ≤ y := by positivity
  have hyT : 1 + y ≤ tailLoss D J j i := by
    unfold tailLoss
    have : y ≤ ((j : ℝ) * θ)⁻¹ := by
      rw [hy]
      exact inv_anti₀ hjθ (by rw [ha]; nlinarith)
    linarith
  have hT1 : 1 ≤ tailLoss D J j i := by linarith
  set T : ℝ := ∑ p ∈ H', (120 * u p + 32647 * u p ^ 2) with hT
  have hTle : T / 16 ≤ 15 / 2 * Real.log (1 + y) + (15 / 2 * CT + 32647 / 16 * Z2) := by
    have : T = 120 * ∑ p ∈ H', u p + 32647 * ∑ p ∈ H', u p ^ 2 := by
      rw [hT, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [this]
    linarith
  have hprod0 : 0 ≤ ∏ p ∈ H', ∫ ω, ‖F p (decodePrimeState ω p)‖ ^ (16 : ℝ)
      ∂(primeModelMeasure nu (badPrimes f) (fixedClassState f s₀ a) hnu heta) :=
    Finset.prod_nonneg fun p _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpowT : (1 + y) ^ (15 / 2 : ℝ) ≤ tailLoss D J j i ^ 8 := by
    calc (1 + y) ^ (15 / 2 : ℝ) ≤ tailLoss D J j i ^ (15 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hyT (by norm_num)
      _ ≤ tailLoss D J j i ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = tailLoss D J j i ^ 8 := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (∏ p ∈ H', ∫ ω, ‖F p (decodePrimeState ω p)‖ ^ (16 : ℝ)
      ∂(primeModelMeasure nu (badPrimes f) (fixedClassState f s₀ a) hnu heta)) ^ (1 / 16 : ℝ)
      ≤ (Real.exp T) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hprod0 hprod (by norm_num)
    _ = Real.exp (T / 16) := by rw [← Real.exp_mul]; ring_nf
    _ ≤ Real.exp (15 / 2 * Real.log (1 + y) + (15 / 2 * CT + 32647 / 16 * Z2)) :=
        Real.exp_le_exp.mpr hTle
    _ = (1 + y) ^ (15 / 2 : ℝ) * Real.exp (15 / 2 * CT + 32647 / 16 * Z2) := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by linarith)]
        ring_nf
    _ ≤ tailLoss D J j i ^ 8 * Real.exp (15 / 2 * CT + 32647 / 16 * Z2) :=
        mul_le_mul_of_nonneg_right hpowT (Real.exp_pos _).le
    _ = Real.exp (15 / 2 * CT + 32647 / 16 * Z2) * tailLoss D J j i ^ 8 := by ring

/-- **Support of the product polynomial.** Fix a newform `f`, an admissible class `(s₀, a)` and
the integer `J`. There is a `D₀` such that for every `D ≥ D₀` and all `j, i` with
`Band(D, J, j, i)`, the literal convolution `M_full * V_i` is supported in
`{1 ≤ n ≤ D^{9/1024}}`. -/
theorem product_polynomial_support (f : HolomorphicNewform) (s₀ a : ℤ) (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ n ∈ (dirichletConvolution (fullSquare f (badPrimes f) (fixedClassState f s₀ a) D j)
          (companionPolynomial f (badPrimes f) (fixedClassState f s₀ a) D J j i)).support,
        1 ≤ n ∧ (n : ℝ) ≤ D ^ (9 / 1024 : ℝ) := by
  let eta : ℕ → ℂ := fixedClassState f s₀ a
  rcases companionPolynomial_support_subset f eta J with ⟨D₀c, hD₀c⟩
  refine ⟨max D₀c 1, ?_⟩
  intro D hD j i hband n hn
  have hD0 : D₀c ≤ D := le_trans (le_max_left _ _) hD
  have hD1 : 1 ≤ D := le_of_lt (ModelBandData.one_lt hband)
  have hD0' : 0 < D := lt_of_lt_of_le (by norm_num) hD1
  rcases dirichletConvolution_mem_support hn with ⟨u, hu, v, hv, _, _, hmul⟩
  have hfull := fullSquare_support_subset f (badPrimes f) eta D j (ModelBandData.one_lt hband) u hu
  have hcomp := hD₀c D hD0 j i hband v hv
  constructor
  · have hnm : 1 ≤ u * v := by simpa using (Nat.mul_le_mul hfull.1 hcomp.1)
    rw [← hmul]
    exact hnm
  · rw [← hmul, Nat.cast_mul]
    have hpb : (u : ℝ) * (v : ℝ) ≤ D ^ (1 / 128 : ℝ) * D ^ (bandLower D J i / 64) := by
      gcongr
      · exact hfull.2
      · exact hcomp.2
    have hprod : D ^ (1 / 128 : ℝ) * D ^ (bandLower D J i / 64) = D ^
        (1 / 128 + bandLower D J i / 64) := by
      rw [Real.rpow_add hD0']
    rw [hprod] at hpb
    have hbl : bandLower D J i ≤ 1 / 16 :=
      le_of_lt (lt_of_lt_of_le (band_upper_control D J j i hband) (bandUpper_le i))
    have hx : 1 / 128 + bandLower D J i / 64 ≤ 9 / 1024 := by nlinarith
    have hxpow : D ^ (1 / 128 + bandLower D J i / 64) ≤ D ^ (9 / 1024 : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le hD1 hx
    exact le_trans hpb hxpow

/-- **Product polynomial coefficients.** Fix a newform `f`, an admissible class `(s₀, a)` and
the integer `J`. There are constants `C` and `D₀` such that for every `D ≥ D₀` and all `j, i`
with `Band(D, J, j, i)` the literal coefficient `c_i(n)` of `M_full * V_i` satisfies
`|c_i(n)| ≤ C d_6(n) n^{-σ}` with `σ = 1/2 + j/L`. -/
theorem exists_norm_dirichletConvolution_fullSquare_companionPolynomial_le
    (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) (J : ℕ) :
    ∃ C D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i → ∀ n : ℕ,
      ‖dirichletConvolution (fullSquare f (badPrimes f) (fixedClassState f s₀ a) D j)
          (companionPolynomial f (badPrimes f) (fixedClassState f s₀ a) D J j i) n‖ ≤
        C * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-modelSigma D j) := by
  classical
  set eta : ℕ → ℂ := fixedClassState f s₀ a with heta_def
  have hS : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ) :=
    fun p hp => fixedClassState_mem_neg_one_zero_one f s₀ a hp
  obtain ⟨C₁, hC₁⟩ := exists_norm_fullSquare_le hRP f (badPrimes f) eta hS
  obtain ⟨C₂, hC₂pos, hC₂⟩ := companionPolynomial_coeff_le hRP f eta heta
  obtain ⟨D₀, hD₀⟩ := hC₂ J
  refine ⟨max C₁ 0 * C₂, D₀, ?_⟩
  intro D hD j i hband n
  set σ := modelSigma D j with hσ_def
  have hD1 : 1 < D := ModelBandData.one_lt hband
  have hL : 0 < logScale D := by unfold logScale; exact Real.log_pos hD1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hσ1 : 1 / 2 ≤ σ := by
    rw [hσ_def]; unfold modelSigma modelShift
    have : 0 ≤ (j : ℝ) / logScale D := div_nonneg hj0 hL.le
    linarith
  have hσ2 : σ ≤ 1 := by
    rw [hσ_def]; unfold modelSigma modelShift
    have hjL : (j : ℝ) ≤ logScale D / 64 := hband.2.2.2.1
    have : (j : ℝ) / logScale D ≤ 1 / 64 := by
      rw [div_le_iff₀ hL]; linarith
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dirichletConvolution_zero]
    simp [divisorFunction]
  have hA : ∀ u : ℕ, ‖fullSquare f (badPrimes f) eta D j u‖ ≤
      max C₁ 0 * (divisorFunction 2 u : ℝ) * (u : ℝ) ^ (-σ) := by
    intro u
    refine le_trans (hC₁ D j hσ1 hσ2 u) ?_
    gcongr
    exact le_max_left _ _
  have hB : ∀ u : ℕ, ‖companionPolynomial f (badPrimes f) eta D J j i u‖ ≤
      C₂ * (divisorFunction 4 u : ℝ) * (u : ℝ) ^ (-σ) :=
    fun u => hD₀ D hD j i hband u
  have hset : (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hn.ne'⟩
    · rintro ⟨h, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩
  have hconv : dirichletConvolution (fullSquare f (badPrimes f) eta D j)
      (companionPolynomial f (badPrimes f) eta D J j i) n =
      ∑ u ∈ n.divisors, fullSquare f (badPrimes f) eta D j u *
        companionPolynomial f (badPrimes f) eta D J j i (n / u) := by
    unfold dirichletConvolution
    rw [Finsupp.onFinset_apply, hset]
  rw [hconv]
  calc ‖∑ u ∈ n.divisors, fullSquare f (badPrimes f) eta D j u *
        companionPolynomial f (badPrimes f) eta D J j i (n / u)‖
      ≤ ∑ u ∈ n.divisors, ‖fullSquare f (badPrimes f) eta D j u‖ *
        ‖companionPolynomial f (badPrimes f) eta D J j i (n / u)‖ := by
        refine le_trans (norm_sum_le _ _) ?_
        exact Finset.sum_le_sum fun u _ => (norm_mul_le _ _)
    _ ≤ ∑ u ∈ n.divisors, (max C₁ 0 * (divisorFunction 2 u : ℝ) * (u : ℝ) ^ (-σ)) *
        (C₂ * (divisorFunction 4 (n / u) : ℝ) * ((n / u : ℕ) : ℝ) ^ (-σ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul (hA u) (hB _) (norm_nonneg _)
          (by have := le_max_right C₁ 0; positivity)
    _ = max C₁ 0 * C₂ * ∑ x ∈ n.divisorsAntidiagonal,
        ((divisorFunction 2 x.1 : ℝ) * (x.1 : ℝ) ^ (-σ)) *
          ((divisorFunction 4 x.2 : ℝ) * (x.2 : ℝ) ^ (-σ)) := by
        rw [Nat.sum_divisorsAntidiagonal
          (fun a b => ((divisorFunction 2 a : ℝ) * (a : ℝ) ^ (-σ)) *
            ((divisorFunction 4 b : ℝ) * (b : ℝ) ^ (-σ))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
    _ = max C₁ 0 * C₂ * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-σ) := by
        rw [divisorFunction_convolution_rpow 2 4 n (-σ)]
        ring

/-- **Weighted divisor sum.** There is a constant `C` such that for every real `V ≥ 2`,
`∑_{1 ≤ n ≤ V} d_6(n) n^{-1/4} ≤ C V^{3/4} (log (2V))^5`. -/
theorem exists_sum_divisorFunction_six_mul_rpow_le :
    ∃ C : ℝ, ∀ V : ℝ, 2 ≤ V →
      ∑ n ∈ Finset.Icc 1 ⌊V⌋₊, (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ) ≤
        C * V ^ (3 / 4 : ℝ) * (Real.log (2 * V)) ^ 5 := by
  refine ⟨64, fun V hV => ?_⟩
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊V⌋₊,
      (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ) ≤
        V ^ (1 / 4 : ℝ) * ((divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnV : (n : ℝ) ≤ V := by
      have := (Finset.mem_Icc.mp hn).2
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hV0.le)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsplit : (n : ℝ) ^ (-(1 / 4) : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hnpos]; norm_num
    rw [hsplit]
    have h14 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ V ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hnpos.le hnV (by norm_num)
    have hd : (0 : ℝ) ≤ (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith [hd, h14]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hbound := divisorFunction_summatory_le V 6 hV1 (by norm_num)
  have hlog2 : 1 ≤ Real.log (2 * V) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlogV : Real.log V ≤ Real.log (2 * V) := Real.log_le_log hV0 (by linarith)
  have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have h1log : (1 + Real.log V) ^ (6 - 1) ≤ 32 * Real.log (2 * V) ^ 5 := by
    have h : 1 + Real.log V ≤ 2 * Real.log (2 * V) := by linarith
    have h' : (1 + Real.log V) ^ 5 ≤ (2 * Real.log (2 * V)) ^ 5 :=
      pow_le_pow_left₀ (by linarith) h 5
    norm_num
    nlinarith [h']
  have hsq : V ^ (1 / 4 : ℝ) * Real.sqrt V = V ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hV0]; norm_num
  have hV14 : 0 ≤ V ^ (1 / 4 : ℝ) := by positivity
  calc ∑ n ∈ Finset.Icc 1 ⌊V⌋₊, (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ)
      ≤ V ^ (1 / 4 : ℝ) * (2 * Real.sqrt V * (1 + Real.log V) ^ (6 - 1)) :=
        le_trans hsum (mul_le_mul_of_nonneg_left hbound hV14)
    _ = 2 * (V ^ (1 / 4 : ℝ) * Real.sqrt V) * (1 + Real.log V) ^ (6 - 1) := by ring
    _ ≤ 2 * V ^ (3 / 4 : ℝ) * (32 * Real.log (2 * V) ^ 5) := by
        rw [hsq]
        gcongr
    _ = 64 * V ^ (3 / 4 : ℝ) * Real.log (2 * V) ^ 5 := by ring

end AnalyticRankExpDecay
