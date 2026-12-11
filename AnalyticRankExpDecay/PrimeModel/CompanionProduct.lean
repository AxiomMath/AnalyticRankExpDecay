module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Data.Finsupp.Pointwise

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Complex.Elementary
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.CoefficientEnvelopes
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.DriftBounds
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.LiteralConvolution
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.SmallReciprocalError

/-!
# Coefficients, supports and the companion product inequality

For the auxiliary polynomial `B_i` and its companion `V_i` this file proves the coefficient bounds
`|b_i(n)| ≤ C L d₄(n) n^{-σ}` and `|v_i(n)| ≤ C d₄(n) n^{-σ}` (from the coefficient envelopes of
the factors and the fixed reciprocal `E_S(σ)`, which is bounded above and below on `[1/2, 1]`),
the literal supports `supp B_i, supp V_i ⊆ [1, D^{w_i/64}]`, and the pointwise inequality
`B_i(ξ) V_i(ξ) ≥ 1` at every allowed real state. For the last one, all factors are real at real
states, the block factors pair to `E_k(x) E_k(-x) ≥ 1` (`k` even), and the small factors are
within `1/8` of their exact values.

## Main results

* `auxiliaryPolynomial_coeff_le`, `companionPolynomial_coeff_le`: the coefficient bounds.
* `auxiliaryPolynomial_support_subset`, `companionPolynomial_support_subset`: the supports.
* `auxiliary_mul_companion_ge_one`: `B_i(ξ) V_i(ξ)` is real and `≥ 1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The fixed reciprocal on `[1/2, 1]` -/

private theorem fixedReciprocal_eq_re_prod (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (σ : ℝ) :
    fixedReciprocal f S eta σ =
      (∏ p ∈ S, (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-(σ : ℂ)))).re := by
  simp [fixedReciprocal, fixedEulerFactor, Finset.prod_inv_distrib]

private theorem fixedReciprocal_bounds (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      m ≤ fixedReciprocal f (badPrimes f) eta σ ∧ fixedReciprocal f (badPrimes f) eta σ ≤ M := by
  have hS : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcont : Continuous fun σ : ℝ => fixedReciprocal f (badPrimes f) eta σ := by
    simp_rw [fixedReciprocal_eq_re_prod]
    refine Complex.continuous_re.comp (continuous_finsetProd _ fun p hp => ?_)
    refine (Polynomial.continuous _).comp (continuous_const.mul ?_)
    exact Continuous.const_cpow Complex.continuous_ofReal.neg
      (Or.inl (by exact_mod_cast (hS p hp).ne_zero))
  have hK : IsCompact (Set.Icc (1 / 2 : ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1, by norm_num, le_rfl⟩
  obtain ⟨σ₀, hσ₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  obtain ⟨σ₁, -, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  refine ⟨fixedReciprocal f (badPrimes f) eta σ₀, fixedReciprocal f (badPrimes f) eta σ₁,
    fixedReciprocal_pos hRP f (badPrimes f) hS eta heta (by linarith [hσ₀.1]),
    fun σ hσ => ⟨hmin hσ, hmax hσ⟩⟩

private theorem band_modelSigma_mem {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    modelSigma D j ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hL : 0 < logScale D := h.logScale_pos
  have hj : (j : ℝ) ≤ logScale D / 64 := h.2.2.2.1
  unfold modelSigma modelShift
  constructor
  · have : 0 ≤ (j : ℝ) / logScale D := div_nonneg (Nat.cast_nonneg _) hL.le
    linarith
  · have : (j : ℝ) / logScale D ≤ 1 / 64 := by
      rw [div_le_iff₀ hL]; linarith
    linarith

/-- Auxiliary coefficient bound: there is `C = C_f` such that for every `J` and all sufficiently
large `D`, every admissible band `(D, J, j, i)` and every `n`, the literal coefficient `b_i(n)` of
`B_i` satisfies `|b_i(n)| ≤ C · L · d₄(n) · n^{-σ}`, with `L = log D` and `σ = 1/2 + j/L`. -/
theorem auxiliaryPolynomial_coeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ,
      ModelBandData D J j i → ∀ n : ℕ,
        ‖auxiliaryPolynomial f (badPrimes f) eta D J j i n‖ ≤
          C * logScale D * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-modelSigma D j) := by
  obtain ⟨m, M, hm, hmM⟩ := fixedReciprocal_bounds hRP f eta heta
  obtain ⟨C₁, hC₁⟩ := quadraticDrift_le hRP f (badPrimes f)
  refine ⟨max M 1 * (3 * Real.exp (2 * C₁) + 1), by positivity, fun J => ?_⟩
  obtain ⟨D₁, h₁⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D₂, h₂⟩ := retainedCount_pos_of_large J
  obtain ⟨D₃, h₃⟩ := smallPrimeCutoff_lt_blockEndpoint_zero_of_large J
  refine ⟨max D₁ (max D₂ D₃), fun D hD j i h n => ?_⟩
  have hy : 5 ≤ smallPrimeCutoff D J i := h₁ D j i (le_trans (le_max_left _ _) hD) h
  have hR := h₂ D j i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD) h
  have hy0 := h₃ D j i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD) h
  have hyZ := cutoff_le_finalEndpoint h hR hy0
  have hσ := band_modelSigma_mem h
  have hL := h.one_lt_logScale
  set S := badPrimes f
  set σ := modelSigma D j
  set y := smallPrimeCutoff D J i
  set Z := finalEndpoint D J j i
  set A := quadraticDrift f S σ y Z
  set ES := fixedReciprocal f S eta σ
  have hES := hmM σ hσ
  have hES0 : 0 < ES := lt_of_lt_of_le hm hES.1
  -- the two majorants
  have hE : ∀ n, ‖literalTaylor 2 (constantAtUnit (correctionPolynomial f S σ y Z)) n‖ ≤
      Real.exp |A| * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    have := literalTaylor_correction_coeff_le hRP f S σ y Z (ε := 1) (Or.inl rfl) n
    rwa [one_smul] at this
  have hY : ∀ n, ‖dirichletConvolution (smallReciprocal f S σ y (smallPrimeDegree D J i))
      (retainedBlockTaylorProduct f S D J j i (-1)) n‖ ≤
      1 * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    rw [one_mul]
    exact dirichletConvolution_retainedBlockTaylorProduct_coeff_le hRP f S h _ (Or.inl rfl)
      (Or.inr rfl) n
  have hconv := norm_dirichletConvolution_le_divisorFunction_four _ _ _ _ σ (Real.exp_pos _).le
      zero_le_one hE hY n
  have hB : auxiliaryPolynomial f S eta D J j i n =
      ((ES * driftScalar f S σ y Z : ℝ) : ℂ) *
        dirichletConvolution (literalTaylor 2 (constantAtUnit (correctionPolynomial f S σ y Z)))
          (dirichletConvolution (smallReciprocal f S σ y (smallPrimeDegree D J i))
            (retainedBlockTaylorProduct f S D J j i (-1))) n := by
    unfold auxiliaryPolynomial
    rw [Finsupp.smul_apply, smul_eq_mul, dirichletConvolution_assoc_swap]
  -- the scalar
  have hlog3Z : Real.log (3 * Z) ≤ 3 * logScale D := by
    have hZ1 : 1 ≤ Z := h.one_le_finalEndpoint
    have hθ := endpointExponent_lt D J j i h hR
    have hD0 : 0 < D := lt_trans one_pos h.one_lt
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlZ : Real.log Z = endpointExponent D J j i * logScale D := by
      change Real.log (Real.rpow D _) = _
      rw [Real.rpow_eq_pow, Real.log_rpow hD0]; rfl
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hθ0 : endpointExponent D J j i * logScale D ≤ logScale D := by
      have : endpointExponent D J j i ≤ 1 := by linarith
      nlinarith
    linarith
  have hlog3Z0 : 0 ≤ Real.log (3 * Z) :=
    Real.log_nonneg (by linarith [h.one_le_finalEndpoint])
  have hexp : Real.exp (A + |A|) ≤ (3 * Real.exp (2 * C₁) + 1) * logScale D := by
    have hAu := hC₁ σ y Z hy hyZ hσ.1
    have hstep : Real.exp (A + |A|) ≤ Real.exp (2 * C₁) * Real.log (3 * Z) + 1 := by
      rcases le_or_gt A 0 with hA | hA
      · rw [abs_of_nonpos hA, add_neg_cancel, Real.exp_zero]
        have := mul_nonneg (Real.exp_pos (2 * C₁)).le hlog3Z0
        linarith
      · rw [abs_of_pos hA]
        have hpos : 0 < Real.log (3 * Z) := by
          have : 0 < Real.log (Real.log (3 * Z)) ∨ Real.log (Real.log (3 * Z)) ≤ 0 :=
            lt_or_ge 0 _
          apply Real.log_pos
          linarith [h.one_le_finalEndpoint]
        have : Real.exp (A + A) ≤ Real.exp (2 * C₁) * Real.log (3 * Z) := by
          calc Real.exp (A + A) ≤ Real.exp (Real.log (Real.log (3 * Z)) + 2 * C₁) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (2 * C₁) * Real.log (3 * Z) := by
                rw [Real.exp_add, Real.exp_log hpos, mul_comm]
        linarith
    have := mul_le_mul_of_nonneg_left hlog3Z (Real.exp_pos (2 * C₁)).le
    nlinarith [Real.exp_pos (2 * C₁)]
  have hscal : (ES * driftScalar f S σ y Z) * Real.exp |A| ≤
      max M 1 * (3 * Real.exp (2 * C₁) + 1) * logScale D := by
    have he : driftScalar f S σ y Z * Real.exp |A| = Real.exp (A + |A|) := by
      unfold driftScalar; rw [Real.exp_add]
    rw [mul_assoc, he, mul_assoc]
    exact mul_le_mul (hES.2.trans (le_max_left _ _)) hexp (Real.exp_pos _).le
      (le_trans zero_le_one (le_max_right _ _))
  have hc0 : 0 ≤ ES * driftScalar f S σ y Z :=
    mul_nonneg hES0.le (Real.exp_pos _).le
  have hd : 0 ≤ (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hB, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  calc (ES * driftScalar f S σ y Z) * ‖_‖
      ≤ (ES * driftScalar f S σ y Z) *
          (Real.exp |A| * 1 * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hconv hc0
    _ = ((ES * driftScalar f S σ y Z) * Real.exp |A|) *
          ((divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
    _ ≤ (max M 1 * (3 * Real.exp (2 * C₁) + 1) * logScale D) *
          ((divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) := mul_le_mul_of_nonneg_right hscal hd
    _ = _ := by ring

/-- Companion coefficient bound: there is `C = C_f` such that for every `J` and all sufficiently
large `D`, every admissible band `(D, J, j, i)` and every `n`, the literal coefficient `v_i(n)` of
`V_i` satisfies `|v_i(n)| ≤ C · d₄(n) · n^{-σ}` (no factor `L`). -/
theorem companionPolynomial_coeff_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ,
      ModelBandData D J j i → ∀ n : ℕ,
        ‖companionPolynomial f (badPrimes f) eta D J j i n‖ ≤
          C * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-modelSigma D j) := by
  obtain ⟨m, M, hm, hmM⟩ := fixedReciprocal_bounds hRP f eta heta
  obtain ⟨C₂, hC₂⟩ := exists_neg_le_quadraticDrift hRP f (badPrimes f)
  refine ⟨2 * m⁻¹ * Real.exp (2 * max C₂ 0), by positivity, fun J => ?_⟩
  obtain ⟨D₁, h₁⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D₂, h₂⟩ := retainedCount_pos_of_large J
  obtain ⟨D₃, h₃⟩ := smallPrimeCutoff_lt_blockEndpoint_zero_of_large J
  refine ⟨max D₁ (max D₂ D₃), fun D hD j i h n => ?_⟩
  have hy : 5 ≤ smallPrimeCutoff D J i := h₁ D j i (le_trans (le_max_left _ _) hD) h
  have hR := h₂ D j i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD) h
  have hy0 := h₃ D j i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD) h
  have hyZ := cutoff_le_finalEndpoint h hR hy0
  have hσ := band_modelSigma_mem h
  set S := badPrimes f
  set σ := modelSigma D j
  set y := smallPrimeCutoff D J i
  set Z := finalEndpoint D J j i
  set A := quadraticDrift f S σ y Z
  set ES := fixedReciprocal f S eta σ
  have hES := hmM σ hσ
  have hES0 : 0 < ES := lt_of_lt_of_le hm hES.1
  have hE : ∀ n, ‖literalTaylor 2 (-constantAtUnit (correctionPolynomial f S σ y Z)) n‖ ≤
      Real.exp |A| * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    have := literalTaylor_correction_coeff_le hRP f S σ y Z (ε := -1) (Or.inr rfl) n
    rwa [neg_one_smul] at this
  have hY : ∀ n, ‖dirichletConvolution (smallNumerator f S σ y (smallPrimeDegree D J i))
      (retainedBlockTaylorProduct f S D J j i 1) n‖ ≤
      1 * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    rw [one_mul]
    exact dirichletConvolution_retainedBlockTaylorProduct_coeff_le hRP f S h _ (Or.inr rfl)
      (Or.inl rfl) n
  have hconv := norm_dirichletConvolution_le_divisorFunction_four _ _ _ _ σ (Real.exp_pos _).le
      zero_le_one hE hY n
  have hB : companionPolynomial f S eta D J j i n =
      ((2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹ : ℝ) : ℂ) *
        dirichletConvolution (literalTaylor 2 (-constantAtUnit (correctionPolynomial f S σ y Z)))
          (dirichletConvolution (smallNumerator f S σ y (smallPrimeDegree D J i))
            (retainedBlockTaylorProduct f S D J j i 1)) n := by
    unfold companionPolynomial
    rw [Finsupp.smul_apply, smul_eq_mul, dirichletConvolution_assoc_swap]
  have hAl := hC₂ σ y Z hσ.1 hy hyZ
  have hexp : Real.exp (|A| - A) ≤ Real.exp (2 * max C₂ 0) := by
    apply Real.exp_le_exp.mpr
    rcases le_or_gt 0 A with hA | hA
    · rw [abs_of_nonneg hA]; have := le_max_right C₂ 0; linarith
    · rw [abs_of_neg hA]; have := le_max_left C₂ 0; linarith
  have hscal : (2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹) * Real.exp |A| ≤
      2 * m⁻¹ * Real.exp (2 * max C₂ 0) := by
    have he : (driftScalar f S σ y Z)⁻¹ * Real.exp |A| = Real.exp (|A| - A) := by
      unfold driftScalar; rw [Real.exp_sub, div_eq_mul_inv, mul_comm]
    rw [mul_assoc, he]
    have := mul_le_mul (inv_anti₀ hm hES.1) hexp (Real.exp_pos _).le (inv_pos.mpr hm).le
    calc 2 * ES⁻¹ * Real.exp (|A| - A) = 2 * (ES⁻¹ * Real.exp (|A| - A)) := by ring
      _ ≤ 2 * (m⁻¹ * Real.exp (2 * max C₂ 0)) := by linarith
      _ = _ := by ring
  have hc0 : 0 ≤ 2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_pos.mpr hES0).le)
      (inv_pos.mpr (Real.exp_pos _)).le
  have hd : 0 ≤ (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hB, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  calc (2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹) * ‖_‖
      ≤ (2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹) *
          (Real.exp |A| * 1 * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hconv hc0
    _ = ((2 * ES⁻¹ * (driftScalar f S σ y Z)⁻¹) * Real.exp |A|) *
          ((divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
    _ ≤ (2 * m⁻¹ * Real.exp (2 * max C₂ 0)) *
          ((divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) := mul_le_mul_of_nonneg_right hscal hd
    _ = _ := by ring

/-- Literal auxiliary support: for fixed `J` and all sufficiently large `D`, every admissible band
`(D, J, j, i)` has `supp B_i ⊆ {n : 1 ≤ n ≤ D^{w_i/64}}`, where `w_i = bandLower D J i`. -/
theorem auxiliaryPolynomial_support_subset (f : HolomorphicNewform) (eta : ℕ → ℂ) (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ n ∈ (auxiliaryPolynomial f (badPrimes f) eta D J j i).support,
        1 ≤ n ∧ (n : ℝ) ≤ D ^ (bandLower D J i / 64) := by
  obtain ⟨D₁, h₁⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D₂, h₂⟩ := retainedCount_pos_of_large J
  obtain ⟨D₃, h₃⟩ := smallPrimeDegree_mul_log_le J
  refine ⟨max D₁ (max D₂ D₃), fun D hD j i h => ?_⟩
  have hy : 5 ≤ smallPrimeCutoff D J i := h₁ D j i (le_trans (le_max_left _ _) hD) h
  have hR := h₂ D j i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD) h
  have hs := h₃ D (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD) j i h
  exact support_subset_of_budget h hR (by linarith) hs _
    (auxiliaryPolynomial_support_length f (badPrimes f) eta h (by linarith))

/-- Literal companion support: for fixed `J` and all sufficiently large `D`, every admissible band
`(D, J, j, i)` has `supp V_i ⊆ {n : 1 ≤ n ≤ D^{w_i/64}}`, where `w_i = bandLower D J i`. -/
theorem companionPolynomial_support_subset (f : HolomorphicNewform) (eta : ℕ → ℂ) (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ n ∈ (companionPolynomial f (badPrimes f) eta D J j i).support,
        1 ≤ n ∧ (n : ℝ) ≤ D ^ (bandLower D J i / 64) := by
  obtain ⟨D₁, h₁⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D₂, h₂⟩ := retainedCount_pos_of_large J
  obtain ⟨D₃, h₃⟩ := smallPrimeDegree_mul_log_le J
  refine ⟨max D₁ (max D₂ D₃), fun D hD j i h => ?_⟩
  have hy : 5 ≤ smallPrimeCutoff D J i := h₁ D j i (le_trans (le_max_left _ _) hD) h
  have hR := h₂ D j i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD) h
  have hs := h₃ D (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD) j i h
  exact support_subset_of_budget h hR (by linarith) hs _
    (companionPolynomial_support_length f (badPrimes f) eta h (by linarith))

/-! ### Evaluation of literal polynomials at multiplicative states -/

private theorem eval_scaled_triple {χ : ℕ → ℂ}
    (hχ : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n) (c : ℂ) (A E P : ℕ →₀ ℂ)
    (hA : A 0 = 0) (hE : E 0 = 0) (hP : P 0 = 0) :
    finitePolynomialEval (c • dirichletConvolution (dirichletConvolution A E) P) χ =
      c * (finitePolynomialEval A χ * finitePolynomialEval E χ * finitePolynomialEval P χ) := by
  rw [finitePolynomialEval_smul,
    finitePolynomialEval_dirichletConvolution _ _ (dirichletConvolution_zero A E) hP χ hχ,
    finitePolynomialEval_dirichletConvolution _ _ hA hE χ hχ]

private theorem taylor_complex_eq (k : ℕ) (x : ℝ) :
    ∑ a ∈ Finset.range (k + 1), ((Nat.factorial a : ℂ))⁻¹ * (x : ℂ) ^ a =
      ((taylorSum k x : ℝ) : ℂ) := by
  unfold taylorSum
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv, mul_comm]

/-! ### Zero index of the factors -/

theorem smallNumerator_apply_zero (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y : ℝ) (ny : ℕ) : smallNumerator f S σ y ny 0 = 0 := by
  simp [smallNumerator, Finsupp.finsetSum_apply, Finsupp.single_apply, normalizedHeckeCoeff]

/-! ### Supports coprime to `S` -/

/-- Every index in the support is positive and has all its prime factors outside `S`. -/
private def GoodSupp (S : Finset ℕ) (X : ℕ →₀ ℂ) : Prop :=
  ∀ n ∈ X.support, n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ∉ S

private theorem goodSupp_conv {S : Finset ℕ} {A B : ℕ →₀ ℂ} (hA : GoodSupp S A)
    (hB : GoodSupp S B) : GoodSupp S (dirichletConvolution A B) := by
  intro n hn
  obtain ⟨m, hm, k, hk, -, -, rfl⟩ := dirichletConvolution_mem_support hn
  refine ⟨Nat.mul_ne_zero (hA m hm).1 (hB k hk).1, fun p hp hpd => ?_⟩
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact (hA m hm).2 p hp h
  · exact (hB k hk).2 p hp h

private theorem goodSupp_smul {S : Finset ℕ} {A : ℕ →₀ ℂ} (c : ℂ) (hA : GoodSupp S A) :
    GoodSupp S (c • A) := fun n hn => hA n (Finsupp.support_smul hn)

private theorem goodSupp_neg {S : Finset ℕ} {A : ℕ →₀ ℂ} (hA : GoodSupp S A) :
    GoodSupp S (-A) := by
  intro n hn; rw [Finsupp.support_neg] at hn; exact hA n hn

private theorem goodSupp_unit (S : Finset ℕ) : GoodSupp S (Finsupp.single 1 1) := by
  intro n hn
  have : n = 1 := by simpa using hn
  subst this
  exact ⟨one_ne_zero, fun p hp hpd => absurd (Nat.le_of_dvd one_pos hpd) (by
    have := hp.two_le; omega)⟩

private theorem goodSupp_literalPower {S : Finset ℕ} {A : ℕ →₀ ℂ} (hA : GoodSupp S A) :
    ∀ a, GoodSupp S (literalPower A a)
  | 0 => goodSupp_unit S
  | a + 1 => goodSupp_conv (goodSupp_literalPower hA a) hA

private theorem goodSupp_literalTaylor {S : Finset ℕ} {A : ℕ →₀ ℂ} (k : ℕ)
    (hA : GoodSupp S A) : GoodSupp S (literalTaylor k A) := by
  intro n hn
  have hne := Finsupp.mem_support_iff.mp hn
  simp only [literalTaylor, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hne
  obtain ⟨a, -, hna⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact goodSupp_literalPower hA a n
    (Finsupp.mem_support_iff.mpr fun hz => by simp [hz] at hna)

private theorem goodSupp_dirichletConvolutionProd {S : Finset ℕ} (F : ℕ → ℕ →₀ ℂ)
    (hF : ∀ s, GoodSupp S (F s)) : ∀ R, GoodSupp S (dirichletConvolutionProd R F)
  | 0 => by rw [dirichletConvolutionProd_zero]; exact goodSupp_unit S
  | R + 1 => by
    rw [dirichletConvolutionProd_succ]
    exact goodSupp_conv (goodSupp_dirichletConvolutionProd F hF R) (hF R)

private theorem goodSupp_of_filter {S : Finset ℕ} (X : ℕ →₀ ℂ) (h0 : X 0 = 0) (T : Finset ℕ)
    (hT : X.support ⊆ T) (hgood : ∀ n ∈ T, ∀ p, p.Prime → p ∣ n → p ∉ S) : GoodSupp S X := by
  intro n hn
  refine ⟨fun h => ?_, hgood n (hT hn)⟩
  subst h
  exact (Finsupp.mem_support_iff.mp hn) h0

private theorem support_sum_single_subset {T : Finset ℕ} (c : ℕ → ℂ) :
    (∑ n ∈ T, Finsupp.single n (c n)).support ⊆ T := by
  intro n hn
  have hne := Finsupp.mem_support_iff.mp hn
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.single_apply] at hmn
  split_ifs at hmn with h
  · exact h ▸ hm
  · exact absurd rfl hmn

open Classical in
private theorem goodSupp_smallReciprocal (f : HolomorphicNewform) (S : Finset ℕ) (σ y : ℝ)
    (ny : ℕ) : GoodSupp S (smallReciprocal f S σ y ny) :=
  goodSupp_of_filter _ (smallReciprocal_apply_zero f S σ y ny) _
    (support_sum_single_subset _)
    (fun _ hn p hp hpd => ((Finset.mem_filter.mp hn).2.1 p hp hpd).1)

open Classical in
private theorem goodSupp_smallNumerator (f : HolomorphicNewform) (S : Finset ℕ) (σ y : ℝ)
    (ny : ℕ) : GoodSupp S (smallNumerator f S σ y ny) :=
  goodSupp_of_filter _ (smallNumerator_apply_zero f S σ y ny) _
    (support_sum_single_subset _)
    (fun _ hn p hp hpd => ((Finset.mem_filter.mp hn).2.1 p hp hpd).1)

private theorem prime_dvd_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ∣ p ^ k) :
    q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)

private theorem goodSupp_blockPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y lower upper : ℝ) : GoodSupp S (blockPolynomial f S σ y lower upper) :=
  goodSupp_of_filter _ (blockPolynomial_apply_zero f S σ y lower upper) _
    (support_sum_single_subset _)
    (fun n hn q hq hqd => by
      have hn' := (Finset.mem_filter.mp hn).2
      have : q = n := by
        have := prime_dvd_prime_pow (k := 1) hn'.1 hq (by simpa using hqd)
        exact this
      rw [this]; exact hn'.2.1)

private theorem goodSupp_constantAtUnit_correction (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y z : ℝ) : GoodSupp S (constantAtUnit (correctionPolynomial f S σ y z)) := by
  classical
  set T := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
  have hW : (correctionPolynomial f S σ y z).support ⊆
      {0} ∪ T.biUnion (fun p => {p ^ 2, p ^ 3}) := by
    unfold correctionPolynomial
    refine (Finsupp.support_add).trans (Finset.union_subset_union
      Finsupp.support_single_subset ?_)
    refine (Finsupp.support_finsetSum).trans ?_
    intro n hn
    rw [Finset.mem_biUnion] at hn ⊢
    obtain ⟨p, hp, hnp⟩ := hn
    refine ⟨p, hp, ?_⟩
    have := (Finsupp.support_add hnp)
    rcases Finset.mem_union.mp this with h | h
    · have := Finsupp.support_single_subset h
      simp only [Finset.mem_singleton] at this
      simp [this]
    · have := Finsupp.support_single_subset h
      simp only [Finset.mem_singleton] at this
      simp [this]
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1; exact (goodSupp_unit S) 1 (by simp)
  have hn0 : n ≠ 0 := by
    intro h; subst h; exact (Finsupp.mem_support_iff.mp hn) (constantAtUnit_apply_zero _)
  have hWn : n ∈ (correctionPolynomial f S σ y z).support := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    apply Finsupp.mem_support_iff.mp hn
    simp [constantAtUnit, hn1, hn0, he]
  refine ⟨hn0, fun q hq hqd => ?_⟩
  rcases Finset.mem_union.mp (hW hWn) with h | h
  · exact absurd (Finset.mem_singleton.mp h) hn0
  · obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp h
    have hp' := (Finset.mem_filter.mp hp).2
    have hqp : q = p := by
      rcases Finset.mem_insert.mp hnp with h2 | h3
      · exact prime_dvd_prime_pow hp'.1 hq (h2 ▸ hqd)
      · exact prime_dvd_prime_pow hp'.1 hq ((Finset.mem_singleton.mp h3) ▸ hqd)
    rw [hqp]; exact hp'.2.1

private theorem multiplicativeState_congr (S : Finset ℕ) (xi xi' : ℕ → ℂ)
    (hxi : ∀ p, p.Prime → p ∉ S → xi p = xi' p) {n : ℕ}
    (hn : ∀ p, p.Prime → p ∣ n → p ∉ S) :
    multiplicativeState xi n = multiplicativeState xi' n := by
  unfold multiplicativeState
  refine Finsupp.prod_congr fun p hp => ?_
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hxi p hpp (hn p hpp (Nat.dvd_of_mem_primeFactors hp))]

private theorem eval_congr_of_goodSupp {S : Finset ℕ} {X : ℕ →₀ ℂ} (hX : GoodSupp S X)
    (xi xi' : ℕ → ℂ) (hxi : ∀ p, p.Prime → p ∉ S → xi p = xi' p) :
    finitePolynomialEval X (multiplicativeState xi) =
      finitePolynomialEval X (multiplicativeState xi') := by
  unfold finitePolynomialEval
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [multiplicativeState_congr S xi xi' hxi (hX n hn).2]

/-! ### Reality of the values -/

private theorem ofReal_re_eq {z : ℂ} (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl (by simp [hz])

private theorem im_sum_single_eq_zero (T : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ n ∈ T, (c n).im = 0)
    (n : ℕ) : ((∑ m ∈ T, Finsupp.single m (c m)) n).im = 0 := by
  rw [Finsupp.finsetSum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hc m hm
  · simp

private theorem reciprocalCoeff_im (f : HolomorphicNewform) (S : Finset ℕ) (n : ℕ) :
    (reciprocalCoeff f S n).im = 0 := by
  unfold reciprocalCoeff
  split_ifs
  · simp
  · refine im_prod_eq_zero _ _ fun p _ => ?_
    rcases (n.factorization p) with _ | _ | _ | h <;> simp [reciprocalLocalCoeff]

private theorem smallReciprocal_im (f : HolomorphicNewform) (S : Finset ℕ) (σ y : ℝ) (ny : ℕ)
    (n : ℕ) : (smallReciprocal f S σ y ny n).im = 0 :=
  im_sum_single_eq_zero _ _ (fun m _ => by
    rw [Complex.mul_im, reciprocalCoeff_im]; simp) n

private theorem smallNumerator_im (f : HolomorphicNewform) (S : Finset ℕ) (σ y : ℝ) (ny : ℕ)
    (n : ℕ) : (smallNumerator f S σ y ny n).im = 0 :=
  im_sum_single_eq_zero _ _ (fun m _ => by simp [Complex.mul_im]) n

private theorem constantAtUnit_correction_im (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y z : ℝ) (n : ℕ) : (constantAtUnit (correctionPolynomial f S σ y z) n).im = 0 := by
  have hW : ∀ m, (correctionPolynomial f S σ y z m).im = 0 := by
    intro m
    simp only [correctionPolynomial, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Complex.add_im, Complex.im_sum, Finsupp.single_apply]
    rw [Finset.sum_eq_zero fun p _ => ?_]
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp only [constantAtUnit, Finsupp.add_apply, Finsupp.single_apply, Finsupp.erase_apply,
    Complex.add_im]
  split_ifs <;> simp [hW]

/-! ### Numerical facts for the companion product -/

private theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

private theorem small_errors_le {y : ℝ} {ny : ℕ} (hy : 5 ≤ y)
    (hny : 128 * Real.sqrt y ≤ (ny : ℝ)) :
    1 / 2 * Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) ≤ 1 / 8 ∧
      4 / 5 * Real.exp (-(Real.log (5 / 4) - 3 / 16) * (ny : ℝ)) ≤ 1 / 8 := by
  have hs : 2 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hn : (256 : ℝ) ≤ ny := by linarith
  have hl2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this
    linarith
  have hl54 : 1 / 5 ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    norm_num at this; linarith
  constructor
  · have h1 : Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 := exp_neg_le_inv_one_add (show (0 : ℝ) ≤ 3 by norm_num)
    norm_num at h2
    linarith
  · have h1 : Real.exp (-(Real.log (5 / 4) - 3 / 16) * (ny : ℝ)) ≤ Real.exp (-(16 / 5)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h85 : (13 / 5 : ℝ) ≤ Real.exp (8 / 5) := by
      have := Real.add_one_le_exp (8 / 5 : ℝ); linarith
    have h165 : (32 / 5 : ℝ) ≤ Real.exp (16 / 5) := by
      have he : Real.exp (16 / 5) = Real.exp (8 / 5) * Real.exp (8 / 5) := by
        rw [← Real.exp_add]; norm_num
      rw [he]; nlinarith
    have h2 : Real.exp (-(16 / 5)) ≤ 5 / 32 := by
      rw [Real.exp_neg]
      calc (Real.exp (16 / 5))⁻¹ ≤ (32 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h165
        _ = 5 / 32 := by norm_num
    nlinarith

private theorem re_mul_ge_of_near_one {a b : ℂ} (ha : ‖a - 1‖ ≤ 1 / 8) (hb : ‖b - 1‖ ≤ 1 / 8) :
    47 / 64 ≤ (a * b).re := by
  have hb' : ‖b‖ ≤ 9 / 8 := by
    have := norm_le_norm_add_norm_sub' b 1
    have h1 : ‖b - 1‖ = ‖b - 1‖ := rfl
    calc ‖b‖ = ‖(b - 1) + 1‖ := by ring_nf
      _ ≤ ‖b - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 9 / 8 := by rw [norm_one]; linarith
  have hab : ‖a * b - 1‖ ≤ 17 / 64 := by
    have he : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [he]
    calc ‖(a - 1) * b + (b - 1)‖ ≤ ‖a - 1‖ * ‖b‖ + ‖b - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ 1 / 8 * (9 / 8) + 1 / 8 := by
          have := mul_le_mul ha hb' (norm_nonneg _) (by norm_num); linarith
      _ = 17 / 64 := by norm_num
  have hre := Complex.abs_re_le_norm (a * b - 1)
  have : (a * b - 1).re = (a * b).re - 1 := by simp
  rw [this] at hre
  have := (abs_le.mp hre).1
  linarith

private theorem taylor_pair_ge_one {k : ℕ} (hk : Even k) (x : ℝ) :
    1 ≤ taylorSum k x * taylorSum k (-x) := by
  rw [taylorSum_mul_taylorSum_neg hk x]
  have : 0 ≤ ∑ l ∈ Finset.Ioc (k / 2) k,
      x ^ (2 * l) / ((l : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (2 * l - k - 1) : ℝ)) := by
    refine Finset.sum_nonneg fun l _ => div_nonneg ?_ (by positivity)
    rw [pow_mul]; exact pow_nonneg (sq_nonneg x) l
  linarith

private theorem one_le_prod_of_one_le (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ i ∈ s, 1 ≤ g i) :
    1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem eval_taylor_real {χ : ℕ → ℂ} (hχ1 : χ 1 = 1)
    (hχ : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n) (hχim : ∀ n, (χ n).im = 0)
    (k : ℕ) (A : ℕ →₀ ℂ) (hA : A 0 = 0) (hAim : ∀ n, (A n).im = 0) :
    finitePolynomialEval (literalTaylor k A) χ =
      ((taylorSum k (finitePolynomialEval A χ).re : ℝ) : ℂ) := by
  rw [finitePolynomialEval_literalTaylor hχ1 hχ k A hA, ← taylor_complex_eq,
    ofReal_re_eq (finitePolynomialEval_im_eq_zero hAim hχim)]

private theorem smul_sign_im {c : ℂ} (hc : c = 1 ∨ c = -1) {A : ℕ →₀ ℂ}
    (hA : ∀ n, (A n).im = 0) (n : ℕ) : ((c • A) n).im = 0 := by
  rcases hc with rfl | rfl <;> simp [hA n]

/-- Pointwise companion product: for every `J` and all sufficiently large `D`, every admissible band
`(D, J, j, i)` and every allowed real state `ξ` (a function on the primes with values in `{-1, 0,
1}`
at the primes outside `S`; this covers every prime-state of the model and the state
`p ↦ χ_Δ(p)` of an actual quadratic character), the value `B_i(ξ) V_i(ξ)` is a real number `≥ 1`.
Here `B_i(ξ)`, `V_i(ξ)` are the values of the finite polynomials at the completely multiplicative
state `n ↦ ∏_{p ∣ n} ξ_p^{v_p(n)}` (`multiplicativeState`). -/
theorem auxiliary_mul_companion_ge_one (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ xi : ℕ → ℂ, (∀ p : ℕ, p.Prime → p ∉ badPrimes f → xi p ∈ ({-1, 0, 1} : Set ℂ)) →
        ∃ r : ℝ, 1 ≤ r ∧
          finitePolynomialEval (auxiliaryPolynomial f (badPrimes f) eta D J j i)
              (multiplicativeState xi) *
            finitePolynomialEval (companionPolynomial f (badPrimes f) eta D J j i)
              (multiplicativeState xi) = (r : ℂ) := by
  obtain ⟨D₁, h₁⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D₂, h₂⟩ := smallPrimeDegree_ge_sqrt_cutoff J
  refine ⟨max D₁ D₂, fun D hD j i h xi hxi => ?_⟩
  have hy := h₁ D j i (le_trans (le_max_left _ _) hD) h
  have hny := h₂ D (le_trans (le_max_right _ _) hD) j i h
  have hσ := band_modelSigma_mem h
  have hSp : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set S := badPrimes f
  set σ := modelSigma D j
  set y := smallPrimeCutoff D J i
  set ny := smallPrimeDegree D J i
  set Z := finalEndpoint D J j i
  set W := constantAtUnit (correctionPolynomial f S σ y Z) with hWdef
  set P : ℕ → ℕ →₀ ℂ := fun s =>
    blockPolynomial f S σ y (blockLowerEndpoint D J i s) (blockEndpoint D J i s) with hPdef
  set R := retainedCount D j i
  set M := smallReciprocal f S σ y ny
  set N := smallNumerator f S σ y ny
  set ES := fixedReciprocal f S eta σ
  set C2 := driftScalar f S σ y Z
  let xi' : ℕ → ℂ := fun p => if p.Prime ∧ p ∉ S then xi p else 0
  have hxi'mem : ∀ p, xi' p ∈ ({-1, 0, 1} : Set ℂ) := by
    intro p
    by_cases hp : p.Prime ∧ p ∉ S
    · simp only [xi', ite_eq_left hp]; exact hxi p hp.1 hp.2
    · simp only [xi', ite_eq_right hp]; simp
  have hagree : ∀ p, p.Prime → p ∉ S → xi p = xi' p := fun p hp hpS => by
    simp [xi', hp, hpS]
  have hxi'im : ∀ p, (xi' p).im = 0 := fun p => by
    rcases hxi'mem p with h | h | h <;> rw [h] <;> simp
  set χ := multiplicativeState xi'
  have hχ1 : χ 1 = 1 := by simp [χ, multiplicativeState]
  have hχ : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n :=
    fun m n hm hn => multiplicativeState_mul xi' hm hn
  have hχim : ∀ n, (χ n).im = 0 := multiplicativeState_im_eq_zero hxi'im
  -- supports coprime to `S`
  have hgP : ∀ (c : ℂ) s, GoodSupp S (literalTaylor (blockDegree D s) (c • P s)) :=
    fun c s => goodSupp_literalTaylor _ (goodSupp_smul c (goodSupp_blockPolynomial _ _ _ _ _ _))
  have hgB : GoodSupp S (auxiliaryPolynomial f S eta D J j i) := by
    unfold auxiliaryPolynomial retainedBlockTaylorProduct
    exact goodSupp_smul _ (goodSupp_conv (goodSupp_conv (goodSupp_smallReciprocal _ _ _ _ _)
      (goodSupp_literalTaylor 2 (goodSupp_constantAtUnit_correction _ _ _ _ _)))
      (goodSupp_dirichletConvolutionProd _ (fun s => hgP (-1) s) _))
  have hgV : GoodSupp S (companionPolynomial f S eta D J j i) := by
    unfold companionPolynomial retainedBlockTaylorProduct
    exact goodSupp_smul _ (goodSupp_conv (goodSupp_conv (goodSupp_smallNumerator _ _ _ _ _)
      (goodSupp_literalTaylor 2 (goodSupp_neg (goodSupp_constantAtUnit_correction _ _ _ _ _))))
      (goodSupp_dirichletConvolutionProd _ (fun s => hgP 1 s) _))
  rw [eval_congr_of_goodSupp hgB xi xi' hagree, eval_congr_of_goodSupp hgV xi xi' hagree]
  -- the real values of the factors
  have hW0 : W 0 = 0 := constantAtUnit_apply_zero _
  have hWim : ∀ n, (W n).im = 0 := constantAtUnit_correction_im _ _ _ _ _
  have hP0 : ∀ (c : ℂ) s, (c • P s) 0 = 0 := fun c s => by
    simp [hPdef, blockPolynomial_apply_zero]
  have hPim : ∀ s n, (P s n).im = 0 := fun s n => blockPolynomial_im_eq_zero _ _ _ _ _ _ n
  set w := (finitePolynomialEval W χ).re
  set p : ℕ → ℝ := fun s => (finitePolynomialEval (P s) χ).re
  have hblock : ∀ (c : ℂ), (c = 1 ∨ c = -1) →
      finitePolynomialEval (dirichletConvolutionProd R fun s =>
        literalTaylor (blockDegree D s) (c • P s)) χ =
        ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (c.re * p s) : ℝ) : ℂ) := by
    intro c hc
    rw [finitePolynomialEval_dirichletConvolutionProd hχ1 hχ R _
        (fun s => literalTaylor_apply_zero _
      _)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [eval_taylor_real hχ1 hχ hχim _ _ (hP0 c s) (smul_sign_im hc (hPim s)),
      finitePolynomialEval_smul]
    rcases hc with rfl | rfl <;> simp [p]
  have hBval : finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) χ =
      ((ES * C2 : ℝ) : ℂ) * (finitePolynomialEval M χ * ((taylorSum 2 w : ℝ) : ℂ) *
        ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (-p s) : ℝ) : ℂ)) := by
    unfold auxiliaryPolynomial retainedBlockTaylorProduct
    rw [eval_scaled_triple hχ _ _ _ _ (smallReciprocal_apply_zero _ _ _ _ _)
      (literalTaylor_apply_zero _ _) (dirichletConvolutionProd_apply_zero _ _),
      eval_taylor_real hχ1 hχ hχim 2 W hW0 hWim, hblock (-1) (Or.inr rfl)]
    push_cast; simp; rfl
  have hVval : finitePolynomialEval (companionPolynomial f S eta D J j i) χ =
      ((2 * ES⁻¹ * C2⁻¹ : ℝ) : ℂ) * (finitePolynomialEval N χ * ((taylorSum 2 (-w) : ℝ) : ℂ) *
        ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (p s) : ℝ) : ℂ)) := by
    unfold companionPolynomial retainedBlockTaylorProduct
    rw [eval_scaled_triple hχ _ _ _ _ (smallNumerator_apply_zero _ _ _ _ _)
      (literalTaylor_apply_zero _ _) (dirichletConvolutionProd_apply_zero _ _),
      eval_taylor_real hχ1 hχ hχim 2 (-W) (by simp [hW0]) (fun n => by simp [hWim n]),
      hblock 1 (Or.inl rfl), finitePolynomialEval_neg]
    push_cast; simp; rfl
  -- the small factors
  have herr := small_errors_le hy hny
  have ha := (small_reciprocal_relative_error hRP f xi' (fun p _ _ => hxi'mem p) y σ ny hy hσ.1
    hny).trans herr.1
  have hb := (smallNumerator_mul_smallReciprocalProduct_sub_one_le hRP f S xi' hxi'mem ny hy
    hσ.1 hny).trans herr.2
  set Q := smallReciprocalProduct f S xi' (σ : ℂ) y
  have hQ : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, div_zero, zero_sub, norm_neg, norm_one] at ha
    norm_num at ha
  have hMN : finitePolynomialEval M χ * finitePolynomialEval N χ =
      (finitePolynomialEval M χ / Q) * (finitePolynomialEval N χ * Q) := by
    field_simp
  have hMNre : 47 / 64 ≤ (finitePolynomialEval M χ * finitePolynomialEval N χ).re := by
    rw [hMN]; exact re_mul_ge_of_near_one ha hb
  have hMNim : (finitePolynomialEval M χ * finitePolynomialEval N χ).im = 0 := by
    rw [Complex.mul_im, finitePolynomialEval_im_eq_zero (smallReciprocal_im _ _ _ _ _) hχim,
      finitePolynomialEval_im_eq_zero (smallNumerator_im _ _ _ _ _) hχim]
    simp
  -- the scalars
  have hES : 0 < ES := fixedReciprocal_pos hRP f S hSp eta heta (by linarith [hσ.1])
  have hC2 : 0 < C2 := Real.exp_pos _
  have hc : ((ES * C2 : ℝ) : ℂ) * ((2 * ES⁻¹ * C2⁻¹ : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul]
    have : ES * C2 * (2 * ES⁻¹ * C2⁻¹) = 2 := by field_simp
    rw [this]; norm_num
  set mn := (finitePolynomialEval M χ * finitePolynomialEval N χ).re
  refine ⟨2 * mn * (taylorSum 2 w * taylorSum 2 (-w)) *
    ∏ s ∈ Finset.range R, (taylorSum (blockDegree D s) (-p s) * taylorSum (blockDegree D s) (p s)),
    ?_, ?_⟩
  · have h1 := taylor_pair_ge_one (even_two) w
    have h2 : 1 ≤ ∏ s ∈ Finset.range R,
        (taylorSum (blockDegree D s) (-p s) * taylorSum (blockDegree D s) (p s)) := by
      refine one_le_prod_of_one_le _ _ fun s _ => ?_
      have := taylor_pair_ge_one (blockDegree_even D s) (-p s)
      rwa [neg_neg] at this
    have hmn0 : 0 ≤ 2 * mn := by linarith
    calc (1 : ℝ) ≤ 2 * mn * 1 * 1 := by linarith
      _ ≤ 2 * mn * (taylorSum 2 w * taylorSum 2 (-w)) * 1 := by
          gcongr
      _ ≤ _ := by
          gcongr
  · rw [hBval, hVval]
    have hmn : finitePolynomialEval M χ * finitePolynomialEval N χ = ((mn : ℝ) : ℂ) :=
      (ofReal_re_eq hMNim).symm
    calc ((ES * C2 : ℝ) : ℂ) * (finitePolynomialEval M χ * ((taylorSum 2 w : ℝ) : ℂ) *
          ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (-p s) : ℝ) : ℂ)) *
        (((2 * ES⁻¹ * C2⁻¹ : ℝ) : ℂ) * (finitePolynomialEval N χ *
          ((taylorSum 2 (-w) : ℝ) : ℂ) *
          ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (p s) : ℝ) : ℂ)))
        = (((ES * C2 : ℝ) : ℂ) * ((2 * ES⁻¹ * C2⁻¹ : ℝ) : ℂ)) *
            (finitePolynomialEval M χ * finitePolynomialEval N χ) *
            (((taylorSum 2 w : ℝ) : ℂ) * ((taylorSum 2 (-w) : ℝ) : ℂ)) *
            ((∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (-p s) : ℝ) : ℂ)) *
              ∏ s ∈ Finset.range R, ((taylorSum (blockDegree D s) (p s) : ℝ) : ℂ)) := by ring
      _ = _ := by
        rw [hc, hmn, ← Finset.prod_mul_distrib]
        push_cast
        ring

end AnalyticRankExpDecay
