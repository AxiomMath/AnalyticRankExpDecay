module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.PrimeModel.EulerRatios.BlockPolynomials
import AnalyticRankExpDecay.PrimeModel.EulerRatios.PrimeSums
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The block-product norm and the finite half-ratio norm

The form `f`, `S = badPrimes f` and the class state `eta` are fixed; "either law" means
`ν = integerZeroMass` or `ν = squarefreeZeroMass`. The block-product norm follows from the block
relative error (`blockRelative_sub_one_modelNorm_le`) by the elementary bound
`‖A‖_{r,ν} ≤ 2 (‖A - 1‖_{r,ν} + 1)`, where the norm of the constant `1` is `1` because the model
measures are probability measures. The half-ratio norm follows from the full-ratio bound
(`finiteEuler_ratio_modelNorm_le`) and the pointwise identity `|L(s)^{1/2}|² = |L(s)|` for the
Euler half powers, which rests on the Taylor series of the complex logarithm and the local
factorization `Q_{f,p}(X) = (1 - α X)(1 - β X)`.

## Main results

* `blockRelative_modelNorm_le`: the model norm of the block product is bounded uniformly in the
  band data.
* `finiteEulerHalf_ratio_modelNorm_le`: the `L^r` norm of the Euler half power of the ratio
  `L_H(s₁)/L_H(s₂)` is at most `C (1 + |s₁ - s₂|/κ)^{2 + 4r}`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology MeasureTheory

open scoped BigOperators ENNReal

/-! ## Measurability of the state-dependent integrands -/

/-- The real block-polynomial value at the decoded state is measurable. -/
private theorem measurable_blockPolynomial_re (f : HolomorphicNewform) (S : Finset ℕ)
    (D : ℝ) (J j i s : ℕ) :
    Measurable (fun ω : ℕ → Fin 3 =>
      (finitePolynomialEval
        (blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
          (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
        (multiplicativeState (decodePrimeState ω))).re) := by
  exact Complex.measurable_re.comp (measurable_finitePolynomialEval_decodePrimeState _)

/-! ## The norm inequality `‖A‖_r ≤ 2 (‖A - 1‖_r + 1)` -/

/-- Pointwise: `|z|^r ≤ 2^r (|z - 1|^r + 1)` for complex `z` and `r ≥ 0`. -/
private theorem norm_rpow_le_two (z : ℂ) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖z‖ ^ r ≤ (2 : ℝ) ^ r * (‖z - 1‖ ^ r + 1) := by
  have hsub : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    have h := norm_add_le (z - 1) 1
    have hu : (z - 1) + 1 = z := by ring
    rw [hu] at h
    simpa using h
  have h1 : ‖z‖ ^ r ≤ (‖z - 1‖ + 1) ^ r := by
    exact Real.rpow_le_rpow (norm_nonneg _) hsub hr0
  have h2 : (‖z - 1‖ + 1) ^ r ≤ (2 : ℝ) ^ r * (‖z - 1‖ ^ r + 1) := by
    have hu0 : 0 ≤ ‖z - 1‖ := norm_nonneg _
    have hle1 : ‖z - 1‖ + 1 ≤ 2 * max ‖z - 1‖ 1 := by
      by_cases hu : ‖z - 1‖ ≤ 1
      · rw [max_eq_right hu]
        linarith
      · have h1le : 1 ≤ ‖z - 1‖ := le_of_not_ge hu
        rw [max_eq_left h1le]
        linarith
    have hmax : max ‖z - 1‖ 1 ≤ ‖z - 1‖ + 1 :=
      max_le (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        (by linarith : (1 : ℝ) ≤ ‖z - 1‖ + 1)
    calc
      (‖z - 1‖ + 1) ^ r ≤ (2 * max ‖z - 1‖ 1) ^ r :=
        Real.rpow_le_rpow (by positivity) hle1 hr0
      _ ≤ (2 : ℝ) ^ r * (max (‖z - 1‖ ^ r) (1 ^ r)) := by
        have hA : 0 ≤ (2 : ℝ) := by norm_num
        have hB : 0 ≤ max ‖z - 1‖ 1 := le_trans (norm_nonneg (z - 1)) (le_max_left (‖z - 1‖)
          (1 : ℝ))
        have hmul : ((2 : ℝ) * max ‖z - 1‖ 1) ^ r = (2 : ℝ) ^ r * (max ‖z - 1‖ 1) ^ r :=
          Real.mul_rpow hA hB
        rw [hmul]
        have hmax2 : (max ‖z - 1‖ 1) ^ r = max (‖z - 1‖ ^ r) (1 ^ r) := by
          by_cases hu : ‖z - 1‖ ≤ 1
          · have hru : ‖z - 1‖ ^ r ≤ 1 ^ r := Real.rpow_le_rpow hu0 hu hr0
            rw [max_eq_right hu, max_eq_right hru, Real.one_rpow]
          · have h1le : 1 ≤ ‖z - 1‖ := le_of_not_ge hu
            have hr1 : 1 ^ r ≤ ‖z - 1‖ ^ r :=
              Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) h1le hr0
            rw [max_eq_left h1le, max_eq_left hr1]
        simp [hmax2]
      _ ≤ (2 : ℝ) ^ r * (‖z - 1‖ ^ r + 1) := by
        have h3 : max (‖z - 1‖ ^ r) (1 ^ r) ≤ ‖z - 1‖ ^ r + 1 := by
          rw [Real.one_rpow]
          exact max_le (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
            (by have hz : 0 ≤ ‖z - 1‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r; linarith)
        simpa [Real.one_rpow] using mul_le_mul_of_nonneg_left h3 (by positivity)
  exact h1.trans h2

/-- Pointwise: `|z - 1|^r ≤ 2^r (|z|^r + 1)`. -/
private theorem norm_rpow_sub_one_le_two (z : ℂ) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖z - 1‖ ^ r ≤ (2 : ℝ) ^ r * (‖z‖ ^ r + 1) := by
  have hsub : ‖z - 1‖ ≤ ‖z‖ + 1 := by
    have h := norm_add_le z (-1)
    have hu : z + (-1) = z - 1 := by ring
    rw [hu] at h
    simpa [norm_one] using h
  have h1 : ‖z - 1‖ ^ r ≤ (‖z‖ + 1) ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) hsub hr0
  have h2 : (‖z‖ + 1) ^ r ≤ (2 : ℝ) ^ r * (‖z‖ ^ r + 1) := by
    have hu0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hle1 : ‖z‖ + 1 ≤ 2 * max ‖z‖ 1 := by
      by_cases hu : ‖z‖ ≤ 1
      · rw [max_eq_right hu]
        linarith
      · have h1le : 1 ≤ ‖z‖ := le_of_not_ge hu
        rw [max_eq_left h1le]
        linarith
    calc
      (‖z‖ + 1) ^ r ≤ (2 * max ‖z‖ 1) ^ r :=
        Real.rpow_le_rpow (by positivity) hle1 hr0
      _ ≤ (2 : ℝ) ^ r * (max (‖z‖ ^ r) (1 ^ r)) := by
        have hA : 0 ≤ (2 : ℝ) := by norm_num
        have hB : 0 ≤ max ‖z‖ 1 := le_trans (norm_nonneg z) (le_max_left ‖z‖ (1 : ℝ))
        have hmul : ((2 : ℝ) * max ‖z‖ 1) ^ r = (2 : ℝ) ^ r * (max ‖z‖ 1) ^ r :=
          Real.mul_rpow hA hB
        rw [hmul]
        have hmax2 : (max ‖z‖ 1) ^ r = max (‖z‖ ^ r) (1 ^ r) := by
          by_cases hu : ‖z‖ ≤ 1
          · have hru : ‖z‖ ^ r ≤ 1 ^ r := Real.rpow_le_rpow hu0 hu hr0
            rw [max_eq_right hu, max_eq_right hru, Real.one_rpow]
          · have h1le : 1 ≤ ‖z‖ := le_of_not_ge hu
            have hr1 : 1 ^ r ≤ ‖z‖ ^ r :=
              Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) h1le hr0
            rw [max_eq_left h1le, max_eq_left hr1]
        simp [hmax2]
      _ ≤ (2 : ℝ) ^ r * (‖z‖ ^ r + 1) := by
        have h3 : max (‖z‖ ^ r) (1 ^ r) ≤ ‖z‖ ^ r + 1 := by
          rw [Real.one_rpow]
          exact max_le (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
            (by have hz : 0 ≤ ‖z‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r; linarith)
        simpa [Real.one_rpow] using mul_le_mul_of_nonneg_left h3 (by positivity)
  exact h1.trans h2

/-- The `L^r` norm of `A` is at most `2 (‖A - 1‖_r + 1)` (Minkowski, crude constant). -/
private theorem modelNorm_le_two_add_one (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    {r : ℝ} (hr : 1 ≤ r) (A : (ℕ → ℂ) → ℂ)
    (hA : Measurable (fun ω : ℕ → Fin 3 => A (decodePrimeState ω))) :
    modelNorm nu S eta hnu heta r A ≤
      2 * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) + 1) := by
  let μ := primeModelMeasure nu S eta hnu heta
  have hA1 : Measurable (fun ω : ℕ → Fin 3 => A (decodePrimeState ω) - 1) :=
    hA.sub measurable_const
  have hpowA : Measurable (fun ω : ℕ → Fin 3 => ‖A (decodePrimeState ω)‖ ^ r) := by
    have hcont : Continuous (fun x : ℝ => x ^ r) :=
      Real.continuous_rpow_const (by linarith : 0 ≤ r)
    exact (hcont.measurable).comp (Measurable.norm hA)
  have hpowA1 : Measurable (fun ω : ℕ → Fin 3 => ‖A (decodePrimeState ω) - 1‖ ^ r) := by
    have hcont : Continuous (fun x : ℝ => x ^ r) :=
      Real.continuous_rpow_const (by linarith : 0 ≤ r)
    exact (hcont.measurable).comp (Measurable.norm hA1)
  have hpt : ∀ ω : ℕ → Fin 3,
      ‖A (decodePrimeState ω)‖ ^ r ≤ (2 : ℝ) ^ r * (‖A (decodePrimeState ω) - 1‖ ^ r + 1) := by
    intro ω
    exact norm_rpow_le_two (A (decodePrimeState ω)) (by linarith)
  have hpt2 : ∀ ω : ℕ → Fin 3,
      ‖A (decodePrimeState ω) - 1‖ ^ r ≤ (2 : ℝ) ^ r * (‖A (decodePrimeState ω)‖ ^ r + 1) := by
    intro ω
    exact norm_rpow_sub_one_le_two (A (decodePrimeState ω)) (by linarith)
  let f : (ℕ → Fin 3) → ℝ≥0∞ := fun ω => ENNReal.ofReal (‖A (decodePrimeState ω)‖ ^ r)
  let g : (ℕ → Fin 3) → ℝ≥0∞ := fun ω => ENNReal.ofReal (‖A (decodePrimeState ω) - 1‖ ^ r)
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ r)
  have hc0 : 0 < (2 : ℝ) ^ r := by positivity
  have hcne : c ≠ 0 := by
    dsimp [c]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hc0)
  have hgmeas : Measurable (fun ω : ℕ → Fin 3 => g ω) := by
    dsimp [g]
    exact ENNReal.continuous_ofReal.measurable.comp hpowA1
  have hfmeas : Measurable (fun ω : ℕ → Fin 3 => f ω) := by
    dsimp [f]
    exact ENNReal.continuous_ofReal.measurable.comp hpowA
  have hptE1 : ∀ ω, f ω ≤ c * (g ω + 1) := by
    intro ω
    dsimp [c, f, g]
    have h := hpt ω
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ r * (‖A (decodePrimeState ω) - 1‖ ^ r + 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ r) * (ENNReal.ofReal (‖A (decodePrimeState ω) - 1‖ ^ r) + 1) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ r)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ ‖A (decodePrimeState ω) - 1‖ ^ r)
        (by norm_num : (0 : ℝ) ≤ 1)]
      simp
    exact (ENNReal.ofReal_le_ofReal h).trans_eq h1
  have hptE2 : ∀ ω, g ω ≤ c * (f ω + 1) := by
    intro ω
    dsimp [c, f, g]
    have h := hpt2 ω
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ r * (‖A (decodePrimeState ω)‖ ^ r + 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ r) * (ENNReal.ofReal (‖A (decodePrimeState ω)‖ ^ r) + 1) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ r)]
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ ‖A (decodePrimeState ω)‖ ^ r)
        (by norm_num : (0 : ℝ) ≤ 1)]
      simp
    exact (ENNReal.ofReal_le_ofReal h).trans_eq h1
  have hmono' : (∫⁻ ω, f ω ∂μ) ≤ ∫⁻ ω, c * (g ω + 1) ∂μ :=
    lintegral_mono (fun ω => hptE1 ω)
  have hmono2 : (∫⁻ ω, g ω ∂μ) ≤ ∫⁻ ω, c * (f ω + 1) ∂μ :=
    lintegral_mono (fun ω => hptE2 ω)
  have hcalc : (∫⁻ ω, c * (g ω + 1) ∂μ) = c * ((∫⁻ ω, g ω ∂μ) + 1) := by
    calc
      (∫⁻ ω, c * (g ω + 1) ∂μ) = c * (∫⁻ ω, (g ω + 1) ∂μ) := by
        exact lintegral_const_mul c (hgmeas.add measurable_const)
      _ = c * ((∫⁻ ω, g ω ∂μ) + (∫⁻ ω, (1 : ℝ≥0∞) ∂μ)) := by
        congr 1
        simp [add_comm]
      _ = c * ((∫⁻ ω, g ω ∂μ) + 1) := by
        congr 1
        have h1 : (∫⁻ ω, (1 : ℝ≥0∞) ∂μ) = 1 := by
          rw [lintegral_const]
          rw [measure_univ]
          simp
        rw [h1]
  have hcR : c.toReal = (2 : ℝ) ^ r := by
    dsimp [c]
    exact ENNReal.toReal_ofReal hc0.le
  by_cases htop : (∫⁻ ω, f ω ∂μ) = ⊤
  · -- the "junk" case: the L^r norm of A is 0 and the right side is nonnegative
    have htopf : (∫⁻ ω, f ω ∂μ) = ⊤ := htop
    have hzeroA : ∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂μ = 0 := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all μ
          (fun ω => Real.rpow_nonneg (norm_nonneg (A (decodePrimeState ω))) r))
          (show AEStronglyMeasurable (fun ω : ℕ → Fin 3 => ‖A (decodePrimeState ω)‖ ^ r) μ
            from hpowA.aestronglyMeasurable)]
      simp [f, htopf]
    rw [modelNorm]
    rw [hzeroA]
    have hrne : 1 / r ≠ 0 := by positivity
    rw [Real.zero_rpow hrne]
    have hnn : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) := by
      unfold modelNorm
      exact Real.rpow_nonneg (MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg (norm_nonneg
        (A (decodePrimeState ω) - 1)) r)) _
    linarith
  · -- the finite case: the L^r norm of A is a genuine average
    have htopf : (∫⁻ ω, f ω ∂μ) ≠ ⊤ := htop
    have hcalc' : (∫⁻ ω, c * (f ω + 1) ∂μ) = c * ((∫⁻ ω, f ω ∂μ) + 1) := by
      calc
        (∫⁻ ω, c * (f ω + 1) ∂μ) = c * (∫⁻ ω, (f ω + 1) ∂μ) := by
          exact lintegral_const_mul c (hfmeas.add measurable_const)
        _ = c * ((∫⁻ ω, f ω ∂μ) + (∫⁻ ω, (1 : ℝ≥0∞) ∂μ)) := by
          congr 1
          simp [add_comm]
        _ = c * ((∫⁻ ω, f ω ∂μ) + 1) := by
          congr 1
          have h1 : (∫⁻ ω, (1 : ℝ≥0∞) ∂μ) = 1 := by
            rw [lintegral_const]
            rw [measure_univ]
            simp
          rw [h1]
    have htopg : (∫⁻ ω, g ω ∂μ) ≠ ⊤ := by
      -- ∫⁻ f < ∞ and g ≤ c(f + 1) give ∫⁻ g < ∞
      intro hg
      have hle : (∫⁻ ω, g ω ∂μ) ≤ ∫⁻ ω, c * (f ω + 1) ∂μ := hmono2
      have htop' : (∫⁻ ω, c * (f ω + 1) ∂μ) = ⊤ := top_le_iff.mp (by simpa [hg] using hle)
      have hfin : c * ((∫⁻ ω, f ω ∂μ) + 1) ≠ ⊤ :=
        ENNReal.mul_ne_top (by dsimp [c]; exact ENNReal.ofReal_ne_top)
          (ENNReal.add_ne_top.mpr ⟨htopf, by norm_num⟩)
      exact absurd (hcalc' ▸ htop') hfin
    have hint : (∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂μ) ≤
        (2 : ℝ) ^ r * ((∫ ω, ‖A (decodePrimeState ω) - 1‖ ^ r ∂μ) + 1) := by
      have hto : (∫⁻ ω, f ω ∂μ).toReal ≤ c.toReal * ((∫⁻ ω, g ω ∂μ).toReal + 1) := by
        have hle1 : (∫⁻ ω, f ω ∂μ).toReal ≤ (∫⁻ ω, c * (g ω + 1) ∂μ).toReal := by
          exact ENNReal.toReal_mono (by
            rw [hcalc]
            exact ENNReal.mul_ne_top (by dsimp [c]; exact ENNReal.ofReal_ne_top)
              (ENNReal.add_ne_top.mpr ⟨htopg, by norm_num⟩))
              hmono'
        calc
          (∫⁻ ω, f ω ∂μ).toReal ≤ (∫⁻ ω, c * (g ω + 1) ∂μ).toReal := hle1
          _ = (c * ((∫⁻ ω, g ω ∂μ) + 1)).toReal := by rw [hcalc]
          _ ≤ c.toReal * ((∫⁻ ω, g ω ∂μ).toReal + 1) := by
            rw [ENNReal.toReal_mul]
            rw [ENNReal.toReal_add htopg (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
            simp [ENNReal.toReal_one]
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all μ
          (fun ω => Real.rpow_nonneg (norm_nonneg (A (decodePrimeState ω))) r))
          (show AEStronglyMeasurable (fun ω : ℕ → Fin 3 => ‖A (decodePrimeState ω)‖ ^ r) μ
            from hpowA.aestronglyMeasurable),
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all μ
          (fun ω => Real.rpow_nonneg (norm_nonneg (A (decodePrimeState ω) - 1)) r))
          (show AEStronglyMeasurable (fun ω : ℕ → Fin 3 => ‖A (decodePrimeState ω) - 1‖ ^ r) μ
            from hpowA1.aestronglyMeasurable)]
      simpa [f, g, hcR] using hto
    have hmain : modelNorm nu S eta hnu heta r A ≤
        ((2 : ℝ) ^ r * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1)) ^ (1 / r) := by
      unfold modelNorm
      have hbase0 : 0 ≤ ∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂μ := by
        exact MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg
          (norm_nonneg (A (decodePrimeState ω))) r)
      have hrpos : 0 < r := by linarith
      apply Real.rpow_le_rpow hbase0 _ (by positivity : 0 ≤ 1 / r)
      have hid : (∫ ω, ‖A (decodePrimeState ω) - 1‖ ^ r ∂μ) =
          modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r := by
        unfold modelNorm
        have hx0 : 0 ≤ ∫ ω, ‖(fun xi => A xi - 1) (decodePrimeState ω)‖ ^ r ∂μ := by
          exact MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg
            (norm_nonneg (A (decodePrimeState ω) - 1)) r)
        rw [← Real.rpow_mul hx0]
        have hrne : r ≠ 0 := by linarith
        have he : (1 / r) * r = 1 := by field_simp [hrne]
        rw [he, Real.rpow_one]
      convert hint using 1
      rw [hid]
      have hcoll : (((modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r) ^ (1 / r)) ^ r) =
          modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r := by
        have hX : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r := by
          exact Real.rpow_nonneg (Real.rpow_nonneg
            (MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg
              (norm_nonneg (A (decodePrimeState ω) - 1)) r)) (1 / r)) r
        rw [← Real.rpow_mul hX]
        have hrne2 : r ≠ 0 := by linarith
        have he2 : (1 / r) * r = 1 := by field_simp [hrne2]
        rw [he2, Real.rpow_one]
      rw [hcoll]
    have hsub : ((2 : ℝ) ^ r * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1)) ^
      (1 / r) ≤
        2 * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) + 1) := by
      have hX : 0 ≤ ((∫ ω, ‖A (decodePrimeState ω) - 1‖ ^ r ∂μ) ^ (1 / r)) ^ r := by
        exact Real.rpow_nonneg (Real.rpow_nonneg
          (MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg
            (norm_nonneg (A (decodePrimeState ω) - 1)) r)) (1 / r)) r
      have hM0 : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r := by
        unfold modelNorm
        exact hX
      have hb0 : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1 := by linarith
      have hrne : r ≠ 0 := by linarith
      have hr1 : r * (1 / r) = 1 := by field_simp [hrne]
      have hmul : ((2 : ℝ) ^ r * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1)) ^
        (1 / r) =
          ((2 : ℝ) ^ r) ^ (1 / r) * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1) ^
            (1 / r) :=
        Real.mul_rpow (x := (2 : ℝ) ^ r)
          (y := modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1) (z := (1 / r))
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r) hb0
      have hp : ((2 : ℝ) ^ r) ^ (1 / r) = (2 : ℝ) ^ (r * (1 / r)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (2 : ℝ) ^ (r * (1 / r)) = 2 := by
        rw [hr1, Real.rpow_one]
      have hM0' : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) := by
        unfold modelNorm
        exact Real.rpow_nonneg (MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg
          (norm_nonneg (A (decodePrimeState ω) - 1)) r)) (1 / r)
      have h3 : (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1) ^ (1 / r) ≤
          modelNorm nu S eta hnu heta r (fun xi => A xi - 1) + 1 := by
        have hc : 0 ≤ 1 / r := by positivity
        have hc1 : 1 / r ≤ 1 := (div_le_iff₀ (by linarith : 0 < r)).mpr (by simpa using hr)
        have hXp : 0 ≤ modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r :=
          Real.rpow_nonneg hM0' r
        have hmeas := Real.rpow_add_le_add_rpow hXp (by norm_num : (0 : ℝ) ≤ 1) hc hc1
        have hc' : (1 : ℝ) ^ (1 / r) = 1 := Real.one_rpow (1 / r)
        have hc'' : (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r) ^ (1 / r) =
            modelNorm nu S eta hnu heta r (fun xi => A xi - 1) := by
          rw [← Real.rpow_mul (by simpa using hM0' : 0 ≤ modelNorm nu S eta hnu heta r 
            (fun xi => A xi - 1))]
          have he3 : r * (1 / r) = 1 := by field_simp [hrne]
          rw [he3, Real.rpow_one]
        exact hmeas.trans (by
          rw [hc'', hc'])
      calc
        ((2 : ℝ) ^ r * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1)) ^ (1 / r)
            = ((2 : ℝ) ^ r) ^ (1 / r) * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1)
              ^ (1 / r) := hmul
        _ = (2 : ℝ) ^ (r * (1 / r)) * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1) ^
          (1 / r) := by rw [hp]
        _ = 2 * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) ^ r + 1) ^ (1 / r) := by rw [h2]
        _ ≤ 2 * (modelNorm nu S eta hnu heta r (fun xi => A xi - 1) + 1) := by
          exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    exact hmain.trans hsub

/-! ### The block-product norm -/

/-- The block product `𝒯_i` has `r`-norm bounded by a
constant depending only on `r`, uniformly over bands, forms, states and either zero-mass law. -/
theorem blockRelative_modelNorm_le (hRP : RamanujanPetersson) (r : ℝ)
    (hr : r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HolomorphicNewform) (eta : ℕ → ℂ)
      (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) (J : ℕ),
      ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
        ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
          ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
            modelNorm nu (badPrimes f) eta hnu heta r
                (fun xi : ℕ → ℂ =>
                  ((blockRelative (retainedCount D j i) (blockDegree D)
                      (fun s => (finitePolynomialEval
                        (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
                          (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
                        (multiplicativeState xi)).re) : ℝ) : ℂ)) ≤ C := by
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hr0 : 0 < r := by linarith
  obtain ⟨C₁, hC₁pos, hC₁⟩ := blockRelative_sub_one_modelNorm_le hRP r hr
  refine ⟨2 * (C₁ + 1), by positivity, ?_⟩
  intro f eta heta J
  obtain ⟨D₀, hD₀⟩ := hC₁ f eta heta J
  refine ⟨D₀, ?_⟩
  intro D hD j i hband nu hlaw hnu
  have hA : Measurable (fun ω : ℕ → Fin 3 =>
      ((blockRelative (retainedCount D j i) (blockDegree D)
        (fun s => (finitePolynomialEval
          (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
            (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState (decodePrimeState ω))).re) : ℝ) : ℂ)) := by
    have hf1 : ∀ s : ℕ, Measurable (fun ω : ℕ → Fin 3 =>
        (finitePolynomialEval
          (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
            (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState (decodePrimeState ω))).re) := fun s =>
      measurable_blockPolynomial_re f (badPrimes f) D J j i s
    have hfin : ∀ (R : ℕ) (k : ℕ → ℕ), Measurable (fun ω : ℕ → Fin 3 =>
        blockRelative R k (fun s => (finitePolynomialEval
          (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
            (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState (decodePrimeState ω))).re)) := by
      intro R k
      unfold blockRelative
      refine Finset.measurable_prod (Finset.range R) ?_
      intro s hs
      have hq : Measurable (fun ω : ℕ → Fin 3 =>
          (finitePolynomialEval
            (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
              (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
            (multiplicativeState (decodePrimeState ω))).re) := hf1 s
      have hexp : Measurable (fun ω : ℕ → Fin 3 => ((Real.exp
          (finitePolynomialEval
            (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
              (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
            (multiplicativeState (decodePrimeState ω))).re) : ℝ)) :=
        (Real.continuous_exp.measurable).comp hq
      have hts : Measurable (fun ω : ℕ → Fin 3 => (taylorSum (k s)
          (-(finitePolynomialEval
            (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
              (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
            (multiplicativeState (decodePrimeState ω))).re))) := by
        unfold taylorSum
        refine Finset.measurable_sum (Finset.range (k s + 1)) ?_
        intro a ha
        have hpow : Measurable (fun ω : ℕ → Fin 3 =>
            (-(finitePolynomialEval
              (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
                (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
              (multiplicativeState (decodePrimeState ω))).re) ^ a) :=
          Measurable.pow (Measurable.neg hq) measurable_const
        have hfac : Measurable (fun ω : ℕ → Fin 3 => ((Nat.factorial a : ℝ)⁻¹)) := measurable_const
        convert hpow.mul hfac using 1
        ext ω
        simp [div_eq_mul_inv]
      exact Measurable.mul hexp hts
    exact (Complex.continuous_ofReal.measurable).comp (hfin (retainedCount D j i) (blockDegree D))
  -- the norm identity: A = blockRelative-value as complex
  let Aω : (ℕ → ℂ) → ℂ := fun xi => ((blockRelative (retainedCount D j i) (blockDegree D)
    (fun s => (finitePolynomialEval
      (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
      (multiplicativeState xi)).re) : ℝ) : ℂ)
  have hbound : modelNorm nu (badPrimes f) eta hnu heta r (fun xi => Aω xi - 1) ≤ C₁ := by
    have hb := hD₀ D hD j i hband nu hlaw hnu
    have hK : 0 ≤ (stopDegree j i : ℝ) := by exact_mod_cast (Nat.zero_le (stopDegree j i))
    have he : Real.exp (-(stopDegree j i : ℝ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc
      modelNorm nu (badPrimes f) eta hnu heta r (fun xi => Aω xi - 1)
          ≤ C₁ * Real.exp (-(stopDegree j i : ℝ) / 2) := by simpa [Aω] using hb
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left he hC₁pos.le
      _ = C₁ := by rw [mul_one]
  have hmain := modelNorm_le_two_add_one nu (badPrimes f) eta hnu heta hr1 Aω hA
  calc
    modelNorm nu (badPrimes f) eta hnu heta r (fun xi : ℕ → ℂ =>
      ((blockRelative (retainedCount D j i) (blockDegree D)
        (fun s => (finitePolynomialEval
          (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
            (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState xi)).re) : ℝ) : ℂ)) ≤
        2 * (modelNorm nu (badPrimes f) eta hnu heta r (fun xi => Aω xi - 1) + 1) := by
      simpa [Aω] using hmain
    _ ≤ 2 * (C₁ + 1) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) (by norm_num)
    _ = 2 * (C₁ + 1) := rfl

/-! ### The finite half-ratio norm -/

/-- For a prime `p`, a state `z ∈ {-1, 0, 1}` and `Re s > 0`, `|z p^{-s}| < 1`. -/
private theorem norm_state_mul_cpow_lt_one_of_re_pos {p : ℕ} (hp : p.Prime) {z : ℂ}
    (hz : z ∈ ({-1, 0, 1} : Set ℂ)) {s : ℂ} (hs : 0 < s.re) :
    ‖z * (p : ℂ) ^ (-s)‖ < 1 := by
  have hz1 : ‖z‖ ≤ 1 := by rcases hz with rfl | rfl | rfl <;> simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hcp : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  rw [norm_mul]
  calc ‖z‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
        mul_le_mul_of_nonneg_right hz1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hcp

/-- `exp (log_E L_p(s, z)) = Q_{f,p}(z p^{-s})⁻¹` for a prime `p`, a state `z ∈ {-1, 0, 1}`
and complex `s` with `Re s > 0` (Deligne's bound from `hRP`). -/
private theorem exp_localEulerLogSeries_of_re_pos (hRP : RamanujanPetersson)
    (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : z ∈ ({-1, 0, 1} : Set ℂ)) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (localEulerLogSeries f p z s) =
      ((reciprocalLocalPolynomial f p).eval (z * (p : ℂ) ^ (-s)))⁻¹ :=
  exp_localEulerLogSeries f p
    (norm_satakeAlpha_mul_lt_one hRP f hp (norm_state_mul_cpow_lt_one_of_re_pos hp hz hs))
    (norm_satakeBeta_mul_lt_one hRP f hp (norm_state_mul_cpow_lt_one_of_re_pos hp hz hs))

/-- `|exp (X / 2)|² = |exp X|`. -/
private theorem norm_exp_half_mul_sq (X : ℂ) :
    ‖Complex.exp ((1 / 2 : ℂ) * X)‖ ^ 2 = ‖Complex.exp X‖ := by
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp [Complex.mul_re]

/-- `|L_H(s)_E^{1/2}|² = |L_H(s)|` at allowed states, for complex `s` with `Re s > 0`. -/
private theorem norm_finiteEulerHalf_sq (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S H : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ}
    (hξ : ∀ p ∈ H, ξ p ∈ ({-1, 0, 1} : Set ℂ)) {s : ℂ} (hs : 0 < s.re) :
    ‖finiteEulerHalf f S H eta ξ s‖ ^ 2 = ‖finiteEuler f S H eta ξ s‖ := by
  unfold finiteEulerHalf finiteEuler fixedEulerHalf eulerHalfPower goodEulerLog
  rw [norm_mul, mul_pow, norm_exp_half_mul_sq, norm_exp_half_mul_sq, Complex.exp_sum,
    Complex.exp_sum, ← norm_mul]
  unfold fixedEulerFactor finiteGoodEuler
  congr 2
  · exact Finset.prod_congr rfl fun p hp => exp_localEulerLogSeries_of_re_pos hRP f (hS p hp)
      (heta p hp) hs
  · exact Finset.prod_congr rfl fun p hp => exp_localEulerLogSeries_of_re_pos hRP f (hH p hp)
      (hξ p hp) hs

/-- The finite half-ratio norm: for fixed `f`, class state `eta` and `r ≥ 2`
there is `C = C_{f,r}` such that the `L^r` norm of the Euler half power of the ratio is bounded
by `C (1 + |s₁ - s₂|/κ)^{2 + 4 r}`. -/
theorem finiteEulerHalf_ratio_modelNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (r : ℝ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Finset ℕ), (∀ p ∈ H, p.Prime ∧ p ∉ badPrimes f) →
      ∀ (κ : ℝ) (s₁ s₂ : ℂ), 0 < κ → κ ≤ 1 / 4 → 1 / 2 + κ ≤ s₁.re → 1 / 2 + κ ≤ s₂.re →
        ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
          ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
            modelNorm nu (badPrimes f) eta hnu heta r
                (fun xi : ℕ → ℂ =>
                  finiteEulerHalf f (badPrimes f) H eta xi s₁ /
                    finiteEulerHalf f (badPrimes f) H eta xi s₂) ≤
              C * (1 + ‖s₁ - s₂‖ / κ) ^ (2 + 4 * r) := by
  obtain ⟨C, hCpos, hCb⟩ := finiteEuler_ratio_modelNorm_le hRP f eta heta (r / 2) (by linarith)
  refine ⟨C ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hCpos _, ?_⟩
  intro H hH κ s₁ s₂ hκ hκ4 hs₁ hs₂ nu hlaw hnu
  have hS : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hHp : ∀ p ∈ H, p.Prime := fun p hp => (hH p hp).1
  have hre₁ : 0 < s₁.re := by linarith
  have hre₂ : 0 < s₂.re := by linarith
  have hr0 : 0 < r := by linarith
  -- pointwise: `|half₁/half₂|^r = |full₁/full₂|^{r/2}`
  have hpt : ∀ ω : ℕ → Fin 3,
      ‖finiteEulerHalf f (badPrimes f) H eta (decodePrimeState ω) s₁ /
          finiteEulerHalf f (badPrimes f) H eta (decodePrimeState ω) s₂‖ ^ r =
        ‖finiteEuler f (badPrimes f) H eta (decodePrimeState ω) s₁ /
          finiteEuler f (badPrimes f) H eta (decodePrimeState ω) s₂‖ ^ (r / 2) := by
    intro ω
    have hξ : ∀ p ∈ H, decodePrimeState ω p ∈ ({-1, 0, 1} : Set ℂ) :=
      fun p _ => decodePrimeState_mem_states ω p
    have hsq : ‖finiteEulerHalf f (badPrimes f) H eta (decodePrimeState ω) s₁ /
          finiteEulerHalf f (badPrimes f) H eta (decodePrimeState ω) s₂‖ ^ 2 =
        ‖finiteEuler f (badPrimes f) H eta (decodePrimeState ω) s₁ /
          finiteEuler f (badPrimes f) H eta (decodePrimeState ω) s₂‖ := by
      rw [norm_div, norm_div, div_pow, norm_finiteEulerHalf_sq hRP f hS heta hHp hξ hre₁,
        norm_finiteEulerHalf_sq hRP f hS heta hHp hξ hre₂]
    rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  -- the norm transfer `‖half‖_r = ‖full‖_{r/2}^{1/2}`
  have hnorm : modelNorm nu (badPrimes f) eta hnu heta r
        (fun xi : ℕ → ℂ =>
          finiteEulerHalf f (badPrimes f) H eta xi s₁ /
            finiteEulerHalf f (badPrimes f) H eta xi s₂) =
      modelNorm nu (badPrimes f) eta hnu heta (r / 2)
        (fun xi : ℕ → ℂ =>
          finiteEuler f (badPrimes f) H eta xi s₁ / finiteEuler f (badPrimes f) H eta xi s₂) ^
        (1 / 2 : ℝ) := by
    rw [modelNorm_def, modelNorm_def]
    simp_rw [hpt]
    rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    field_simp
  rw [hnorm]
  have hb := hCb H hH κ s₁ s₂ hκ hκ4 hs₁ hs₂ nu hlaw hnu
  have hx : 0 ≤ 1 + ‖s₁ - s₂‖ / κ := by positivity
  calc
    modelNorm nu (badPrimes f) eta hnu heta (r / 2)
          (fun xi : ℕ → ℂ =>
            finiteEuler f (badPrimes f) H eta xi s₁ / finiteEuler f (badPrimes f) H eta xi s₂) ^
          (1 / 2 : ℝ)
        ≤ (C * (1 + ‖s₁ - s₂‖ / κ) ^ (4 + 16 * (r / 2))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (modelNorm_nonneg _ _) hb (by norm_num)
    _ = C ^ (1 / 2 : ℝ) * (1 + ‖s₁ - s₂‖ / κ) ^ (2 + 4 * r) := by
      rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
      congr 2
      ring


end AnalyticRankExpDecay
