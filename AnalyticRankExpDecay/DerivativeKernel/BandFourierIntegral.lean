module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs
public import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation

import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.DerivativeKernel.BandKernelFourier
import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.Detector.BandTail
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.MonomialTruncation
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The band Fourier integral

Integrating the pointwise decay of `BandKernelFourier` against the weight `(1 + |t| L / j)^64`
bounds the weighted `L¹` norm of the Fourier transform of the band kernel. The second part of the
file collects facts about the integer prime model used for the centered detector in the actual
family (`FamilySums`, `CapWeight`): truncated sums of the polynomial profile, the model and
class numerators of the transfer profile, and elementary bounds on multiplicative states.

## Main results

* `integral_norm_fourierTransform_bandKernel_le`:
  `∫ |k̂_c(t)| (1 + |t| L / j)^64 dt ≤ C j e^{a_ρ j} u^{j - 64}`.
* `exists_norm_sum_polynomialProfile_le`: model-side truncation of the polynomial profile sum.
* `expectation_eq_modelNorm_sq`: the class-transfer expectation of `|A|²` is a squared model
  norm.
* `fullModelNumerator_polynomialTransferProfile_eq`,
  `fullClassNumerator_polynomialTransferProfile_eq`: the numerators of the transfer profile.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces) and §12.1 (the centered derivative estimate).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The elementary majorant behind the band Fourier integral: a value bounded by
`K min{1, (A/|t|)^67}` times `(1 + |t| B)^64` is at most `2 K (1 + A B)^64 (1 + (t/A)²)⁻¹`. -/
private lemma band_majorant_aux {K A B m t : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hB : 0 ≤ B)
    (ht : t ≠ 0) (hmt : m ≤ K * min 1 ((A / |t|) ^ 67)) :
    m * (1 + |t| * B) ^ 64 ≤ 2 * K * (1 + A * B) ^ 64 * (1 + (t / A) ^ 2)⁻¹ := by
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hsq : (t / A) ^ 2 = (|t| / A) ^ 2 := by rw [← sq_abs, abs_div, abs_of_pos hA]
  have hpos1 : 0 < 1 + (t / A) ^ 2 := by positivity
  have hAB : 0 ≤ 1 + A * B := by positivity
  rcases le_or_gt |t| A with hle | hgt
  · have hm1 : m ≤ K := by
      calc m ≤ K * min 1 ((A / |t|) ^ 67) := hmt
        _ ≤ K * 1 := by gcongr; exact min_le_left _ _
        _ = K := mul_one K
    have hpow : (1 + |t| * B) ^ 64 ≤ (1 + A * B) ^ 64 := by
      gcongr
    have hs1 : (|t| / A) ^ 2 ≤ 1 := by
      have : |t| / A ≤ 1 := (div_le_one hA).mpr hle
      have h0 : 0 ≤ |t| / A := by positivity
      nlinarith
    have hinv : 1 ≤ 2 * (1 + (t / A) ^ 2)⁻¹ := by
      rw [hsq] at hpos1 ⊢
      rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
      linarith
    calc m * (1 + |t| * B) ^ 64 ≤ K * (1 + A * B) ^ 64 :=
          mul_le_mul hm1 hpow (by positivity) hK
      _ = K * (1 + A * B) ^ 64 * 1 := by ring
      _ ≤ K * (1 + A * B) ^ 64 * (2 * (1 + (t / A) ^ 2)⁻¹) := by gcongr
      _ = 2 * K * (1 + A * B) ^ 64 * (1 + (t / A) ^ 2)⁻¹ := by ring
  · set s := |t| / A with hs
    have hs1 : 1 < s := (one_lt_div hA).mpr hgt
    have hspos : 0 < s := by linarith
    have hAt : A / |t| = s⁻¹ := by rw [hs, inv_div]
    have hm2 : m ≤ K * (s ^ 67)⁻¹ := by
      calc m ≤ K * min 1 ((A / |t|) ^ 67) := hmt
        _ ≤ K * (A / |t|) ^ 67 := by gcongr; exact min_le_right _ _
        _ = K * (s ^ 67)⁻¹ := by rw [hAt, inv_pow]
    have hlin : 1 + |t| * B ≤ s * (1 + A * B) := by
      have : |t| = s * A := by rw [hs]; field_simp
      rw [this]
      nlinarith
    have hpow : (1 + |t| * B) ^ 64 ≤ s ^ 64 * (1 + A * B) ^ 64 := by
      rw [← mul_pow]
      gcongr
    have hcube : (s ^ 3)⁻¹ ≤ 2 * (1 + (t / A) ^ 2)⁻¹ := by
      rw [hsq]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1.le (by norm_num)
      have h3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1.le
      nlinarith
    calc m * (1 + |t| * B) ^ 64 ≤ K * (s ^ 67)⁻¹ * (s ^ 64 * (1 + A * B) ^ 64) :=
          mul_le_mul hm2 hpow (by positivity) (by positivity)
      _ = K * (1 + A * B) ^ 64 * (s ^ 3)⁻¹ := by
          field_simp
      _ ≤ K * (1 + A * B) ^ 64 * (2 * (1 + (t / A) ^ 2)⁻¹) := by gcongr
      _ = 2 * K * (1 + A * B) ^ 64 * (1 + (t / A) ^ 2)⁻¹ := by ring

/-- Weighted band Fourier norm.

Fix `f`, `0 < a_e < a₀ < a₁ < a_f`, `0 < ρ ≤ ϱ`. There are `D₀` and `C > 0` such that for `D ≥ D₀`,
`J₀(f) ≤ j ≤ L/32`, `y ∈ [a_e, a_f]`, `u/2 ≤ w < u ≤ b` (`b = 1/16`) and `w c_- ≥ 1`, the function
`t ↦ |k̂_c(t)| (1 + |t| L / j)^64` is integrable and its integral is at most
`C j e^{a_ρ j} u^{j - 64}` (`k_c` the band kernel with `c = c_f(D, y)`, `c_- = c_f(D, a₀)`). -/
theorem integral_norm_fourierTransform_bandKernel_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (ρ : ℝ) (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ y : ℝ, y ∈ Set.Icc ae af →
        ∀ u w : ℝ, u / 2 ≤ w → w < u → u ≤ bandTop → 1 ≤ w * lowerLogScale f D a₀ →
          MeasureTheory.Integrable (fun t : ℝ =>
            ‖fourierTransform
                (fun x => bandKernel ρ D (logConductor f D y) (lowerLogScale f D a₀) u w j x) t‖ *
              (1 + |t| * logScale D / (j : ℝ)) ^ 64) ∧
          ∫ t : ℝ,
            ‖fourierTransform
                (fun x => bandKernel ρ D (logConductor f D y) (lowerLogScale f D a₀) u w j x) t‖ *
              (1 + |t| * logScale D / (j : ℝ)) ^ 64 ≤
            C * ((j : ℝ) * Real.exp (coefficientCost ρ * j) * u ^ ((j : ℤ) - 64)) := by
  obtain ⟨D₁, C, hCpos, hpt⟩ :=
    norm_fourierTransform_bandKernel_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f ρ hρ hρϱ
  obtain ⟨D₂, C₂, hsc⟩ := logConductor_sub_logScale_le f (af := af) hae
  refine ⟨max (max D₁ D₂) (Real.exp (2 * |C₂| + 2)),
    2 * Real.pi * C ^ 2 * (1 + 2 * C) ^ 64, by positivity, ?_⟩
  intro D hD j hj hjL y hy u w huw hwu hub hwc
  have hD₁ : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD₂ : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDe : Real.exp (2 * |C₂| + 2) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDe
  have hL : 2 * |C₂| + 2 ≤ logScale D := by
    unfold logScale
    rw [Real.le_log_iff_exp_le hDpos]
    exact hDe
  set L := logScale D with hLdef
  set cm := lowerLogScale f D a₀ with hcm
  have ha₀I : a₀ ∈ Set.Icc ae af := ⟨hea₀.le, (ha₀₁.trans ha₁f).le⟩
  have hcmL : |cm - L| ≤ C₂ := hsc D hD₂ a₀ ha₀I
  have hcm_ge : L / 2 ≤ cm := by
    have h1 := (abs_le.mp hcmL).1
    have h2 := le_abs_self C₂
    linarith
  have hcm1 : 1 ≤ cm := by linarith [abs_nonneg C₂]
  have hcmpos : 0 < cm := by linarith
  have hLle : L ≤ 2 * cm := by linarith
  have hLpos : 0 < L := by linarith [abs_nonneg C₂]
  have hj0 : 0 < (j : ℝ) := by
    have : (1 : ℝ) ≤ initialDerivativeOrder f := by
      unfold initialDerivativeOrder
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : (initialDerivativeOrder f : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hwpos : 0 < w := by
    by_contra hw
    push Not at hw
    have : w * cm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw hcmpos.le
    linarith
  have hupos : 0 < u := lt_trans hwpos hwu
  have hu1 : u ≤ 1 := le_trans hub (by unfold bandTop; norm_num)
  set E := Real.exp (coefficientCost ρ * j) with hE
  set k := fourierTransform
    (fun x => bandKernel ρ D (logConductor f D y) cm u w j x) with hk
  set K := C * (u * cm * E * u ^ j) with hK
  set A := C * j / (u * cm) with hA
  set B := L / j with hB
  have hKnn : 0 ≤ K := by positivity
  have hApos : 0 < A := by positivity
  have hBnn : 0 ≤ B := by positivity
  have hkc : Continuous k := continuous_fourierTransform _
  set G : ℝ → ℝ := fun t => 2 * K * (1 + A * B) ^ 64 * (1 + (t / A) ^ 2)⁻¹ with hG
  have hGint : MeasureTheory.Integrable G :=
    (integrable_inv_one_add_sq.comp_div hApos.ne').const_mul _
  have hGval : ∫ t, G t = 2 * K * (1 + A * B) ^ 64 * (A * Real.pi) := by
    rw [hG, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_div (fun t => (1 + t ^ 2)⁻¹) A,
      integral_univ_inv_one_add_sq, abs_of_pos hApos, smul_eq_mul]
  have hfeq : (fun t : ℝ => ‖k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64) =
      fun t => ‖k t‖ * (1 + |t| * B) ^ 64 := by
    funext t
    rw [hB, mul_div_assoc]
  have hbound : ∀ᵐ t ∂MeasureTheory.volume,
      ‖k t‖ * (1 + |t| * B) ^ 64 ≤ G t := by
    have hne : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t ht
    have hp := hpt D hD₁ j hj hjL y hy u w huw hwu hub hwc t ht
    have hAt : C * (j : ℝ) / (u * cm * |t|) = A / |t| := by
      rw [hA, div_div]
    rw [hAt] at hp
    refine band_majorant_aux hKnn hApos hBnn ht ?_
    calc ‖k t‖ ≤ C * (u * cm * E * u ^ j * min 1 ((A / |t|) ^ 67)) := hp
      _ = K * min 1 ((A / |t|) ^ 67) := by rw [hK]; ring
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ‖k t‖ * (1 + |t| * B) ^ 64) := by
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hint : MeasureTheory.Integrable (fun t : ℝ => ‖k t‖ * (1 + |t| * B) ^ 64) := by
    refine hGint.mono' hmeas ?_
    filter_upwards [hbound] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact ht
  refine ⟨by rw [hfeq]; exact hint, ?_⟩
  rw [hfeq]
  calc ∫ t, ‖k t‖ * (1 + |t| * B) ^ 64 ≤ ∫ t, G t :=
        MeasureTheory.integral_mono_ae hint hGint hbound
    _ = 2 * K * (1 + A * B) ^ 64 * (A * Real.pi) := hGval
    _ = 2 * Real.pi * C ^ 2 * ((j : ℝ) * E * u ^ j) * (1 + A * B) ^ 64 := by
        rw [hK, hA]
        field_simp
    _ ≤ 2 * Real.pi * C ^ 2 * ((j : ℝ) * E * u ^ j) * ((1 + 2 * C) ^ 64 * (u ^ 64)⁻¹) := by
        gcongr
        have hAB : A * B ≤ 2 * C / u := by
          rw [hA, hB]
          rw [show C * (j : ℝ) / (u * cm) * (L / j) = C * L / (u * cm) by
            field_simp]
          rw [div_le_div_iff₀ (by positivity) hupos]
          nlinarith [mul_pos hCpos hupos]
        have h1u : 1 ≤ 1 / u := by rw [le_div_iff₀ hupos]; linarith
        calc (1 + A * B) ^ 64 ≤ ((1 + 2 * C) / u) ^ 64 := by
              gcongr
              calc 1 + A * B ≤ 1 / u + 2 * C / u := by linarith
                _ = (1 + 2 * C) / u := by ring
          _ = (1 + 2 * C) ^ 64 * (u ^ 64)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    _ = 2 * Real.pi * C ^ 2 * (1 + 2 * C) ^ 64 *
          ((j : ℝ) * E * u ^ ((j : ℤ) - 64)) := by
        rw [zpow_sub₀ hupos.ne', zpow_natCast,
          show u ^ (64 : ℤ) = u ^ (64 : ℕ) from zpow_natCast u 64]
        field_simp

/-! ### The integer prime model for the centered detector in the actual family -/

open MeasureTheory Set

lemma multiplicativeState_congr_of_le (M : ℕ) {ξ ξ' : ℕ → ℂ}
    (h : ∀ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ξ p = ξ' p) {n : ℕ} (hn : n ≤ M) :
    multiplicativeState ξ n = multiplicativeState ξ' n :=
  multiplicativeState_congr_primeFactors fun p hp => h p (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega),
      Nat.prime_of_mem_primeFactors hp⟩)

lemma integerZeroMass_mem_Icc (f : HolomorphicNewform) :
    ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1 := by
  intro p hp _
  unfold integerZeroMass
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩

/-- The class-transfer integer expectation of `|A|²` is the squared integer-model norm. -/
lemma expectation_eq_modelNorm_sq (f : HolomorphicNewform) (s a : ℤ) (M : ℕ)
    (A : (ℕ → ℂ) → ℂ)
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ξ p = ξ' p) →
      A ξ = A ξ') :
    integerPrimeExpectation (badPrimes f) ((Finset.range (M + 1)).filter Nat.Prime)
        (progressionState (classModulus f) s a) (fun xi => ((‖A xi‖ ^ 2 : ℝ) : ℂ)) =
      ((modelNorm integerZeroMass (badPrimes f) (fixedClassState f s a)
        (integerZeroMass_mem_Icc f) (fixedClassState_mem f s a) 2 A ^ 2 : ℝ) : ℂ) := by
  set P := (Finset.range (M + 1)).filter Nat.Prime with hP
  unfold integerPrimeExpectation
  have hν : (fun p : ℕ => 1 / (p : ℝ)) = integerZeroMass := by
    funext p; simp [integerZeroMass]
  rw [hν]
  have hext : ∀ x, finitePrimeExtension (badPrimes f) (progressionState (classModulus f) s a) P x =
      finitePrimeExtension (badPrimes f) (fixedClassState f s a) P x := by
    intro x
    funext p
    unfold finitePrimeExtension
    split_ifs with h1 h2
    · rfl
    · unfold progressionState fixedClassState
      rw [ite_eq_left h2, ite_eq_left (dvd_classModulus_of_mem_badPrimes f h2)]
    · rfl
  have hstep : finitePrimeExpectation integerZeroMass (badPrimes f)
      (progressionState (classModulus f) s a) P (fun xi => ((‖A xi‖ ^ 2 : ℝ) : ℂ)) =
      finitePrimeExpectation integerZeroMass (badPrimes f) (fixedClassState f s a) P
        (fun xi => ((‖A xi‖ ^ 2 : ℝ) : ℂ)) := by
    unfold finitePrimeExpectation
    simp_rw [hext]
  rw [hstep, ← integral_primeModelMeasure_eq_finitePrimeExpectation integerZeroMass (badPrimes f)
    (fixedClassState f s a) (integerZeroMass_mem_Icc f) (fixedClassState_mem f s a) P
    (fun p hp => (Finset.mem_filter.mp hp).2) _ (fun ξ ξ' h => by simp only [hA ξ ξ' h])]
  rw [integral_complex_ofReal, modelNorm_def]
  congr 1
  have h0 : 0 ≤ ∫ ω, ‖A (decodePrimeState ω)‖ ^ (2 : ℝ) ∂(primeModelMeasure integerZeroMass
      (badPrimes f) (fixedClassState f s a) (integerZeroMass_mem_Icc f)
      (fixedClassState_mem f s a)) :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The monomial truncation error, restated for finite partial sums of any length `N ≥ 2Y`. -/
private lemma monomial_partial_sum_bound (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {ae a₀ af : ℝ}
    (hae : 0 < ae) (h0 : ae < a₀) (h1 : a₀ < af) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      ∀ y ∈ Set.Icc ae af, ∀ ξ : ℕ → ℂ, (∀ n, ‖ξ n‖ ≤ 1) →
      ∀ N : ℕ, 2 * numeratorLength f D a₀ ae af bandTop ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
                (n : ℝ) : ℝ) : ℂ) -
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af bandTop),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
                (n : ℝ) : ℝ) : ℂ) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af bandTop : ℝ)) : ℝ) : ℂ)‖ ≤
          C * D ^ C * Real.exp (-(logScale D ^ 2 / 4)) := by
  obtain ⟨D₀, C, hC0, hm⟩ := monomial_truncation_error_le hRP f hae h0 h1
  refine ⟨D₀, C, hC0, ?_⟩
  intro D hD m hm1 hm2 y hy ξ hξ N hN
  set Y := numeratorLength f D a₀ ae af bandTop with hY
  set ξ' : ℕ → ℂ := fun n => if n ≤ N then ξ n else 0 with hξ'
  have hξ'1 : ∀ n, ‖ξ' n‖ ≤ 1 := by
    intro n; simp only [hξ']; split_ifs
    · exact hξ n
    · simp
  have hb := hm D hD m hm1 hm2 bandTop (by unfold bandTop; norm_num) (by unfold bandTop; norm_num)
    y hy ξ' hξ'1
  set W : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
    (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
      (n : ℝ) : ℝ) : ℂ) with hW
  have htsum : (∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * ξ' (n + 1) *
        ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
          ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
          (n : ℝ) : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : n + 1 ≤ N := Finset.mem_range.mp hn
      simp only [hξ', ite_eq_left this]
    · intro n hn
      have : ¬ (n + 1 ≤ N) := by have := Finset.mem_range.not.mp hn; omega
      simp only [hξ', ite_eq_right this, mul_zero, zero_mul]
  have hcut : (∑ n ∈ Finset.Icc 1 (2 * Y),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ' n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
            (n : ℝ) : ℝ) : ℂ) *
          ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 (2 * Y),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) bandTop m
            (n : ℝ) : ℝ) : ℂ) *
          ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n ≤ N := le_trans (Finset.mem_Icc.mp hn).2 hN
    simp only [hξ', ite_eq_left this]
  rw [htsum, hcut] at hb
  exact hb

/-- Model-side truncation of the polynomial profile sum, for any partial length `N ≥ 2 Y_b`. -/
lemma exists_norm_sum_polynomialProfile_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {ae a₀ af : ℝ}
    (hae : 0 < ae) (h0 : ae < a₀) (h1 : a₀ < af) :
    ∃ D₀ C A : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ y ∈ Set.Icc ae af, ∀ ξ : ℕ → ℂ, (∀ n, ‖ξ n‖ ≤ 1) →
      ∀ N : ℕ, 2 * numeratorLength f D a₀ ae af bandTop ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                (lowerLogScale f D a₀) bandTop (n : ℝ) j -
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af bandTop),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                (lowerLogScale f D a₀) bandTop (n : ℝ) j *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af bandTop : ℝ)) : ℝ) : ℂ)‖ ≤
          C * Real.exp (coefficientCost orderFraction * j) * D ^ A *
            Real.exp (-(logScale D ^ 2 / 4)) := by
  have haf : ae ≤ af := by linarith
  have hϱ : 0 < orderFraction := by unfold orderFraction; positivity
  obtain ⟨Dm, Cm, hCm, hm⟩ := monomial_partial_sum_bound hRP f hae h0 h1
  obtain ⟨De, hcoef⟩ := sum_coefficientEnvelope_le f hae haf
  obtain ⟨Ce, hCe, hCeb⟩ := hcoef 0 hϱ le_rfl
  refine ⟨max (max Dm De) 2, Ce * Cm, Cm, by positivity, ?_⟩
  intro D hD j hj hjL y hy ξ hξ N hN
  have hDm : Dm ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDe : De ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD1 : 1 < D := by linarith [le_max_right (max Dm De) 2]
  have hD0 : 0 < D := by linarith
  set Y := numeratorLength f D a₀ ae af bandTop with hY
  set c := logConductor f D y with hc
  set I := Finset.range (degreeCutoff orderFraction j + 1) with hI
  set b : ℕ → ℂ := fun a => detectorMonomialCoeff orderFraction j a
    (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) with hb
  set Wm : ℕ → ℕ → ℂ := fun a n => ((monomialProfile (halfWeight f) c (lowerLogScale f D a₀)
    bandTop (j + 2 * a) (n : ℝ) : ℝ) : ℂ) with hWm
  set T : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
    (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hT
  set ψ : ℕ → ℂ := fun n => ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) with hψ
  have hexp : ∀ n : ℕ, polynomialProfile orderFraction D (halfWeight f) c
      (lowerLogScale f D a₀) bandTop (n : ℝ) j = ∑ a ∈ I, b a * Wm a n := fun n =>
    polynomialProfile_eq_sum _ _ _ _ _ _ _ _
  have hdiff : (∑ n ∈ Finset.Icc 1 N, T n * polynomialProfile orderFraction D (halfWeight f) c
        (lowerLogScale f D a₀) bandTop (n : ℝ) j -
      ∑ n ∈ Finset.Icc 1 (2 * Y), T n * polynomialProfile orderFraction D (halfWeight f) c
        (lowerLogScale f D a₀) bandTop (n : ℝ) j * ψ n) =
      ∑ a ∈ I, b a * (∑ n ∈ Finset.Icc 1 N, T n * Wm a n -
        ∑ n ∈ Finset.Icc 1 (2 * Y), T n * Wm a n * ψ n) := by
    simp_rw [hexp, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.Icc 1 N),
      Finset.sum_comm (s := Finset.Icc 1 (2 * Y))]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by ring
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by ring
  have hgoal : (∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              polynomialProfile orderFraction D (halfWeight f) c
                (lowerLogScale f D a₀) bandTop (n : ℝ) j -
          ∑ n ∈ Finset.Icc 1 (2 * Y),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              polynomialProfile orderFraction D (halfWeight f) c
                (lowerLogScale f D a₀) bandTop (n : ℝ) j *
              ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)) =
      ∑ a ∈ I, b a * (∑ n ∈ Finset.Icc 1 N, T n * Wm a n -
        ∑ n ∈ Finset.Icc 1 (2 * Y), T n * Wm a n * ψ n) := hdiff
  rw [hgoal]
  set E := Cm * D ^ Cm * Real.exp (-(logScale D ^ 2 / 4)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hmono : ∀ a ∈ I, ‖∑ n ∈ Finset.Icc 1 N, T n * Wm a n -
      ∑ n ∈ Finset.Icc 1 (2 * Y), T n * Wm a n * ψ n‖ ≤ E := by
    intro a ha
    obtain ⟨h268, hL, _⟩ :=
        le_add_two_mul_and_le_of_mem_range_degreeCutoff f hD1 hj hjL hϱ le_rfl a ha
    exact hm D hDm (j + 2 * a) h268 hL y hy ξ hξ N hN
  have hbsum : ∑ a ∈ I, ‖b a‖ ≤ Ce * Real.exp (coefficientCost orderFraction * j) := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hCeb D hDe j hj hjL)
    have h := norm_iteratedDeriv_detectorMonomialCoeff_le_envelope f hD0 hae orderFraction j a 0 hy
    rw [iteratedDeriv_zero] at h
    convert h using 2
    simp only [hb, conductorDisplacement, hc]
    push_cast
    ring_nf
  calc ‖∑ a ∈ I, b a * (∑ n ∈ Finset.Icc 1 N, T n * Wm a n -
        ∑ n ∈ Finset.Icc 1 (2 * Y), T n * Wm a n * ψ n)‖
      ≤ ∑ a ∈ I, ‖b a‖ * E := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmono a ha) (norm_nonneg _)
    _ = (∑ a ∈ I, ‖b a‖) * E := by rw [Finset.sum_mul]
    _ ≤ (Ce * Real.exp (coefficientCost orderFraction * j)) * E :=
        mul_le_mul_of_nonneg_right hbsum hE0
    _ = Ce * Cm * Real.exp (coefficientCost orderFraction * j) * D ^ Cm *
          Real.exp (-(logScale D ^ 2 / 4)) := by rw [hE]; ring

lemma finitePolynomialEval_smul_of_ne_zero (c : ℂ) (hc : c ≠ 0) (a : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (c • a) ξ = c * finitePolynomialEval a ξ := by
  unfold finitePolynomialEval
  rw [Finsupp.support_smul_eq hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- The model numerator of the polynomial transfer profile at a point of `[a₀, a₁]`. -/
lemma fullModelNumerator_polynomialTransferProfile_eq (f : HolomorphicNewform)
    {ae a₀ a₁ af : ℝ} (h0 : ae < a₀) (h1 : a₁ < af) (ρ D v : ℝ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc a₀ a₁) (xi : ℕ → ℂ) :
    fullModelNumerator f (numeratorLength f D a₀ ae af v : ℝ) t
        (polynomialTransferProfile f ρ D ae a₀ a₁ af v j) xi =
      ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          polynomialProfile ρ D (halfWeight f) (logConductor f D t) (lowerLogScale f D a₀) v
            (n : ℝ) j *
          ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ) := by
  unfold fullModelNumerator
  rw [natFloor_two_mul_natCast]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  unfold polynomialTransferProfile
  rw [transferLift_integer_coefficients h0 h1 _ ht hn0]
  ring

/-- The class numerator of the polynomial transfer profile at `r / D ∈ [a₀, a₁]`. -/
lemma fullClassNumerator_polynomialTransferProfile_eq (f : HolomorphicNewform)
    {ae a₀ a₁ af : ℝ} (h0 : ae < a₀) (h1 : a₁ < af) (ρ D v : ℝ) (j : ℕ) (s r : ℤ)
    (ht : (r : ℝ) / D ∈ Set.Icc a₀ a₁) :
    fullClassNumerator f D (numeratorLength f D a₀ ae af v : ℝ)
        (polynomialTransferProfile f ρ D ae a₀ a₁ af v j) s r =
      ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter (s * r) (n : ℤ) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          polynomialProfile ρ D (halfWeight f) (logConductor f D ((r : ℝ) / D))
            (lowerLogScale f D a₀) v (n : ℝ) j *
          ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ) := by
  unfold fullClassNumerator
  rw [natFloor_two_mul_natCast]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  unfold polynomialTransferProfile
  rw [transferLift_integer_coefficients h0 h1 _ ht hn0]
  ring

theorem numeratorLength_one_le (f : HolomorphicNewform) {D a₀ ae af v : ℝ}
    (hD : 1 < D) (hae : 0 < ae) (haf : ae ≤ af) :
    (1 : ℝ) ≤ (numeratorLength f D a₀ ae af v : ℝ) := by
  have hpos : 0 < extendedScale f D ae af := by
    unfold extendedScale
    have hcont : Continuous (fun y => conductorScale f D y) := by
      unfold conductorScale
      fun_prop
    have hbdd := (isCompact_Icc (a := ae) (b := af)).bddAbove_image
      (f := fun y => conductorScale f D y) hcont.continuousOn
    exact lt_of_lt_of_le (conductorScale_pos f (by linarith) hae)
      (le_csSup hbdd (mem_image_of_mem _ ⟨le_refl ae, haf⟩))
  have hL : 0 < logScale D := Real.log_pos hD
  have h1 : 1 ≤ numeratorLength f D a₀ ae af v := by
    unfold numeratorLength
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  exact_mod_cast h1

end AnalyticRankExpDecay

end
