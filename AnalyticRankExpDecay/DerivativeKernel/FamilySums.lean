module

public import AnalyticRankExpDecay.DerivativeKernel.BandFourierIntegral
public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.DerivativeKernel.CenteredDetector
import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.Detector.HeatReflection
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.Mollifier.FullModelFactorization
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NumberTheory.Divisors.Bounds
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# Sums over the actual family: numerics of the transfer

The centered detector in the actual family is transferred from the integer model by the
class-transfer theorem. This file checks its hypotheses: the model norm of the centered detector
with the finite numerator, the identification of the class-transfer sum over `r` with the sum over
the native averaging family, the admissibility of the data, and the numerical inequality
`𝓔(D, D^{1/128}, Y, 1/2048) · max {1, 𝓜}² ≤ D e^{-ϱ j}` for large `D`.

## Main results

* `exists_modelNorm_centeredDetector_le`: the model norm of the centered detector with finite
  numerator.
* `tsum_localClass_eq_sum_family`, `fixedLocalMollifier_mul_fullClassNumerator_eq`: the
  class-transfer sum is the family sum.
* `transferAdmissible_family`: admissibility of the transfer data.
* `transferError_mul_sq_le`: the numerical inequality.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.1 (the centered derivative
  estimate).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

private lemma norm_finitePolynomialEval_le_sum_of_norm_le_one (a : ℕ →₀ ℂ) {ξ : ℕ → ℂ}
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    ‖finitePolynomialEval a ξ‖ ≤ ∑ n ∈ a.support, ‖a n‖ := by
  unfold finitePolynomialEval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  calc ‖a n‖ * ‖ξ n‖ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (hξ n) (norm_nonneg _)
    _ = ‖a n‖ := mul_one _

/-- The integer-model norm of the centered polynomial detector with the finite numerator of the
class transfer, at every `t ∈ [a₀, a₁]`. -/
lemma exists_modelNorm_centeredDetector_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) :
    ∃ D₀ C C' A : ℝ, 0 < C ∧ 0 < C' ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 64 → ∀ t ∈ Set.Icc a₀ a₁,
        modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
            (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) 2
            (fun xi => fixedLocalMollifier (badPrimes f) (fun _ => 1)
                (((gammaNormalizer f D j : ℝ) : ℂ)⁻¹ •
                  fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j) xi *
              fullModelNumerator f (numeratorLength f D a₀ ae af bandTop : ℝ) t
                (polynomialTransferProfile f orderFraction D ae a₀ a₁ af bandTop j) xi - 1) ≤
          C * Real.exp (-(orderFraction * j / 2)) +
            (gammaNormalizer f D j)⁻¹ *
              (∑ n ∈ (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j).support,
                ‖fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j n‖) *
              (C' * Real.exp (coefficientCost orderFraction * j) * D ^ A *
                Real.exp (-(logScale D ^ 2 / 4))) := by
  have haf : ae ≤ af := by linarith
  obtain ⟨Dd, Cd, hCd, hdet⟩ :=
    centeredDetector_model_le hRP f s₀ r₀ ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f
  obtain ⟨Dp, Cp, Ap, hCp, hpoly⟩ := exists_norm_sum_polynomialProfile_le hRP f hae hea₀
      (lt_trans ha₀₁ ha₁f)
  obtain ⟨C₃, hC₃, hG⟩ := gammaNormalizer_bounds f
  refine ⟨max (max Dd Dp) 2, Cd + 1, Cp, Ap, by linarith, hCp, ?_⟩
  intro D hD j hj hjL t ht
  have hDd : Dd ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDp : Dp ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD1 : 1 < D := by linarith [le_max_right (max Dd Dp) 2]
  have hL : 0 < logScale D := Real.log_pos hD1
  have ht' : t ∈ Set.Icc ae af := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hjL32 : (j : ℝ) ≤ logScale D / 32 := by linarith
  have hGb := hG D j (by unfold modelShift; positivity)
    (by unfold modelShift; rw [div_le_iff₀ hL]; linarith)
  have hGpos : 0 < gammaNormalizer f D j := lt_of_lt_of_le (inv_pos.mpr hC₃) hGb.1
  set G := gammaNormalizer f D j with hGdef
  have hGne : ((G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  set FS := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hFS
  set Y := numeratorLength f D a₀ ae af bandTop with hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := numeratorLength_one_le f hD1 hae haf
  have hY0 : 0 < Y := by exact_mod_cast (lt_of_lt_of_le one_pos hY1)
  set W : ℕ → ℂ := fun n => polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
    (lowerLogScale f D a₀) bandTop (n : ℝ) j with hW
  set ψ : ℕ → ℂ := fun n => ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) with hψ
  set ε := Real.exp (-(orderFraction * j / 2)) with hε
  obtain ⟨N₀, hN₀⟩ := hdet D hDd j hj hjL t ht' (integerZeroMass_mem_Icc f)
    (fixedClassState_mem f s₀ r₀) ε (Real.exp_pos _)
  set N := max N₀ (2 * Y) with hN
  set Aξ : (ℕ → ℂ) → ℂ := fun xi => finitePolynomialEval FS (multiplicativeState xi) /
    ((G : ℝ) : ℂ) with hAξ
  set SN : (ℕ → ℂ) → ℂ := fun xi => ∑ n ∈ Finset.Icc 1 N,
    ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
      (n : ℂ) ^ (-(1 / 2 : ℂ)) * W n with hSN
  set Sc : (ℕ → ℂ) → ℂ := fun xi => ∑ n ∈ Finset.Icc 1 (2 * Y),
    ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * W n * ψ n with hSc
  have hF : (fun xi => fixedLocalMollifier (badPrimes f) (fun _ => 1)
      (((G : ℝ) : ℂ)⁻¹ • FS) xi *
        fullModelNumerator f (Y : ℝ) t
          (polynomialTransferProfile f orderFraction D ae a₀ a₁ af bandTop j) xi - 1) =
      (fun xi => Aξ xi * SN xi - 1) + (fun xi => Aξ xi * (Sc xi - SN xi)) := by
    funext xi
    simp only [Pi.add_apply]
    unfold fixedLocalMollifier
    rw [finitePolynomialEval_smul_of_ne_zero _ (inv_ne_zero hGne),
      fullModelNumerator_polynomialTransferProfile_eq f hea₀ ha₁f orderFraction D bandTop j ht xi]
    simp only [hAξ, hSc]
    rw [div_eq_inv_mul]
    ring
  rw [hF]
  -- finite dependence
  set M := max N (FS.support.sup id) with hM
  set T := (Finset.range (M + 1)).filter Nat.Prime with hT
  have hdepA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → Aξ ξ = Aξ ξ' := by
    intro ξ ξ' h
    simp only [hAξ]
    congr 1
    unfold finitePolynomialEval
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [multiplicativeState_congr_of_le M h
        (le_trans (show n ≤ FS.support.sup id from Finset.le_sup (f := id) hn) (le_max_right _ _))]
  have hdepN : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → SN ξ = SN ξ' := by
    intro ξ ξ' h
    simp only [hSN]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [multiplicativeState_congr_of_le M h (le_trans (Finset.mem_Icc.mp hn).2 (le_max_left _ _))]
  have hdepc : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → Sc ξ = Sc ξ' := by
    intro ξ ξ' h
    simp only [hSc]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [multiplicativeState_congr_of_le M h (le_trans (Finset.mem_Icc.mp hn).2
      (le_trans (le_max_right _ _) (le_max_left _ _)))]
  set μ := primeModelMeasure integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
    (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) with hμ
  have hm1 : MemLp (fun ω => (fun xi => Aξ xi * SN xi - 1) (decodePrimeState ω))
      (ENNReal.ofReal 2) μ :=
    memLp_decode_of_finiteDependence T (A := fun xi => Aξ xi * SN xi - 1) (fun ξ ξ' h => by
      show Aξ ξ * SN ξ - 1 = Aξ ξ' * SN ξ' - 1
      rw [hdepA ξ ξ' h, hdepN ξ ξ' h]) μ _
  have hm2 : MemLp (fun ω => (fun xi => Aξ xi * (Sc xi - SN xi)) (decodePrimeState ω))
      (ENNReal.ofReal 2) μ :=
    memLp_decode_of_finiteDependence T (A := fun xi => Aξ xi * (Sc xi - SN xi)) (fun ξ ξ' h => by
      show Aξ ξ * (Sc ξ - SN ξ) = Aξ ξ' * (Sc ξ' - SN ξ')
      rw [hdepA ξ ξ' h, hdepN ξ ξ' h, hdepc ξ ξ' h]) μ _
  refine (modelNorm_add_le (by norm_num) hm1 hm2).trans ?_
  set K₀ := G⁻¹ * ∑ n ∈ FS.support, ‖FS n‖ with hK₀
  set T₀ := Cp * Real.exp (coefficientCost orderFraction * j) * D ^ Ap *
    Real.exp (-(logScale D ^ 2 / 4)) with hT₀
  have hfirst : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
      (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) 2
      (fun xi => Aξ xi * SN xi - 1) ≤ Cd * ε + ε := hN₀ N (le_max_left _ _)
  have hpt : ∀ ω : ℕ → Fin 3, ‖Aξ (decodePrimeState ω) * (Sc (decodePrimeState ω) -
      SN (decodePrimeState ω))‖ ≤ ‖(((K₀ * T₀ : ℝ)) : ℂ)‖ := by
    intro ω
    set ξ := decodePrimeState ω with hξ
    have hmS : ∀ n, ‖multiplicativeState ξ n‖ ≤ 1 :=
      norm_multiplicativeState_le_one (fun p => norm_decodePrimeState_le_one ω p)
    have hA : ‖Aξ ξ‖ ≤ K₀ := by
      simp only [hAξ, hK₀]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGpos, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_finitePolynomialEval_le_sum_of_norm_le_one FS hmS)
          (inv_nonneg.mpr hGpos.le)
    have hSNeq : SN ξ = ∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
        multiplicativeState ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * W n := by
      simp only [hSN, natCast_cpow_neg_half]
    have hS : ‖Sc ξ - SN ξ‖ ≤ T₀ := by
      rw [norm_sub_rev, hSNeq]
      exact hpoly D hDp j hj hjL32 t ht' (multiplicativeState ξ) hmS N (le_max_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ K₀ * T₀)]
    exact mul_le_mul hA hS (norm_nonneg _) (by positivity)
  have hsecond : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
      (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) 2
      (fun xi => Aξ xi * (Sc xi - SN xi)) ≤ K₀ * T₀ := by
    have h := modelNorm_mono_ae (nu := integerZeroMass) (S := badPrimes f)
      (eta := fixedClassState f s₀ r₀) (hnu := integerZeroMass_mem_Icc f)
      (heta := fixedClassState_mem f s₀ r₀) (r := 2) (by norm_num)
      (A := fun xi => Aξ xi * (Sc xi - SN xi)) (B := fun _ => (((K₀ * T₀ : ℝ)) : ℂ))
      (integrable_const _) (Filter.Eventually.of_forall hpt)
    rw [modelNorm_const (by norm_num), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h
    exact h
  calc _ ≤ (Cd * ε + ε) + K₀ * T₀ := add_le_add hfirst hsecond
    _ = (Cd + 1) * ε + K₀ * T₀ := by ring
    _ = _ := by simp only [hK₀, hT₀]

private lemma natAbs_sign_mul {s r : ℤ} (hs : s = 1 ∨ s = -1) (hr : 0 ≤ r) :
    (s * r).natAbs = r.natAbs ∧ |((s * r : ℤ) : ℝ)| = (r : ℝ) := by
  rcases hs with rfl | rfl
  · simp [abs_of_nonneg (show (0 : ℝ) ≤ r by exact_mod_cast hr)]
  · simp [abs_of_nonneg (show (0 : ℝ) ≤ r by exact_mod_cast hr)]

private lemma mem_localClass {f : HolomorphicNewform} {s a Δ : ℤ} (hs : s = 1 ∨ s = -1)
    (hΔ : Δ ∈ localClass f s a) : s * (Δ.natAbs : ℤ) = Δ ∧ 0 < Δ.natAbs := by
  obtain ⟨r, hr0, _, _, rfl⟩ := hΔ
  have h := (natAbs_sign_mul (r := (r : ℤ)) hs (by positivity)).1
  rw [h]
  exact ⟨by simp, by simpa using hr0⟩

open scoped Classical in
/-- The class-transfer sum over `r ∈ ℕ` with `s r ∈ 𝒞_{f,s,a}` is the sum over the native
averaging family, for a weight supported in `[a₀, a₁]`. -/
lemma tsum_localClass_eq_sum_family (f : HolomorphicNewform) (s a : ℤ) (hs : s = 1 ∨ s = -1)
    {D a₀ a₁ : ℝ} (hD : 0 < D) (Φ : ℝ → ℝ) (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) (X : ℕ → ℝ) :
    (∑' r : ℕ, if s * (r : ℤ) ∈ localClass f s a then Φ ((r : ℝ) / D) * X r else 0) =
      ∑ Δ ∈ nativeAveragingFamily f s a D a₀ a₁, Φ (|(Δ : ℝ)| / D) * X Δ.natAbs := by
  classical
  set fam := nativeAveragingFamily f s a D a₀ a₁ with hfam
  set g : ℕ → ℝ := fun r => if s * (r : ℤ) ∈ localClass f s a then Φ ((r : ℝ) / D) * X r
    else 0 with hg
  have hmem : ∀ Δ ∈ fam, Δ ∈ localClass f s a ∧ a₀ * D ≤ |(Δ : ℝ)| ∧ |(Δ : ℝ)| ≤ a₁ * D := by
    intro Δ hΔ
    exact (Finset.mem_filter.mp hΔ).2
  have hterm : ∀ Δ ∈ fam, Φ (|(Δ : ℝ)| / D) * X Δ.natAbs = g Δ.natAbs := by
    intro Δ hΔ
    obtain ⟨hcl, _, _⟩ := hmem Δ hΔ
    obtain ⟨heq, _⟩ := mem_localClass hs hcl
    have habs : |(Δ : ℝ)| = ((Δ.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [hg, heq, ite_eq_left hcl, habs]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn Int.natAbs (fam : Set ℤ) := by
    intro Δ hΔ Δ' hΔ' h
    obtain ⟨e1, _⟩ := mem_localClass hs (hmem Δ hΔ).1
    obtain ⟨e2, _⟩ := mem_localClass hs (hmem Δ' hΔ').1
    rw [← e1, ← e2, h]
  rw [← Finset.sum_image (g := Int.natAbs) (f := g) hinj]
  apply tsum_eq_sum
  intro r hr
  change (if s * (r : ℤ) ∈ localClass f s a then Φ ((r : ℝ) / D) * X r else 0) = 0
  split_ifs with hcl
  · by_contra hne
    have hΦ : Φ ((r : ℝ) / D) ≠ 0 := left_ne_zero_of_mul hne
    have hsupp : (r : ℝ) / D ∈ Set.Icc a₀ a₁ := hΦI (subset_tsupport _ hΦ)
    obtain ⟨hnat, habs⟩ := natAbs_sign_mul (r := (r : ℤ)) hs (by positivity)
    have hr1 : a₀ * D ≤ (r : ℝ) := by
      have := hsupp.1; rwa [le_div_iff₀ hD] at this
    have hr2 : (r : ℝ) ≤ a₁ * D := by
      have := hsupp.2; rwa [div_le_iff₀ hD] at this
    apply hr
    refine Finset.mem_image.mpr ⟨s * (r : ℤ), ?_, by rw [hnat]; simp⟩
    rw [hfam]
    unfold nativeAveragingFamily
    rw [Finset.mem_filter, Finset.mem_Icc]
    have habs' : |((s * (r : ℤ) : ℤ) : ℝ)| = (r : ℝ) := by exact_mod_cast habs
    refine ⟨?_, hcl, by rw [habs']; exact hr1, by rw [habs']; exact hr2⟩
    have hle : |s * (r : ℤ)| ≤ ⌈a₁ * D⌉ := by
      have h1 : ((|s * (r : ℤ)| : ℤ) : ℝ) ≤ a₁ * D := by
        rw [Int.cast_abs]; push_cast at habs' ⊢; rw [habs']; exact hr2
      exact Int.cast_le.mp (le_trans h1 (Int.le_ceil _)) |>.trans (le_refl _)
    exact abs_le.mp hle
  · rfl

private lemma logConductor_natAbs (f : HolomorphicNewform) {D : ℝ} (hD : 0 < D) (Δ : ℤ) :
    logConductor f D (((Δ.natAbs : ℕ) : ℤ) / D) = nativeTwistLog f Δ := by
  unfold logConductor nativeTwistLog nativeTwistScale conductorScale
  congr 1
  have habs : |(Δ : ℝ)| = (((Δ.natAbs : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  field_simp

/-- The class-transfer summand at `r = |Δ|` is the summand of the target, for every `Δ` of the
native averaging family. -/
lemma fixedLocalMollifier_mul_fullClassNumerator_eq (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) {ae a₀ a₁ af : ℝ} (hea₀ : ae < a₀)
    (ha₁f : a₁ < af) {D : ℝ} (hD : 1 < D) (j : ℕ) (hG : 0 < gammaNormalizer f D j) {Δ : ℤ}
    (hΔ : Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁) :
    fixedLocalMollifier (badPrimes f) (fun _ => 1)
        (((gammaNormalizer f D j : ℝ) : ℂ)⁻¹ •
          fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
        (fun p : ℕ => quadraticCharacter (s₀ * ((Δ.natAbs : ℕ) : ℤ)) (p : ℤ)) *
      fullClassNumerator f D (numeratorLength f D a₀ ae af bandTop : ℝ)
        (polynomialTransferProfile f orderFraction D ae a₀ a₁ af bandTop j) s₀
        ((Δ.natAbs : ℕ) : ℤ) =
    ((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
        ((gammaNormalizer f D j : ℝ) : ℂ) *
      polynomialFinite f orderFraction D a₀ ae af bandTop j Δ := by
  classical
  have hD0 : 0 < D := by linarith
  obtain ⟨hcl, hlo, hhi⟩ := (Finset.mem_filter.mp hΔ).2
  obtain ⟨heq, _⟩ := mem_localClass hs hcl
  have habs : |(Δ : ℝ)| = (((Δ.natAbs : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have ht : (((Δ.natAbs : ℕ) : ℤ) : ℝ) / D ∈ Set.Icc a₀ a₁ := by
    rw [← habs]
    exact ⟨by rw [le_div_iff₀ hD0]; exact hlo, by rw [div_le_iff₀ hD0]; exact hhi⟩
  rw [fullClassNumerator_polynomialTransferProfile_eq f hea₀ ha₁f orderFraction D bandTop j s₀ _ ht,
    heq, logConductor_natAbs f hD0 Δ]
  set FS := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hFS
  have hGne : ((gammaNormalizer f D j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hev : finitePolynomialEval FS
      (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) =
      ((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) := by
    have hcongr : finitePolynomialEval FS (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) =
        finitePolynomialEval FS
          (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) := by
      unfold finitePolynomialEval
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (fullSquare_support_subset f _ _ D j hD n hn).1
      dsimp only
      rw [Mollifier.quadraticCharacter_natCast_eq_multiplicativeState Δ (by omega)]
    have him := (fullSquare_eval_nonneg f (badPrimes f) (fixedClassState f s₀ r₀) D j
      (fun p : ℕ => quadraticCharacter Δ (p : ℤ)) (fun p => im_quadraticCharacter_natCast Δ p)).1
    unfold fullSquareCharacterValue
    rw [← hFS, hcongr]
    exact (Complex.ext (by simp) (by rw [Complex.ofReal_im, him])).symm
  unfold fixedLocalMollifier polynomialFinite
  rw [finitePolynomialEval_smul_of_ne_zero _ (inv_ne_zero hGne), hev, div_eq_inv_mul, one_mul]
  ring

private lemma coprime_prod_of_mem_halfReciprocalPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (η : ℕ → ℂ)
    (σ X : ℝ) :
    ∀ n ∈ (halfReciprocalPolynomial f S η σ X).support, Nat.Coprime n (∏ p ∈ S, p) := by
  classical
  intro n hn
  let s : Finset ℕ := (Finset.Ico 1 (Nat.ceil X)).filter (fun n : ℕ => (n : ℝ) < X)
  let c : ℕ → ℂ := fun m =>
    ((Real.sqrt (fixedReciprocal f S η σ : ℝ) : ℝ) : ℂ) * halfReciprocalCoeff f S m *
      (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ)
  have hcoef0 : (halfReciprocalPolynomial f S η σ X) n ≠ 0 := Finsupp.mem_support_iff.mp hn
  dsimp [halfReciprocalPolynomial] at hcoef0
  have hext : (∑ j ∈ s, Finsupp.single j (c j)) n = if n ∈ s then c n else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  by_contra hcop
  apply hcoef0
  change (∑ j ∈ s, Finsupp.single j (c j)) n = 0
  rw [hext]
  split_ifs
  · simp only [c]
    unfold halfReciprocalCoeff
    rw [ite_eq_right (fun h => hcop h.2)]
    simp
  · rfl

private lemma coprime_badProduct_of_mem_fullSquare (f : HolomorphicNewform) (η : ℕ → ℂ) (D : ℝ)
    (j : ℕ) :
    ∀ n ∈ (fullSquare f (badPrimes f) η D j).support, Nat.Coprime n (badProduct f) := by
  intro n hn
  obtain ⟨m, hm, n', hn', _, _, rfl⟩ := dirichletConvolution_mem_support hn
  exact Nat.Coprime.mul_left (coprime_prod_of_mem_halfReciprocalPolynomial f _ η _ _ m hm)
    (coprime_prod_of_mem_halfReciprocalPolynomial f _ η _ _ n' hn')

private lemma one_le_divisorFunction_three {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ divisorFunction 3 n := by
  unfold divisorFunction
  rw [ite_eq_right (by omega)]
  apply Finset.card_pos.mpr
  refine ⟨fun i => if i = 0 then n else 1, ?_⟩
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun i => ?_, ?_⟩
  · split_ifs <;> omega
  · simp

private lemma divisorFunction_two_le_six (n : ℕ) : (divisorFunction 2 n : ℝ) ≤
    divisorFunction 6 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [divisorFunction]
  · have h := divisorFunction_mul_le 2 3 n
    have h3 := one_le_divisorFunction_three (n := n) hn
    have : divisorFunction 2 n ≤ divisorFunction 6 n := by
      calc divisorFunction 2 n = divisorFunction 2 n * 1 := by ring
        _ ≤ divisorFunction 2 n * divisorFunction 3 n := Nat.mul_le_mul_left _ h3
        _ ≤ divisorFunction (2 * 3) n := h
    exact_mod_cast this

lemma coefficientCost_le : coefficientCost orderFraction ≤ 1 / 320 := by
  have hϱ : 0 < orderFraction := by unfold orderFraction; positivity
  have h := envelopeCost_le_centralRadius_div_ten hϱ le_rfl
  have hsq : coefficientRadius orderFraction ≤ 1 := by
    unfold coefficientRadius
    exact Real.sqrt_le_one.mpr (by unfold orderFraction; norm_num)
  unfold envelopeCost at h
  unfold centralRadius at h
  nlinarith [sq_nonneg orderFraction]

/-- A fixed multiple of a power of `log D` is eventually at most `D^ε`. -/
private lemma exists_mul_log_pow_le_rpow (K : ℝ) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → K * Real.log D ^ B ≤ D ^ ε := by
  have h := isLittleO_log_rpow_rpow_atTop (B : ℝ) hε
  have h2 := h.bound (c := 1 / (|K| + 1)) (by positivity)
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp (h2.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨D₁, fun D hD => ?_⟩
  obtain ⟨hb, hD1⟩ := hD₁ D hD
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hb
  calc K * Real.log D ^ B ≤ (|K| + 1) * Real.log D ^ B :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg hlog _)
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * D ^ ε) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = D ^ ε := by field_simp

/-- Gaussian decay in `log D` beats every fixed power of `D`. -/
lemma exists_mul_rpow_exp_neg_log_sq_le_inv (K B : ℝ) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      K * D ^ B * Real.exp (-(Real.log D ^ 2 / 4)) ≤ D⁻¹ := by
  set K' := |K| + 1 with hK'
  have hK'1 : 1 ≤ K' := by linarith [abs_nonneg K]
  have hlK : 0 ≤ Real.log K' := Real.log_nonneg hK'1
  set L₀ := 4 * (|B| + 1) + 4 * Real.log K' + 1 with hL₀
  have hL₀1 : 1 ≤ L₀ := by linarith [abs_nonneg B]
  refine ⟨Real.exp L₀, by linarith [Real.add_one_le_exp L₀], fun D hD => ?_⟩
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  set L := Real.log D with hL
  have hLL : L₀ ≤ L := by rw [hL]; exact (Real.le_log_iff_exp_le hD0).mpr hD
  have hDB : D ^ B = Real.exp (B * L) := by rw [Real.rpow_def_of_pos hD0, mul_comm]
  have hDi : D⁻¹ = Real.exp (-L) := by rw [Real.exp_neg, hL, Real.exp_log hD0]
  have hK : K ≤ Real.exp (Real.log K') :=
      by rw [Real.exp_log (by linarith)]; linarith [le_abs_self K]
  have hkey : Real.log K' + B * L + -(L ^ 2 / 4) ≤ -L := by
    have h1 : L * L₀ ≤ L * L := mul_le_mul_of_nonneg_left hLL (by linarith)
    have hB : B * L ≤ |B| * L := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
    have h2 : Real.log K' ≤ L * Real.log K' := by nlinarith
    nlinarith
  calc K * D ^ B * Real.exp (-(Real.log D ^ 2 / 4))
      ≤ Real.exp (Real.log K') * D ^ B * Real.exp (-(L ^ 2 / 4)) := by
        gcongr
    _ = Real.exp (Real.log K' + B * L + -(L ^ 2 / 4)) := by
        rw [hDB, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hkey
    _ = D⁻¹ := hDi.symm

/-- The class-transfer admissibility `𝖠_{f,C,I^ext}` of the data of the centered detector:
`k = G⁻¹ M_full`, `H = 𝖧^P_{b,j}`, `U = D^{1/128}`, `N = Y_b`, `ε = 1/2048`. -/
lemma transferAdmissible_family (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) :
    ∃ Cad D₀ : ℝ, 0 < Cad ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 64 →
        TransferAdmissible f Cad (Set.Icc ae af) D (D ^ (1 / 128 : ℝ))
          (numeratorLength f D a₀ ae af bandTop : ℝ) (1 / 2048)
          (((gammaNormalizer f D j : ℝ) : ℂ)⁻¹ •
            fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
          (polynomialTransferProfile f orderFraction D ae a₀ a₁ af bandTop j) := by
  have haf : ae ≤ af := by linarith
  have hϱ : 0 < orderFraction := by unfold orderFraction; positivity
  obtain ⟨C₃, hC₃, hG⟩ := gammaNormalizer_bounds f
  obtain ⟨C₀, hFSb⟩ := exists_norm_fullSquare_le hRP f (badPrimes f) (fixedClassState f s₀ r₀)
    (fun _ => f.prime_of_mem_badPrimes)
  obtain ⟨Ds, Cs, hCs, hsemi⟩ :=
    transferSeminorm_polynomialTransferProfile_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f orderFraction hϱ
        le_rfl
  obtain ⟨Dn, Cn, hCn, hnum⟩ := two_mul_numeratorLength_le f hae hea₀ (lt_trans ha₀₁ ha₁f)
  obtain ⟨Dl, hDl⟩ := exists_mul_log_pow_le_rpow (Cn / 2) 2 (ε := 3 / 128) (by norm_num)
  set C₀' := max C₀ 0 with hC₀'
  refine ⟨C₃ * C₀' + 1, max (max (max Ds Dn) Dl) (max (Real.exp 16) (2 * Real.pi / ae + 2)),
    by positivity, ?_⟩
  intro D hD j hj hjL
  have hDs : Ds ≤ D := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hD
  have hDn : Dn ≤ D := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hD
  have hDl' : Dl ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD16 : Real.exp 16 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDpi : 2 * Real.pi / ae + 2 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hD1 : 1 < D := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (16 : ℝ)]) hD16
  have hD0 : 0 < D := by linarith
  have hL16 : 16 ≤ logScale D := by
    unfold logScale; exact (Real.le_log_iff_exp_le hD0).mpr hD16
  have hL : 0 < logScale D := by linarith
  have hjL32 : (j : ℝ) ≤ logScale D / 32 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hGb := hG D j (by unfold modelShift; positivity)
    (by unfold modelShift; rw [div_le_iff₀ hL]; linarith)
  have hGpos : 0 < gammaNormalizer f D j := lt_of_lt_of_le (inv_pos.mpr hC₃) hGb.1
  have hGinv : (gammaNormalizer f D j)⁻¹ ≤ C₃ := inv_le_of_inv_le₀ hC₃ hGb.1
  have hGne : ((gammaNormalizer f D j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  set FS := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hFS
  set Y := numeratorLength f D a₀ ae af bandTop with hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := numeratorLength_one_le f hD1 hae haf
  set U := D ^ (1 / 128 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hD1.le (by norm_num)
  have hUD : U ≤ D := by
    calc U ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
      _ = D := Real.rpow_one D
  have h2Y := hnum D hDn bandTop (by unfold bandTop; norm_num) (by unfold bandTop; norm_num)
  have hband : 1 - bandTop / 2 = 31 / 32 := by unfold bandTop; norm_num
  rw [hband] at h2Y
  have hlogc := hDl D hDl'
  have hUY : U * (Y : ℝ) ≤ D := by
    have hYb : (Y : ℝ) ≤ D ^ (31 / 32 : ℝ) * D ^ (3 / 128 : ℝ) := by
      have : (Y : ℝ) ≤ D ^ (31 / 32 : ℝ) * (Cn / 2 * logScale D ^ 2) := by
        unfold logScale at h2Y ⊢; nlinarith
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold logScale; exact hlogc
    calc U * (Y : ℝ) ≤ D ^ (1 / 128 : ℝ) * (D ^ (31 / 32 : ℝ) * D ^ (3 / 128 : ℝ)) :=
          mul_le_mul_of_nonneg_left hYb (by positivity)
      _ = D ^ ((1 / 128 : ℝ) + 31 / 32 + 3 / 128) := by
          rw [Real.rpow_add hD0, Real.rpow_add hD0]; ring
      _ = D := by norm_num
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hYD : (Y : ℝ) ≤ D := le_trans (le_mul_of_one_le_left (by linarith) hU1) hUY
  have hσ1 : 1 / 2 ≤ modelSigma D j := by
    unfold modelSigma modelShift; have : 0 ≤ (j : ℝ) / logScale D := by positivity
    linarith
  have hσ2 : modelSigma D j ≤ 1 := by
    unfold modelSigma modelShift
    have : (j : ℝ) / logScale D ≤ 1 / 64 := by rw [div_le_iff₀ hL]; linarith
    linarith
  have hlog2 : 1 ≤ Real.log (2 + Real.log D) := by
    rw [Real.le_log_iff_exp_le (by unfold logScale at hL; linarith)]
    have := Real.exp_one_lt_d9
    unfold logScale at hL16
    linarith
  have hlogprod : 1 ≤ Real.log D * Real.log (2 + Real.log D) := by
    unfold logScale at hL16; nlinarith
  have hc : ∀ y ∈ Set.Icc ae af, 0 < logConductor f D y :=
    logConductor_pos_of_mem f hae (by linarith)
  have hcmin : 0 < lowerLogScale f D a₀ := hc a₀ ⟨hea₀.le, by linarith⟩
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  have hv : (0 : ℝ) < bandTop := by unfold bandTop; norm_num
  refine ⟨isCompact_Icc, fun y hy => lt_of_lt_of_le hae hy.1, by positivity, hD16, hU1, hY1,
    hUD.trans hDD, hYD.trans hDD, hUY, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 1 / Real.log D ≤ 1 / 16 := by
      unfold logScale at hL16
      exact one_div_le_one_div_of_le (by norm_num) hL16
    linarith
  · intro u hu
    rw [Finsupp.support_smul_eq (inv_ne_zero hGne)] at hu
    obtain ⟨hu1, huU⟩ := fullSquare_support_subset f _ _ D j hD1 u hu
    exact ⟨by omega, huU, coprime_badProduct_of_mem_fullSquare f _ D j u hu⟩
  · intro u
    rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hGpos]
    have hb := hFSb D j hσ1 hσ2 u
    have hb' : ‖FS u‖ ≤ C₀' * (divisorFunction 2 u : ℝ) * (u : ℝ) ^ (-(modelSigma D j)) := by
      refine hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · have h0 : (divisorFunction 2 0 : ℝ) = 0 := by simp [divisorFunction]
      rw [h0, mul_zero, zero_mul] at hb'
      have : ‖FS 0‖ = 0 := le_antisymm hb' (norm_nonneg _)
      rw [this, mul_zero]
      have h6 : (divisorFunction 6 0 : ℝ) = 0 := by simp [divisorFunction]
      rw [h6]; simp
    · have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have hpow : (u : ℝ) ^ (-(modelSigma D j)) ≤ (u : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      have hd := divisorFunction_two_le_six u
      have hd0 : (0 : ℝ) ≤ divisorFunction 2 u := by positivity
      calc (gammaNormalizer f D j)⁻¹ * ‖FS u‖
          ≤ C₃ * (C₀' * (divisorFunction 2 u : ℝ) * (u : ℝ) ^ (-(modelSigma D j))) :=
            mul_le_mul hGinv hb' (norm_nonneg _) hC₃.le
        _ ≤ C₃ * (C₀' * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ))) := by
            gcongr
        _ = (C₃ * C₀') * 1 * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ (C₃ * C₀' + 1) * (Real.log D * Real.log (2 + Real.log D)) *
              (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)) := by
            gcongr
            linarith
        _ = (C₃ * C₀' + 1) * Real.log D * Real.log (2 + Real.log D) *
              (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · exact contDiff_transferLift_monomial f hD0 hae hea₀ ha₁f hc
      (fun c n => polynomialProfile orderFraction D (halfWeight f) c (lowerLogScale f D a₀) bandTop
        n j)
      (contDiffOn_polynomialProfile orderFraction D (halfWeight f) (lowerLogScale f D a₀)
        bandTop hκ hcmin hv j)
  · intro t x htx
    unfold polynomialTransferProfile
    refine transferLift_eq_zero_of_not_mem (by linarith) _ ?_
    rw [Set.mem_prod]
    exact htx
  · exact (hsemi D hDs j hj hjL32).1

/-- `𝓔(D, D^{1/128}, Y, 1/2048) · max{1, 𝓜}² ≤ D e^{-ϱ j}` for the lengths of the centered
detector, once `D` is large. -/
lemma transferError_mul_sq_le (Cn Cs : ℝ) (hCn : 0 < Cn) (hCs : 0 < Cs) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, (j : ℝ) ≤ logScale D / 64 → ∀ Y M : ℝ, 1 ≤ Y →
      D ^ (1 / 128 : ℝ) * Y ≤ D →
      2 * Y ≤ Cn * D ^ (31 / 32 : ℝ) * logScale D ^ 2 →
      M ≤ Cs * (1 + (j : ℝ)) ^ 44 * Real.exp (coefficientCost orderFraction * j) →
      transferError D (D ^ (1 / 128 : ℝ)) Y (1 / 2048) * (max 1 M) ^ 2 ≤
        D * Real.exp (-(orderFraction * j)) := by
  set K : ℝ := 2048 ^ 73 * (Cn / 2) * (Cs + 1) ^ 2 * 2 ^ 88 with hK
  obtain ⟨D₁, hD₁⟩ := exists_mul_log_pow_le_rpow K 70090 (ε := 1 / 100) (by norm_num)
  refine ⟨max D₁ (Real.exp 1), fun D hD j hjL Y M hY1 hUY hY hM => ?_⟩
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hD
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDe
  set L := Real.log D with hL
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hD0).mpr hDe
  have hLs : logScale D = L := rfl
  rw [hLs] at hjL hY
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hrp : ∀ x : ℝ, D ^ x = Real.exp (x * L) := fun x => by
    rw [Real.rpow_def_of_pos hD0, mul_comm]
  set U := D ^ (1 / 128 : ℝ) with hU
  have hU0 : 0 ≤ U := by positivity
  have hU2 : U ^ 2 = Real.exp (L / 64) := by
    rw [hU, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, hrp]; congr 1; ring
  have hUYp : (U * Y) ^ (2 * (1 / 2048 : ℝ)) ≤ Real.exp (L / 1024) := by
    calc (U * Y) ^ (2 * (1 / 2048 : ℝ)) ≤ D ^ (2 * (1 / 2048 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hUY (by norm_num)
      _ = Real.exp (L / 1024) := by rw [hrp]; congr 1; ring
  have hY' : Y ≤ Cn / 2 * Real.exp (31 / 32 * L) * L ^ 2 := by
    rw [hrp] at hY; linarith
  have ha := coefficientCost_le
  have ha0 : 0 ≤ coefficientCost orderFraction := by
    unfold coefficientCost orderFraction
    have : 0 ≤ Real.log (2 / Real.sqrt ((2 : ℝ) ^ (-(24 : ℤ)))) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have : Real.sqrt ((2 : ℝ) ^ (-(24 : ℤ))) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      linarith
    positivity
  have hM' : (max 1 M) ^ 2 ≤ (Cs + 1) ^ 2 * (2 * L) ^ 88 * Real.exp (L / 10240) := by
    have hX : 1 ≤ (1 + (j : ℝ)) ^ 44 * Real.exp (coefficientCost orderFraction * j) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
        (Real.one_le_exp (by positivity))
    have hmax : max 1 M ≤ (Cs + 1) * ((1 + (j : ℝ)) ^ 44 *
        Real.exp (coefficientCost orderFraction * j)) := by
      apply max_le
      · exact hX.trans (le_mul_of_one_le_left (by linarith) (by linarith))
      · rw [mul_assoc] at hM
        exact hM.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hm0 : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
    calc (max 1 M) ^ 2 ≤ ((Cs + 1) * ((1 + (j : ℝ)) ^ 44 *
          Real.exp (coefficientCost orderFraction * j))) ^ 2 := pow_le_pow_left₀ hm0 hmax 2
      _ = (Cs + 1) ^ 2 * ((1 + (j : ℝ)) ^ 2) ^ 44 *
          Real.exp (2 * (coefficientCost orderFraction * j)) := by
          rw [show 2 * (coefficientCost orderFraction * j) = coefficientCost orderFraction * j +
            coefficientCost orderFraction * j by ring, Real.exp_add]; ring
      _ ≤ (Cs + 1) ^ 2 * ((2 * L) ^ 2) ^ 44 * Real.exp (L / 10240) := by
          gcongr
          · linarith
          · calc 2 * (coefficientCost orderFraction * j) ≤ 2 * (1 / 320 * (L / 64)) := by
                  gcongr
              _ = L / 10240 := by ring
      _ = (Cs + 1) ^ 2 * (2 * L) ^ 88 * Real.exp (L / 10240) := by ring
  have hK0 : 0 ≤ K := by positivity
  have hlogK := hD₁ D (le_trans (le_max_left _ _) hD)
  rw [hrp] at hlogK
  have heps : ((1 / 2048 : ℝ)) ^ (-(73 : ℤ)) = 2048 ^ 73 := by norm_num
  unfold transferError
  rw [heps, hU2]
  have hϱj : orderFraction * j ≤ L / 2 ^ 30 := by
    unfold orderFraction
    have : (2 : ℝ) ^ (-(24 : ℤ)) * j ≤ (2 : ℝ) ^ (-(24 : ℤ)) * (L / 64) :=
      mul_le_mul_of_nonneg_left hjL (by positivity)
    calc (2 : ℝ) ^ (-(24 : ℤ)) * j ≤ (2 : ℝ) ^ (-(24 : ℤ)) * (L / 64) := this
      _ = L / 2 ^ 30 := by norm_num; ring
  have hexp4 : Real.exp (L / 64) * Real.exp (31 / 32 * L) * Real.exp (L / 1024) *
      Real.exp (L / 10240) = Real.exp ((1 / 64 + 31 / 32 + 1 / 1024 + 1 / 10240) * L) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc 2048 ^ 73 * Real.log D ^ 70000 * Real.exp (L / 64) * Y * (U * Y) ^ (2 * (1 / 2048 : ℝ)) *
        (max 1 M) ^ 2
      ≤ 2048 ^ 73 * L ^ 70000 * Real.exp (L / 64) * (Cn / 2 * Real.exp (31 / 32 * L) * L ^ 2) *
          Real.exp (L / 1024) * ((Cs + 1) ^ 2 * (2 * L) ^ 88 * Real.exp (L / 10240)) := by
        gcongr
    _ = (K * L ^ 70090) * (Real.exp (L / 64) * Real.exp (31 / 32 * L) * Real.exp (L / 1024) *
          Real.exp (L / 10240)) := by rw [hK]; ring
    _ ≤ Real.exp (1 / 100 * L) * Real.exp ((1 / 64 + 31 / 32 + 1 / 1024 + 1 / 10240) * L) := by
        rw [hexp4]; exact mul_le_mul_of_nonneg_right hlogK (by positivity)
    _ = Real.exp (L - L / 2 ^ 30) * Real.exp (-(L * (1 - 1 / 2 ^ 30 -
          (1 / 100 + 1 / 64 + 31 / 32 + 1 / 1024 + 1 / 10240)))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (L - L / 2 ^ 30) * 1 := by
        gcongr
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (by linarith) (by norm_num))
    _ ≤ D * Real.exp (-(orderFraction * j)) := by
        rw [mul_one, show L - L / 2 ^ 30 = L + -(L / 2 ^ 30) by ring, Real.exp_add, hL,
          Real.exp_log hD0]
        gcongr

end AnalyticRankExpDecay

end
