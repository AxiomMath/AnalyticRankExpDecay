module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Count.BandNorm.Profiles
import AnalyticRankExpDecay.Count.BandNorm.TransferProfiles
import AnalyticRankExpDecay.Count.QuadraticState
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The two sides of the class transfer for one band

For one band the homogeneous class transfer compares a model side with an actual side.
`bandTransfer_modelSide_le` bounds the finite integer expectation of the squared truncated model
numerator by the model norm of the untruncated profile series plus the tail bound of
`Count.BandNorm.TransferProfiles`. `bandTransfer_actualSide_le` bounds the weighted sum over the
native family of the squared band contribution by twice the class numerators of the transfer profile
plus twice the error of the truncation.

## Main results

* `bandTransfer_modelSide_le`: the model side of the class transfer.
* `eq_mul_natAbs_of_mem_nativeAveragingFamily`: the members of the native family are `s₀ |Δ|` in the
  local class, with `a₀ D ≤ |Δ| ≤ a₁ D`.
* `bandTransfer_actualSide_le`: the actual side of the class transfer.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

/-! ### The model side -/

private theorem primeModelMeasure_congr_eta {nu : ℕ → ℝ} {S : Finset ℕ} {eta eta' : ℕ → ℂ}
    (he : ∀ p ∈ S, eta p = eta' p)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (heta' : ∀ p ∈ S, eta' p ∈ ({-1, 0, 1} : Set ℂ)) :
    primeModelMeasure nu S eta hnu heta = primeModelMeasure nu S eta' hnu heta' := by
  have hc : primeModelCoordinate nu S eta = primeModelCoordinate nu S eta' := by
    funext p
    unfold primeModelCoordinate
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp, ite_eq_left hp, he p hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  unfold primeModelMeasure
  simp only [hc]

/-- The model side of the class transfer: the finite integer expectation of the squared truncated
numerator is controlled by the model norm of the untruncated sum plus the model tail. -/
theorem bandTransfer_modelSide_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ r₀ p ∈ ({-1, 0, 1} : Set ℂ))
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1)
    (aux : ℕ →₀ ℂ) (G : ℝ) (hG : 0 < G) (D ae a₀ a₁ af u w U : ℝ) (j : ℕ) (L2 : ℝ) (hea₀ : ae < a₀)
        (ha₁f : a₁ < af)
    (t : ℝ) (ht : t ∈ Set.Icc a₀ a₁)
    (hc : 0 < logConductor f D t) (hcmin : 0 < lowerLogScale f D a₀)
    (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u)
    (huc : u * lowerLogScale f D a₀ ≤ logConductor f D t)
    (hY1 : 1 ≤ numeratorLength f D a₀ ae af w) (hL2 : 0 < L2)
    (hYz : L2 ≤ (numeratorLength f D a₀ ae af w : ℝ) *
      Real.exp (w * lowerLogScale f D a₀ / 2 - logConductor f D t))
    (hsupp : ∀ n ∈ aux.support, (n : ℝ) ≤ U) :
    ‖integerPrimeExpectation (badPrimes f)
        ((Finset.range (max ⌊2 * (numeratorLength f D a₀ ae af w : ℝ)⌋₊ ⌊U⌋₊ + 1)).filter
          Nat.Prime)
        (progressionState (classModulus f) s₀ r₀)
        (fun xi => (((‖fixedLocalMollifier (badPrimes f) (fun _ => 1) ((G : ℂ)⁻¹ • aux) xi *
          fullModelNumerator f (numeratorLength f D a₀ ae af w : ℝ) t
            (polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j) xi‖ ^ 2 :
                ℝ)) : ℂ))‖ ≤
      (modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
          (fun xi =>
            finitePolynomialEval aux (multiplicativeState xi) / (G : ℂ) *
              ∑' n : ℕ,
                ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                  ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  (polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                      (lowerLogScale f D a₀) w ((n + 1 : ℕ) : ℝ) j -
                    polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                      (lowerLogScale f D a₀) u ((n + 1 : ℕ) : ℝ) j)) +
        G⁻¹ * (∑ n ∈ aux.support, ‖aux n‖) *
          ((∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
            ‖detectorMonomialCoeff orderFraction j a
              (((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ))‖) *
            (4 / 3 : ℝ) ^ (halfWeight f) * Real.exp (-L2 / 8) *
            (1 + 8 * (numeratorLength f D a₀ ae af w : ℝ) / L2) ^ 2)) ^ 2 := by
  set S := badPrimes f with hSdef
  set η := fixedClassState f s₀ r₀ with hηdef
  set η' := progressionState (classModulus f) s₀ r₀ with hη'def
  set Y := numeratorLength f D a₀ ae af w with hYdef
  set c := logConductor f D t with hcdef
  set cmin := lowerLogScale f D a₀ with hcmindef
  set H := polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j with hHdef
  set P := (Finset.range (max ⌊2 * (Y : ℝ)⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime with hPdef
  set Bmax : ℝ := ∑ n ∈ aux.support, ‖aux n‖ with hBmax
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set τ : ℝ := (∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
      ‖detectorMonomialCoeff orderFraction j a
        (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
      (4 / 3 : ℝ) ^ (halfWeight f) * Real.exp (-L2 / 8) * (1 + 8 * (Y : ℝ) / L2) ^ 2 with hτdef
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ ∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
        ‖detectorMonomialCoeff orderFraction j a
          (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hκ : 0 < halfWeight f := by have := one_le_halfWeight f; linarith
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  -- the expectation as a model integral
  have hηP : ∀ p ∈ S, η' p = η p := by
    intro p hp
    simp only [hη'def, hηdef, progressionState, fixedClassState]
    rw [ite_eq_left (dvd_classModulus_of_mem_badPrimes f hp), ite_eq_left hp]
  have heta' : ∀ p ∈ S, η' p ∈ ({-1, 0, 1} : Set ℂ) := fun p hp => (hηP p hp) ▸ heta p hp
  have hnu' : ∀ p, Nat.Prime p → p ∉ S → (fun p : ℕ => 1 / (p : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 :=
    fun p hp _ => ⟨by positivity,
      (div_le_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt.le)⟩
  set F : (ℕ → ℂ) → ℂ := fun xi => fixedLocalMollifier S (fun _ => 1) ((G : ℂ)⁻¹ • aux) xi *
    fullModelNumerator f (Y : ℝ) t H xi with hFdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) →
      (fun xi => (((‖F xi‖ ^ 2 : ℝ)) : ℂ)) ξ = (fun xi => (((‖F xi‖ ^ 2 : ℝ)) : ℂ)) ξ' := by
    intro ξ ξ' h
    have hms : ∀ n : ℕ, n ≤ max ⌊2 * (Y : ℝ)⌋₊ ⌊U⌋₊ →
        multiplicativeState ξ n = multiplicativeState ξ' n := by
      intro n hn
      apply multiplicativeState_congr_primeFactors
      intro p hp
      apply h
      rw [hPdef, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
      have hpn : p ≤ n := Nat.le_of_mem_primeFactors hp
      omega
    have hK : finitePolynomialEval ((G : ℂ)⁻¹ • aux) (multiplicativeState ξ) =
        finitePolynomialEval ((G : ℂ)⁻¹ • aux) (multiplicativeState ξ') := by
      unfold finitePolynomialEval
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ∈ aux.support := by
        by_cases hG0 : (G : ℂ)⁻¹ = 0
        · simp [hG0] at hn
        · rwa [Finsupp.support_smul_eq hG0] at hn
      rw [hms n (le_trans (Nat.le_floor (hsupp n hn')) (le_max_right _ _))]
    have hT : fullModelNumerator f (Y : ℝ) t H ξ = fullModelNumerator f (Y : ℝ) t H ξ' := by
      unfold fullModelNumerator
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hms n (le_trans (Finset.mem_Icc.mp hn).2 (le_max_left _ _))]
    simp only [hFdef, fixedLocalMollifier, hK, hT]
  have hexp : integerPrimeExpectation S P η' (fun xi => (((‖F xi‖ ^ 2 : ℝ)) : ℂ)) =
      ∫ ω, (((‖F (decodePrimeState ω)‖ ^ 2 : ℝ)) : ℂ)
        ∂(primeModelMeasure integerZeroMass S η hnu heta) := by
    unfold integerPrimeExpectation
    rw [← integral_primeModelMeasure_eq_finitePrimeExpectation _ _ _ hnu' heta' P hP _ hA,
      primeModelMeasure_congr_eta hηP hnu' heta' heta]
    rw [primeModelMeasure_congr_nu (by funext p; simp [integerZeroMass]) hnu' hnu heta heta]
  rw [hexp, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun ω => by positivity)]
  set μ := primeModelMeasure integerZeroMass S η hnu heta with hμ
  set B : (ℕ → Fin 3) → ℂ := fun ω =>
    finitePolynomialEval aux (multiplicativeState (decodePrimeState ω)) with hBdef
  set tr : (ℕ → Fin 3) → ℂ := fun ω => ∑ n ∈ Finset.Icc 1 (2 * Y),
      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState (decodePrimeState ω) n *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (polynomialProfile orderFraction D (halfWeight f) c cmin w (n : ℝ) j -
          polynomialProfile orderFraction D (halfWeight f) c cmin u (n : ℝ) j) *
        ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) with htrdef
  set un : (ℕ → Fin 3) → ℂ := fun ω => ∑' n : ℕ,
      ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
        multiplicativeState (decodePrimeState ω) (n + 1) *
        ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (polynomialProfile orderFraction D (halfWeight f) c cmin w ((n + 1 : ℕ) : ℝ) j -
          polynomialProfile orderFraction D (halfWeight f) c cmin u ((n + 1 : ℕ) : ℝ) j)
    with hundef
  set g : (ℕ → Fin 3) → ℂ := fun ω => (G : ℂ)⁻¹ * B ω * tr ω with hgdef
  set A151 : (ℕ → ℂ) → ℂ := fun xi =>
      finitePolynomialEval aux (multiplicativeState xi) / (G : ℂ) *
        ∑' n : ℕ,
          ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
            ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (polynomialProfile orderFraction D (halfWeight f) c cmin w ((n + 1 : ℕ) : ℝ) j -
              polynomialProfile orderFraction D (halfWeight f) c cmin u ((n + 1 : ℕ) : ℝ) j)
    with hA151
  set a : (ℕ → Fin 3) → ℂ := fun ω => A151 (decodePrimeState ω) with hadef
  have haeq : ∀ ω, a ω = B ω / (G : ℂ) * un ω := fun ω => rfl
  have hFg : ∀ ω, F (decodePrimeState ω) = g ω := by
    intro ω
    simp only [hFdef, fixedLocalMollifier, one_mul, finitePolynomialEval_smul, hgdef, hBdef,
      htrdef]
    rw [fullModelNumerator_polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j
        hea₀ ha₁f t ht]
  set δ : ℝ := G⁻¹ * Bmax * τ with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hdiff : ∀ ω, ‖g ω - a ω‖ ≤ δ := by
    intro ω
    have htail := norm_profileSeries_sub_truncation_le hRP f orderFraction D (halfWeight f) c cmin u
        w j Y L2 hY1 hL2
      hκ hc hcmin hu huw hwu huc hYz (multiplicativeState (decodePrimeState ω))
      (norm_multiplicativeState_decodePrimeState_le ω)
    have he : g ω - a ω = (G : ℂ)⁻¹ * B ω * (tr ω - un ω) := by
      rw [haeq]; simp only [hgdef]; ring
    rw [he, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG,
      norm_sub_rev]
    have hB : ‖B ω‖ ≤ Bmax := norm_finitePolynomialEval_decodePrimeState_le aux ω
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) htail (norm_nonneg _)
      (by positivity)
  -- measurability
  have hBm : Measurable B := measurable_finitePolynomialEval_decodePrimeState aux
  have htrm : Measurable tr := by
    simp only [htrdef]
    exact Finset.measurable_sum _ fun n _ =>
      (((measurable_const.mul (measurable_multiplicativeState_decodePrimeState n)).mul
          measurable_const).mul
        measurable_const).mul measurable_const
  have hunm : Measurable un := by
    simp only [hundef]
    exact Measurable.tsum fun n =>
      ((measurable_const.mul (measurable_multiplicativeState_decodePrimeState (n + 1))).mul
        measurable_const).mul measurable_const
  have hgm : Measurable g := (measurable_const.mul hBm).mul htrm
  have ham : Measurable a := by
    have : a = fun ω => B ω / (G : ℂ) * un ω := funext haeq
    rw [this]; exact (hBm.div_const _).mul hunm
  -- boundedness of `g`
  set Tb : ℝ := ∑ n ∈ Finset.Icc 1 (2 * Y), ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ *
      ‖(((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ *
      ‖polynomialProfile orderFraction D (halfWeight f) c cmin w (n : ℝ) j -
          polynomialProfile orderFraction D (halfWeight f) c cmin u (n : ℝ) j‖ *
      ‖((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ with hTb
  have htrb : ∀ ω, ‖tr ω‖ ≤ Tb := by
    intro ω
    simp only [htrdef, hTb]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 := norm_multiplicativeState_decodePrimeState_le ω n
    have : ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ *
        ‖multiplicativeState (decodePrimeState ω) n‖ ≤ ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ :=
      by nlinarith [norm_nonneg ((normalizedHeckeCoeff f n : ℝ) : ℂ)]
    gcongr
  have hgb : ∀ ω, ‖g ω‖ ≤ G⁻¹ * Bmax * Tb := by
    intro ω
    simp only [hgdef]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
    have hB : ‖B ω‖ ≤ Bmax := norm_finitePolynomialEval_decodePrimeState_le aux ω
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) (htrb ω) (norm_nonneg _)
      (by positivity)
  have hab : ∀ ω, ‖a ω‖ ≤ G⁻¹ * Bmax * Tb + δ := by
    intro ω
    have : a ω = g ω - (g ω - a ω) := by ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (hgb ω) (hdiff ω))
  have hgL := memLp_two_of_norm_le (μ := μ) hgm _ hgb
  have haL := memLp_two_of_norm_le (μ := μ) ham _ hab
  -- the eLpNorm chain
  set M := modelNorm integerZeroMass S η hnu heta 2 A151 with hMdef
  have hM0 : 0 ≤ M := by
    simp only [hMdef, modelNorm]
    exact Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
  have haM : eLpNorm a 2 μ = ENNReal.ofReal M := eLpNorm_two_eq_modelNorm A151 haL
  have hsub : eLpNorm (fun ω => g ω - a ω) 2 μ ≤ ENNReal.ofReal δ := by
    refine (eLpNorm_le_of_ae_bound (hgm.sub ham).aestronglyMeasurable
      (Filter.Eventually.of_forall hdiff)).trans ?_
    simp
  have hgle : eLpNorm g 2 μ ≤ ENNReal.ofReal M + ENNReal.ofReal δ := by
    have hga : g = fun ω => a ω + (g ω - a ω) := by funext ω; ring
    calc eLpNorm g 2 μ = eLpNorm (fun ω => a ω + (g ω - a ω)) 2 μ := by rw [← hga]
      _ ≤ eLpNorm a 2 μ + eLpNorm (fun ω => g ω - a ω) 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal δ := by rw [haM]; gcongr
  have hint : ∫ ω, ‖F (decodePrimeState ω)‖ ^ 2 ∂μ = (eLpNorm g 2 μ ^ 2).toReal := by
    simp only [hFg]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity)
      (hgm.norm.pow_const 2).aestronglyMeasurable, ← lintegral_sq_norm_eq_eLpNorm_sq μ g
          hgm.aestronglyMeasurable]
  rw [hint]
  have hfin : (ENNReal.ofReal M + ENNReal.ofReal δ) ^ 2 ≠ ⊤ := by
    exact ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  calc (eLpNorm g 2 μ ^ 2).toReal ≤ ((ENNReal.ofReal M + ENNReal.ofReal δ) ^ 2).toReal :=
        ENNReal.toReal_mono hfin (pow_le_pow_left₀ (by positivity) hgle 2)
    _ = (M + δ) ^ 2 := by
        rw [← ENNReal.ofReal_add hM0 hδ0, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.toReal_ofReal (by positivity)]

/-! ### The actual side -/

private theorem sq_norm_le_two_mul_add (x y : ℂ) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h := norm_add_le y (x - y)
  rw [add_sub_cancel] at h
  have h0 := norm_nonneg x
  nlinarith [norm_nonneg y, norm_nonneg (x - y), sq_nonneg (‖y‖ - ‖x - y‖)]

open scoped Classical in
/-- The members of the native family are `s₀ r` with `r = |Δ|`. -/
theorem eq_mul_natAbs_of_mem_nativeAveragingFamily (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (D a₀ a₁ : ℝ) {Δ : ℤ} (hΔ : Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁) :
    s₀ * (Δ.natAbs : ℤ) = Δ ∧ 0 < Δ.natAbs ∧ Δ ∈ localClass f s₀ r₀ ∧
      a₀ * D ≤ |(Δ : ℝ)| ∧ |(Δ : ℝ)| ≤ a₁ * D := by
  unfold nativeAveragingFamily at hΔ
  obtain ⟨-, hcl, hlo, hhi⟩ := Finset.mem_filter.mp hΔ
  refine ⟨?_, ?_, hcl, hlo, hhi⟩ <;> obtain ⟨r, hr, -, -, hrΔ⟩ := hcl
  · subst hrΔ
    rcases hs₀ with rfl | rfl <;> simp
  · subst hrΔ
    rcases hs₀ with rfl | rfl <;> simp <;> omega

open scoped Classical in
/-- The actual side of the class transfer: if the band contribution differs from its truncation
by at most `errA` on the native family, the weighted sum of its squares is at most twice the sum of
the class numerators of the transfer profile plus twice the truncation error. -/
theorem bandTransfer_actualSide_le (f : HolomorphicNewform) (s₀ r₀ : ℤ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (D ae a₀ a₁ af u w : ℝ) (j : ℕ) (hD : 0 < D) (hea₀ : ae < a₀) (ha₁f : a₁ < af) (Φ : ℝ → ℝ)
        (hΦn : ∀ x, 0 ≤ Φ x)
    (hΦt : tsupport Φ ⊆ Set.Icc a₀ a₁) (aux : ℕ →₀ ℂ) (haux : ∀ n ∈ aux.support, n ≠ 0)
    (G : ℝ) (hG : 0 < G) (errA : ℝ)
    (herr : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      ‖(polynomialShort f orderFraction D a₀ u j Δ - polynomialShort f orderFraction D a₀ w j Δ) -
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) w (n : ℝ) j -
                polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) u (n : ℝ) j) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)‖ ≤
        errA) :
    ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
        Φ (|(Δ : ℝ)| / D) *
          ‖finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (G : ℂ) *
            (polynomialShort f orderFraction D a₀ u j Δ -
              polynomialShort f orderFraction D a₀ w j Δ)‖ ^ 2 ≤
      2 * (∑' r : ℕ, if s₀ * (r : ℤ) ∈ localClass f s₀ r₀ then
              Φ ((r : ℝ) / D) *
                ‖fixedLocalMollifier (badPrimes f) (fun _ => 1) ((G : ℂ)⁻¹ • aux)
                      (fun p : ℕ => quadraticCharacter (s₀ * (r : ℤ)) (p : ℤ)) *
                    fullClassNumerator f D (numeratorLength f D a₀ ae af w : ℝ)
                      (polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j) s₀
                      (r : ℤ)‖ ^ 2
            else 0) +
        2 * (∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, Φ (|(Δ : ℝ)| / D)) *
          (G⁻¹ * (∑ n ∈ aux.support, ‖aux n‖) * errA) ^ 2 := by
  set fam := nativeAveragingFamily f s₀ r₀ D a₀ a₁ with hfam
  set Bmax : ℝ := ∑ n ∈ aux.support, ‖aux n‖ with hBmax
  set g : ℕ → ℝ := fun r => if s₀ * (r : ℤ) ∈ localClass f s₀ r₀ then
      Φ ((r : ℝ) / D) *
        ‖fixedLocalMollifier (badPrimes f) (fun _ => 1) ((G : ℂ)⁻¹ • aux)
              (fun p : ℕ => quadraticCharacter (s₀ * (r : ℤ)) (p : ℤ)) *
            fullClassNumerator f D (numeratorLength f D a₀ ae af w : ℝ)
              (polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j) s₀
              (r : ℤ)‖ ^ 2
    else 0 with hgdef
  have hg0 : ∀ r, 0 ≤ g r := by
    intro r; simp only [hgdef]; split_ifs
    · exact mul_nonneg (hΦn _) (by positivity)
    · exact le_rfl
  -- pointwise comparison
  have hpt : ∀ Δ ∈ fam, Φ (|(Δ : ℝ)| / D) *
      ‖finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (G : ℂ) *
        (polynomialShort f orderFraction D a₀ u j Δ -
          polynomialShort f orderFraction D a₀ w j Δ)‖ ^ 2 ≤
      2 * g Δ.natAbs + 2 * Φ (|(Δ : ℝ)| / D) * (G⁻¹ * Bmax * errA) ^ 2 := by
    intro Δ hΔ
    obtain ⟨hsr, hr0, hcl, hlo, hhi⟩ :=
        eq_mul_natAbs_of_mem_nativeAveragingFamily f s₀ r₀ hs₀ D a₀ a₁ hΔ
    have habs : |(Δ : ℝ)| = (Δ.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hrD : (Δ.natAbs : ℝ) / D ∈ Set.Icc a₀ a₁ := by
      rw [← habs]
      exact ⟨(le_div_iff₀ hD).mpr hlo, (div_le_iff₀ hD).mpr hhi⟩
    have hKT := fullClassNumerator_polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j
        hD hea₀ ha₁f
      s₀ hs₀ Δ.natAbs hrD
    rw [hsr] at hKT
    have hgΔ : g Δ.natAbs = Φ (|(Δ : ℝ)| / D) *
        ‖(G : ℂ)⁻¹ * finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) *
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) w (n : ℝ) j -
                polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) u (n : ℝ) j) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) :
                  ℂ)‖ ^ 2 := by
      simp only [hgdef, hsr, ite_eq_left hcl, habs, fixedLocalMollifier, one_mul,
        finitePolynomialEval_smul, finitePolynomialEval_multiplicativeState_quadraticCharacter aux
            haux, hKT]
    rw [hgΔ]
    have hsq := sq_norm_le_two_mul_add
      (finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (G : ℂ) *
        (polynomialShort f orderFraction D a₀ u j Δ - polynomialShort f orderFraction D a₀ w j Δ))
      ((G : ℂ)⁻¹ * finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) *
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) w (n : ℝ) j -
                polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) u (n : ℝ) j) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ))
    have hdiff : ‖finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (G : ℂ) *
        (polynomialShort f orderFraction D a₀ u j Δ - polynomialShort f orderFraction D a₀ w j Δ) -
        (G : ℂ)⁻¹ * finitePolynomialEval aux (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) *
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) w (n : ℝ) j -
                polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) u (n : ℝ) j) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)‖ ≤
        G⁻¹ * Bmax * errA := by
      rw [div_eq_inv_mul, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, norm_mul, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_finitePolynomialEval_quadraticCharacter_le aux Δ) (by positivity))
        (herr Δ hΔ) (norm_nonneg _) (by positivity)
    have hΦ0 := hΦn (|(Δ : ℝ)| / D)
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hΦ0, mul_le_mul_of_nonneg_left hd2 hΦ0]
  -- summation
  have hinj : Set.InjOn Int.natAbs (fam : Set ℤ) := by
    intro Δ hΔ Δ' hΔ' h
    rw [← (eq_mul_natAbs_of_mem_nativeAveragingFamily f s₀ r₀ hs₀ D a₀ a₁ hΔ).1,
        ← (eq_mul_natAbs_of_mem_nativeAveragingFamily f
        s₀ r₀ hs₀ D a₀ a₁ hΔ').1, h]
  have hsumm : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌈a₁ * D⌉₊ + 1))
    intro r hr
    simp only [Finset.mem_range, not_lt] at hr
    simp only [hgdef]
    split_ifs
    · have hrD : a₁ < (r : ℝ) / D := by
        rw [lt_div_iff₀ hD]
        have : (⌈a₁ * D⌉₊ : ℝ) + 1 ≤ r := by exact_mod_cast hr
        linarith [Nat.le_ceil (a₁ * D)]
      have : Φ ((r : ℝ) / D) = 0 := by
        by_contra hne
        exact absurd (hΦt (subset_tsupport _ hne)).2 (not_le.mpr hrD)
      rw [this, zero_mul]
    · rfl
  have hfg : ∑ Δ ∈ fam, g Δ.natAbs ≤ ∑' r, g r := by
    rw [← Finset.sum_image hinj]
    exact hsumm.sum_le_tsum _ (fun r _ => hg0 r)
  calc _ ≤ ∑ Δ ∈ fam, (2 * g Δ.natAbs + 2 * Φ (|(Δ : ℝ)| / D) * (G⁻¹ * Bmax * errA) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ Δ ∈ fam, g Δ.natAbs +
          2 * (∑ Δ ∈ fam, Φ (|(Δ : ℝ)| / D)) * (G⁻¹ * Bmax * errA) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
        have := hfg
        linarith

end AnalyticRankExpDecay

end
