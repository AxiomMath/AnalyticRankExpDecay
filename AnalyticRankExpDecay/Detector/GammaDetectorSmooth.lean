module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Calculus.ShiftIntegral
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.LogMoments
import AnalyticRankExpDecay.Detector.TaylorCoefficients
public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Joint smoothness of the gamma-convolved detector in its parameters

For fixed `ρ, j, v` the pre-gamma detector `F_{0;ρ,j,d,γ,v}(r)` is a polynomial in
`S = 1 - r/(j+d)`, with coefficients entire in `d`, times the cutoff `ρ_cut(2S/(vγ) - 1)`.
In the variables `(d, u, w, r)` with `u = 1/(j+d)`, `w = 1/(vγ)` it is a polynomial expression
without singularities; damping the coefficients by a bump in `d` makes it a function of temperate
growth on `ℝ⁴` (`preGammaDetectorLift`). Its gamma convolution is then `C^∞` on `ℝ⁴`
(`ShiftIntegral.contDiff_integral_shift`) and equals the gamma detector on the curve
`(d, 1/(j+d), 1/(vγ), t)` wherever the bump is `1`.

## Main results

* `preGammaDetectorLift_hasTemperateGrowth`: the damped detector has temperate growth on `ℝ⁴`.
* `gammaDetectorLift_contDiff`: its gamma convolution `gammaDetectorLift` is `C^∞`.
* `gammaDetector_eq_gammaDetectorLift`: the gamma detector is `gammaDetectorLift` on the parameter
  curve.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.1 and §11.5 (gamma integration of
  the detector).
-/

@[expose] public section

namespace AnalyticRankExpDecay.Detector

open MeasureTheory Set Filter

/-- The smooth transition function has temperate growth. -/
theorem smoothTransition_hasTemperateGrowth : Real.smoothTransition.HasTemperateGrowth := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hfd : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.fderiv_eq]; simp
    · have : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.fderiv_eq]; simp
  refine Function.HasTemperateGrowth.of_fderiv
    (hfd.hasTemperateGrowth (hs.fderiv_right (by simp))) (hs.differentiable (by simp))
    (k := 0) (C := 1) fun x => ?_
  simp only [pow_zero, mul_one, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
  exact Real.smoothTransition.le_one x

/-- A smooth bump: `1` on `[c - 1, c + 1]`, `0` off `(c - 2, c + 2)`. -/
noncomputable def bump (c d : ℝ) : ℝ :=
  Real.smoothTransition (d - c + 2) * Real.smoothTransition (c + 2 - d)

theorem bump_contDiff (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump c) := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_hasCompactSupport (c : ℝ) : HasCompactSupport (bump c) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c - 2) (b := c + 2)) fun x hx => ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  unfold bump
  rcases hx with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := c + 2 - x) (by linarith), mul_zero]

theorem bump_eq_one {c d : ℝ} (h : |d - c| ≤ 1) : bump c d = 1 := by
  unfold bump
  rw [abs_le] at h
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The damped coefficient `β(d) q_h(j,d)` has temperate growth. -/
theorem dampedCoeff_hasTemperateGrowth (c : ℝ) (j h : ℕ) :
    (fun d : ℝ => ((bump c d : ℝ) : ℂ) * detectorTaylorCoeff j h (d : ℂ)).HasTemperateGrowth := by
  refine HasCompactSupport.hasTemperateGrowth ?_ ?_
  · exact ((bump_hasCompactSupport c).comp_left Complex.ofReal_zero).mul_right
  · exact (Complex.ofRealCLM.contDiff.comp (bump_contDiff c)).mul
      (detectorTaylorCoeff_real_contDiff j h)

/-- The detector in the variables `p = (d, u, w, r)`, with its coefficients damped by `bump c`:
`ρ_cut(2 S w - 1) S^j ∑_h β(d) q_h(j,d) (S² - 1)^h`, `S = 1 - r u`. -/
noncomputable def preGammaDetectorLift (ρ : ℝ) (j : ℕ) (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ((detectorCutoff (2 * (1 - p.2.2.2 * p.2.1) * p.2.2.1 - 1) : ℝ) : ℂ) *
    ((((1 - p.2.2.2 * p.2.1 : ℝ)) : ℂ) ^ j *
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1),
        (((bump c p.1 : ℝ) : ℂ) * detectorTaylorCoeff j h (p.1 : ℂ)) *
          ((((1 - p.2.2.2 * p.2.1 : ℝ)) : ℂ) ^ 2 - 1) ^ h)

theorem preGammaDetectorLift_hasTemperateGrowth (ρ : ℝ) (j : ℕ) (c : ℝ) :
    (preGammaDetectorLift ρ j c).HasTemperateGrowth := by
  have hd : (fun p : ℝ × ℝ × ℝ × ℝ => p.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasTemperateGrowth
  have hu : (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasTemperateGrowth
  have hw : (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasTemperateGrowth
  have hr : (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2).HasTemperateGrowth :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasTemperateGrowth
  have hofR : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  have hS : (fun p : ℝ × ℝ × ℝ × ℝ => 1 - p.2.2.2 * p.2.1).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub (hr.mul hu)
  have hSc : (fun p : ℝ × ℝ × ℝ × ℝ => (((1 - p.2.2.2 * p.2.1 : ℝ)) : ℂ)).HasTemperateGrowth :=
    hofR.comp hS
  have hcut : (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((detectorCutoff (2 * (1 - p.2.2.2 * p.2.1) * p.2.2.1 - 1) : ℝ) : ℂ)).HasTemperateGrowth :=
    hofR.comp (smoothTransition_hasTemperateGrowth.comp
      ((((Function.HasTemperateGrowth.const 2).mul hS).mul hw).sub
        (Function.HasTemperateGrowth.const 1)))
  have hsum : (fun p : ℝ × ℝ × ℝ × ℝ => ∑ h ∈ Finset.range (degreeCutoff ρ j + 1),
      (((bump c p.1 : ℝ) : ℂ) * detectorTaylorCoeff j h (p.1 : ℂ)) *
        ((((1 - p.2.2.2 * p.2.1 : ℝ)) : ℂ) ^ 2 - 1) ^ h).HasTemperateGrowth := by
    refine Function.HasTemperateGrowth.sum fun h _ => ?_
    exact ((dampedCoeff_hasTemperateGrowth c j h).comp hd).mul
      (((hSc.pow 2).sub (Function.HasTemperateGrowth.const 1)).pow h)
  exact hcut.mul ((hSc.pow j).mul hsum)

/-- The unit vector of the last coordinate. -/
def lastBasisVector : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)

/-- The gamma convolution of the damped detector. -/
noncomputable def gammaDetectorLift (ρ : ℝ) (j : ℕ) (c κ δ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  ∫ x, preGammaDetectorLift ρ j c (p + (-δ * Real.log x) • lastBasisVector)
      ∂((gammaMeasure κ).restrict (Ioi 0))

theorem gammaDetectorLift_contDiff (ρ : ℝ) (j : ℕ) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gammaDetectorLift ρ j c κ δ) := by
  have := GammaLaw.isFiniteMeasure_restrict hκ
  rw [contDiff_infty]
  intro n
  exact ShiftIntegral.contDiff_integral_shift
    ((Real.measurable_log.const_mul _).aemeasurable)
    (GammaLaw.integrable_one_add_abs_log_pow hκ δ) lastBasisVector n (preGammaDetectorLift ρ j c)
    (preGammaDetectorLift_hasTemperateGrowth ρ j c)

/-- On the parameter curve, the damped detector is the pre-gamma detector. -/
theorem preGammaDetectorLift_eq {ρ : ℝ} {j : ℕ} {c d γ v : ℝ} (hd : |d - c| ≤ 1) (r : ℝ) :
    preGammaDetectorLift ρ j c (d, 1 / ((j : ℝ) + d), 1 / (v * γ), r) = preGammaDetector ρ j d γ v
        r := by
  unfold preGammaDetectorLift preGammaDetector parameterDetectorPolynomial detectorTaylorPolynomial
  simp only [bump_eq_one hd, Complex.ofReal_one, one_mul]
  have h1 : r * (1 / ((j : ℝ) + d)) = r / ((j : ℝ) + d) := by ring
  have h2 : 2 * (1 - r / ((j : ℝ) + d)) * (1 / (v * γ)) =
      2 * (1 - r / ((j : ℝ) + d)) / (v * γ) := by
    ring
  rw [h1, h2]

/-- The gamma detector is the smooth `gammaDetectorLift` on the parameter curve. -/
theorem gammaDetector_eq_gammaDetectorLift {ρ : ℝ} {j : ℕ} {c d γ v : ℝ} (hd : |d - c| ≤ 1)
    (κ δ t : ℝ) :
    gammaDetector (preGammaDetector ρ j d γ v) κ δ t =
      gammaDetectorLift ρ j c κ δ (d, 1 / ((j : ℝ) + d), 1 / (v * γ), t) := by
  unfold gammaDetector gammaDetectorLift
  congr 1
  funext x
  have : ((d, 1 / ((j : ℝ) + d), 1 / (v * γ), t) : ℝ × ℝ × ℝ × ℝ) + (-δ * Real.log x) •
      lastBasisVector =
      (d, 1 / ((j : ℝ) + d), 1 / (v * γ), t - δ * Real.log x) := by
    simp only [lastBasisVector, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk]
    ring_nf
  rw [this, preGammaDetectorLift_eq hd]

end AnalyticRankExpDecay.Detector
