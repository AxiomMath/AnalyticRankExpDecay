module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Detector.TaylorCoefficients
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Joint smoothness of the pre-gamma detector

The pre-gamma detector `F_{0;ρ,j,d,γ,v}(r)` (`preGammaDetector`) is the smooth cutoff
`χ(2(1 - r/(j + d))/(vγ) - 1)` times the parameter detector polynomial in `1 - r/(j + d)`, whose
coefficients are the detector Taylor coefficients `q_h(j, d)`. The cutoff is a composition of
smooth maps away from `j + d = 0` and `γ = 0`, and `d ↦ q_h(j, d)` is smooth on the real line
(`detectorTaylorCoeff_real_contDiff`), so the detector is jointly smooth in `((d, γ), r)`.

## Main results

* `contDiffOn_preGammaDetector`: `((d, γ), r) ↦ F_{0;ρ,j,d,γ,v}(r)` is `C^∞` on
  `{j + d > 0, γ > 0} × ℝ` for `v > 0`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.1 and §11.4 (the pre-gamma
  detector and its parameter derivatives).
-/

@[expose] public section

open Set

open scoped ContDiff

namespace AnalyticRankExpDecay.Detector

/-- The pre-gamma detector is jointly smooth in `((d, γ), r)` on `{j + d > 0, γ > 0} × ℝ`. -/
theorem contDiffOn_preGammaDetector (ρ : ℝ) (j : ℕ) {v : ℝ} (hv : 0 < v) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => preGammaDetector ρ j q.1.1 q.1.2 v q.2)
      ({p : ℝ × ℝ | 0 < (j : ℝ) + p.1 ∧ 0 < p.2} ×ˢ univ) := by
  set S := ({p : ℝ × ℝ | 0 < (j : ℝ) + p.1 ∧ 0 < p.2} ×ˢ (univ : Set ℝ)) with hSdef
  have hA : ∀ q ∈ S, (j : ℝ) + q.1.1 ≠ 0 := fun q hq => (hq.1.1).ne'
  have hG : ∀ q ∈ S, v * q.1.2 ≠ 0 := fun q hq => (mul_pos hv hq.1.2).ne'
  have hs : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => 1 - q.2 / ((j : ℝ) + q.1.1)) S := by
    apply contDiffOn_const.sub
    exact (contDiff_snd.contDiffOn).div (contDiffOn_const.add
      (contDiff_fst.fst.contDiffOn)) hA
  have hcut : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      detectorCutoff (2 * (1 - q.2 / ((j : ℝ) + q.1.1)) / (v * q.1.2) - 1)) S := by
    have harg : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
        2 * (1 - q.2 / ((j : ℝ) + q.1.1)) / (v * q.1.2) - 1) S := by
      apply ContDiffOn.sub _ contDiffOn_const
      exact (contDiffOn_const.mul hs).div (contDiffOn_const.mul
        (contDiff_fst.snd.contDiffOn)) hG
    exact Real.smoothTransition.contDiff.comp_contDiffOn harg
  have hsC : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      (((1 - q.2 / ((j : ℝ) + q.1.1) : ℝ)) : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have hcoef : ∀ h : ℕ, ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      detectorTaylorCoeff j h ((q.1.1 : ℝ) : ℂ)) S := fun h =>
    ((detectorTaylorCoeff_real_contDiff j h).comp contDiff_fst.fst).contDiffOn
  have hpoly : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      parameterDetectorPolynomial ρ j ((q.1.1 : ℝ) : ℂ)
        (((1 - q.2 / ((j : ℝ) + q.1.1) : ℝ)) : ℂ)) S := by
    unfold parameterDetectorPolynomial detectorTaylorPolynomial
    apply (hsC.pow j).mul
    apply ContDiffOn.sum
    intro h _
    exact (hcoef h).mul (((hsC.pow 2).sub contDiffOn_const).pow h)
  have hcutC := Complex.ofRealCLM.contDiff.comp_contDiffOn hcut
  unfold preGammaDetector
  exact hcutC.mul hpoly

end AnalyticRankExpDecay.Detector
