module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.TypeStar

/-!
# Transforms and uniform bounds

The integral transforms and the `≪` notation of *Exponential tails for analytic ranks of
quadratic twists*, in the normalization of its §9, as plain definitions: the Fourier
transform `ĥ(t) = ∫ h(x) e^{-itx} dx` (no `2π` in the exponent, unlike Mathlib's `𝓕`), the Mellin
transform over `(0, ∞)`, the normalized vertical integral `(1/2π) ∫ F(α + it) dt`, and the
logarithmic derivative `𝒟H(x) = x H'(x)`.

## Main definitions

* `UniformBound`: `F ≪_S G`, i.e. `‖F x‖ ≤ C G x` on `S` for some `C ≥ 0`.
* `verticalIntegral`: `𝒱_α(F) = (1/2π) ∫_ℝ F(α + it) dt`.
* `fourierTransform`: `ĥ(t) = ∫_ℝ h(x) e^{-itx} dx`.
* `mellinTransform`: `𝔐F(z) = ∫_0^∞ F(x) x^{z-1} dx`.
* `logarithmicDerivative`: `𝒟H(x) = x H'(x)`.
-/

@[expose] public section

open scoped Real
open MeasureTheory

namespace AnalyticRankExpDecay

/-- `F ≪_S G`: `‖F x‖ ≤ C * G x` for all `x ∈ S`, for some constant `C ≥ 0`. -/
def UniformBound {alpha E : Type*} [NormedAddCommGroup E] (S : Set alpha) (F : alpha → E)
    (G : alpha → Real) : Prop :=
  ∃ C : Real, 0 ≤ C ∧ ∀ x ∈ S, ‖F x‖ ≤ C * G x

/-- `𝒱_α(F) = (1/2π) ∫_ℝ F(α + it) dt`. -/
noncomputable def verticalIntegral (alpha : Real) (F : Complex → Complex) : Complex :=
  (1 / (2 * (Real.pi : Complex))) * ∫ t : Real, F ((alpha : Complex) + (t : Complex) * Complex.I)

/-- `ĥ(t) = ∫_ℝ h(x) e^{-itx} dx`. -/
noncomputable def fourierTransform (h : Real → Complex) (t : Real) : Complex :=
  ∫ x : Real, h x * Complex.exp (-(Complex.I * (t : Complex) * (x : Complex)))

/-- `𝔐F(z) = ∫_0^∞ F(x) x^(z-1) dx`. -/
noncomputable def mellinTransform (F : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 0, F x * (x : ℂ) ^ (z - 1)

/-- `𝒟 H (x) = x H'(x)`. For a function of two variables, `𝒟_x H (t,x)` is this operator applied
to the slice `x ↦ H t x`. -/
noncomputable def logarithmicDerivative (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * deriv H x

end AnalyticRankExpDecay
