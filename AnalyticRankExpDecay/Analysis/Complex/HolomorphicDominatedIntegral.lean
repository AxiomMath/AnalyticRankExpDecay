/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.TypeStar

/-!
# Differentiation under the integral sign for a holomorphic family

A family `function : ℂ → Space → ℂ` that is pointwise holomorphic in the parameter and pointwise
measurable, and whose values on a ball of radius `2` around every parameter are dominated by an
integrable function, has a holomorphic integral `parameter ↦ ∫ point, function parameter point`.
The derivative is measurable as a limit of difference quotients, and it is bounded on a ball of
radius `1` by the Cauchy estimates; these two facts feed Mathlib's differentiation under the
integral sign.

## Main results

* `measurable_deriv`: the derivative of the family is measurable.
* `norm_deriv_le_two_mul`: Cauchy's estimate bounds the derivative on the smaller ball.
* `differentiable_integral`: the integral of the family is holomorphic.
-/

@[expose] public section

open MeasureTheory Filter

namespace AnalyticRankExpDecay.HolomorphicIntegral

variable {Space : Type*} [MeasurableSpace Space]

/-- **The derivative of a pointwise holomorphic family is measurable.** The derivative at `center`
is the limit of the difference quotients along the sequence `1 / (index + 1)`, each of which is
measurable, so the limit is measurable. -/
theorem measurable_deriv (function : ℂ → Space → ℂ)
    (measurable : ∀ parameter, Measurable (function parameter))
    (holomorphic : ∀ point, Differentiable ℂ (fun parameter => function parameter point))
    (center : ℂ) :
    Measurable (fun point => deriv (fun parameter => function parameter point) center) := by
  let step : ℕ → ℂ := fun index => 1 / ((index : ℂ) + 1)
  have nonzero : ∀ index, step index ≠ 0 := by
    intro index
    apply div_ne_zero one_ne_zero
    exact_mod_cast Nat.succ_ne_zero index
  have converges : Tendsto step atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun index => nonzero index)⟩
  apply measurable_of_tendsto_metrizable
    (f := fun index point =>
      (step index)⁻¹ * (function (center + step index) point - function center point))
    (fun index => measurable_const.mul ((measurable _).sub (measurable _)))
  apply tendsto_pi_nhds.mpr
  intro point
  exact ((holomorphic point center).hasDerivAt.tendsto_slope_zero).comp converges

/-- **The Cauchy estimate on a ball**: a holomorphic function bounded by `bound` on the ball of
radius `2` around `center` has derivative at most `2 * bound` on the ball of radius `1`. -/
theorem norm_deriv_le_two_mul (function : ℂ → ℂ) (holomorphic : Differentiable ℂ function)
    (center parameter : ℂ) (nearby : parameter ∈ Metric.ball center 1) (bound : ℝ)
    (bounded : ∀ value ∈ Metric.ball center 2, ‖function value‖ ≤ bound) :
    ‖deriv function parameter‖ ≤ 2 * bound := by
  have parameterIn : parameter ∈ Metric.ball center 2 :=
    Metric.ball_subset_ball (by norm_num) nearby
  have inclusion : Metric.ball parameter 1 ⊆ Metric.ball center 2 := by
    intro value membership
    have triangle := dist_triangle value parameter center
    have first := Metric.mem_ball.mp membership
    have second := Metric.mem_ball.mp nearby
    exact Metric.mem_ball.mpr (by linarith)
  have maps : Set.MapsTo function (Metric.ball parameter 1)
      (Metric.closedBall (function parameter) (2 * bound)) := by
    intro value membership
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (by linarith [bounded value (inclusion membership), bounded parameter parameterIn])
  simpa only [div_one] using
    Complex.norm_deriv_le_div_of_mapsTo_ball holomorphic.differentiableOn maps zero_lt_one

/-- **Differentiation under the integral sign for a holomorphic family**: if every parameter
admits a dominating integrable function on the ball of radius `2` around it, then the integral of
the family is holomorphic. -/
theorem differentiable_integral (measure : Measure Space) (function : ℂ → Space → ℂ)
    (measurable : ∀ parameter, Measurable (function parameter))
    (holomorphic : ∀ point, Differentiable ℂ (fun parameter => function parameter point))
    (dominated : ∀ center : ℂ, ∃ bound : Space → ℝ, Integrable bound measure ∧
      ∀ parameter ∈ Metric.ball center 2, ∀ point, ‖function parameter point‖ ≤ bound point) :
    Differentiable ℂ (fun parameter => ∫ point, function parameter point ∂measure) := by
  intro center
  obtain ⟨bound, integrableBound, bounded⟩ := dominated center
  have atCenter : Integrable (function center) measure :=
    integrableBound.mono' (measurable center).aestronglyMeasurable
      (Eventually.of_forall (bounded center (Metric.mem_ball_self (by norm_num))))
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := function)
    (F' := fun parameter point => deriv (fun parameter => function parameter point) parameter)
    (s := Metric.ball center 1) (bound := fun point => 2 * bound point)
    (Metric.ball_mem_nhds center zero_lt_one)
    (Eventually.of_forall (fun parameter => (measurable parameter).aestronglyMeasurable)) atCenter
    (measurable_deriv function measurable holomorphic center).aestronglyMeasurable
    (Eventually.of_forall (fun point parameter nearby =>
      norm_deriv_le_two_mul (fun parameter => function parameter point) (holomorphic point) center
        parameter nearby (bound point) (fun value membership => bounded value membership point)))
    (integrableBound.const_mul 2)
    (Eventually.of_forall (fun point parameter _ => (holomorphic point parameter).hasDerivAt))
  exact result.2.differentiableAt


end AnalyticRankExpDecay.HolomorphicIntegral

end
