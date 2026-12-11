module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

/-!
# Derivatives of real functions viewed as complex functions

`deriv` and `iteratedDeriv` commute with the coercion `ℝ → ℂ`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The derivative of `x ↦ (φ x : ℂ)` is the coercion of the derivative of `φ`. -/
lemma deriv_ofReal_comp (φ : ℝ → ℝ) :
    deriv (fun x => (φ x : ℂ)) = fun x => ((deriv φ x : ℝ) : ℂ) := by
  funext x
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact hφ.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt hφ, deriv_zero_of_not_differentiableAt]
    · simp
    · intro h
      apply hφ
      have := (Complex.reCLM.differentiableAt (x := (φ x : ℂ))).comp x h
      simpa [Function.comp_def] using this

/-- Iterated derivatives commute with the coercion `ℝ → ℂ`. -/
lemma iteratedDeriv_ofReal_comp (φ : ℝ → ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => (φ x : ℂ)) = fun x => ((iteratedDeriv j φ x : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, deriv_ofReal_comp, iteratedDeriv_succ]

/-- Spatial derivatives of `e^{-t}`. -/
theorem iteratedDeriv_ofReal_exp_neg (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) =
      fun t => (-1 : ℂ) ^ n * ((Real.exp (-t) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ))
        (((Real.exp (-t) * (-1) : ℝ)) : ℂ) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
    rw [(h.const_mul ((-1 : ℂ) ^ n)).deriv]
    push_cast
    ring

end AnalyticRankExpDecay
