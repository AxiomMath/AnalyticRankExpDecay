module

public import Mathlib.Data.FunLike.Fintype
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import AnalyticRankExpDecay.NumberTheory.LSeries.DirichletStripBounds

/-!
# The entire function `(w - 1) L(w, χ)`

`lFunctionMulSubOne χ` is `(w - 1) L(w, χ)` away from `w = 1`, extended by its limit at `w = 1`
(where only the trivial character has a pole). It is entire, and the uniform bound of
`exists_norm_sub_one_mul_LFunction_le` for `(w - 1) L(w, χ)` extends to `w = 1` by continuity.

## Main results

* `lFunctionMulSubOne_eq`: `lFunctionMulSubOne χ w = (w - 1) L(w, χ)` for `w ≠ 1`.
* `differentiable_lFunctionMulSubOne`: `lFunctionMulSubOne χ` is entire.
* `exists_norm_lFunctionMulSubOne_le`: the bound of `exists_norm_sub_one_mul_LFunction_le`,
  everywhere.
-/

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

open Classical in
/-- `(w - 1) L(w, χ)`, extended continuously to `w = 1`. -/
def lFunctionMulSubOne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q
  else fun w => (w - 1) * DirichletCharacter.LFunction χ w

theorem lFunctionMulSubOne_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w ≠ 1) :
    lFunctionMulSubOne χ w = (w - 1) * DirichletCharacter.LFunction χ w := by
  unfold lFunctionMulSubOne
  split_ifs with h
  · subst h
    simp [Function.update_of_ne hw]
  · rfl

theorem differentiable_lFunctionMulSubOne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (lFunctionMulSubOne χ) := by
  unfold lFunctionMulSubOne
  split_ifs with h
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact (differentiable_id.sub_const 1).mul (DirichletCharacter.differentiable_LFunction h)

theorem exists_norm_lFunctionMulSubOne_le (T : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℂ),
      |w.re| ≤ T → ‖lFunctionMulSubOne χ w‖ ≤ B * ((q : ℝ) * (2 + ‖w‖)) ^ A := by
  obtain ⟨A, B, hB, hbd⟩ := exists_norm_sub_one_mul_LFunction_le (T + 1)
  refine ⟨max A 0, B, le_max_right _ _, hB, fun q _ χ w hw => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hmono : ∀ z : ℂ, B * ((q : ℝ) * (2 + ‖z‖)) ^ A ≤ B * ((q : ℝ) * (2 + ‖z‖)) ^ max A 0 := by
    intro z
    gcongr
    · nlinarith [norm_nonneg z]
    · exact le_max_left _ _
  -- the bound off `w = 1`, on the wider strip
  have hoff : ∀ z : ℂ, z ≠ 1 → |z.re| ≤ T + 1 →
      ‖lFunctionMulSubOne χ z‖ ≤ B * ((q : ℝ) * (2 + ‖z‖)) ^ max A 0 := by
    intro z hz hzT
    rw [lFunctionMulSubOne_eq χ hz]
    exact (hbd q χ z hzT).trans (hmono z)
  by_cases hw1 : w = 1
  · subst hw1
    have hcont : ContinuousAt
        (fun z : ℂ => ‖lFunctionMulSubOne χ z‖ - B * ((q : ℝ) * (2 + ‖z‖)) ^ max A 0) 1 := by
      apply ContinuousAt.sub
      · exact (differentiable_lFunctionMulSubOne χ).continuous.continuousAt.norm
      · apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.rpow_const
        · exact continuousAt_const.mul (continuousAt_const.add continuous_norm.continuousAt)
        · right; exact le_max_right _ _
    have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        ‖lFunctionMulSubOne χ z‖ - B * ((q : ℝ) * (2 + ‖z‖)) ^ max A 0 ≤ 0 := by
      have hre : ∀ᶠ z in 𝓝 (1 : ℂ), |z.re| < T + 1 := by
        have h1 : |(1 : ℂ).re| < T + 1 := by simp at hw ⊢; linarith
        exact (continuous_abs.comp continuous_re).continuousAt.eventually_lt
          continuousAt_const h1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hre] with z hz hzT
      exact sub_nonpos.mpr (hoff z hz hzT.le)
    have := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    linarith
  · exact hoff w hw1 (by linarith)


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
