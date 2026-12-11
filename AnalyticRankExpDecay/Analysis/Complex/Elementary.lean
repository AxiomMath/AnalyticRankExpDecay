module

public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Elementary facts about complex numbers

Small facts about complex numbers used throughout: nonvanishing of `1 - a` for `‖a‖ < 1`, squares of
bounded numbers, and real parts of powers and products of real numbers.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- `1 - A ≠ 0` when `‖A‖ < 1`. -/
theorem one_sub_ne_zero_of_norm_lt_one {A : ℂ} (hA : ‖A‖ < 1) : 1 - A ≠ 0 := by
  intro h
  have : A = 1 := by linear_combination -h
  rw [this, norm_one] at hA
  exact lt_irrefl _ hA

/-- `‖t²‖ ≤ ρ²` when `‖t‖ ≤ ρ`. -/
lemma norm_sq_le_sq_of_norm_le {t : ℂ} {ρ : ℝ} (ht : ‖t‖ ≤ ρ) : ‖t ^ 2‖ ≤ ρ ^ 2 := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht 2

/-- Powers of a real complex number are real. -/
theorem im_pow_eq_zero {z : ℂ} (hz : z.im = 0) (k : ℕ) : (z ^ k).im = 0 := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz])
  rw [this, ← Complex.ofReal_pow]
  exact Complex.ofReal_im _

/-- Finite products of real complex numbers are real. -/
theorem im_prod_eq_zero {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, (g i).im = 0) : (∏ i ∈ s, g i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Complex.mul_im, hg a (Finset.mem_insert_self a s),
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
    simp

end AnalyticRankExpDecay
