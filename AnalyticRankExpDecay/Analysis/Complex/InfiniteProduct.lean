module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Infinite products of complex numbers

Infinite products `∏' i, f i` with `∑ ‖f i - 1‖ < ∞`: convergence, the bound
`‖∏' f‖ ≤ exp (∑ ‖f i - 1‖)`, and a perturbation bound for one factor.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- An infinite product `∏ f i` with `∑ ‖f i - 1‖` summable converges to its value. -/
lemma hasProd_tprod_of_summable_norm_sub_one {ι : Type*} (f : ι → ℂ)
    (hs : Summable fun i => ‖f i - 1‖) : HasProd f (∏' i, f i) := by
  have := multipliable_one_add_of_summable hs
  simp only [add_sub_cancel] at this
  exact this.hasProd

/-- `‖∏' f‖ ≤ exp (∑' ‖f - 1‖)` when `∑ ‖f - 1‖` converges. -/
theorem norm_tprod_le_exp {ι : Type*} (f : ι → ℂ) (hs : Summable fun i => ‖f i - 1‖) :
    ‖∏' i, f i‖ ≤ Real.exp (∑' i, ‖f i - 1‖) := by
  have hm : Multipliable f := by
    simpa using multipliable_one_add_of_summable (f := fun i => f i - 1) hs
  refine hasProd_le_of_prod_le hm.hasProd.norm fun s => ?_
  calc ∏ i ∈ s, ‖f i‖ ≤ ∏ i ∈ s, Real.exp ‖f i - 1‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        calc ‖f i‖ = ‖(f i - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖f i - 1‖ + 1 := by simpa using norm_add_le (f i - 1) 1
          _ ≤ Real.exp ‖f i - 1‖ := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ s, ‖f i - 1‖) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' i, ‖f i - 1‖) :=
        Real.exp_le_exp.mpr (hs.sum_le_tsum s (fun _ _ => norm_nonneg _))

/-- `‖(1 + a) w - 1‖ ≤ (A + B + A B) ρ` from `‖w - 1‖ ≤ A ρ`, `‖a‖ ≤ B ρ`, `ρ ≤ 1`. -/
lemma norm_mul_one_add_sub_one_le {w a : ℂ} {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hw : ‖w - 1‖ ≤ A * ρ) (ha : ‖a‖ ≤ B * ρ) :
    ‖w * (1 + a) - 1‖ ≤ (A + B + A * B) * ρ := by
  have e : w * (1 + a) - 1 = (w - 1) + a + (w - 1) * a := by ring
  rw [e]
  have h1 : ‖(w - 1) * a‖ ≤ A * B * ρ := by
    rw [norm_mul]
    calc ‖w - 1‖ * ‖a‖ ≤ (A * ρ) * (B * ρ) := mul_le_mul hw ha (norm_nonneg _) (by positivity)
      _ = A * B * ρ * ρ := by ring
      _ ≤ A * B * ρ * 1 := by gcongr
      _ = A * B * ρ := by ring
  calc ‖(w - 1) + a + (w - 1) * a‖ ≤ ‖w - 1‖ + ‖a‖ + ‖(w - 1) * a‖ := norm_add₃_le
    _ ≤ A * ρ + B * ρ + A * B * ρ := by gcongr
    _ = (A + B + A * B) * ρ := by ring

end AnalyticRankExpDecay
