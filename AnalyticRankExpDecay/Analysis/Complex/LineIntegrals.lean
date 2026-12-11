module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import AnalyticRankExpDecay.Analysis.Transforms
import Mathlib.Tactic.Lemma

/-!
# Integrals along horizontal and vertical lines

Bounds and limits for integrals of `F(c + i v)` over a horizontal segment `c ∈ [a, b]` when `F`
decays like `(1 + |v|)⁻³`, and the congruence lemma for `verticalIntegral`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter
open scoped Topology Interval

/-- A horizontal segment integral is bounded by the length times the bound on the integrand. -/
theorem norm_horizontalIntegral_le {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) (v : ℝ) :
    ‖∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)‖ ≤
      C * ((1 + |v|) ^ (3 : ℕ))⁻¹ * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro c hc
  rw [uIoc_of_le hab] at hc
  exact hb c ⟨hc.1.le, hc.2⟩ v

/-- `verticalIntegral` only sees the line. -/
lemma verticalIntegral_congr {α : ℝ} {F H : ℂ → ℂ}
    (h : ∀ y : ℝ, F ((α : ℂ) + (y : ℂ) * Complex.I) = H ((α : ℂ) + (y : ℂ) * Complex.I)) :
    verticalIntegral α F = verticalIntegral α H := by
  unfold verticalIntegral
  congr 1
  exact integral_congr_ae (Eventually.of_forall h)

/-- Under a bound `C (1 + |v|)⁻³` on the segment, the horizontal integral tends to `0` as
`v → ∞`. -/
theorem tendsto_horizontalIntegral_of_cubic_decay {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) :
    Tendsto (fun v : ℝ => ∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => 1 + v) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have ht : Tendsto (fun v : ℝ => ((1 + v) ^ (3 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp h1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using (ht.const_mul C).mul_const |b - a|)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  simpa only [abs_of_nonneg hv] using norm_horizontalIntegral_le hab hb v

end AnalyticRankExpDecay
