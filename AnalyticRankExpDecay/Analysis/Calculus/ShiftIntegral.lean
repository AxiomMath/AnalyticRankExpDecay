module

public import Mathlib.Analysis.Distribution.TemperateGrowth

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.TypeStar

/-!
# Smoothness of shifted integrals of functions of temperate growth

Let `μ` be a finite measure, `φ : α → ℝ` measurable with all moments `(1 + |φ|)^K` integrable,
`e` a vector and `g` a function of temperate growth. Then `p ↦ ∫ g(p + φ(a) e) dμ(a)` is `C^∞`:
every derivative of `g` has temperate growth, so it is dominated near `p₀` by a multiple of
`(1 + |φ|)^K`, and the derivatives pass under the integral by dominated differentiation. This is
the smoothness of the Gamma-convolved detectors (`φ(x) = -δ log x`, `μ` a Gamma law).

## Main results

* `hasTemperateGrowth_fderiv`: the derivative of a function of temperate growth has temperate
  growth.
* `contDiff_integral_shift`: `p ↦ ∫ g(p + φ(a) e) dμ(a)` is smooth.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace ShiftIntegral

open MeasureTheory Filter Topology Metric

universe u

/-- The derivative of a function of temperate growth has temperate growth. -/
theorem hasTemperateGrowth_fderiv {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : g.HasTemperateGrowth) :
    (fderiv ℝ g).HasTemperateGrowth := by
  refine ⟨hg.1.fderiv_right (by simp), fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hg.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩

/-- `1 + ‖p + s • e‖ ≤ (2 + ‖p₀‖ + ‖e‖) (1 + |s|)` for `p` within `1` of `p₀`. -/
theorem one_add_norm_shift_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₀ p : E} (hp : p ∈ ball p₀ 1) (e : E) (s : ℝ) :
    1 + ‖p + s • e‖ ≤ (2 + ‖p₀‖ + ‖e‖) * (1 + |s|) := by
  have h1 : ‖p‖ ≤ ‖p₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' p p₀
    rw [mem_ball, dist_eq_norm] at hp
    linarith
  have h2 : ‖p + s • e‖ ≤ ‖p‖ + |s| * ‖e‖ := by
    calc ‖p + s • e‖ ≤ ‖p‖ + ‖s • e‖ := norm_add_le _ _
      _ = ‖p‖ + |s| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h3 : 0 ≤ |s| := abs_nonneg s
  have h4 : 0 ≤ ‖e‖ := norm_nonneg e
  have h5 : 0 ≤ ‖p₀‖ := norm_nonneg p₀
  nlinarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem aestronglyMeasurable_comp_shift {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {φ : α → ℝ} (hφ : AEMeasurable φ μ) (e : E) {g : E → F}
    (hg : Continuous g) (p : E) : AEStronglyMeasurable (fun a => g (p + φ a • e)) μ :=
  (hg.comp (continuous_const.add (continuous_id.smul (continuous_const (y := e))))
    ).comp_aestronglyMeasurable (g := fun s : ℝ => g (p + s • e)) hφ.aestronglyMeasurable

private theorem shift_bound {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) {p₀ p : E} (hp : p ∈ ball p₀ 1) (e : E) (s : ℝ) :
    ‖g (p + s • e)‖ ≤ C * (2 + ‖p₀‖ + ‖e‖) ^ k * (1 + |s|) ^ k := by
  calc ‖g (p + s • e)‖ ≤ C * (1 + ‖p + s • e‖) ^ k := hb _
    _ ≤ C * ((2 + ‖p₀‖ + ‖e‖) * (1 + |s|)) ^ k := by
        gcongr
        exact one_add_norm_shift_le hp e s
    _ = _ := by rw [mul_pow]; ring

/-- **Smoothness of shifted integrals.** -/
theorem contDiff_integral_shift [IsFiniteMeasure μ] {φ : α → ℝ} (hφ : AEMeasurable φ μ)
    (hmom : ∀ K : ℕ, Integrable (fun a => (1 + |φ a|) ^ K) μ) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : E → F),
      g.HasTemperateGrowth → ContDiff ℝ n (fun p => ∫ a, g (p + φ a • e) ∂μ) := by
  induction n with
  | zero =>
    intro F _ _ _ g hg
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨k, C, hC, hb⟩ := hg.norm_iteratedFDeriv_le_uniform 0
    have hb0 : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k := fun x => by
      simpa using hb 0 le_rfl x
    refine continuousAt_of_dominated
      (bound := fun a => C * (2 + ‖p₀‖ + ‖e‖) ^ k * (1 + |φ a|) ^ k)
      (Eventually.of_forall fun p => aestronglyMeasurable_comp_shift hφ e hg.1.continuous p) ?_
      ((hmom k).const_mul _) (ae_of_all _ fun a => ?_)
    · filter_upwards [ball_mem_nhds p₀ one_pos] with p hp
      exact ae_of_all _ fun a => shift_bound hC hb0 hp e (φ a)
    · exact (hg.1.continuous.comp (continuous_id.add continuous_const)).continuousAt
  | succ n ih =>
    intro F _ _ _ g hg
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun p => ∫ a, fderiv ℝ g (p + φ a • e) ∂μ,
      ih (fderiv ℝ g) (hasTemperateGrowth_fderiv hg), fun p₀ => ?_⟩
    obtain ⟨k, C, hC, hb⟩ := hg.norm_iteratedFDeriv_le_uniform 1
    have hb0 : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k := fun x => by
      simpa using hb 0 (by norm_num) x
    have hb1 : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ k := fun x => by
      have := hb 1 le_rfl x
      rwa [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ g), norm_iteratedFDeriv_fderiv]
    have hbi : Integrable (fun a => C * (2 + ‖p₀‖ + ‖e‖) ^ k * (1 + |φ a|) ^ k) μ :=
      (hmom k).const_mul _
    have hdiff : Differentiable ℝ g := hg.1.differentiable (by simp)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds p₀ one_pos)
      (Eventually.of_forall fun p => aestronglyMeasurable_comp_shift hφ e hg.1.continuous p)
      (hbi.mono' (aestronglyMeasurable_comp_shift hφ e hg.1.continuous p₀)
        (ae_of_all _ fun a => shift_bound hC hb0 (mem_ball_self one_pos) e (φ a)))
      (aestronglyMeasurable_comp_shift (F := E →L[ℝ] F) hφ e (hg.1.continuous_fderiv (by simp)) p₀)
      (ae_of_all _ fun a p hp => shift_bound hC hb1 hp e (φ a)) hbi
      (ae_of_all _ fun a p _ => ?_)
    have := (hdiff (p + φ a • e)).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (φ a • e))
    exact this


end ShiftIntegral


end AnalyticRankExpDecay

end
