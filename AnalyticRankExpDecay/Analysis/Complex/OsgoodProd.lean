/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
/- This file is adapted from xiyin137/OSreconstruction
(`OSReconstruction/SCV/SeparatelyAnalytic.lean`, commit 135ed13, Apache License 2.0). -/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Osgood's lemma (product form)

A continuous function `f : ℂ × E → ℂ` on an open product `U₁ ×ˢ U₂` which is holomorphic in each
factor separately is jointly holomorphic. The proof bounds the Taylor remainder of `z ↦ f(z, x)`
uniformly in `x` near a point, through the Cauchy power series and its coefficient bounds, and
shows that the `z`-derivative is continuous in `x`; together with the derivative in `x` this gives
a joint Fréchet derivative.

## Main results

* `exists_norm_taylor_remainder_le`: a uniform Taylor remainder bound for a continuous family of
  holomorphic functions.
* `differentiableOn_of_separately`: Osgood's lemma for `ℂ × E`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.Osgood

noncomputable section

open Complex Filter Topology Set MeasureTheory intervalIntegral

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Uniform estimates for a family of holomorphic functions -/

omit [NormedSpace ℂ E] in
/-- The `z`-derivative of `f(z, x)` at `z₀` is continuous in `x` when `f` is jointly continuous
and holomorphic in `z`. By the Cauchy integral formula
`∂_z f(z₀, x) = (2πi)⁻¹ ∮ f(ζ, x) / (ζ - z₀)² dζ`, and the integrand is continuous in `x` and
uniformly bounded on the circle. -/
lemma continuousAt_deriv_of_continuousOn [CompleteSpace E]
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set E} (hV : IsOpen V)
    (f : ℂ × E → ℂ)
    (hf_cont : ContinuousOn f (Metric.closedBall z₀ ρ ×ˢ V))
    (hf_z : ∀ x ∈ V, DifferentiableOn ℂ (fun z => f (z, x)) (Metric.closedBall z₀ ρ))
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ContinuousAt (fun x => deriv (fun z => f (z, x)) z₀) x₀ := by
  -- Strategy: Use Complex.cderiv (Cauchy integral for derivative) at radius ρ/2.
  -- cderiv = deriv by Cauchy formula, and norm_cderiv_sub_lt gives a Cauchy estimate.
  -- Tube lemma gives uniform bound on sphere → bound on derivative difference.
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Setup: radius ρ' = ρ/2 for cderiv, with closedBall z₀ ρ' ⊂ ball z₀ ρ
  set ρ' := ρ / 2 with hρ'_def
  have hρ' : 0 < ρ' := by positivity
  have hρ'_lt : ρ' < ρ := by linarith
  have h_sphere_sub : Metric.sphere z₀ ρ' ⊆ Metric.closedBall z₀ ρ :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ'_lt.le)
  -- cderiv ρ' agrees with deriv for each x ∈ V
  have h_cderiv : ∀ x ∈ V,
      Complex.cderiv ρ' (fun z => f (z, x)) z₀ = deriv (fun z => f (z, x)) z₀ := by
    intro x hx
    exact Complex.cderiv_eq_deriv Metric.isOpen_ball
      ((hf_z x hx).mono Metric.ball_subset_closedBall) hρ'
      (Metric.closedBall_subset_ball hρ'_lt)
  -- ContinuousOn on sphere for norm_cderiv_sub_lt
  have h_cont_sp : ∀ x ∈ V,
      ContinuousOn (fun z => f (z, x)) (Metric.sphere z₀ ρ') := by
    intro x hx; exact ((hf_z x hx).continuousOn).mono h_sphere_sub
  -- Get δ_V with ball x₀ δ_V ⊆ V
  obtain ⟨δ_V, hδ_V, hball_V⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  -- Tube lemma: uniform bound ‖f(w,x) - f(w,x₀)‖ < ε*ρ' on closedBall z₀ ρ
  have h_nhds : ∀ w ∈ Metric.closedBall z₀ ρ,
      ∃ εw > 0, ∀ w' ∈ Metric.closedBall z₀ ρ, ∀ x ∈ V,
        ‖w' - w‖ < εw → ‖x - x₀‖ < εw → ‖f (w', x) - f (w, x₀)‖ < ε * ρ' / 2 := by
    intro w hw
    have h_cwa := hf_cont (w, x₀) ⟨hw, hx₀⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at h_cwa
    obtain ⟨δw, hδw, hball⟩ := h_cwa (ε * ρ' / 2) (by positivity)
    refine ⟨δw, hδw, fun w' hw' x hx hw'_near hx_near => ?_⟩
    have h_dist : dist (w', x) (w, x₀) < δw := by
      rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])
    have := hball ⟨hw', hx⟩ h_dist
    rwa [dist_eq_norm] at this
  have h_choice : ∀ w, ∃ εw > 0, w ∈ Metric.closedBall z₀ ρ →
      ∀ w' ∈ Metric.closedBall z₀ ρ, ∀ x ∈ V,
        ‖w' - w‖ < εw → ‖x - x₀‖ < εw → ‖f (w', x) - f (w, x₀)‖ < ε * ρ' / 2 := by
    intro w
    by_cases hw : w ∈ Metric.closedBall z₀ ρ
    · obtain ⟨εw, hεw, hb⟩ := h_nhds w hw; exact ⟨εw, hεw, fun _ => hb⟩
    · exact ⟨1, one_pos, fun h => absurd h hw⟩
  choose εw hεw h_bound_εw using h_choice
  obtain ⟨t, ht_sub, ht_cover⟩ := (isCompact_closedBall z₀ ρ).elim_nhds_subcover
    (fun w => Metric.ball w (εw w)) (fun w _ => Metric.ball_mem_nhds w (hεw w))
  have ht_ne : t.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    exact absurd (ht_cover (Metric.mem_closedBall_self hρ.le)) (by simp [h_empty])
  set δ₁ := t.inf' ht_ne εw
  have hδ₁ : 0 < δ₁ := by rw [Finset.lt_inf'_iff]; intro w _; exact hεw w
  have h_unif : ∀ w ∈ Metric.closedBall z₀ ρ, ∀ x ∈ V, ‖x - x₀‖ < δ₁ →
      ‖f (w, x) - f (w, x₀)‖ < ε * ρ' := by
    intro w hw x hx hxδ
    obtain ⟨wᵢ, hwᵢ_mem, hw_in_ball⟩ := Set.mem_iUnion₂.mp (ht_cover hw)
    rw [Metric.mem_ball, dist_eq_norm] at hw_in_ball
    have hδ₁_le : δ₁ ≤ εw wᵢ := Finset.inf'_le _ hwᵢ_mem
    have hwᵢ_in := ht_sub wᵢ hwᵢ_mem
    have h1 := h_bound_εw wᵢ hwᵢ_in w hw x hx hw_in_ball (lt_of_lt_of_le hxδ hδ₁_le)
    have h2 := h_bound_εw wᵢ hwᵢ_in w hw x₀ hx₀ hw_in_ball
      (by rw [sub_self, norm_zero]; exact hεw wᵢ)
    have : f (w, x) - f (w, x₀) =
        (f (w, x) - f (wᵢ, x₀)) + (f (wᵢ, x₀) - f (w, x₀)) := by ring
    rw [this]
    calc ‖(f (w, x) - f (wᵢ, x₀)) + (f (wᵢ, x₀) - f (w, x₀))‖
        ≤ ‖f (w, x) - f (wᵢ, x₀)‖ + ‖f (wᵢ, x₀) - f (w, x₀)‖ := norm_add_le _ _
      _ < ε * ρ' / 2 + ε * ρ' / 2 := add_lt_add h1 (by rwa [norm_sub_rev])
      _ = ε * ρ' := by ring
  -- Main conclusion via norm_cderiv_sub_lt
  refine ⟨min δ₁ δ_V, lt_min hδ₁ hδ_V, fun x hx => ?_⟩
  rw [dist_eq_norm] at hx
  have hx_V : x ∈ V := hball_V (show dist x x₀ < δ_V by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hx (min_le_right _ _))
  have hxδ₁ : ‖x - x₀‖ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  -- Sphere bound (sphere ⊆ closedBall)
  have h_sphere : ∀ w ∈ Metric.sphere z₀ ρ',
      ‖(fun z => f (z, x)) w - (fun z => f (z, x₀)) w‖ < ε * ρ' :=
    fun w hw => h_unif w (h_sphere_sub hw) x hx_V hxδ₁
  -- Apply Cauchy estimate
  have h_bound := Complex.norm_cderiv_sub_lt hρ' h_sphere (h_cont_sp x hx_V) (h_cont_sp x₀ hx₀)
  rw [dist_eq_norm, ← h_cderiv x hx_V, ← h_cderiv x₀ hx₀]
  calc ‖Complex.cderiv ρ' (fun z => f (z, x)) z₀ -
        Complex.cderiv ρ' (fun z => f (z, x₀)) z₀‖
      < ε * ρ' / ρ' := h_bound
    _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hρ')

/-- The linear term of the Cauchy power series: `p₁(h) = g'(z₀) h`. -/
private lemma cauchyPowerSeries_one_eq_deriv_mul (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ)) (h : ℂ) :
    (cauchyPowerSeries g z₀ ρ 1) (fun _ => h) = deriv g z₀ * h := by
  set R : NNReal := ⟨ρ, hρ.le⟩
  have hR : (0 : NNReal) < R := by exact_mod_cast hρ
  have hps := hg.hasFPowerSeriesOnBall hR
  set p := cauchyPowerSeries g z₀ ρ
  have hd : deriv g z₀ = (p 1) (fun _ => 1) := hps.hasFPowerSeriesAt.deriv
  -- p 1 (fun _ => h) = h • p 1 (fun _ => 1) by multilinearity
  have h_smul : (p 1) (fun _ => h) = h • (p 1) (fun _ => 1) := by
    conv_lhs => rw [show (fun _ : Fin 1 => h) = (fun i => h • (fun _ : Fin 1 => (1:ℂ)) i) from
      by ext; simp]
    rw [(p 1).map_smul_univ (fun _ => h) (fun _ => 1)]
    simp [Finset.prod_const, smul_eq_mul]
  rw [h_smul, hd, smul_eq_mul, mul_comm]

/-- The geometric tail bound `∑_{n ≥ 0} M r^{n+2} ≤ 2 M r²` for `0 ≤ r < 1/2`. -/
private lemma tsum_geometric_tail_le (M r : ℝ) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hr2 : r < 1 / 2) :
    ∑' n, M * r ^ (n + 2) ≤ 2 * M * r ^ 2 := by
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  conv_lhs => rw [show (fun n => M * r ^ (n + 2)) = (fun n => M * r ^ 2 * r ^ n) from
    by ext n; ring]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]
  calc M * r ^ 2 * (1 - r)⁻¹
      ≤ M * r ^ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_comm₀ h1r (by norm_num : (0:ℝ) < 2)]
        linarith
    _ = 2 * M * r ^ 2 := by ring

/-- The Cauchy coefficient bound `‖pₙ(h)‖ ≤ M (‖h‖ / ρ)ⁿ`. -/
private lemma cauchyPowerSeries_coeff_bound (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ))
    (M : ℝ) (hM : ∀ w ∈ Metric.closedBall z₀ ρ, ‖g w‖ ≤ M) (n : ℕ) (h : ℂ) :
    ‖(cauchyPowerSeries g z₀ ρ n) (fun _ => h)‖ ≤ M * (‖h‖ / ρ) ^ n := by
  set p := cauchyPowerSeries g z₀ ρ
  -- Step 1: ‖p n (fun _ => h)‖ ≤ ‖p n‖ * ‖h‖^n
  have h1 : ‖(p n) (fun _ => h)‖ ≤ ‖p n‖ * ‖h‖ ^ n := by
    have := (p n).le_opNorm (fun _ => h)
    simp only [Finset.prod_const, Finset.card_fin] at this
    exact this
  -- Step 2: ‖p n‖ ≤ A * |ρ|⁻¹^n by Cauchy estimates
  have h2 := norm_cauchyPowerSeries_le g z₀ ρ n
  set A := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap z₀ ρ θ)‖ with hA_def
  -- Step 3: A ≤ M (bound the integral)
  have hg_cont : Continuous (fun θ => g (circleMap z₀ ρ θ)) :=
    hg.continuousOn.comp_continuous (lipschitzWith_circleMap z₀ ρ).continuous
      (fun θ => circleMap_mem_closedBall z₀ hρ.le θ)
  have h_int_bound : ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
      ‖g (circleMap z₀ ρ θ)‖ ≤ 2 * Real.pi * M := by
    have h_mono := intervalIntegral.integral_mono_on
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hg_cont.norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.MeasureSpace.volume))
      (fun θ _ => hM _ (circleMap_mem_closedBall z₀ hρ.le θ))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_mono
    linarith
  have hA_le : A ≤ M := by
    calc A = (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
        ‖g (circleMap z₀ ρ θ)‖ := rfl
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M) := by
          apply mul_le_mul_of_nonneg_left h_int_bound (by positivity)
      _ = M := by field_simp
  -- Step 4: Combine all bounds
  have hρ_abs : |ρ| = ρ := abs_of_pos hρ
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM z₀ (Metric.mem_closedBall_self hρ.le))
  calc ‖(p n) (fun _ => h)‖
      ≤ ‖p n‖ * ‖h‖ ^ n := h1
    _ ≤ A * |ρ|⁻¹ ^ n * ‖h‖ ^ n := by
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
    _ ≤ M * |ρ|⁻¹ ^ n * ‖h‖ ^ n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_le (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _))
          (pow_nonneg (norm_nonneg _) _)
    _ = M * (‖h‖ / ρ) ^ n := by
        rw [hρ_abs, div_eq_mul_inv, mul_pow]; ring

/-- The first-order Taylor remainder is the tail `∑_{n ≥ 2} pₙ(h)` of the power series. -/
private lemma taylor_remainder_eq_tsum (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ))
    (h : ℂ) (hh : ‖h‖ < ρ) :
    g (z₀ + h) - g z₀ - deriv g z₀ * h =
      ∑' n, (cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h) := by
  set R : NNReal := ⟨ρ, hρ.le⟩
  have hR : (0 : NNReal) < R := by exact_mod_cast hρ
  have hps := hg.hasFPowerSeriesOnBall hR
  have hh_mem : h ∈ Metric.eball (0 : ℂ) R := by
    change edist h 0 < ↑R
    rw [eDist_eq_eNorm_sub, sub_zero]
    exact_mod_cast hh
  -- Full series sums to g(z₀ + h)
  have h_hassum : HasSum (fun n => (cauchyPowerSeries g z₀ ρ n) (fun _ => h))
      (g (z₀ + h)) := hps.hasSum hh_mem
  -- Use hasSum_nat_add_iff' to extract the tail
  have h_tail := (hasSum_nat_add_iff' (f := fun n =>
      (cauchyPowerSeries g z₀ ρ n) (fun _ => h)) 2).mpr h_hassum
  -- h_tail sums to g(z₀+h) - ∑ i in range 2, f i
  have h_range : ∑ i ∈ Finset.range 2,
      (cauchyPowerSeries g z₀ ρ i) (fun _ => h) =
    (cauchyPowerSeries g z₀ ρ 0) (fun _ : Fin 0 => h) +
    (cauchyPowerSeries g z₀ ρ 1) (fun _ => h) := by
    simp [Finset.sum_range_succ]
  -- Identify the two terms
  have hf0 : (cauchyPowerSeries g z₀ ρ 0) (fun _ : Fin 0 => h) = g z₀ :=
    hps.coeff_zero _
  have hf1 := cauchyPowerSeries_one_eq_deriv_mul z₀ ρ hρ g hg h
  rw [show g (z₀ + h) - g z₀ - deriv g z₀ * h =
    g (z₀ + h) - (∑ i ∈ Finset.range 2, (cauchyPowerSeries g z₀ ρ i) (fun _ => h))
    from by rw [h_range, hf0, hf1]; ring]
  exact h_tail.tsum_eq.symm

/-- The tail of the Cauchy power series is summable. -/
private lemma taylor_tail_summable (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ))
    (h : ℂ) (hh : ‖h‖ < ρ) :
    Summable (fun n => (cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h)) := by
  set R : NNReal := ⟨ρ, hρ.le⟩
  have hR : (0 : NNReal) < R := by exact_mod_cast hρ
  have hps := hg.hasFPowerSeriesOnBall hR
  have hh_mem : z₀ + h ∈ Metric.eball z₀ R := by
    change edist (z₀ + h) z₀ < ↑R
    rw [eDist_eq_eNorm_sub, add_sub_cancel_left]
    exact_mod_cast hh
  -- The full series is summable (HasSum implies Summable)
  have h_sum := (hps.hasSum_sub hh_mem).summable
  simp only [add_sub_cancel_left] at h_sum
  -- The tail of a summable series is summable
  exact h_sum.comp_injective (fun _ _ h => by omega)

/-- The tail of the Cauchy power series is at most `4 M ‖h‖² / ρ²` for `‖h‖ < ρ / 2`, by the
coefficient bound and the geometric tail bound. -/
private lemma taylor_tail_norm_le (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ))
    (M : ℝ) (hM : ∀ w ∈ Metric.closedBall z₀ ρ, ‖g w‖ ≤ M)
    (h : ℂ) (hh : ‖h‖ < ρ / 2) :
    ‖∑' n, (cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h)‖ ≤
      4 * M / ρ ^ 2 * ‖h‖ ^ 2 := by
  have hh_lt_ρ : ‖h‖ < ρ := by linarith
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM z₀ (Metric.mem_closedBall_self hρ.le))
  -- Ratio r = ‖h‖/ρ < 1/2
  set r := ‖h‖ / ρ with hr_def
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) hρ.le
  have hr_half : r < 1 / 2 := by
    rw [hr_def, div_lt_div_iff₀ hρ (by norm_num : (0:ℝ) < 2)]; linarith
  -- Step 1: ‖∑' an‖ ≤ ∑' ‖an‖
  -- Need summability of norms
  have h_tail_sum := taylor_tail_summable z₀ ρ hρ g hg h hh_lt_ρ
  have h_norm_sum : Summable (fun n => ‖(cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h)‖) :=
    h_tail_sum.norm
  have h1 := norm_tsum_le_tsum_norm h_norm_sum
  -- Step 2: ‖an‖ ≤ M * r^(n+2) by coefficient bound
  have h_coeff : ∀ n, ‖(cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h)‖ ≤ M * r ^ (n + 2) :=
    fun n => cauchyPowerSeries_coeff_bound z₀ ρ hρ g hg M hM (n + 2) h
  -- Step 3: ∑' ‖an‖ ≤ ∑' M * r^(n+2)
  have h_geom_sum : Summable (fun n => M * r ^ (n + 2)) := by
    have : Summable (fun n => M * r ^ 2 * r ^ n) :=
      (summable_geometric_of_lt_one hr_nn (by linarith)).mul_left (M * r ^ 2)
    convert this using 1; ext n; ring
  have h2 : ∑' n, ‖(cauchyPowerSeries g z₀ ρ (n + 2)) (fun _ => h)‖ ≤
      ∑' n, M * r ^ (n + 2) :=
    h_norm_sum.tsum_le_tsum h_coeff h_geom_sum
  -- Step 4: ∑' M * r^(n+2) ≤ 2 * M * r² by geometric tail
  have h3 := tsum_geometric_tail_le M r hM_nn hr_nn hr_half
  -- Step 5: 2 * M * r² ≤ 4 * M / ρ² * ‖h‖²
  -- Since r = ‖h‖/ρ, r² = ‖h‖²/ρ², so M * r² = M * ‖h‖² / ρ²
  have h4 : 2 * M * r ^ 2 ≤ 4 * M / ρ ^ 2 * ‖h‖ ^ 2 := by
    rw [hr_def, div_pow]
    have hρ2 : (ρ : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [sq_nonneg ‖h‖]
  linarith

/-- The Taylor remainder bound `‖g(z₀ + h) - g(z₀) - g'(z₀) h‖ ≤ 4 M ‖h‖² / ρ²` for
`‖h‖ < ρ / 2`. -/
private lemma taylor_remainder_single {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ ρ))
    {M : ℝ} (hM : ∀ w ∈ Metric.closedBall z₀ ρ, ‖g w‖ ≤ M)
    {h : ℂ} (hh : ‖h‖ < ρ / 2) :
    ‖g (z₀ + h) - g z₀ - deriv g z₀ * h‖ ≤ 4 * M / ρ ^ 2 * ‖h‖ ^ 2 := by
  rw [taylor_remainder_eq_tsum z₀ ρ hρ g hg h (by linarith)]
  exact taylor_tail_norm_le z₀ ρ hρ g hg M hM h hh

omit [NormedSpace ℂ E] in
/-- A function continuous on `closedBall z₀ ρ ×ˢ V` is bounded at the points `(w, x)` with
`w ∈ closedBall z₀ ρ`, `x ∈ V` and `‖x - x₀‖ < δ`, for some `δ > 0`: it is bounded on the
compact slice `closedBall z₀ ρ × {x₀}`, and the tube lemma gives a uniform `δ`. -/
private lemma uniform_bound_near_point [CompleteSpace E]
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set E}
    (f : ℂ × E → ℂ)
    (hf_cont : ContinuousOn f (Metric.closedBall z₀ ρ ×ˢ V))
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ (M : ℝ) (δ : ℝ), 0 ≤ M ∧ 0 < δ ∧
      ∀ w ∈ Metric.closedBall z₀ ρ, ∀ x ∈ V, ‖x - x₀‖ < δ → ‖f (w, x)‖ ≤ M := by
  -- Step 1: f is bounded on the compact slice closedBall z₀ ρ × {x₀}
  have hK₀ : IsCompact (Metric.closedBall z₀ ρ ×ˢ ({x₀} : Set E)) :=
    (isCompact_closedBall z₀ ρ).prod isCompact_singleton
  have hK₀_sub : Metric.closedBall z₀ ρ ×ˢ ({x₀} : Set E) ⊆ Metric.closedBall z₀ ρ ×ˢ V :=
    Set.prod_mono le_rfl (Set.singleton_subset_iff.mpr hx₀)
  obtain ⟨M₀, hM₀⟩ := hK₀.exists_bound_of_continuousOn (hf_cont.mono hK₀_sub)
  set M := |M₀| + 1 with hM_def
  -- Step 2: For each w ∈ closedBall z₀ ρ, ContinuousOn of f at (w, x₀) gives a neighborhood
  -- where ‖f‖ < M. We use the open preimage approach.
  -- The norm function (fun p => ‖f p‖) is ContinuousOn on the domain.
  -- The set {p | ‖f p‖ < M} is open in the ambient space when f is continuous.
  -- But f is only ContinuousOn, so we use nhdsWithin.
  -- For each (w, x₀) with w ∈ closedBall z₀ ρ:
  --   ‖f(w, x₀)‖ ≤ M₀ < |M₀| + 1 = M
  --   By ContinuousWithinAt: {p | ‖f p‖ < M} ∈ nhdsWithin (w,x₀) (domain)
  --   So there's an open U_w ∋ (w,x₀) with ‖f‖ < M on U_w ∩ domain
  -- By compactness of closedBall z₀ ρ, finitely many U_w cover.
  -- Extracting the "x-component" gives a uniform δ.
  have hM₀_lt_M : ∀ w ∈ Metric.closedBall z₀ ρ, ‖f (w, x₀)‖ < M := by
    intro w hw
    have := hM₀ (w, x₀) ⟨hw, Set.mem_singleton x₀⟩
    calc ‖f (w, x₀)‖ ≤ M₀ := this
      _ ≤ |M₀| := le_abs_self M₀
      _ < |M₀| + 1 := lt_add_one _
  -- For each w, get a neighborhood where ‖f‖ < M
  have h_nhds : ∀ w ∈ Metric.closedBall z₀ ρ,
      ∃ ε > 0, ∀ w' x', ‖w' - w‖ < ε → ‖x' - x₀‖ < ε → x' ∈ V →
        w' ∈ Metric.closedBall z₀ ρ → ‖f (w', x')‖ < M := by
    intro w hw
    have h_cont_at := hf_cont (w, x₀) ⟨hw, hx₀⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at h_cont_at
    obtain ⟨ε, hε, hδ_ball⟩ := h_cont_at (M - ‖f (w, x₀)‖) (by linarith [hM₀_lt_M w hw])
    refine ⟨ε, hε, fun w' x' hw' hx' hxV hw'_ball => ?_⟩
    have h_mem : (w', x') ∈ Metric.closedBall z₀ ρ ×ˢ V := ⟨hw'_ball, hxV⟩
    have h_dist : dist (w', x') (w, x₀) < ε := by
      rw [Prod.dist_eq]
      exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])
    have := hδ_ball h_mem h_dist
    rw [dist_eq_norm] at this
    have h_tri := norm_sub_norm_le (f (w', x')) (f (w, x₀))
    linarith
  -- Step 3: By compactness of closedBall z₀ ρ, extract finite subcover and uniform δ
  -- Choose ε for each w (using classical choice; for w ∉ closedBall, pick 1)
  have h_choice : ∀ w, ∃ ε > 0, w ∈ Metric.closedBall z₀ ρ →
      ∀ w' x', ‖w' - w‖ < ε → ‖x' - x₀‖ < ε → x' ∈ V →
        w' ∈ Metric.closedBall z₀ ρ → ‖f (w', x')‖ < M := by
    intro w
    by_cases hw : w ∈ Metric.closedBall z₀ ρ
    · obtain ⟨ε, hε, hb⟩ := h_nhds w hw
      exact ⟨ε, hε, fun _ => hb⟩
    · exact ⟨1, one_pos, fun h => absurd h hw⟩
  choose ε hε h_bound_ε using h_choice
  -- Cover closedBall by balls
  have hK : IsCompact (Metric.closedBall z₀ ρ) := isCompact_closedBall z₀ ρ
  have h_cover_nhds : ∀ w ∈ Metric.closedBall z₀ ρ,
      Metric.ball w (ε w) ∈ nhds w :=
    fun w _ => Metric.ball_mem_nhds w (hε w)
  obtain ⟨t, ht_sub, ht_cover⟩ := hK.elim_nhds_subcover (fun w => Metric.ball w (ε w)) h_cover_nhds
  -- Take δ = min over t of ε values
  have ht_ne : t.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have := ht_cover (Metric.mem_closedBall_self (le_of_lt hρ))
    simp [h_empty] at this
  set δ₁ := t.inf' ht_ne ε
  have hδ₁_pos : 0 < δ₁ := by
    rw [Finset.lt_inf'_iff]
    intro w _; exact hε w
  refine ⟨M, δ₁, ?_, hδ₁_pos, fun w hw x hxV hxδ => ?_⟩
  · linarith [abs_nonneg M₀]
  -- For any w ∈ closedBall, find which ball in the cover contains it
  have hw_cover := ht_cover hw
  simp only [Set.mem_iUnion] at hw_cover
  obtain ⟨wᵢ, hwᵢ_mem, hw_in_ball⟩ := hw_cover
  rw [Metric.mem_ball, dist_eq_norm] at hw_in_ball
  have hδ₁_le : δ₁ ≤ ε wᵢ := Finset.inf'_le _ hwᵢ_mem
  have hwᵢ_in : wᵢ ∈ Metric.closedBall z₀ ρ := ht_sub wᵢ hwᵢ_mem
  have := h_bound_ε wᵢ hwᵢ_in w x hw_in_ball (lt_of_lt_of_le hxδ hδ₁_le) hxV hw
  linarith

omit [NormedSpace ℂ E] in
/-- **Uniform Taylor remainder bound** for a family of holomorphic functions. If `f` is
continuous on `closedBall z₀ ρ ×ˢ V` and holomorphic in `z` for each `x ∈ V`, then
`‖f(z₀ + h, x) - f(z₀, x) - ∂_z f(z₀, x) h‖ ≤ C ‖h‖²` for `‖h‖ < ρ / 2` and `x` near `x₀`. The
remainder is `∑_{n ≥ 2} aₙ(x) hⁿ`, the Cauchy estimates give `|aₙ(x)| ≤ M / ρⁿ` with `M` a bound
for `f` near the compact slice, and the geometric series gives the bound. -/
lemma exists_norm_taylor_remainder_le [CompleteSpace E]
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set E}
    (f : ℂ × E → ℂ)
    (hf_cont : ContinuousOn f (Metric.closedBall z₀ ρ ×ˢ V))
    (hf_z : ∀ x ∈ V, DifferentiableOn ℂ (fun z => f (z, x)) (Metric.closedBall z₀ ρ))
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ (C : ℝ) (δ : ℝ), C ≥ 0 ∧ δ > 0 ∧
      ∀ (h : ℂ) (x : E), x ∈ V → ‖x - x₀‖ < δ → ‖h‖ < ρ / 2 →
      ‖f (z₀ + h, x) - f (z₀, x) - deriv (fun z => f (z, x)) z₀ * h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨M, δ, hM_nn, hδ_pos, h_bound⟩ :=
    uniform_bound_near_point hρ f hf_cont hx₀
  exact ⟨4 * M / ρ ^ 2, δ, by positivity, hδ_pos, fun h x hxV hxδ hh =>
    taylor_remainder_single hρ (hf_z x hxV) (h_bound · · x hxV hxδ) hh⟩

/-! ### Osgood's Lemma -/

/-- **Osgood's lemma (product form).** A continuous function `f : ℂ × E → ℂ` on an open product
`U₁ ×ˢ U₂` that is holomorphic in each factor separately is jointly holomorphic.

The joint Fréchet derivative is `L(h, k) = a h + B k` with `a = ∂_z f(z₀, x₀)` and
`B = D_x f(z₀, x₀)`; the remainder is `o(‖(h, k)‖)` by three estimates: the Taylor remainder in
`z` is `O(‖h‖²)` uniformly in `x`, `(a(x₀ + k) - a(x₀)) h = o(‖h‖)` by the continuity of the
`z`-derivative, and the Fréchet remainder in `x` is `o(‖k‖)`. -/
theorem differentiableOn_of_separately [CompleteSpace E]
    {U₁ : Set ℂ} {U₂ : Set E} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (f : ℂ × E → ℂ)
    (hf_cont : ContinuousOn f (U₁ ×ˢ U₂))
    (hf_z : ∀ x ∈ U₂, DifferentiableOn ℂ (fun z => f (z, x)) U₁)
    (hf_x : ∀ z ∈ U₁, DifferentiableOn ℂ (fun x => f (z, x)) U₂) :
    DifferentiableOn ℂ f (U₁ ×ˢ U₂) := by
  intro ⟨z₀, x₀⟩ ⟨hz₀, hx₀⟩
  -- Step 1: Find neighborhoods inside U₁ and U₂
  obtain ⟨ρ₀, hρ₀, hball_z⟩ := Metric.isOpen_iff.mp hU₁ z₀ hz₀
  obtain ⟨r_x, hr_x, hball_x⟩ := Metric.isOpen_iff.mp hU₂ x₀ hx₀
  set ρ := ρ₀ / 2
  have hρ : 0 < ρ := by positivity
  have hρ_lt : ρ < ρ₀ := by change ρ₀ / 2 < ρ₀; linarith
  have hcball_sub : Metric.closedBall z₀ ρ ⊆ U₁ :=
    fun w hw => hball_z (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) hρ_lt)
  -- Step 2: DifferentiableAt in each variable
  have h_z_at : DifferentiableAt ℂ (fun z => f (z, x₀)) z₀ :=
    (hf_z x₀ hx₀ z₀ hz₀).differentiableAt (hU₁.mem_nhds hz₀)
  have h_x_at : DifferentiableAt ℂ (fun x => f (z₀, x)) x₀ :=
    (hf_x z₀ hz₀ x₀ hx₀).differentiableAt (hU₂.mem_nhds hx₀)
  -- Step 3: Candidate Fréchet derivative L(h,k) = a·h + B(k)
  -- a_of x = ∂f/∂z(z₀, x), the z-derivative as a function of x
  set a_of : E → ℂ := fun x => deriv (fun z => f (z, x)) z₀
  set B : E →L[ℂ] ℂ := fderiv ℂ (fun x => f (z₀, x)) x₀
  set L : ℂ × E →L[ℂ] ℂ :=
    ContinuousLinearMap.coprod (a_of x₀ • ContinuousLinearMap.id ℂ ℂ) B
  suffices HasFDerivAt f L (z₀, x₀) from this.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- Step 4: the three estimates
  have hf_z_ball : ∀ x ∈ U₂, DifferentiableOn ℂ (fun z => f (z, x))
      (Metric.closedBall z₀ ρ) :=
    fun x hx => (hf_z x hx).mono hcball_sub
  have hf_cont_ball : ContinuousOn f (Metric.closedBall z₀ ρ ×ˢ U₂) :=
    hf_cont.mono (Set.prod_mono hcball_sub Subset.rfl)
  -- (i) Continuity of z-derivative in x
  have h_a_cont : ContinuousAt a_of x₀ :=
    continuousAt_deriv_of_continuousOn hρ hU₂ f hf_cont_ball hf_z_ball hx₀
  -- (ii) Taylor remainder bound
  obtain ⟨C_t, δ_t, hCt, hδt, h_taylor⟩ :=
    exists_norm_taylor_remainder_le hρ f hf_cont_ball hf_z_ball hx₀
  -- (iii) HasFDerivAt for x-part
  have h_x_fderiv : HasFDerivAt (fun x => f (z₀, x)) B x₀ := h_x_at.hasFDerivAt
  -- Step 5: ε-δ proof of isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Get δ₂ from continuity of a_of at x₀
  obtain ⟨δ₂, hδ₂, h_a_near⟩ := Metric.continuousAt_iff.mp h_a_cont (c / 3) (by positivity)
  -- Get δ₃ from HasFDerivAt of x-part
  have h_x_fderiv' := h_x_fderiv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at h_x_fderiv'
  obtain ⟨δ₃, hδ₃, h_x_bound⟩ :=
    Metric.eventually_nhds_iff.mp (h_x_fderiv' (show (0 : ℝ) < c / 3 from by positivity))
  -- Choose overall δ
  have hCt1 : (0 : ℝ) < C_t + 1 := by linarith
  refine Metric.eventually_nhds_iff.mpr
    ⟨min (min (ρ / 2) (c / (3 * (C_t + 1)))) (min (min δ₂ δ₃) (min δ_t r_x)),
     by positivity, fun p hp => ?_⟩
  rw [dist_zero_right] at hp
  -- Extract individual bounds from the nested min
  simp only [lt_min_iff] at hp
  obtain ⟨⟨hp_ρ, hp_ct⟩, ⟨hp_δ₂, hp_δ₃⟩, hp_δt, hp_rx⟩ := hp
  -- Component norm bounds
  have h_fst : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h_snd : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  -- Membership: x₀ + p.2 ∈ U₂
  have hx_mem : x₀ + p.2 ∈ U₂ :=
    hball_x (show dist (x₀ + p.2) x₀ < r_x by
      simpa [dist_eq_norm] using lt_of_le_of_lt h_snd hp_rx)
  -- Step 6: Decompose remainder into three terms
  -- T₁ = Taylor remainder in z, T₂ = derivative variation, T₃ = Fréchet in x
  set T₁ := f (z₀ + p.1, x₀ + p.2) - f (z₀, x₀ + p.2) - a_of (x₀ + p.2) * p.1
  set T₂ := (a_of (x₀ + p.2) - a_of x₀) * p.1
  set T₃ := f (z₀, x₀ + p.2) - f (z₀, x₀) - B p.2
  -- Show the remainder equals T₁ + T₂ + T₃
  have h_decomp : f ((z₀, x₀) + p) - f (z₀, x₀) - L p = T₁ + T₂ + T₃ := by
    -- Unfold L p and use definitional equality (z₀, x₀) + p = (z₀ + p.1, x₀ + p.2)
    have hLp : L p = a_of x₀ * p.1 + B p.2 := by
      simp [L, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
    have hfp : f ((z₀, x₀) + p) = f (z₀ + p.1, x₀ + p.2) := rfl
    rw [hfp, hLp]; simp only [T₁, T₂, T₃]; ring
  rw [h_decomp]
  -- Step 7: Bound each term by (c/3) * ‖p‖
  -- T₁ bound: Taylor remainder ≤ C_t * ‖p.1‖² ≤ (c/3) * ‖p‖
  have hT₁ : ‖T₁‖ ≤ c / 3 * ‖p‖ := by
    have h_tay := h_taylor p.1 (x₀ + p.2) hx_mem
      (show ‖x₀ + p.2 - x₀‖ < δ_t by simpa [add_sub_cancel_left] using lt_of_le_of_lt h_snd hp_δt)
      (show ‖p.1‖ < ρ / 2 from lt_of_le_of_lt h_fst hp_ρ)
    -- h_tay : ‖T₁‖ ≤ C_t * ‖p.1‖ ^ 2
    have hCt_mul : C_t * ‖p‖ ≤ c / 3 := by
      have h1 : (C_t + 1) * ‖p‖ < (C_t + 1) * (c / (3 * (C_t + 1))) :=
        mul_lt_mul_of_pos_left hp_ct hCt1
      have h2 : (C_t + 1) * (c / (3 * (C_t + 1))) = c / 3 := by field_simp
      nlinarith [norm_nonneg p]
    have hsq : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg p.1, norm_nonneg p]) h_fst
    calc ‖T₁‖ ≤ C_t * ‖p.1‖ ^ 2 := h_tay
      _ ≤ C_t * ‖p‖ ^ 2 := by nlinarith
      _ = C_t * ‖p‖ * ‖p‖ := by ring
      _ ≤ c / 3 * ‖p‖ := by nlinarith [norm_nonneg p]
  -- T₂ bound: derivative variation * h ≤ (c/3) * ‖p‖
  have hT₂ : ‖T₂‖ ≤ c / 3 * ‖p‖ := by
    have h_an := h_a_near (show dist (x₀ + p.2) x₀ < δ₂ by
      simpa [dist_eq_norm] using lt_of_le_of_lt h_snd hp_δ₂)
    -- h_an : dist (a_of (x₀ + p.2)) (a_of x₀) < c / 3
    rw [dist_eq_norm] at h_an
    calc ‖T₂‖ = ‖(a_of (x₀ + p.2) - a_of x₀) * p.1‖ := rfl
      _ = ‖a_of (x₀ + p.2) - a_of x₀‖ * ‖p.1‖ := norm_mul _ _
      _ ≤ ‖a_of (x₀ + p.2) - a_of x₀‖ * ‖p‖ := by
        nlinarith [norm_nonneg (a_of (x₀ + p.2) - a_of x₀)]
      _ ≤ c / 3 * ‖p‖ := by nlinarith [norm_nonneg p]
  -- T₃ bound: Fréchet remainder ≤ (c/3) * ‖p‖
  have hT₃ : ‖T₃‖ ≤ c / 3 * ‖p‖ := by
    have h_xb := h_x_bound (show dist p.2 0 < δ₃ by
      simpa [dist_zero_right] using lt_of_le_of_lt h_snd hp_δ₃)
    -- h_xb : ‖f (z₀, x₀ + p.2) - f (z₀, x₀) - B p.2‖ ≤ c / 3 * ‖p.2‖
    calc ‖T₃‖ ≤ c / 3 * ‖p.2‖ := h_xb
      _ ≤ c / 3 * ‖p‖ := by nlinarith [norm_nonneg p.2, norm_nonneg p]
  -- Step 8: Combine via triangle inequality
  calc ‖T₁ + T₂ + T₃‖ ≤ ‖T₁ + T₂‖ + ‖T₃‖ := norm_add_le _ _
    _ ≤ (‖T₁‖ + ‖T₂‖) + ‖T₃‖ := by linarith [norm_add_le T₁ T₂]
    _ ≤ c / 3 * ‖p‖ + c / 3 * ‖p‖ + c / 3 * ‖p‖ := by linarith
    _ = c * ‖p‖ := by ring



end


end AnalyticRankExpDecay.Osgood

end
