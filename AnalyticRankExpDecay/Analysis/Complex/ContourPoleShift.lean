module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaConvexity
import PrimeNumberTheoremAnd.ZetaBounds
import Mathlib.Tactic.Lemma

/-!
# Moving a vertical contour across a simple pole, and `ζ` near `Re s = 1`

If `F` is holomorphic on the closed strip `a ≤ Re z ≤ b` except for a simple pole at `p` with
`a < Re p < b` and residue `A`, integrable on both edges and `O((1 + |y|)⁻³)` uniformly in the
strip, then the two vertical integrals differ by `2πA`: the rectangle integrals of
`F(z) - A/(z - p)` vanish, the horizontal sides tend to `0`, and the pole contributes `2πiA`. The
file also records the bounds for `ζ` near `s = 1` used with it.

## Main results

* `integral_sub_integral_eq_of_simplePole`: `∫ F(b + iy) dy - ∫ F(a + iy) dy = 2πA`.
* `riemannZeta_sub_inv_isBigO`: `ζ(s) - (s - 1)⁻¹ = O(1)` near `s = 1`.
* `riemannZeta_shift_sub_inv_isBigO`: `ζ(1 + u + v) - (u + v)⁻¹ = O(1)` near `u = -v`.
* `mul_sub_div_isBigO`: a simple pole times a function differentiable at the pole.
* `norm_riemannZeta_le_of_dist`: a linear bound for `ζ` on `1/2 ≤ Re s ≤ 3` away from `s = 1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace ContourShift

open Complex Set Filter Topology MeasureTheory Asymptotics

open scoped Interval

private lemma cubic_tendsto_zero (C L : ℝ) :
    Tendsto (fun T : ℝ => C * ((1 + T) ^ (3 : ℕ))⁻¹ * L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have ht : Tendsto (fun T : ℝ => ((1 + T) ^ (3 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp h1)
  simpa using (ht.const_mul C).mul_const L

private lemma horiz_tendsto_zero {F : ℂ → ℂ} {a b C Y₀ : ℝ} (hab : a ≤ b)
    (hh : ∀ c ∈ Icc a b, ∀ y : ℝ, Y₀ ≤ |y| → ‖F ((c : ℂ) + y * I)‖ ≤ C * ((1 + |y|) ^ 3)⁻¹)
    (sgn : ℝ) (hs : |sgn| = 1) :
    Tendsto (fun T : ℝ => ∫ c : ℝ in a..b, F ((c : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (cubic_tendsto_zero C |b - a|)
  filter_upwards [eventually_ge_atTop (max Y₀ 0)] with T hT
  have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
  have habs : |sgn * T| = T := by rw [abs_mul, hs, one_mul, abs_of_nonneg hT0]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro c hc
  rw [uIoc_of_le hab] at hc
  have := hh c ⟨hc.1.le, hc.2⟩ (sgn * T) (by rw [habs]; exact le_trans (le_max_left _ _) hT)
  rwa [habs] at this

/-- **Moving a vertical contour across a simple pole.** -/
theorem integral_sub_integral_eq_of_simplePole {F : ℂ → ℂ} {a b C Y₀ : ℝ} {p A : ℂ}
    (ha : a < p.re) (hb : p.re < b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z ≠ p → DifferentiableAt ℂ F z)
    (hpole : (fun z => F z - A / (z - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hia : Integrable (fun y : ℝ => F ((a : ℂ) + y * I)))
    (hib : Integrable (fun y : ℝ => F ((b : ℂ) + y * I)))
    (hh : ∀ c ∈ Icc a b, ∀ y : ℝ, Y₀ ≤ |y| → ‖F ((c : ℂ) + y * I)‖ ≤ C * ((1 + |y|) ^ 3)⁻¹) :
    (∫ y : ℝ, F ((b : ℂ) + y * I)) - (∫ y : ℝ, F ((a : ℂ) + y * I)) = 2 * Real.pi * A := by
  have hab : a ≤ b := (ha.trans hb).le
  -- the rectangle identity for large `T`
  have hrect : ∀ᶠ T : ℝ in atTop,
      (∫ c : ℝ in a..b, F ((c : ℂ) + ((-1 * T : ℝ) : ℂ) * I)) -
        (∫ c : ℝ in a..b, F ((c : ℂ) + ((1 * T : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in -T..T, F ((b : ℂ) + y * I)) -
        I * (∫ y : ℝ in -T..T, F ((a : ℂ) + y * I)) = 2 * Real.pi * I * A := by
    filter_upwards [eventually_gt_atTop (|p.im|)] with T hT
    have hz : ((a : ℂ) + ((-T : ℝ) : ℂ) * I).re = a := by simp
    have hw : ((b : ℂ) + ((T : ℝ) : ℂ) * I).re = b := by simp
    have hzi : ((a : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
    have hwi : ((b : ℂ) + ((T : ℝ) : ℂ) * I).im = T := by simp
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hT
    have hmem : Rectangle ((a : ℂ) + ((-T : ℝ) : ℂ) * I) ((b : ℂ) + ((T : ℝ) : ℂ) * I) ∈ 𝓝 p := by
      rw [rectangle_mem_nhds_iff, hz, hw, hzi, hwi]
      refine ⟨?_, ?_⟩
      · rw [uIoo_of_le hab]; exact ⟨ha, hb⟩
      · rw [uIoo_of_le (by linarith)]
        exact ⟨by linarith [neg_abs_le p.im], by linarith [le_abs_self p.im]⟩
    have hholo : HolomorphicOn F
        (Rectangle ((a : ℂ) + ((-T : ℝ) : ℂ) * I) ((b : ℂ) + ((T : ℝ) : ℂ) * I) \ {p}) := by
      intro z hz'
      obtain ⟨hzR, hzp⟩ := hz'
      have hre : z.re ∈ Icc a b := by
        have := hzR.1
        rw [hz, hw, uIcc_of_le hab] at this
        exact this
      exact (hd z hre hzp).differentiableWithinAt
    have hnear : (F - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ) := hpole
    have key := ResidueTheoremOnRectangleWithSimplePole' (z := (a : ℂ) + ((-T : ℝ) : ℂ) * I)
      (w := (b : ℂ) + ((T : ℝ) : ℂ) * I) (by rw [hz, hw]; exact hab)
      (by rw [hzi, hwi]; linarith) hmem hholo hnear
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero this) I_ne_zero
    have key' : RectangleIntegral F ((a : ℂ) + ((-T : ℝ) : ℂ) * I)
        ((b : ℂ) + ((T : ℝ) : ℂ) * I) = 2 * Real.pi * I * A := by
      have := congrArg (fun x => (2 * (Real.pi : ℂ) * I) • x) key
      simp only [RectangleIntegral', smul_smul] at this
      rw [mul_one_div_cancel h2pi, one_smul] at this
      rw [this, smul_eq_mul]
    rw [RectangleIntegral, HIntegral, HIntegral, VIntegral, VIntegral, hz, hw, hzi, hwi]
      at key'
    simp only [smul_eq_mul] at key'
    rw [← key']
    have e1 : ((-1 * T : ℝ) : ℂ) = ((-T : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((1 * T : ℝ) : ℂ) = ((T : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2]
  have hbot := horiz_tendsto_zero (F := F) hab hh (-1) (by norm_num)
  have htop := horiz_tendsto_zero (F := F) hab hh 1 (by norm_num)
  have hA := intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hB := intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hlim := ((hbot.sub htop).add (hB.const_mul I)).sub (hA.const_mul I)
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrect.mono fun T hT => hT.symm))
  simp only [sub_self, zero_add] at he
  have he' : I * ((∫ y : ℝ, F ((b : ℂ) + y * I)) - ∫ y : ℝ, F ((a : ℂ) + y * I)) =
      I * (2 * Real.pi * A) := by
    rw [mul_sub]; rw [he]; ring
  exact mul_left_cancel₀ I_ne_zero he'

/-- `ζ(s) - (s - 1)⁻¹ = O(1)` near `s = 1`. -/
theorem riemannZeta_sub_inv_isBigO :
    (fun s : ℂ => riemannZeta s - 1 / (s - 1)) =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, hbdd⟩ := riemannZetaResidue
  have := BddAbove_to_IsBigO hU hbdd
  refine this.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  simp [one_div]

/-- A linear bound for `ζ` in the strip `1/2 ≤ Re s ≤ 3`, at distance at least `δ` from `1`. -/
theorem norm_riemannZeta_le_of_dist {δ : ℝ} (hδ : 0 < δ) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 → δ ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ (1 + δ⁻¹ + 8) * (1 + |s.im|) := by
  intro s hs1 hs2 hsd
  have hs_ne : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hsd; linarith
  have hσ : zetaAbelContinuationReLower < s.re :=
    lt_of_lt_of_le zetaAbelContinuationReLower_lt_half (by simpa using hs1)
  have h := norm_riemannZeta_le s (mem_zetaAbelContinuationDomain_of_re hs_ne hσ)
  have hre : 0 < s.re := by linarith
  have h1 : ‖1 / (s - 1)‖ ≤ δ⁻¹ := by
    rw [norm_div, norm_one, one_div]
    exact inv_anti₀ hδ hsd
  have hn : ‖s‖ ≤ 3 + |s.im| := by
    calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [re_add_im]
      _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
      _ = |s.re| + |s.im| := by simp
      _ ≤ 3 + |s.im| := by rw [abs_of_pos hre]; linarith
  have h2 : ‖s‖ / s.re ≤ 2 * (3 + |s.im|) := by
    rw [div_le_iff₀ hre]
    nlinarith [abs_nonneg s.im, norm_nonneg s]
  have hδ0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hi := abs_nonneg s.im
  calc ‖riemannZeta s‖ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := h
    _ ≤ 1 + δ⁻¹ + 2 * (3 + |s.im|) := by linarith
    _ ≤ (1 + δ⁻¹ + 8) * (1 + |s.im|) := by nlinarith

/-- If `f(u) - (u - p)⁻¹ = O(1)` near `p` and `φ` is differentiable at `p`, then
`f(u) φ(u) - φ(p)/(u - p) = O(1)` near `p`. -/
theorem mul_sub_div_isBigO {φ f : ℂ → ℂ} {p : ℂ} (hφ : DifferentiableAt ℂ φ p)
    (hf : (fun u => f u - 1 / (u - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (fun u => f u * φ u - φ p / (u - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have h1 : φ =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    (hφ.continuousAt.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  have h2 : slope φ p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ.hasDerivAt).isBigO_one ℂ
  have h4 : (fun u => φ u * (f u - 1 / (u - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have := h1.mul hf
    refine this.trans (isBigO_of_le _ fun u => ?_)
    simp
  have h3 := h4.add h2
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - p ≠ 0 := sub_ne_zero.mpr hu
  simp only [slope_def_field]
  field_simp
  ring

/-- `ζ(1 + u + v) - (u - (-v))⁻¹ = O(1)` near `u = -v`. -/
theorem riemannZeta_shift_sub_inv_isBigO (v : ℂ) :
    (fun u : ℂ => riemannZeta (1 + u + v) - 1 / (u - -v)) =O[𝓝[≠] (-v)] (1 : ℂ → ℂ) := by
  have ht : Tendsto (fun u : ℂ => 1 + u + v) (𝓝[≠] (-v)) (𝓝[≠] 1) := by
    have hc : ContinuousWithinAt (fun u : ℂ => 1 + u + v) {-v}ᶜ (-v) :=
      (by fun_prop : Continuous fun u : ℂ => 1 + u + v).continuousWithinAt
    have hm : MapsTo (fun u : ℂ => 1 + u + v) {-v}ᶜ {1}ᶜ := by
      intro u hu h1
      apply hu
      simp only [mem_singleton_iff] at h1 ⊢
      linear_combination h1
    have := hc.tendsto_nhdsWithin hm
    simpa using this
  have := riemannZeta_sub_inv_isBigO.comp_tendsto ht
  refine this.congr' (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun _ => rfl)
  simp only [Function.comp]
  congr 2
  ring


end ContourShift


end AnalyticRankExpDecay

end
