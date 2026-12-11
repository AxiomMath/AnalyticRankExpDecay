module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Separated.LocalFactors
import AnalyticRankExpDecay.SecondMoment.Separated.VerticalLines
import Mathlib.Tactic.Lemma

/-!
# Uniform reciprocal smoothing

The reciprocal smoothing `ℛ_h(k₁; R₁, R₂, t, u, v; s)` is a double vertical integral of the
residual `Y_h` against the Mellin transforms of the Li cutoff. Shifting both contours to the left
by `δ ≍ 1 / log (3 + T)` (with `log T ≍ √log(2 R₁ R₂)`) and truncating at height `T` gives a
saving `e^{-c √log(2 R₁ R₂)}`; the constants are uniform over the finite orbit `ℋ_g`.

## Main results

* `exists_norm_gaussResidualSmoothing_le`: `|ℛ_h(k₁; R₁, R₂, t, u, v; s)| ≤
  C_g (1+|t|)^{1/5} (1+|u|) (1+|v|) e^{-c_g √log(2 R₁ R₂)}` for `h ∈ ℋ_g`, `Re s ≥ 3/5`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-- The final exponent bookkeeping of the shifted case. -/
private lemma shifted_exponent_bound {b W R1 R2 K0 : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hK0 : 0 ≤ K0)
    (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hW : W = Real.sqrt (Real.log (2 * R1 * R2))) :
    2 * (K0 * (7 * Real.exp W) ^ (b / 2)) * (1 + Real.exp W)⁻¹ +
        K0 * (7 * Real.exp W) ^ (b / 2) *
          (R1 ^ (-(b / Real.log (7 * Real.exp W))) * R2 ^ (-(b / Real.log (7 * Real.exp W)))) ≤
      K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))) * Real.exp (-(b / 2) * W) := by
  have hR10 : 0 < R1 := by linarith
  have hR20 : 0 < R2 := by linarith
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hlog7 : 1 < Real.log 7 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hL : 0 < Real.log (2 * R1 * R2) := Real.log_pos (by nlinarith)
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.sqrt_nonneg _
  have hW2 : W ^ 2 = Real.log (2 * R1 * R2) := by rw [hW]; exact Real.sq_sqrt hL.le
  have hlogR : Real.log R1 + Real.log R2 = W ^ 2 - Real.log 2 := by
    rw [hW2, Real.log_mul (by positivity) hR20.ne', Real.log_mul (by norm_num) hR10.ne']
    ring
  set L : ℝ := Real.log 7 with hLdef
  have hlog7T : Real.log (7 * Real.exp W) = L + W := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos W).ne', Real.log_exp]
  set δ : ℝ := b / Real.log (7 * Real.exp W) with hδ
  have hLW : 0 < L + W := by linarith
  have hδ' : δ = b / (L + W) := by rw [hδ, hlog7T]
  -- `R₁^{-δ} R₂^{-δ} ≤ e^{-b (W - L - 1)}`
  have hRR : R1 ^ (-δ) * R2 ^ (-δ) ≤ Real.exp (-(b * (W - L - 1))) := by
    rw [Real.rpow_def_of_pos hR10, Real.rpow_def_of_pos hR20, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log R1 * -δ + Real.log R2 * -δ = -(δ * (W ^ 2 - Real.log 2)) := by
      rw [← hlogR]; ring
    rw [h1, neg_le_neg_iff, hδ', div_mul_eq_mul_div, le_div_iff₀ hLW]
    have : (W - L - 1) * (L + W) ≤ W ^ 2 - Real.log 2 := by nlinarith
    nlinarith
  -- `(7 e^W)^{b/2} = 7^{b/2} e^{bW/2}`
  have h7 : (7 * Real.exp W) ^ (b / 2) = (7 : ℝ) ^ (b / 2) * Real.exp (b / 2 * W) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos W).le, ← Real.exp_mul]
    ring_nf
  have h7le : (7 : ℝ) ^ (b / 2) ≤ 7 := by
    calc (7 : ℝ) ^ (b / 2) ≤ (7 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 7 := Real.rpow_one 7
  have h7n : 0 ≤ (7 : ℝ) ^ (b / 2) := by positivity
  have hT : (1 + Real.exp W)⁻¹ ≤ Real.exp (-W) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos W) (by linarith)
  rw [h7]
  set e1 := Real.exp (b / 2 * W)
  have he1 : 0 ≤ e1 := (Real.exp_pos _).le
  -- the two pieces
  have hp1 : e1 * (1 + Real.exp W)⁻¹ ≤ Real.exp (-(b / 2) * W) := by
    calc e1 * (1 + Real.exp W)⁻¹ ≤ e1 * Real.exp (-W) := mul_le_mul_of_nonneg_left hT he1
      _ = Real.exp (b / 2 * W - W) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(b / 2) * W) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have hp2 : e1 * (R1 ^ (-δ) * R2 ^ (-δ)) ≤
      Real.exp (b * (L + 1)) * Real.exp (-(b / 2) * W) := by
    calc e1 * (R1 ^ (-δ) * R2 ^ (-δ)) ≤ e1 * Real.exp (-(b * (W - L - 1))) :=
          mul_le_mul_of_nonneg_left hRR he1
      _ = Real.exp (b * (L + 1)) * Real.exp (-(b / 2) * W) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hE0 : 0 ≤ Real.exp (b * (L + 1)) := (Real.exp_pos _).le
  have hX0 : 0 ≤ Real.exp (-(b / 2) * W) := (Real.exp_pos _).le
  calc 2 * (K0 * ((7 : ℝ) ^ (b / 2) * e1)) * (1 + Real.exp W)⁻¹ +
        K0 * ((7 : ℝ) ^ (b / 2) * e1) * (R1 ^ (-δ) * R2 ^ (-δ))
      = 2 * K0 * (7 : ℝ) ^ (b / 2) * (e1 * (1 + Real.exp W)⁻¹) +
        K0 * (7 : ℝ) ^ (b / 2) * (e1 * (R1 ^ (-δ) * R2 ^ (-δ))) := by ring
    _ ≤ 2 * K0 * (7 : ℝ) ^ (b / 2) * Real.exp (-(b / 2) * W) +
        K0 * (7 : ℝ) ^ (b / 2) * (Real.exp (b * (L + 1)) * Real.exp (-(b / 2) * W)) := by
        gcongr
    _ ≤ 2 * K0 * 7 * Real.exp (-(b / 2) * W) +
        K0 * 7 * (Real.exp (b * (L + 1)) * Real.exp (-(b / 2) * W)) := by
        gcongr
    _ = _ := by ring

/-- The polynomial bookkeeping of the unshifted case: when `e^W ≤ 1 + |u| + |v| + |t|`, the
height factor `(3 + |u+t| + |v-t|)^{b/2}` is absorbed by `(1+|t|)^{1/5}(1+|u|)(1+|v|) e^{-bW/2}`. -/
private lemma unshifted_exponent_bound {b W u v t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 5)
    (hcase : Real.exp W ≤ 1 + |u| + |v| + |t|) :
    (3 + |u + t| + |v - t|) ^ (b / 2) ≤
      3 * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) * Real.exp (-(b / 2) * W)) := by
  set H : ℝ := 1 + |u| + |v| + |t| with hH
  have hH1 : 1 ≤ H := by rw [hH]; linarith [abs_nonneg u, abs_nonneg v, abs_nonneg t]
  have hH0 : 0 < H := by linarith
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  have ht := abs_nonneg t
  -- `3 + |u+t| + |v-t| ≤ 3 H`
  have h1 : 3 + |u + t| + |v - t| ≤ 3 * H := by
    have := abs_add_le u t
    have := abs_sub v t
    rw [hH]; linarith
  have h2 : (3 + |u + t| + |v - t|) ^ (b / 2) ≤ 3 * H ^ (b / 2) := by
    calc (3 + |u + t| + |v - t|) ^ (b / 2) ≤ (3 * H) ^ (b / 2) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (3 : ℝ) ^ (b / 2) * H ^ (b / 2) := Real.mul_rpow (by norm_num) hH0.le
      _ ≤ 3 * H ^ (b / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (3 : ℝ) ^ (b / 2) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 := Real.rpow_one 3
  -- `H^{1/5} ≤ (1+|t|)^{1/5} (1+|u|) (1+|v|)`
  have h3 : H ^ ((1 : ℝ) / 5) ≤ (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) := by
    have hprod : H ≤ (1 + |t|) * (1 + |u|) * (1 + |v|) := by
      rw [hH]; nlinarith [mul_nonneg hu hv, mul_nonneg ht hu, mul_nonneg ht hv,
        mul_nonneg (mul_nonneg ht hu) hv]
    have hu1 : (1 + |u|) ^ ((1 : ℝ) / 5) ≤ 1 + |u| := by
      calc (1 + |u|) ^ ((1 : ℝ) / 5) ≤ (1 + |u|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + |u| := Real.rpow_one _
    have hv1 : (1 + |v|) ^ ((1 : ℝ) / 5) ≤ 1 + |v| := by
      calc (1 + |v|) ^ ((1 : ℝ) / 5) ≤ (1 + |v|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + |v| := Real.rpow_one _
    calc H ^ ((1 : ℝ) / 5) ≤ ((1 + |t|) * (1 + |u|) * (1 + |v|)) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow hH0.le hprod (by norm_num)
      _ = (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) ^ ((1 : ℝ) / 5) * (1 + |v|) ^ ((1 : ℝ) / 5) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) := by
          gcongr
  -- `H^{-b/2} ≤ e^{-bW/2}`
  have h4 : H ^ (-(b / 2)) ≤ Real.exp (-(b / 2) * W) := by
    have : Real.exp (-(b / 2) * W) = (Real.exp W) ^ (-(b / 2)) := by
      rw [← Real.exp_mul]; ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos W) hcase (by linarith)
  -- `H^{b/2} ≤ H^{1/5} H^{-b/2}`
  have h5 : H ^ (b / 2) ≤ H ^ ((1 : ℝ) / 5) * H ^ (-(b / 2)) := by
    rw [← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  calc (3 + |u + t| + |v - t|) ^ (b / 2) ≤ 3 * H ^ (b / 2) := h2
    _ ≤ 3 * (H ^ ((1 : ℝ) / 5) * H ^ (-(b / 2))) := by gcongr
    _ ≤ 3 * (((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|)) *
          Real.exp (-(b / 2) * W)) := by
        gcongr
    _ = _ := by ring

/-- The reciprocal smoothing bound for one `h ∈ ℋ_g`. -/
private lemma gaussResidualSmoothing_bound_single (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ k1 : ℤ, k1 ≠ 0 → Squarefree k1 →
      ∀ R1 R2 : ℝ, 1 ≤ R1 → 1 ≤ R2 → ∀ s : ℂ, 3 / 5 ≤ s.re → ∀ u v t : ℝ,
        ‖gaussResidualSmoothing g h k1 R1 R2 t u v s‖ ≤
          C * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
            Real.exp (-c * Real.sqrt (Real.log (2 * R1 * R2)))) := by
  obtain ⟨b, hb, hb40, hY⟩ := gaussEulerResidual_region hRP g h hh
  set ε : ℝ := b / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  obtain ⟨CY, hCY, hYb⟩ := hY ε hε0
  obtain ⟨CM, hCM, hM⟩ := liCutoff_mellin_decay (-1) 1 4
  set K0 : ℝ := CY * CM ^ 2 with hK0
  have hK0n : 0 ≤ K0 := by positivity
  refine ⟨b / 2, K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))), by positivity, by positivity, ?_⟩
  intro k1 hk1 hsq R1 R2 hR1 hR2 s hs u v t
  have hR10 : 0 < R1 := by linarith
  have hR20 : 0 < R2 := by linarith
  set A : ℝ := u + t with hA
  set B : ℝ := v - t with hB
  set M : ℂ → ℂ := mellinTransform (fun x => (liCutoff x : ℂ)) with hMdef
  have hMd : Differentiable ℂ M := liCutoff_mellin_differentiable
  set Φ : ℂ → ℂ → ℂ := fun w1 w2 =>
    gaussEulerResidual g h ((A : ℂ) * Complex.I + w1) ((B : ℂ) * Complex.I + w2) s k1 1 *
      (R1 : ℂ) ^ w1 * (R2 : ℂ) ^ w2 * M w1 * M w2 with hΦ
  have hRdef : gaussResidualSmoothing g h k1 R1 R2 t u v s =
      verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2)) := rfl
  have hR1c : (R1 : ℂ) ≠ 0 := by exact_mod_cast hR10.ne'
  have hR2c : (R2 : ℂ) ≠ 0 := by exact_mod_cast hR20.ne'
  -- pointwise facts
  have hpt : ∀ x1 x2 y1 y2 : ℝ,
      -b / Real.log (3 + |A + y1| + |B + y2|) ≤ x1 → x1 ≤ 0 →
      -b / Real.log (3 + |A + y1| + |B + y2|) ≤ x2 → x2 ≤ 0 → -1 ≤ x1 → -1 ≤ x2 →
      ‖Φ ((x1 : ℂ) + (y1 : ℂ) * Complex.I) ((x2 : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤
          K0 * (3 + |A + y1| + |B + y2|) ^ ε * (R1 ^ x1 * R2 ^ x2) *
            (((1 + |y1|) ^ 4)⁻¹ * ((1 + |y2|) ^ 4)⁻¹) ∧
        DifferentiableAt ℂ (fun w => Φ w ((x2 : ℂ) + (y2 : ℂ) * Complex.I))
          ((x1 : ℂ) + (y1 : ℂ) * Complex.I) ∧
        DifferentiableAt ℂ (Φ ((x1 : ℂ) + (y1 : ℂ) * Complex.I))
          ((x2 : ℂ) + (y2 : ℂ) * Complex.I) ∧
        ContinuousAt (fun q : ℂ × ℂ => Φ q.1 q.2)
          ((x1 : ℂ) + (y1 : ℂ) * Complex.I, (x2 : ℂ) + (y2 : ℂ) * Complex.I) := by
    intro x1 x2 y1 y2 h1 h1' h2 h2' h1'' h2''
    set w1 : ℂ := (x1 : ℂ) + (y1 : ℂ) * Complex.I with hw1
    set w2 : ℂ := (x2 : ℂ) + (y2 : ℂ) * Complex.I with hw2
    set α : ℂ := (A : ℂ) * Complex.I + w1 with hα
    set β : ℂ := (B : ℂ) * Complex.I + w2 with hβ
    have hαre : α.re = x1 := by simp [hα, hw1]
    have hαim : α.im = A + y1 := by simp [hα, hw1]
    have hβre : β.re = x2 := by simp [hβ, hw2]
    have hβim : β.im = B + y2 := by simp [hβ, hw2]
    have habs : |α.im| = |A + y1| := by rw [hαim]
    have habs' : |β.im| = |B + y2| := by rw [hβim]
    obtain ⟨hYn, hYd1, hYd2, hYc⟩ := hYb s hs k1 hk1 hsq α β
      (by rw [hαre, habs, habs']; exact h1) (by rw [hαre]; linarith)
      (by rw [hβre, habs, habs']; exact h2) (by rw [hβre]; linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hw1re : w1.re = x1 := by simp [hw1]
      have hw1im : w1.im = y1 := by simp [hw1]
      have hw2re : w2.re = x2 := by simp [hw2]
      have hw2im : w2.im = y2 := by simp [hw2]
      have hM1 : ‖M w1‖ ≤ CM / (1 + |y1|) ^ 4 := by
        have := hM w1 ⟨by rw [hw1re]; linarith, by rw [hw1re]; linarith⟩
        rwa [hw1im] at this
      have hM2 : ‖M w2‖ ≤ CM / (1 + |y2|) ^ 4 := by
        have := hM w2 ⟨by rw [hw2re]; linarith, by rw [hw2re]; linarith⟩
        rwa [hw2im] at this
      have hr1 : ‖(R1 : ℂ) ^ w1‖ = R1 ^ x1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hR10, hw1re]
      have hr2 : ‖(R2 : ℂ) ^ w2‖ = R2 ^ x2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hR20, hw2re]
      have hYn' : ‖gaussEulerResidual g h α β s k1 1‖ ≤ CY * (3 + |A + y1| + |B + y2|) ^ ε := by
        rw [← habs, ← habs']; exact hYn
      simp only [hΦ, norm_mul]
      rw [hr1, hr2]
      have hp1 : 0 ≤ R1 ^ x1 := Real.rpow_nonneg hR10.le _
      have hp2 : 0 ≤ R2 ^ x2 := Real.rpow_nonneg hR20.le _
      calc ‖gaussEulerResidual g h α β s k1 1‖ * R1 ^ x1 * R2 ^ x2 * ‖M w1‖ * ‖M w2‖
          ≤ (CY * (3 + |A + y1| + |B + y2|) ^ ε) * R1 ^ x1 * R2 ^ x2 *
              (CM / (1 + |y1|) ^ 4) * (CM / (1 + |y2|) ^ 4) := by gcongr
        _ = _ := by rw [hK0]; field_simp
    · have hc : DifferentiableAt ℂ (fun w : ℂ => (A : ℂ) * Complex.I + w) w1 := by fun_prop
      have h1 := differentiableAt_fun_comp (f := fun a => gaussEulerResidual g h a β s k1 1)
        (g := fun w : ℂ => (A : ℂ) * Complex.I + w) hYd1 hc
      exact (((h1.mul (differentiableAt_id.const_cpow (Or.inl hR1c))).mul_const _).mul
        (hMd w1)).mul_const _
    · have hc : DifferentiableAt ℂ (fun w : ℂ => (B : ℂ) * Complex.I + w) w2 := by fun_prop
      have h1 := differentiableAt_fun_comp (f := fun b => gaussEulerResidual g h α b s k1 1)
        (g := fun w : ℂ => (B : ℂ) * Complex.I + w) hYd2 hc
      exact ((((h1.mul_const _).mul (differentiableAt_id.const_cpow (Or.inl hR2c))).mul_const _).mul
        (hMd w2))
    · have hc : ContinuousAt
          (fun q : ℂ × ℂ => ((A : ℂ) * Complex.I + q.1, (B : ℂ) * Complex.I + q.2)) (w1, w2) := by
        fun_prop
      have h1 : ContinuousAt (fun q : ℂ × ℂ =>
          gaussEulerResidual g h ((A : ℂ) * Complex.I + q.1) ((B : ℂ) * Complex.I + q.2) s k1 1)
          (w1, w2) :=
        ContinuousAt.comp
          (f := fun q : ℂ × ℂ => ((A : ℂ) * Complex.I + q.1, (B : ℂ) * Complex.I + q.2))
          (g := fun q : ℂ × ℂ => gaussEulerResidual g h q.1 q.2 s k1 1) hYc hc
      have hr1 : ContinuousAt (fun q : ℂ × ℂ => (R1 : ℂ) ^ q.1) (w1, w2) :=
        (continuous_fst.const_cpow (Or.inl hR1c)).continuousAt
      have hr2 : ContinuousAt (fun q : ℂ × ℂ => (R2 : ℂ) ^ q.2) (w1, w2) :=
        (continuous_snd.const_cpow (Or.inl hR2c)).continuousAt
      have hm1 : ContinuousAt (fun q : ℂ × ℂ => M q.1) (w1, w2) :=
        (hMd.continuous.comp continuous_fst).continuousAt
      have hm2 : ContinuousAt (fun q : ℂ × ℂ => M q.2) (w1, w2) :=
        (hMd.continuous.comp continuous_snd).continuousAt
      exact (((h1.mul hr1).mul hr2).mul hm1).mul hm2
  set W : ℝ := Real.sqrt (Real.log (2 * R1 * R2)) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set T : ℝ := Real.exp W with hT
  have hT1 : 1 ≤ T := Real.one_le_exp hW0
  have hAB : |A| + |B| ≤ 2 * (|u| + |v| + |t|) := by
    have h1 : |A| ≤ |u| + |t| := by rw [hA]; exact abs_add_le u t
    have h2 : |B| ≤ |v| + |t| := by rw [hB]; exact abs_sub v t
    linarith [abs_nonneg t, abs_nonneg u, abs_nonneg v]
  have hneg : ∀ X : ℝ, 3 ≤ X → -b / Real.log X ≤ 0 := by
    intro X hX
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hb.le (Real.log_nonneg (by linarith)))
  have hX3 : ∀ y1 y2 : ℝ, 3 ≤ 3 + |A + y1| + |B + y2| := by
    intro y1 y2; linarith [abs_nonneg (A + y1), abs_nonneg (B + y2)]
  have hdec : ∀ y : ℝ, ((1 + |y|) ^ 4)⁻¹ ≤ lineWeight y := by
    intro y
    have := pow_mul_decay_le_lineWeight (y := y) zero_le_one
    rwa [Real.rpow_zero, one_mul] at this
  -- the bound on the lines
  have hlinept : ∀ y1 y2 : ℝ, ‖Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
      (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤
        K0 * (3 + |A| + |B|) ^ ε * (lineWeight y1 * lineWeight y2) := by
    intro y1 y2
    have h := (hpt 0 0 y1 y2 (hneg _ (hX3 y1 y2)) le_rfl (hneg _ (hX3 y1 y2)) le_rfl
      (by norm_num) (by norm_num)).1
    have hsplit := three_add_abs_add_abs_le_mul A B y1 y2
    have hpow : (3 + |A + y1| + |B + y2|) ^ ε ≤
        (3 + |A| + |B|) ^ ε * ((1 + |y1|) ^ ε * (1 + |y2|) ^ ε) := by
      calc _ ≤ ((3 + |A| + |B|) * ((1 + |y1|) * (1 + |y2|))) ^ ε :=
            Real.rpow_le_rpow (by linarith [hX3 y1 y2]) hsplit hε0.le
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
    have hw1 := pow_mul_decay_le_lineWeight (y := y1) hε1
    have hw2 := pow_mul_decay_le_lineWeight (y := y2) hε1
    calc _ ≤ K0 * (3 + |A + y1| + |B + y2|) ^ ε * (R1 ^ (0 : ℝ) * R2 ^ (0 : ℝ)) *
          (((1 + |y1|) ^ 4)⁻¹ * ((1 + |y2|) ^ 4)⁻¹) := h
      _ ≤ K0 * ((3 + |A| + |B|) ^ ε * ((1 + |y1|) ^ ε * (1 + |y2|) ^ ε)) * 1 *
          (((1 + |y1|) ^ 4)⁻¹ * ((1 + |y2|) ^ 4)⁻¹) := by
          rw [Real.rpow_zero, Real.rpow_zero, mul_one]
          gcongr
      _ = K0 * (3 + |A| + |B|) ^ ε * (((1 + |y1|) ^ ε * ((1 + |y1|) ^ 4)⁻¹) *
          ((1 + |y2|) ^ ε * ((1 + |y2|) ^ 4)⁻¹)) := by ring
      _ ≤ K0 * (3 + |A| + |B|) ^ ε * (lineWeight y1 * lineWeight y2) := by
          have : 0 ≤ K0 * (3 + |A| + |B|) ^ ε := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul hw1 hw2 (by positivity)
            (lineWeight_nonneg _)) this
  have hPq : 1 ≤ (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) := by
    have h1 : 1 ≤ (1 + |t|) ^ ((1 : ℝ) / 5) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    have h2 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have h3 : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hE0 : 0 ≤ Real.exp (b * (Real.log 7 + 1)) := (Real.exp_pos _).le
  have hX0 : 0 ≤ Real.exp (-(b / 2) * W) := (Real.exp_pos _).le
  rw [hRdef]
  by_cases hcase : T ≤ 1 + |u| + |v| + |t|
  · -- an external height exceeds `T`: the unshifted bound
    have hB0n : 0 ≤ K0 * (3 + |A| + |B|) ^ ε := by positivity
    refine (norm_doubleVerticalIntegral_le Φ hB0n hlinept).trans ?_
    have hun := unshifted_exponent_bound (b := b) (W := W) (u := u) (v := v) (t := t) hb
      (by linarith) hcase
    calc K0 * (3 + |A| + |B|) ^ ε
        ≤ K0 * (3 * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
            Real.exp (-(b / 2) * W))) := mul_le_mul_of_nonneg_left hun hK0n
      _ ≤ K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))) *
          ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) * Real.exp (-(b / 2) * W)) := by
          have hP0 : 0 ≤ (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
              Real.exp (-(b / 2) * W) := by positivity
          have : (3 : ℝ) ≤ 7 * (2 + Real.exp (b * (Real.log 7 + 1))) := by linarith
          calc K0 * (3 * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
                Real.exp (-(b / 2) * W)))
              = K0 * 3 * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
                Real.exp (-(b / 2) * W)) := by ring
            _ ≤ K0 * (7 * (2 + Real.exp (b * (Real.log 7 + 1)))) *
                ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
                Real.exp (-(b / 2) * W)) := by gcongr
            _ = _ := by ring
  · -- every external height is below `T`: shift both contours by `δ = b / log(7T)`
    rw [not_le] at hcase
    have hH : |u| + |v| + |t| < T := by linarith
    have hlog7 : 1 < Real.log 7 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog7T : 1 < Real.log (7 * T) :=
      lt_of_lt_of_le hlog7 (Real.log_le_log (by norm_num) (by linarith))
    set δ : ℝ := b / Real.log (7 * T) with hδ
    have hδ0 : 0 < δ := div_pos hb (by linarith)
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_iff₀ (by linarith)]
      linarith
    have hsqh : ∀ y1 y2 : ℝ, |y1| ≤ T → |y2| ≤ T → 3 + |A + y1| + |B + y2| ≤ 7 * T := by
      intro y1 y2 h1 h2
      have := abs_add_le A y1
      have := abs_add_le B y2
      linarith
    have hregion : ∀ y1 y2 : ℝ, |y1| ≤ T → |y2| ≤ T →
        -b / Real.log (3 + |A + y1| + |B + y2|) ≤ -δ := by
      intro y1 y2 h1 h2
      have hl0 : 0 < Real.log (3 + |A + y1| + |B + y2|) :=
        Real.log_pos (by linarith [hX3 y1 y2])
      have hl : Real.log (3 + |A + y1| + |B + y2|) ≤ Real.log (7 * T) :=
        Real.log_le_log (by linarith [hX3 y1 y2]) (hsqh y1 y2 h1 h2)
      rw [neg_div, neg_le_neg_iff, hδ]
      exact div_le_div_of_nonneg_left hb.le hl0 hl
    have hIcc : ∀ y : ℝ, y ∈ Icc (-T) T → |y| ≤ T := fun y hy => abs_le.mpr hy
    set Bd : ℝ := K0 * (7 * T) ^ ε with hBd
    have hBdn : 0 ≤ Bd := by positivity
    have hline' : ∀ y1 y2 : ℝ, ‖Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤ Bd * (lineWeight y1 * lineWeight y2) := by
      intro y1 y2
      refine (hlinept y1 y2).trans ?_
      have h3 : 3 + |A| + |B| ≤ 7 * T := by linarith
      have : (3 + |A| + |B|) ^ ε ≤ (7 * T) ^ ε :=
        Real.rpow_le_rpow (by linarith [abs_nonneg A, abs_nonneg B]) h3 hε0.le
      have hw : 0 ≤ lineWeight y1 * lineWeight y2 :=
        mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)
      rw [hBd]
      gcongr
    have hptI : ∀ x1 x2 y1 y2 : ℝ, x1 ∈ Icc (-δ) 0 → x2 ∈ Icc (-δ) 0 → |y1| ≤ T → |y2| ≤ T →
        _ := fun x1 x2 y1 y2 hx1 hx2 hy1 hy2 =>
      hpt x1 x2 y1 y2 ((hregion y1 y2 hy1 hy2).trans hx1.1) hx1.2
        ((hregion y1 y2 hy1 hy2).trans hx2.1) hx2.2 (by linarith [hx1.1]) (by linarith [hx2.1])
    have hcont : Continuous (fun y : ℝ × ℝ =>
        Φ (((0 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I) (((0 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have h := (hpt 0 0 y.1 y.2 (hneg _ (hX3 y.1 y.2)) le_rfl (hneg _ (hX3 y.1 y.2)) le_rfl
        (by norm_num) (by norm_num)).2.2.2
      have hc : ContinuousAt (fun y : ℝ × ℝ => ((((0 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I),
          (((0 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I))) y := by fun_prop
      exact ContinuousAt.comp (g := fun q : ℂ × ℂ => Φ q.1 q.2)
        (f := fun y : ℝ × ℝ => ((((0 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I),
          (((0 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I))) h hc
    have hcontOn : ∀ x1 x2 : ℝ, x1 ∈ Icc (-δ) 0 → x2 ∈ Icc (-δ) 0 →
        ContinuousOn (fun y : ℝ × ℝ =>
          Φ ((x1 : ℂ) + (y.1 : ℂ) * Complex.I) ((x2 : ℂ) + (y.2 : ℂ) * Complex.I))
          (Icc (-T) T ×ˢ Icc (-T) T) := by
      intro x1 x2 hx1 hx2 y hy
      apply ContinuousAt.continuousWithinAt
      have h := (hptI x1 x2 y.1 y.2 hx1 hx2 (hIcc _ hy.1) (hIcc _ hy.2)).2.2.2
      have hc : ContinuousAt (fun y : ℝ × ℝ => (((x1 : ℂ) + (y.1 : ℂ) * Complex.I),
          ((x2 : ℂ) + (y.2 : ℂ) * Complex.I))) y := by fun_prop
      exact ContinuousAt.comp (g := fun q : ℂ × ℂ => Φ q.1 q.2)
        (f := fun y : ℝ × ℝ => (((x1 : ℂ) + (y.1 : ℂ) * Complex.I),
          ((x2 : ℂ) + (y.2 : ℂ) * Complex.I))) h hc
    have hδm : (-δ : ℝ) ∈ Icc (-δ) 0 := ⟨le_rfl, by linarith⟩
    have h0m : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith, le_rfl⟩
    have hmain := norm_doubleVerticalIntegral_sub_le Φ hT1 hδ0 hδ1 hBdn hBdn hR1 hR2 hcont hline'
      (hcontOn 0 (-δ) h0m hδm) (hcontOn (-δ) (-δ) hδm hδm)
      (by
        intro y1 hy1 z hzr hzi
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        rw [hz]
        exact (hptI 0 z.re y1 z.im h0m hzr (hIcc _ hy1) (hIcc _ hzi)).2.2.1)
      (by
        intro y2 hy2 z hzr hzi
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        rw [hz]
        exact (hptI z.re (-δ) z.im y2 hzr hδm (hIcc _ hzi) (hIcc _ hy2)).2.1)
      (by
        intro x1 hx1 x2 hx2 y1 hy1 y2 hy2
        have h := (hptI x1 x2 y1 y2 hx1 hx2 (hIcc _ hy1) (hIcc _ hy2)).1
        refine h.trans ?_
        have hpow : (3 + |A + y1| + |B + y2|) ^ ε ≤ (7 * T) ^ ε :=
          Real.rpow_le_rpow (by linarith [hX3 y1 y2]) (hsqh y1 y2 (hIcc _ hy1) (hIcc _ hy2))
            hε0.le
        have hRp : 0 ≤ R1 ^ x1 * R2 ^ x2 :=
          mul_nonneg (Real.rpow_nonneg hR10.le _) (Real.rpow_nonneg hR20.le _)
        rw [hBd]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK0n) hRp)
          (mul_le_mul (hdec y1) (hdec y2) (by positivity) (lineWeight_nonneg _)) (by positivity)
          (by positivity))
    refine hmain.trans ?_
    have hfin := shifted_exponent_bound (b := b) (W := W) (R1 := R1) (R2 := R2) (K0 := K0) hb
      (by linarith) hK0n hR1 hR2 hW
    calc (Bd + Bd) * (1 + T)⁻¹ + Bd * (R1 ^ (-δ) * R2 ^ (-δ))
        = 2 * (K0 * (7 * Real.exp W) ^ (b / 2)) * (1 + Real.exp W)⁻¹ +
          K0 * (7 * Real.exp W) ^ (b / 2) *
            (R1 ^ (-(b / Real.log (7 * Real.exp W))) *
              R2 ^ (-(b / Real.log (7 * Real.exp W)))) := by
          rw [hBd, hδ, hT, hε]; ring
      _ ≤ K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))) * Real.exp (-(b / 2) * W) := hfin
      _ ≤ K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))) *
          ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) * Real.exp (-(b / 2) * W)) := by
          have hC0 : 0 ≤ K0 * 7 * (2 + Real.exp (b * (Real.log 7 + 1))) := by positivity
          apply mul_le_mul_of_nonneg_left _ hC0
          calc Real.exp (-(b / 2) * W) = 1 * Real.exp (-(b / 2) * W) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hPq hX0

/-- Uniform external-height reciprocal smoothing: for a fixed newform `g` there are constants
`c_g > 0` and `C_g ≥ 0` such that for every `h ∈ ℋ_g`, every signed squarefree `k₁ ≠ 0`,
all `R₁, R₂ ≥ 1`, every `s` with `Re s ≥ 3/5` and all real `u, v, t`,
`|ℛ_h(k₁; R₁, R₂, t, u, v; s)| ≤ C_g (1+|t|)^{1/5} (1+|u|) (1+|v|) e^{-c_g √log(2 R₁ R₂)}`.
The constants depend only on `g` (the orbit `ℋ_g` is finite): not on `k₁, s, R₁, R₂, t, u, v`. -/
theorem exists_norm_gaussResidualSmoothing_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ h ∈ fixedTwistOrbit g, ∀ k₁ : ℤ, k₁ ≠ 0 → Squarefree k₁ →
      ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → 1 ≤ R₂ → ∀ s : ℂ, 3 / 5 ≤ s.re → ∀ u v t : ℝ,
        ‖gaussResidualSmoothing g h k₁ R₁ R₂ t u v s‖ ≤
          C * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
            Real.exp (-c * Real.sqrt (Real.log (2 * R₁ * R₂)))) := by
  have hone := fun h (hh : h ∈ fixedTwistOrbit g) => gaussResidualSmoothing_bound_single hRP g h hh
  choose! c C hc hCn hb using hone
  set S := fixedTwistOrbit g with hS
  have hsum : 0 ≤ ∑ h ∈ S, (c h)⁻¹ :=
    Finset.sum_nonneg (fun h hh => (inv_pos.mpr (hc h hh)).le)
  refine ⟨(∑ h ∈ S, (c h)⁻¹ + 1)⁻¹, ∑ h ∈ S, C h, by positivity,
    Finset.sum_nonneg (fun h hh => hCn h hh), ?_⟩
  intro h hh k1 hk1 hsq R1 R2 hR1 hR2 s hs u v t
  refine (hb h hh k1 hk1 hsq R1 R2 hR1 hR2 s hs u v t).trans ?_
  have hc0 : (∑ h ∈ S, (c h)⁻¹ + 1)⁻¹ ≤ c h := by
    have h1 : (c h)⁻¹ ≤ ∑ h ∈ S, (c h)⁻¹ + 1 := by
      have := Finset.single_le_sum (f := fun h => (c h)⁻¹)
        (fun h hh => (inv_pos.mpr (hc h hh)).le) hh
      linarith
    have := inv_anti₀ (inv_pos.mpr (hc h hh)) h1
    rwa [inv_inv] at this
  have hW0 : 0 ≤ Real.sqrt (Real.log (2 * R1 * R2)) := Real.sqrt_nonneg _
  have hexp : Real.exp (-c h * Real.sqrt (Real.log (2 * R1 * R2))) ≤
      Real.exp (-(∑ h ∈ S, (c h)⁻¹ + 1)⁻¹ * Real.sqrt (Real.log (2 * R1 * R2))) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hCle : C h ≤ ∑ h ∈ S, C h := Finset.single_le_sum (fun h hh => hCn h hh) hh
  have hP0 : 0 ≤ (1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) := by positivity
  exact mul_le_mul hCle (mul_le_mul_of_nonneg_left hexp hP0) (by positivity)
    (Finset.sum_nonneg (fun h hh => hCn h hh))

end AnalyticRankExpDecay

end
