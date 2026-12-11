/- This file is adapted from tomdif/RamanujanLean (`RamanujanTau/Stirling/GammaRatio.lean`,
`RamanujanTau/RankinError/GammaBound.lean` and `RamanujanTau/RankinSharp/PL.lean`, commit f80eda88,
MIT License). -/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Lemma

/-!
# Elementary bounds for `Γ` on vertical lines, and Phragmén–Lindelöf in a strip

Elementary substitutes for Stirling's formula: for `Re z ≥ 1` and real `θ ≥ 0`,
`‖Γ(z)‖ ‖z‖^θ ≤ e¹⁰ ‖Γ(z + θ)‖`, and `‖Γ(z + θ)‖ ≤ (n + 1)! e¹⁰ ‖z‖^θ ‖Γ(z)‖` for `θ ≤ n + 1`,
obtained from the almost log-concavity of `x ↦ |x + iy|` and the functional equation. These give
ratios `Γ(α + it) / Γ(β + it)` on vertical lines, bounds for `Γ` and `1/Γ` in vertical strips via
the reflection formula, and, together with Mathlib's `PhragmenLindelof.vertical_strip`, a
packaged Phragmén–Lindelöf principle for functions of exponential growth in a strip of width
less than `2π`.

## Main results

* `Stirling.norm_Gamma_mul_rpow_le_add`: `‖Γ(z)‖ ‖z‖^θ ≤ e¹⁰ ‖Γ(z + θ)‖` for `Re z ≥ 1`, `θ ≥ 0`.
* `Stirling.norm_Gamma_add_le`: `‖Γ(z + θ)‖ ≤ (n + 1)! e¹⁰ ‖z‖^θ ‖Γ(z)‖` for `0 ≤ θ ≤ n + 1`.
* `Stirling.norm_Gamma_ratio_le_of_le`: the resulting bound for `‖Γ(α + it)‖ / ‖Γ(β + it)‖`.
* `PhragmenLindelof.norm_Gamma_le_Gamma_re`: `‖Γ(w)‖ ≤ Γ(Re w)` for `Re w > 0`.
* `PhragmenLindelof.exists_norm_inv_Gamma_le`: a bound for `1/Γ` in a vertical strip.
* `PhragmenLindelof.norm_le_of_vertical_strip`: a bound `C` on the edges of a strip propagates to
  the strip.
-/

@[expose] public section

namespace AnalyticRankExpDecay.Stirling

open Complex Real Filter Topology

lemma sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma one_le_norm_of_re {z : ℂ} (hz : 1 ≤ z.re) : 1 ≤ ‖z‖ := by
  have := Complex.abs_re_le_norm z; rw [abs_of_pos (by linarith)] at this; linarith

/-- **Almost log-concavity of `x ↦ |x+iy|`.** -/
lemma norm_add_ofReal_le {w : ℂ} (hw : 1 ≤ w.re) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖w + θ‖ ≤ Real.exp (θ * (5 / (w.re - 1 / 2) - 5 / (w.re + 1 / 2))) * ‖w + 1‖ ^ θ *
      ‖w‖ ^ (1 - θ) := by
  set x := w.re with hx
  set y := w.im with hy
  have hA : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := sq_norm_eq w
  have hB : ‖w + 1‖ ^ 2 = (x + 1) ^ 2 + y ^ 2 := by rw [sq_norm_eq]; simp [hx, hy]
  have hM : ‖w + θ‖ ^ 2 = (x + θ) ^ 2 + y ^ 2 := by rw [sq_norm_eq]; simp [hx, hy]
  set A := x ^ 2 + y ^ 2 with hAdef
  set B := (x + 1) ^ 2 + y ^ 2 with hBdef
  set M := (x + θ) ^ 2 + y ^ 2 with hMdef
  have hx2 : x ^ 2 ≤ A := by nlinarith [sq_nonneg y]
  have hxB : x ^ 2 ≤ B := by nlinarith [sq_nonneg y]
  have hA0 : 0 < A := by nlinarith
  have hB0 : 0 < B := by nlinarith
  have hM0 : 0 < M := by nlinarith [sq_nonneg y]
  have nw : 0 < ‖w‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re hw)
  have nw1 : 0 < ‖w + 1‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re (by simp; linarith))
  have nwθ : 0 < ‖w + θ‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re (by simp; linarith))
  -- logarithmic inequalities
  have l1 : Real.log M - Real.log A ≤ θ * (2 * x + 1) / A := by
    rw [← Real.log_div hM0.ne' hA0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hM0 hA0)).trans ?_
    rw [div_sub_one hA0.ne', div_le_div_iff_of_pos_right hA0]
    nlinarith
  have l2 : (2 * x + 1) / B ≤ Real.log B - Real.log A := by
    have := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
    rw [Real.log_div hA0.ne' hB0.ne'] at this
    have e : (2 * x + 1) / B = 1 - A / B := by
      field_simp; rw [hAdef, hBdef]; ring
    rw [e]; linarith
  have hx1 : (1:ℝ) ≤ x := hw
  have l3 : (2 * x + 1) / A - (2 * x + 1) / B ≤ 10 / (x ^ 2 - 1 / 4) := by
    have e : (2 * x + 1) / A - (2 * x + 1) / B = (2 * x + 1) ^ 2 / (A * B) := by
      field_simp; rw [hAdef, hBdef]; ring
    rw [e]
    have h9 : (2 * x + 1) ^ 2 / (A * B) ≤ 9 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : x ^ 2 * x ^ 2 ≤ A * B := mul_le_mul hx2 hxB (by positivity) hA0.le
      nlinarith
    refine h9.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have hg : 5 / (x - 1 / 2) - 5 / (x + 1 / 2) = 5 / (x ^ 2 - 1 / 4) := by
    have h1' : x - 1 / 2 ≠ 0 := by intro h; linarith
    have h2' : x + 1 / 2 ≠ 0 := by intro h; linarith
    have h3' : x ^ 2 - 1 / 4 ≠ 0 := by intro h; nlinarith
    rw [div_sub_div _ _ h1' h2', show 5 * (x + 1 / 2) - (x - 1 / 2) * 5 = 5 by ring,
      show (x - 1 / 2) * (x + 1 / 2) = x ^ 2 - 1 / 4 by ring]
  -- in terms of logs of norms
  have eM : Real.log M = 2 * Real.log ‖w + θ‖ := by
    rw [← hM, Real.log_pow]; push_cast; ring
  have eA : Real.log A = 2 * Real.log ‖w‖ := by rw [← hA, Real.log_pow]; push_cast; ring
  have eB : Real.log B = 2 * Real.log ‖w + 1‖ := by rw [← hB, Real.log_pow]; push_cast; ring
  have key : Real.log ‖w + θ‖ ≤ θ * (5 / (x - 1 / 2) - 5 / (x + 1 / 2)) +
      Real.log ‖w + 1‖ * θ + Real.log ‖w‖ * (1 - θ) := by
    rw [hg]
    have hθl : θ * ((2 * x + 1) / A) - θ * ((2 * x + 1) / B) ≤ θ * (10 / (x ^ 2 - 1 / 4)) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left l3 h0
    have l2' : θ * ((2 * x + 1) / B) ≤ θ * (Real.log B - Real.log A) :=
      mul_le_mul_of_nonneg_left l2 h0
    have e10 : θ * (10 / (x ^ 2 - 1 / 4)) = 2 * (θ * (5 / (x ^ 2 - 1 / 4))) := by ring
    have l1' : Real.log M - Real.log A ≤ θ * ((2 * x + 1) / A) := by
      rw [mul_div_assoc'] ; exact l1
    rw [eM, eA, eB] at *
    nlinarith
  calc ‖w + θ‖ = Real.exp (Real.log ‖w + θ‖) := (Real.exp_log nwθ).symm
    _ ≤ Real.exp (θ * (5 / (x - 1 / 2) - 5 / (x + 1 / 2)) +
          Real.log ‖w + 1‖ * θ + Real.log ‖w‖ * (1 - θ)) := Real.exp_le_exp.2 key
    _ = _ := by
        rw [Real.rpow_def_of_pos nw1, Real.rpow_def_of_pos nw, ← Real.exp_add, ← Real.exp_add]

/-- The telescoped product bound. -/
lemma prod_norm_add_le {z : ℂ} (hz : 1 ≤ z.re) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) :
    (∏ j ∈ Finset.range n, ‖z + θ + j‖) * ‖z‖ ^ θ ≤
      Real.exp (θ * (5 / (z.re - 1 / 2) - 5 / (z.re + n - 1 / 2))) * ‖z + n‖ ^ θ *
        ∏ j ∈ Finset.range n, ‖z + j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hre : (z + n).re = z.re + n := by simp
    have key := norm_add_ofReal_le (w := z + n) (by rw [hre]; linarith) h0 h1
    rw [hre] at key
    have e1 : z + (n : ℂ) + (θ : ℂ) = z + θ + n := by ring
    have e2 : z + (n : ℂ) + 1 = z + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e1, e2] at key
    have hzn : 0 < ‖z + n‖ := by
      have := Complex.abs_re_le_norm (z + n); rw [hre] at this
      have : 0 < |z.re + n| := by rw [abs_of_pos (by linarith)]; linarith
      linarith
    have hP : 0 ≤ ∏ j ∈ Finset.range n, ‖z + j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc (∏ j ∈ Finset.range n, ‖z + θ + j‖) * ‖z + θ + n‖ * ‖z‖ ^ θ
        = ((∏ j ∈ Finset.range n, ‖z + θ + j‖) * ‖z‖ ^ θ) * ‖z + θ + n‖ := by ring
      _ ≤ (Real.exp (θ * (5 / (z.re - 1 / 2) - 5 / (z.re + n - 1 / 2))) * ‖z + n‖ ^ θ *
            ∏ j ∈ Finset.range n, ‖z + j‖) *
          (Real.exp (θ * (5 / (z.re + n - 1 / 2) - 5 / (z.re + n + 1 / 2))) *
            ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ θ * ‖z + n‖ ^ (1 - θ)) := by
          gcongr
      _ = Real.exp (θ * (5 / (z.re - 1 / 2) - 5 / (z.re + n - 1 / 2)) +
            θ * (5 / (z.re + n - 1 / 2) - 5 / (z.re + n + 1 / 2))) *
            ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ θ * ((∏ j ∈ Finset.range n, ‖z + j‖) *
              (‖z + n‖ ^ θ * ‖z + n‖ ^ (1 - θ))) := by rw [Real.exp_add]; ring
      _ = _ := by
          rw [← Real.rpow_add hzn, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
          congr 2
          · congr 1; push_cast; ring

/-- **Core inequality.** For `Re z ≥ 1` and `0 ≤ θ ≤ 1`: `‖Γ(z)‖ ‖z‖^θ ≤ e¹⁰ ‖Γ(z+θ)‖`. -/
theorem norm_Gamma_mul_rpow_le {z : ℂ} (hz : 1 ≤ z.re) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖Complex.Gamma z‖ * ‖z‖ ^ θ ≤ Real.exp 10 * ‖Complex.Gamma (z + θ)‖ := by
  set c : ℝ := ‖z + 1‖ with hc
  have hlimL : Tendsto (fun n : ℕ => ‖Complex.GammaSeq z n‖ * ‖z‖ ^ θ) atTop
      (𝓝 (‖Complex.Gamma z‖ * ‖z‖ ^ θ)) :=
    ((Complex.GammaSeq_tendsto_Gamma z).norm).mul_const _
  have hlimR : Tendsto (fun n : ℕ => Real.exp 10 * (1 + c / n) * ‖Complex.GammaSeq (z + θ) n‖) atTop
      (𝓝 (Real.exp 10 * (1 + 0) * ‖Complex.Gamma (z + θ)‖)) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)).const_mul _).mul
      (Complex.GammaSeq_tendsto_Gamma (z + θ)).norm
  rw [add_zero, mul_one] at hlimR
  refine le_of_tendsto_of_tendsto hlimL hlimR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < n := hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hzpos : ∀ j : ℕ, 0 < ‖z + j‖ := by
    intro j
    have := Complex.abs_re_le_norm (z + j)
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    simp only [add_re, natCast_re] at this
    rw [abs_of_pos (by linarith)] at this; linarith
  have hzθpos : ∀ j : ℕ, 0 < ‖z + θ + j‖ := by
    intro j
    have := Complex.abs_re_le_norm (z + θ + j)
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    simp only [add_re, natCast_re, ofReal_re] at this
    rw [abs_of_pos (by linarith)] at this; linarith
  set P := ∏ j ∈ Finset.range (n + 1), ‖z + j‖ with hPdef
  set Q := ∏ j ∈ Finset.range (n + 1), ‖z + θ + j‖ with hQdef
  have hP : 0 < P := Finset.prod_pos fun j _ => hzpos j
  have hQ : 0 < Q := Finset.prod_pos fun j _ => hzθpos j
  have gz : ‖Complex.GammaSeq z n‖ = (n : ℝ) ^ z.re * (n.factorial : ℝ) / P := by
    unfold Complex.GammaSeq
    rw [norm_div, norm_mul, norm_natCast_cpow_of_pos hn0, norm_prod, Complex.norm_natCast]
  have gzθ : ‖Complex.GammaSeq (z + θ) n‖ =
      (n : ℝ) ^ z.re * (n : ℝ) ^ θ * (n.factorial : ℝ) / Q := by
    unfold Complex.GammaSeq
    rw [norm_div, norm_mul, norm_natCast_cpow_of_pos hn0, norm_prod, Complex.norm_natCast]
    simp only [add_re, ofReal_re]
    rw [Real.rpow_add hnR]
  -- the product bound at `n+1`
  have hprod := prod_norm_add_le hz h0 h1 (n + 1)
  rw [← hPdef, ← hQdef] at hprod
  have hexp : θ * (5 / (z.re - 1 / 2) - 5 / (z.re + ((n + 1 : ℕ) : ℝ) - 1 / 2)) ≤ 10 := by
    have hn1 : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have a1 : 5 / (z.re - 1 / 2) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have a2 : 0 ≤ 5 / (z.re + ((n + 1 : ℕ) : ℝ) - 1 / 2) := div_nonneg (by norm_num) (by linarith)
    have a3 : 5 / (z.re + ((n + 1 : ℕ) : ℝ) - 1 / 2) ≤ 5 / (z.re - 1 / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    nlinarith
  have hprod' : Q * ‖z‖ ^ θ ≤ Real.exp 10 * ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ θ * P := by
    refine hprod.trans ?_
    gcongr
  -- `‖z + n + 1‖^θ ≤ n^θ (1 + c/n)`
  have hnorm : ‖z + ((n + 1 : ℕ) : ℂ)‖ ≤ (n : ℝ) * (1 + c / n) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hnR.ne']
    have : z + ((n + 1 : ℕ) : ℂ) = (z + 1) + (n : ℂ) := by push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]; linarith
  have hc0 : 0 ≤ c := norm_nonneg _
  have h1c : 1 ≤ 1 + c / n := by have : 0 ≤ c / n := by positivity
                                 linarith
  have hpow : ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ θ ≤ (n : ℝ) ^ θ * (1 + c / n) := by
    calc ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ θ ≤ ((n : ℝ) * (1 + c / n)) ^ θ :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm h0
      _ = (n : ℝ) ^ θ * (1 + c / n) ^ θ := Real.mul_rpow hnR.le (by linarith)
      _ ≤ (n : ℝ) ^ θ * (1 + c / n) := by
          gcongr
          calc (1 + c / n) ^ θ ≤ (1 + c / n) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1c h1
            _ = 1 + c / n := Real.rpow_one _
  rw [gz, gzθ]
  have hnx : 0 < (n : ℝ) ^ z.re * (n.factorial : ℝ) := by positivity
  calc (n : ℝ) ^ z.re * (n.factorial : ℝ) / P * ‖z‖ ^ θ
      = ((n : ℝ) ^ z.re * (n.factorial : ℝ) / (P * Q)) * (Q * ‖z‖ ^ θ) := by
        field_simp
    _ ≤ ((n : ℝ) ^ z.re * (n.factorial : ℝ) / (P * Q)) *
          (Real.exp 10 * ((n : ℝ) ^ θ * (1 + c / n)) * P) := by
        exact mul_le_mul_of_nonneg_left (hprod'.trans (by gcongr)) (by positivity)
    _ = Real.exp 10 * (1 + c / n) * ((n : ℝ) ^ z.re * (n : ℝ) ^ θ * (n.factorial : ℝ) / Q) := by
        field_simp

lemma norm_le_norm_add_ofReal {z : ℂ} (hz : 0 ≤ z.re) {θ : ℝ} (h0 : 0 ≤ θ) : ‖z‖ ≤ ‖z + θ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_eq, sq_norm_eq]; simp; nlinarith

/-- **Upper bound, `0 ≤ θ ≤ 1`.** `‖Γ(z+θ)‖ ≤ e¹⁰ ‖z‖^θ ‖Γ(z)‖` for `Re z ≥ 1`. -/
theorem norm_Gamma_add_le_one {z : ℂ} (hz : 1 ≤ z.re) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖Complex.Gamma (z + θ)‖ ≤ Real.exp 10 * ‖z‖ ^ θ * ‖Complex.Gamma z‖ := by
  have hzθ : 1 ≤ (z + θ).re := by simp; linarith
  have hc := norm_Gamma_mul_rpow_le hzθ (θ := 1 - θ) (by linarith) (by linarith)
  have e : z + (θ : ℂ) + ((1 - θ : ℝ) : ℂ) = z + 1 := by push_cast; ring
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  rw [e, Complex.Gamma_add_one z hz0, norm_mul] at hc
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re hz)
  have hmono : ‖z‖ ^ (1 - θ) ≤ ‖z + θ‖ ^ (1 - θ) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_le_norm_add_ofReal (by linarith) h0) (by linarith)
  have hsplit : ‖z‖ = ‖z‖ ^ θ * ‖z‖ ^ (1 - θ) := by
    rw [← Real.rpow_add hzpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have hpos : 0 < ‖z‖ ^ (1 - θ) := Real.rpow_pos_of_pos hzpos _
  have : ‖Complex.Gamma (z + θ)‖ * ‖z‖ ^ (1 - θ) ≤
      (Real.exp 10 * ‖z‖ ^ θ * ‖Complex.Gamma z‖) * ‖z‖ ^ (1 - θ) := by
    calc ‖Complex.Gamma (z + θ)‖ * ‖z‖ ^ (1 - θ)
        ≤ ‖Complex.Gamma (z + θ)‖ * ‖z + θ‖ ^ (1 - θ) := by gcongr
      _ ≤ Real.exp 10 * (‖z‖ * ‖Complex.Gamma z‖) := hc
      _ = Real.exp 10 * ((‖z‖ ^ θ * ‖z‖ ^ (1 - θ)) * ‖Complex.Gamma z‖) := by rw [← hsplit]
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hpos

/-- **Lower bound, every real `θ ≥ 0`.** `‖Γ(z)‖ ‖z‖^θ ≤ e¹⁰ ‖Γ(z+θ)‖` for `Re z ≥ 1`. -/
theorem norm_Gamma_mul_rpow_le_add {z : ℂ} (hz : 1 ≤ z.re) {θ : ℝ} (h0 : 0 ≤ θ) :
    ‖Complex.Gamma z‖ * ‖z‖ ^ θ ≤ Real.exp 10 * ‖Complex.Gamma (z + θ)‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re hz)
  suffices H : ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ n + 1 →
      ‖Complex.Gamma z‖ * ‖z‖ ^ θ ≤ Real.exp 10 * ‖Complex.Gamma (z + θ)‖ by
    obtain ⟨n, hn⟩ := exists_nat_ge θ
    exact H n θ h0 (by linarith)
  intro n
  induction n with
  | zero => intro θ h0 h1; exact norm_Gamma_mul_rpow_le hz h0 (by simpa using h1)
  | succ n ih =>
    intro θ h0 h1
    rcases le_or_gt θ (n + 1) with h | h
    · exact ih θ h0 h
    · have hθ1 : 0 ≤ θ - 1 := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hIH := ih (θ - 1) hθ1 (by push_cast at h1; linarith)
      have hne : z + ((θ - 1 : ℝ) : ℂ) ≠ 0 := by
        intro h'; have := congrArg re h'; simp at this; linarith
      have hG : Complex.Gamma (z + θ) = (z + ((θ - 1 : ℝ) : ℂ)) *
          Complex.Gamma (z + ((θ - 1 : ℝ) : ℂ)) := by
        rw [← Complex.Gamma_add_one _ hne]; congr 1; push_cast; ring
      have hnorm : ‖z‖ ≤ ‖z + ((θ - 1 : ℝ) : ℂ)‖ := norm_le_norm_add_ofReal (by linarith) hθ1
      have hsplit : ‖z‖ ^ θ = ‖z‖ ^ (θ - 1) * ‖z‖ := by
        rw [← Real.rpow_add_one hzpos.ne']; ring_nf
      rw [hG, norm_mul, hsplit]
      calc ‖Complex.Gamma z‖ * (‖z‖ ^ (θ - 1) * ‖z‖)
          = (‖Complex.Gamma z‖ * ‖z‖ ^ (θ - 1)) * ‖z‖ := by ring
        _ ≤ (Real.exp 10 * ‖Complex.Gamma (z + ((θ - 1 : ℝ) : ℂ))‖) *
            ‖z + ((θ - 1 : ℝ) : ℂ)‖ := by gcongr
        _ = _ := by ring

/-- **Upper bound, every real `0 ≤ θ ≤ n+1`.** `‖Γ(z+θ)‖ ≤ (n+1)! e¹⁰ ‖z‖^θ ‖Γ(z)‖`
for `Re z ≥ 1`. -/
theorem norm_Gamma_add_le {z : ℂ} (hz : 1 ≤ z.re) (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ n + 1) :
    ‖Complex.Gamma (z + θ)‖ ≤ ((n + 1).factorial : ℝ) * Real.exp 10 * ‖z‖ ^ θ *
      ‖Complex.Gamma z‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos (one_le_norm_of_re hz)
  have hz1 : 1 ≤ ‖z‖ := one_le_norm_of_re hz
  induction n generalizing θ with
  | zero =>
    have := norm_Gamma_add_le_one hz h0 (by simpa using h1)
    simpa using this
  | succ n ih =>
    rcases le_or_gt θ (n + 1) with h | h
    · refine (ih h0 h).trans ?_
      have hf : ((n + 1).factorial : ℝ) ≤ ((n + 1 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      gcongr
    · have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hθ1 : 0 ≤ θ - 1 := by linarith
      have hIH := ih hθ1 (by push_cast at h1; linarith)
      have hne : z + ((θ - 1 : ℝ) : ℂ) ≠ 0 := by
        intro h'; have := congrArg re h'; simp at this; linarith
      have hG : Complex.Gamma (z + θ) = (z + ((θ - 1 : ℝ) : ℂ)) *
          Complex.Gamma (z + ((θ - 1 : ℝ) : ℂ)) := by
        rw [← Complex.Gamma_add_one _ hne]; congr 1; push_cast; ring
      have hnorm : ‖z + ((θ - 1 : ℝ) : ℂ)‖ ≤ (n + 2) * ‖z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ1]
        push_cast at h1
        nlinarith
      have hsplit : ‖z‖ ^ θ = ‖z‖ ^ (θ - 1) * ‖z‖ := by
        rw [← Real.rpow_add_one hzpos.ne']; ring_nf
      have hfac : ((n + 1 + 1).factorial : ℝ) = (n + 2) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hG, norm_mul, hsplit, hfac]
      calc ‖z + ((θ - 1 : ℝ) : ℂ)‖ * ‖Complex.Gamma (z + ((θ - 1 : ℝ) : ℂ))‖
          ≤ ((n + 2) * ‖z‖) * (((n + 1).factorial : ℝ) * Real.exp 10 * ‖z‖ ^ (θ - 1) *
            ‖Complex.Gamma z‖) := by gcongr
        _ = _ := by ring

/-! ### The ratio in `t`-form -/

/-- `‖Γ(α+it)‖ ≤ (n+1)! e¹⁰ ‖β+it‖^{α−β} ‖Γ(β+it)‖` for `1 ≤ β ≤ α ≤ β+n+1`. -/
theorem norm_Gamma_ratio_le_of_le {α β : ℝ} (hβ : 1 ≤ β) (hαβ : β ≤ α) (n : ℕ)
    (hn : α - β ≤ n + 1) (t : ℝ) :
    ‖Complex.Gamma (α + t * I)‖ ≤ ((n + 1).factorial : ℝ) * Real.exp 10 *
      ‖(β : ℂ) + t * I‖ ^ (α - β) * ‖Complex.Gamma (β + t * I)‖ := by
  have h := norm_Gamma_add_le (z := (β : ℂ) + t * I) (by simpa using hβ) n
    (θ := α - β) (by linarith) hn
  have e : (β : ℂ) + t * I + ((α - β : ℝ) : ℂ) = α + t * I := by push_cast; ring
  rwa [e] at h


end AnalyticRankExpDecay.Stirling

namespace AnalyticRankExpDecay.PhragmenLindelof

open Complex Real MeasureTheory Set Filter Topology Asymptotics

lemma norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  rw [h1, h2] at this
  have e1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
  have e2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
  linarith

/-- `‖Γ(w)⁻¹‖ ≤ Γ(1 − Re w) e^{π|Im w|}/π` for `Re w ≤ 1/2`. -/
lemma norm_inv_Gamma_le_left {w : ℂ} (hw : w.re ≤ 1 / 2) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ Real.Gamma (1 - w.re) * Real.exp (π * |w.im|) / π := by
  have h1w : 0 < (1 - w).re := by simp; linarith
  have hG1 := Complex.Gamma_ne_zero_of_re_pos h1w
  have hπ := Real.pi_pos
  by_cases hG : Complex.Gamma w = 0
  · rw [hG, inv_zero, norm_zero]
    exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.exp_pos _).le)
      hπ.le
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hG hG1 hrefl
  have hinv : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    field_simp
    rw [mul_comm (Complex.Gamma w), hrefl] at *
    field_simp
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hb1 : ‖Complex.Gamma (1 - w)‖ ≤ Real.Gamma (1 - w.re) := by
    have := norm_Gamma_le_Gamma_re h1w; simpa using this
  have hb2 : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    have := PhragmenLindelof.norm_sin_le_exp (π * w)
    have e : |(↑π * w).im| = π * |w.im| := by
      simp [abs_mul, abs_of_pos hπ]
    rwa [e] at this
  apply div_le_div_of_nonneg_right _ hπ.le
  exact mul_le_mul hb1 hb2 (norm_nonneg _) (by
    have : 0 < 1 - w.re := by linarith
    exact (Real.Gamma_pos_of_pos this).le)

lemma exists_norm_inv_Gamma_le {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -A ≤ w.re → 1 ≤ |w.im| →
      ‖(Complex.Gamma w)⁻¹‖ ≤ C * Real.exp (π * |w.im|) := by
  -- bound for `Γ` on `[1/2, 1 + A]`
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) (1 + A)) := by
    intro u hu
    refine (Real.differentiableAt_Gamma (fun m => ?_)).continuousAt.continuousWithinAt
    intro h; have := hu.1; rw [h] at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  obtain ⟨G, hGb⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  have hπ := Real.pi_pos
  refine ⟨|G| / π, by positivity, ?_⟩
  -- the claim for `Re w ≤ 1/2 + n`, by induction on `n`
  have key : ∀ n : ℕ, ∀ w : ℂ, -A ≤ w.re → w.re ≤ 1 / 2 + n → 1 ≤ |w.im| →
      ‖(Complex.Gamma w)⁻¹‖ ≤ |G| / π * Real.exp (π * |w.im|) := by
    intro n
    induction n with
    | zero =>
      intro w h1 h2 _
      simp only [CharP.cast_eq_zero, add_zero] at h2
      refine (norm_inv_Gamma_le_left h2).trans ?_
      have hu : 1 - w.re ∈ Icc (1 / 2 : ℝ) (1 + A) := ⟨by linarith, by linarith⟩
      have := hGb _ hu
      rw [Real.norm_eq_abs] at this
      have hG0 : Real.Gamma (1 - w.re) ≤ |G| := (le_abs_self _).trans (this.trans (le_abs_self _))
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hπ.le
      exact mul_le_mul_of_nonneg_right hG0 (Real.exp_pos _).le
    | succ n ih =>
      intro w h1 h2 h3
      by_cases hn : w.re ≤ 1 / 2 + n
      · exact ih w h1 hn h3
      push Not at hn
      have hw1 : w - 1 ≠ 0 := by
        intro h
        have := congrArg im h
        simp only [sub_im, one_im, sub_zero, zero_im] at this
        rw [this] at h3
        norm_num at h3
      have hrec : Complex.Gamma w = (w - 1) * Complex.Gamma (w - 1) := by
        have := Complex.Gamma_add_one (w - 1) hw1
        rwa [sub_add_cancel] at this
      have hIH := ih (w - 1) (by simp; linarith)
        (by simp; push_cast at h2; linarith)
        (by simpa using h3)
      have hnorm : 1 ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
      rw [hrec, mul_inv, norm_mul, norm_inv]
      have : ‖w - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm
      have h0 : 0 ≤ ‖(Complex.Gamma (w - 1))⁻¹‖ := norm_nonneg _
      simp only [sub_im, one_im, sub_zero] at hIH
      calc ‖w - 1‖⁻¹ * ‖(Complex.Gamma (w - 1))⁻¹‖ ≤ 1 * ‖(Complex.Gamma (w - 1))⁻¹‖ :=
            mul_le_mul_of_nonneg_right this h0
        _ ≤ _ := by rw [one_mul]; exact hIH
  intro w h1 h3
  obtain ⟨n, hn⟩ := exists_nat_ge w.re
  exact key n w h1 (by linarith) h3

/-- `|Γ(ū)| = |Γ(u)|`. -/
lemma norm_Gamma_conj (u : ℂ) : ‖Complex.Gamma (starRingEnd ℂ u)‖ = ‖Complex.Gamma u‖ := by
  rw [Complex.Gamma_conj, Complex.norm_conj]


theorem norm_le_of_vertical_strip {f : ℂ → ℂ} {a b a' C K L : ℝ} (ha' : a' < a) (hab : a < b)
    (hw : b - a < 2 * π) (hf : DifferentiableOn ℂ f {s : ℂ | a' < s.re})
    (hg : ∀ s : ℂ, a < s.re → s.re < b → 1 ≤ |s.im| → ‖f s‖ ≤ K * Real.exp (L * |s.im|))
    (hA : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ C) (hB : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ C)
    {s : ℂ} (h1 : a ≤ s.re) (h2 : s.re ≤ b) : ‖f s‖ ≤ C := by
  have hclos : closure (re ⁻¹' Ioo a b) ⊆ {s : ℂ | a' < s.re} := by
    rw [closure_preimage_re, closure_Ioo hab.ne]
    intro z hz; simp only [mem_preimage, mem_Icc] at hz; simp; linarith [hz.1]
  refine PhragmenLindelof.vertical_strip (hf.mono hclos).diffContOnCl
    ⟨1 / 2, ?_, 2 * |L|, ?_⟩ hA hB h1 h2
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · refine IsBigO.of_bound |K| ?_
    have him : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop, 1 ≤ |z.im| :=
      tendsto_comap.eventually (eventually_ge_atTop (1:ℝ))
    have hstrip : ∀ᶠ z : ℂ in 𝓟 (re ⁻¹' Ioo a b), z ∈ re ⁻¹' Ioo a b :=
      eventually_principal.2 fun z hz => hz
    filter_upwards [him.filter_mono inf_le_left, hstrip.filter_mono inf_le_right] with z hz1 hz2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (hg z hz2.1 hz2.2 hz1).trans ?_
    have ht : 0 ≤ |z.im| := abs_nonneg _
    have he := Real.add_one_le_exp (1 / 2 * |z.im|)
    have hL : L * |z.im| ≤ 2 * |L| * Real.exp (1 / 2 * |z.im|) := by
      have : L * |z.im| ≤ |L| * |z.im| := mul_le_mul_of_nonneg_right (le_abs_self L) ht
      nlinarith [abs_nonneg L]
    calc K * Real.exp (L * |z.im|) ≤ |K| * Real.exp (L * |z.im|) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
      _ ≤ |K| * Real.exp (2 * |L| * Real.exp (1 / 2 * |z.im|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hL) (abs_nonneg K)


end AnalyticRankExpDecay.PhragmenLindelof

end
