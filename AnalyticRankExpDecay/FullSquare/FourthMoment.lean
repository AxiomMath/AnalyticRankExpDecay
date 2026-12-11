module

public import AnalyticRankExpDecay.FullSquare.HalfPower.ContourIdentity

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.FullSquare.LogCutoff
import AnalyticRankExpDecay.NewForms.SatakeBound
import Mathlib.Tactic.Lemma

/-!
# The reciprocal half power on a vertical line left of the pole

For `a < 0` the function `u ↦ e^{au} (ψ_log(u) - 1)` is integrable, and Fourier inversion
(`fourier_inversion`) together with the cutoff transform gives the inversion formula
`ψ_log(log n / log X) - 1 = (1/2π) ∫ 𝒦_X(a + it) n^{-a-it} dt` for `X > 1` and `n ≥ 1`. The
cutoff kernel `𝒦_X` is integrable on the line `Re w = a`, so integrating the Dirichlet series of
the reciprocal half power `exp(-½ L_H)` (`hasSum_contourCoeff_mul_cpow`) term by term against it
expresses the cutoff polynomial minus the value at `σ`.

The second part collects the bounds for the local Euler-logarithm series used by the fourth
moments: with `q_p = p^{-1/2}` (`halfRoot`) and `B_p = ∑_h 2 q_p^{h+1}` (`seriesBound`), each local
series is bounded by `B_p` on `Re s ≥ 1/2` and is jointly measurable in the decoded prime state
and the path parameter.

## Main results

* `neg_contour_integral_eq`: for `a < 0 < σ + a`, the integral of `𝒦_X(a + it)` against
  `exp(-½ L_H(σ + a + it))` equals `∑_{n < X} c(n) n^{-σ} ψ_log(log n / log X) - exp(-½ L_H(σ))`.
* `norm_localEulerLogSeries_le`, `norm_goodEulerLog_le`: the local and good-prime Euler
  logarithms are bounded by `B_p` and `∑_{p ∈ H} B_p`.
* `measurable_goodEulerLog_decode`: joint measurability of the good-prime Euler logarithm at the
  decoded state.
-/

@[expose] public section

open scoped ContDiff

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Cutoff inversion on a vertical line to the left of the pole -/

/-- `u ↦ e^{wu} (ψ_log(u) - 1)`, integrable when `Re w < 0`. -/
private noncomputable def negWeightedCutoff (w : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (w * (u : ℂ)) * ((logCutoff u : ℂ) - 1)

private theorem negWeightedCutoff_continuous (w : ℂ) : Continuous (negWeightedCutoff w) :=
  ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
    ((Complex.continuous_ofReal.comp logCutoff_continuous).sub continuous_const)

private theorem norm_logCutoff_sub_one_le (u : ℝ) : ‖((logCutoff u : ℂ) - 1)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [logCutoff_nonneg u, logCutoff_le_one u]

private theorem negWeightedCutoff_norm_le (w : ℂ) (u : ℝ) :
    ‖negWeightedCutoff w u‖ ≤ Real.exp (w.re * u) := by
  rw [negWeightedCutoff, norm_mul, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_logCutoff_sub_one_le u)

private theorem negWeightedCutoff_integrable {w : ℂ} (hw : w.re < 0) :
    Integrable (negWeightedCutoff w) := by
  have hs : Function.support (negWeightedCutoff w) ⊆ Ioi (1 / 2) := by
    intro u hu
    by_contra hn
    exact hu (by simp [negWeightedCutoff, logCutoff_eq_one_of_le_half (le_of_not_gt hn)])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (integrableOn_exp_mul_Ioi hw (1 / 2)).mono'
    (negWeightedCutoff_continuous w).aestronglyMeasurable
    (Filter.Eventually.of_forall (negWeightedCutoff_norm_le w))

private theorem negWeightedCutoff_hasDerivAt (w : ℂ) (u : ℝ) :
    HasDerivAt (negWeightedCutoff w)
      (w * negWeightedCutoff w u - (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * w)) u := by
  have h := (((hasDerivAt_id u).ofReal_comp.const_mul w).cexp).mul
    (((logCutoff_hasDerivAt u).ofReal_comp).sub_const (1 : ℂ))
  have hf : negWeightedCutoff w = (fun x : ℝ => Complex.exp (w * ((id x : ℝ) : ℂ))) *
      fun x => ((logCutoff x : ℝ) : ℂ) - 1 := by
    funext x; simp [negWeightedCutoff]
  rw [hf]
  convert h using 1
  rw [cutoffDensity_eq_bump]
  simp only [Pi.mul_apply, id]
  push_cast
  ring_nf

private theorem negWeightedCutoff_integral {w : ℂ} (hw : w.re < 0) :
    (∫ u : ℝ, negWeightedCutoff w u) = cutoffTransform w / w := by
  have hi := negWeightedCutoff_integrable hw
  have hd := cutoffDensity_transform_integrable w
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (negWeightedCutoff_hasDerivAt w) ((hi.const_mul w).sub hd) hi
  rw [integral_sub (hi.const_mul w) hd, integral_const_mul,
    cutoffDensity_transform_integral] at hz
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  apply (eq_div_iff hw0).mpr
  linear_combination hz

private theorem negWeightedCutoff_fourierTransform {a : ℝ} (ha : a < 0) (t : ℝ) :
    fourierTransform (negWeightedCutoff (a : ℂ)) t =
      cutoffTransform ((a : ℂ) - Complex.I * (t : ℂ)) / ((a : ℂ) - Complex.I * (t : ℂ)) := by
  rw [← negWeightedCutoff_integral (w := (a : ℂ) - Complex.I * (t : ℂ)) (by simpa using ha)]
  unfold fourierTransform
  apply integral_congr_ae
  filter_upwards [] with u
  dsimp [negWeightedCutoff]
  rw [mul_comm _ ((logCutoff u : ℂ) - 1), mul_assoc, ← Complex.exp_add]
  rw [mul_comm ((logCutoff u : ℂ) - 1)]
  congr 2
  ring

private theorem negFourier_continuous {a : ℝ} (ha : a < 0) :
    Continuous (fourierTransform (negWeightedCutoff (a : ℂ))) := by
  have he : fourierTransform (negWeightedCutoff (a : ℂ)) = fun t : ℝ =>
      cutoffTransform ((a : ℂ) - Complex.I * (t : ℂ)) / ((a : ℂ) - Complex.I * (t : ℂ)) := by
    funext t
    exact negWeightedCutoff_fourierTransform ha t
  rw [he]
  refine Continuous.div ?_ ?_ ?_
  · exact cutoffTransform_continuous.comp (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_id)))
  · exact continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_id))
  · intro t hz
    have hr := congrArg Complex.re hz
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re] at hr
    exact ha.ne (by linarith)

private theorem negFourier_bound {a : ℝ} (ha : a < 0) :
    ∃ C : ℝ, ∀ t : ℝ,
      ‖fourierTransform (negWeightedCutoff (a : ℂ)) t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, hbound⟩ := cutoffTransform_decay 2
  refine ⟨|C| * Real.exp (a / 2) / (-a), fun t => ?_⟩
  let w : ℂ := (a : ℂ) - Complex.I * (t : ℂ)
  have hre : w.re = a := by simp [w]
  have him : w.im = -t := by simp [w]
  have haN : -a ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rw [hre, abs_of_neg ha] at this
    exact this
  have htN : |t| ≤ ‖w‖ := by simpa [him] using Complex.abs_im_le_norm w
  have hsq : 1 + t ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    have ht2 : t ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_abs t, norm_nonneg w, abs_nonneg t]
    nlinarith [norm_nonneg w]
  rw [negWeightedCutoff_fourierTransform ha, norm_div]
  change ‖cutoffTransform w‖ / ‖w‖ ≤ _
  have hna : 0 < -a := by linarith
  have hb : ‖cutoffTransform w‖ ≤ |C| * Real.exp (a / 2) * ((1 + t ^ 2))⁻¹ := by
    have hmax : max (w.re / 2) w.re = a / 2 := by rw [hre]; exact max_eq_left (by linarith)
    calc
      ‖cutoffTransform w‖ ≤ C * Real.exp (max (w.re / 2) w.re) * (1 + ‖w‖) ^ (-(2 : ℤ)) :=
        hbound w
      _ = C * Real.exp (a / 2) * ((1 + ‖w‖) ^ 2)⁻¹ := by rw [hmax, zpow_neg, zpow_ofNat]
      _ ≤ |C| * Real.exp (a / 2) * ((1 + ‖w‖) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (a / 2) * ((1 + t ^ 2))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (by positivity) hsq
  calc
    _ ≤ (|C| * Real.exp (a / 2) * ((1 + t ^ 2))⁻¹) / (-a) :=
      div_le_div₀ (by positivity) hb hna haN
    _ = _ := by ring

private theorem negFourier_integrable {a : ℝ} (ha : a < 0) :
    Integrable (fourierTransform (negWeightedCutoff (a : ℂ))) := by
  obtain ⟨C, hC⟩ := negFourier_bound ha
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (negFourier_continuous ha).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

private theorem logCutoff_sub_one_inversion {a : ℝ} (ha : a < 0) (x : ℝ) :
    (logCutoff x : ℂ) - 1 = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      cutoffTransform ((a : ℂ) + Complex.I * (t : ℂ)) / ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (x : ℂ)) := by
  have hi := fourier_inversion (negWeightedCutoff (a : ℂ))
    (negWeightedCutoff_continuous _) (negWeightedCutoff_integrable (by simpa using ha))
    (negFourier_integrable ha) x
  calc
    (logCutoff x : ℂ) - 1 = Complex.exp (-(a : ℂ) * (x : ℂ)) * negWeightedCutoff (a : ℂ) x := by
      rw [negWeightedCutoff, ← mul_assoc, ← Complex.exp_add]
      simp
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-(a : ℂ) * (x : ℂ)) *
        (fourierTransform (negWeightedCutoff (a : ℂ)) t *
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by
      rw [hi, integral_const_mul]
      ring
    _ = _ := by
      congr 1
      rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [negWeightedCutoff_fourierTransform ha]
      simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring

private theorem logCutoff_sub_one_scaled_inversion {X : ℝ} (hX : 1 < X) {a : ℝ} (ha : a < 0)
    (u : ℝ) :
    (logCutoff (u / Real.log X) : ℂ) - 1 = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      cutoffKernel X ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ)) := by
  let L : ℝ := Real.log X
  have hL : 0 < L := Real.log_pos hX
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  let H : ℝ → ℂ := fun t =>
    cutoffTransform (((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) /
      (((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-(((a * L : ℝ) : ℂ) + Complex.I * (t : ℂ)) * ((u / L : ℝ) : ℂ))
  have hi : (logCutoff (u / L) : ℂ) - 1 = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, H t :=
    logCutoff_sub_one_inversion (mul_neg_of_neg_of_pos ha hL) _
  have he (t : ℝ) : cutoffKernel X ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.exp (-((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ)) = (L : ℂ) * H (L * t) := by
    have hw : (a : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
      intro hz
      have hr := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re] at hr
      exact ha.ne (by linarith)
    have hz : ((a * L : ℝ) : ℂ) + Complex.I * ((L * t : ℝ) : ℂ) =
        ((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ) := by
      push_cast
      ring
    have hu : (-(((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ))) * ((u / L : ℝ) : ℂ) =
        -((a : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ) := by
      push_cast
      field_simp
    dsimp [H, cutoffKernel]
    rw [hz, hu]
    change _ = (L : ℂ) * (cutoffTransform (((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ)) /
      (((a : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ)) * _)
    field_simp
    rfl
  rw [show u / Real.log X = u / L from rfl, hi]
  congr 1
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hL), Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- Cutoff inversion to the left of the pole: for `X > 1`, `a < 0` and `n ≥ 1`,
`ψ_log(log n / log X) - 1 = (1/2π) ∫ 𝒦_X(a + it) n^{-a-it} dt`. -/
private theorem logCutoff_sub_one_eq_integral {X a : ℝ} (hX : 1 < X) (ha : a < 0) {n : ℕ}
    (hn : 1 ≤ n) :
    ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) - 1 =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
          (n : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have h0 := logCutoff_sub_one_scaled_inversion hX ha (u := Real.log n)
  rw [h0, ← one_div (2 * (Real.pi : ℂ))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  · congr 1
    ring
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_zero_of_lt hn))]
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnR.le]
    congr 1
    ring

/-! ### The cutoff kernel on a vertical line to the left of the pole -/

private theorem neg_line_ne_zero {a : ℝ} (ha : a < 0) (t : ℝ) :
    (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private theorem cutoffKernel_neg_line_continuous (X : ℝ) {a : ℝ} (ha : a < 0) :
    Continuous (fun t : ℝ => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold cutoffKernel
  exact (cutoffTransform_continuous.comp (by fun_prop)).div (by fun_prop) (neg_line_ne_zero ha)

private theorem cutoffKernel_neg_line_bound {X a : ℝ} (hX : 1 < X) (ha : a < 0) :
    ∃ B : ℝ, ∀ t : ℝ, ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      B * (1 + (Real.log X * t) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := cutoffTransform_decay 2
  have hL : 0 < Real.log X := Real.log_pos hX
  have hna : 0 < -a := by linarith
  refine ⟨|C| * Real.exp (a * Real.log X / 2) / (-a), fun t => ?_⟩
  set L := Real.log X
  set w : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  set z : ℂ := w * (L : ℂ)
  have hzre : z.re = a * L := by simp [z, w]
  have hzim : z.im = t * L := by simp [z, w]
  have hmax : max (z.re / 2) z.re = a * L / 2 := by
    rw [hzre]; exact max_eq_left (by nlinarith)
  have hw : -a ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    have hre : w.re = a := by simp [w]
    rw [hre, abs_of_neg ha] at this
    exact this
  have hz : |L * t| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rwa [hzim, mul_comm] at this
  have hpow : (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) ≤ (1 + (L * t) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    apply inv_anti₀ (by positivity)
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    have : (L * t) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    nlinarith
  have hF : ‖cutoffTransform z‖ ≤ |C| * Real.exp (a * L / 2) * (1 + (L * t) ^ 2)⁻¹ := by
    calc ‖cutoffTransform z‖ ≤ C * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) :=
          hC z
      _ ≤ |C| * Real.exp (a * L / 2) * (1 + ‖z‖) ^ (-(2 : ℕ) : ℤ) := by
          rw [hmax]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp (a * L / 2) * (1 + (L * t) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  change ‖cutoffTransform z / w‖ ≤ _
  rw [norm_div]
  calc ‖cutoffTransform z‖ / ‖w‖ ≤ ‖cutoffTransform z‖ / (-a) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hna hw
    _ ≤ (|C| * Real.exp (a * L / 2) * (1 + (L * t) ^ 2)⁻¹) / (-a) :=
        div_le_div_of_nonneg_right hF hna.le
    _ = |C| * Real.exp (a * L / 2) / (-a) * (1 + (L * t) ^ 2)⁻¹ := by ring

private theorem cutoffKernel_neg_line_integrable {X a : ℝ} (hX : 1 < X) (ha : a < 0) :
    Integrable (fun t : ℝ => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨B, hB⟩ := cutoffKernel_neg_line_bound hX ha
  have hL : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  exact Integrable.mono' ((integrable_inv_one_add_sq.comp_mul_left' hL).const_mul B)
    (cutoffKernel_neg_line_continuous X ha).aestronglyMeasurable (ae_of_all _ hB)

/-! ### The reciprocal half power against the kernel on the shifted line -/

/-- **The reciprocal half power against the cutoff kernel left of the pole.** For `X > 1`,
`a < 0 < σ + a`, a finite set `H` of good primes and a state `ξ` bounded by `1` on `H`,
`(1/2π) ∫ 𝒦_X(a + it) exp(-½ L_H(σ + a + it)) dt` equals
`∑_{n < X} c(n) n^{-σ} ψ_log(log n / log X) - exp(-½ L_H(σ))`, where `c = contourCoeff`. -/
theorem neg_contour_integral_eq (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S H : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ S) (xi : ℕ → ℂ)
    (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) {X a σ : ℝ} (hX : 1 < X) (ha : a < 0) (hσa : 0 < σ + a) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) *
          goodEulerLog f H xi ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ halfIndex X, contourCoeff f S H xi n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) -
      Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (σ : ℂ)) := by
  have hσ : 0 < σ := by linarith
  set K : ℝ → ℂ := fun t => cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) with hK
  set w : ℝ → ℂ := fun t => (σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I with hw
  set c : ℕ → ℂ := contourCoeff f S H xi with hc
  have hwre : ∀ t, 0 < (w t).re := fun t => by simp [w]; linarith
  have hw0 : ∀ t, -(w t) ≠ 0 := fun t h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.zero_re] at this
    linarith [hwre t]
  have hexp : ∀ t, Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t)) =
      ∑' m : ℕ, c m * (m : ℂ) ^ (-(w t)) := fun t =>
    ((hasSum_contourCoeff_mul_cpow hRP f hS hH xi hxi (hwre t)).1.tsum_eq).symm
  set w0 : ℂ := ((σ + a : ℝ) : ℂ) with hw0def
  have hw0re : 0 < w0.re := by simp [w0]; linarith
  have hs0 := (hasSum_contourCoeff_mul_cpow hRP f hS hH xi hxi hw0re).2
  set G : ℕ → ℝ → ℂ := fun m t => K t * (c m * (m : ℂ) ^ (-(w t))) with hG
  have hnorm : ∀ m t, ‖G m t‖ = ‖K t‖ * ‖c m * (m : ℂ) ^ (-w0)‖ := by
    intro m t
    simp only [G, norm_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c, contourCoeff_zero]
    · rw [Complex.norm_natCast_cpow_of_pos hm, Complex.norm_natCast_cpow_of_pos hm]
      simp [w, w0]
  have hKint : Integrable K := cutoffKernel_neg_line_integrable hX ha
  have hKcont : Continuous K := cutoffKernel_neg_line_continuous X ha
  have hcont : ∀ m, Continuous (G m) := by
    intro m
    refine hKcont.mul (continuous_const.mul ?_)
    exact Continuous.const_cpow (by fun_prop) (Or.inr hw0)
  have hint : ∀ m, Integrable (G m) := fun m =>
    Integrable.mono' (hKint.norm.mul_const _) (hcont m).aestronglyMeasurable
      (ae_of_all _ fun t => (hnorm m t).le)
  have hsum : Summable fun m => ∫ t, ‖G m t‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact hs0.mul_left _
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hinteg : (fun t => K t * Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t))) =
      fun t => ∑' m, G m t := by
    funext t
    rw [hexp t, ← tsum_mul_left]
  have hpow : ∀ m : ℕ, 0 < m → (((m : ℝ) ^ (-σ) : ℝ) : ℂ) = (m : ℂ) ^ (-(σ : ℂ)) := by
    intro m _
    rw [Complex.ofReal_cpow (Nat.cast_nonneg m)]
    push_cast
    rfl
  have hterm : ∀ m, ∫ t, G m t = (2 * (Real.pi : ℂ)) *
      (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ) - 1)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [G, c, contourCoeff_zero]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hsplit : ∀ t, G m t = (c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ)) *
        (K t * (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) := by
      intro t
      have h1 : -(w t) = -(σ : ℂ) + -((a : ℂ) + (t : ℂ) * Complex.I) := by simp [w]; ring
      simp only [G]
      rw [h1, Complex.cpow_add _ _ hm0, hpow m hm]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hinv := logCutoff_sub_one_eq_integral hX ha hm
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    simp only [K]
    calc c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))
        = c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * ((2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ)) *
          ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            (m : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)))) := by
          rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel hpi, one_mul]
      _ = _ := by rw [← hinv]; ring
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, K t * Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t)) = _
  rw [hinteg, ← hswap]
  simp_rw [hterm]
  rw [tsum_mul_left]
  -- split the series
  have hfin : ∀ m ∉ halfIndex X, c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ) = 0 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [c, contourCoeff_zero]
    have hXm : X ≤ (m : ℝ) := by
      by_contra hlt
      push Not at hlt
      apply hm
      unfold halfIndex
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hm1, Nat.lt_ceil.mpr hlt⟩, hlt⟩
    rw [logCutoff_eq_zero_of_le hX hXm]
    simp
  have hσre : 0 < ((σ : ℝ) : ℂ).re := by simpa using hσ
  have hsig := (hasSum_contourCoeff_mul_cpow hRP f hS hH xi hxi hσre).1
  have hsig' : HasSum (fun m : ℕ => c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ))
      (Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (σ : ℂ))) := by
    convert hsig using 1
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c, contourCoeff_zero]
    · rw [hpow m hm]
  have hA : Summable (fun m : ℕ => c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ)) :=
    summable_of_ne_finset_zero hfin
  have hsplit : (fun m : ℕ => c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
      (((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ) - 1)) =
      fun m => c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ) - c m * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    funext m; ring
  rw [hsplit, hA.tsum_sub hsig'.summable, tsum_eq_sum hfin, hsig'.tsum_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-! ### Bounds for the local Euler-logarithm series -/

/-- `q_p = p^{-1/2}`. -/
noncomputable def halfRoot (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))

/-- `p^{-1/2} ≥ 0`. -/
lemma halfRoot_nonneg (p : ℕ) : 0 ≤ halfRoot p := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For a prime `p`, `p^{-1/2} < 1`. -/
lemma halfRoot_lt_one {p : ℕ} (hp : p.Prime) : halfRoot p < 1 := by
  have h2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg h2 (by norm_num)

/-- The majorant `B_p = ∑_h 2 q_p^{h+1}` of the local Euler-logarithm series. -/
noncomputable def seriesBound (p : ℕ) : ℝ := ∑' h : ℕ, 2 * halfRoot p ^ (h + 1)

/-- The majorant series `∑_h 2 q_p^{h+1}` converges for a prime `p`. -/
lemma summable_seriesMajorant {p : ℕ} (hp : p.Prime) :
    Summable (fun h : ℕ => 2 * halfRoot p ^ (h + 1)) := by
  have := summable_geometric_of_lt_one (halfRoot_nonneg p) (halfRoot_lt_one hp)
  exact (this.mul_left (2 * halfRoot p)).congr (fun h => by ring)

/-- `B_p ≥ 0`. -/
lemma seriesBound_nonneg (p : ℕ) : 0 ≤ seriesBound p :=
  tsum_nonneg (fun h => by have := halfRoot_nonneg p; positivity)

/-- Under Ramanujan–Petersson, the `h`-th term of the local Euler-logarithm series at a state
`‖z‖ ≤ 1` and `Re s ≥ 1/2` has norm at most `2 q_p^{h+1}`. -/
lemma norm_localEulerLogTerm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) (h : ℕ) :
    ‖(satakeAlpha f p ^ (h + 1) + satakeBeta f p ^ (h + 1)) * z ^ (h + 1) *
        (p : ℂ) ^ (-(((h : ℂ) + 1) * s)) / ((h : ℂ) + 1)‖ ≤ 2 * halfRoot p ^ (h + 1) := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hab : ‖satakeAlpha f p ^ (h + 1) + satakeBeta f p ^ (h + 1)‖ ≤ 2 := by
    calc _ ≤ ‖satakeAlpha f p‖ ^ (h + 1) + ‖satakeBeta f p‖ ^ (h + 1) := by
            rw [← norm_pow, ← norm_pow]; exact norm_add_le _ _
      _ ≤ 1 + 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hα
            · exact pow_le_one₀ (norm_nonneg _) hβ
      _ = 2 := by norm_num
  have hzp : ‖z ^ (h + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hcp : ‖(p : ℂ) ^ (-(((h : ℂ) + 1) * s))‖ ≤ halfRoot p ^ (h + 1) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, halfRoot, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le h1
    have : (-(((h : ℂ) + 1) * s)).re = -(((h : ℝ) + 1) * s.re) := by
      simp [Complex.mul_re]
    rw [this]
    push_cast
    nlinarith
  have hden : (1 : ℝ) ≤ ‖((h : ℂ) + 1)‖ := by
    have : ((h : ℂ) + 1) = (((h + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    push_cast; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  rw [norm_div, norm_mul, norm_mul]
  have hq := pow_nonneg (halfRoot_nonneg p) (h + 1)
  calc _ ≤ ‖satakeAlpha f p ^ (h + 1) + satakeBeta f p ^ (h + 1)‖ * ‖z ^ (h + 1)‖ *
          ‖(p : ℂ) ^ (-(((h : ℂ) + 1) * s))‖ := div_le_self (by positivity) hden
    _ ≤ 2 * 1 * halfRoot p ^ (h + 1) := by gcongr
    _ = _ := by ring

/-- The local Euler-logarithm series is bounded by `B_p` on `Re s ≥ 1/2`. -/
lemma norm_localEulerLogSeries_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖localEulerLogSeries f p z s‖ ≤ seriesBound p :=
  tsum_of_norm_bounded (summable_seriesMajorant hp).hasSum
    (fun h => norm_localEulerLogTerm_le hRP f hp hz hs h)

/-- The local Euler-logarithm series is continuous along a continuous path in `Re s ≥ 1/2`. -/
lemma continuous_localEulerLogSeries (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ 1) {g : ℝ → ℂ} (hg : Continuous g)
    (hgs : ∀ t, 1 / 2 ≤ (g t).re) :
    Continuous (fun t => localEulerLogSeries f p z (g t)) := by
  unfold localEulerLogSeries
  refine continuous_tsum (fun h => ?_) (summable_seriesMajorant hp)
    (fun h t => norm_localEulerLogTerm_le hRP f hp hz (hgs t) h)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  fun_prop (disch := exact Or.inl hp0)

/-- The values `-1, 0, 1` of a ternary digit have norm at most `1`. -/
lemma norm_fin_three_sub_one_le (k : Fin 3) : ‖((k : ℕ) : ℂ) - 1‖ ≤ 1 := by
  fin_cases k <;> norm_num

/-- The good-prime Euler logarithm is bounded by `∑_{p ∈ H} B_p` on `Re s ≥ 1/2`. -/
lemma norm_goodEulerLog_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {H : Finset ℕ}
    (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ} (hξ : ∀ p ∈ H, ‖ξ p‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖goodEulerLog f H ξ s‖ ≤ ∑ p ∈ H, seriesBound p := by
  unfold goodEulerLog
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
    norm_localEulerLogSeries_le hRP f (hH p hp) (hξ p hp) hs)

private lemma measurable_localEulerLogSeries_decode (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {H : Finset ℕ} (hH : ∀ p ∈ H, p.Prime) {g : ℝ → ℂ} (hg : Continuous g)
    (hgs : ∀ t, 1 / 2 ≤ (g t).re) (p : ℕ) (hp : p ∈ H) :
      Measurable (fun q : (ℕ → Fin 3) × ℝ =>
      localEulerLogSeries f p (decodePrimeState q.1 p) (g q.2)) := by
  let Ψ : ℝ × Fin 3 → ℂ := fun x => localEulerLogSeries f p (((x.2 : ℕ) : ℂ) - 1) (g x.1)
  have hΨ : Measurable Ψ := by
    refine measurable_from_prod_countable_left (fun k => ?_)
    exact (continuous_localEulerLogSeries hRP f (hH p hp)
        (norm_fin_three_sub_one_le k) hg hgs).measurable
  have hm : Measurable (fun q : (ℕ → Fin 3) × ℝ => (q.2, q.1 p)) :=
    measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_fst)
  have heq : (fun q : (ℕ → Fin 3) × ℝ =>
      localEulerLogSeries f p (decodePrimeState q.1 p) (g q.2)) =
      Ψ ∘ (fun q : (ℕ → Fin 3) × ℝ => (q.2, q.1 p)) := by
    funext q
    rfl
  rw [heq]
  exact hΨ.comp hm

/-- The good-prime Euler logarithm at the decoded state is jointly measurable in the state and
the path parameter. -/
lemma measurable_goodEulerLog_decode (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {H : Finset ℕ} (hH : ∀ p ∈ H, p.Prime) {g : ℝ → ℂ} (hg : Continuous g)
    (hgs : ∀ t, 1 / 2 ≤ (g t).re) :
    Measurable (fun q : (ℕ → Fin 3) × ℝ => goodEulerLog f H (decodePrimeState q.1) (g q.2)) := by
  have key : ∀ p ∈ H, Measurable (fun q : (ℕ → Fin 3) × ℝ =>
      localEulerLogSeries f p (decodePrimeState q.1 p) (g q.2)) := by
    intro p hp
    exact measurable_localEulerLogSeries_decode hRP f hH hg hgs p hp
  have := Finset.measurable_sum H key
  simpa only [goodEulerLog] using this

end AnalyticRankExpDecay

end
