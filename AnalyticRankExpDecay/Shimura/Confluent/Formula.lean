module

public import AnalyticRankExpDecay.Shimura.Confluent.Kernel

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

import AnalyticRankExpDecay.Analysis.Fourier.InversePowers

/-!
# The confluent integral as a convolution of two Gamma kernels

For `Re α, Re β > 1`, `y > 0` and real `ξ`,

`∫ (x + iy)^{-α} (x - iy)^{-β} e(-ξx) dx
   = e^{iπ(β-α)/2} 2π Γ(α)⁻¹ Γ(β)⁻¹ ∫ k_β(t) k_α(t + 2πξ) dt`,

with `k_γ(t) = 1_{t>0} t^{γ-1} e^{-yt}` (`gammaKernel`). Write `x + iy = i (y - ix)` and
`x - iy = -i (y + ix)`, express `(y + ix)^{-β}` as a Gamma integral, exchange the integrals, and
evaluate the inner `x`-integral by Fourier inversion of `(y + 2πiω)^{-α}`
(`AnalyticRankExpDecay.Analysis.Fourier.InversePowers`). For `a ≥ 0` the convolution is
`e^{-ya} kerIntegral _ _ a (2y)`.

## Main results

* `integral_cpow_mul_exp_I`: `∫ (y - ix)^{-α} e^{-ixτ} dx = 2π k_α(τ) / Γ(α)`.
* `cpow_neg_eq_integral`: `(y + ix)^{-β} = Γ(β)⁻¹ ∫ k_β(t) e^{-ixt} dt`.
* `seed_fourier_formula`: the convolution formula above.
* `integral_gammaKernel_mul_gammaKernel_add`:
  `∫ k_γ(t) k_δ(t + a) dt = e^{-ya} kerIntegral γ δ a (2y)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter

open scoped Topology FourierTransform

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Confluent

/-! ### Powers of `±i w` -/

theorem arg_lt_of_re_pos {w : ℂ} (hw : 0 < w.re) : |w.arg| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)

theorem cpow_I_mul {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    (I * w) ^ c = cexp (c * (Real.pi / 2 * I)) * w ^ c := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hIw : I * w ≠ 0 := mul_ne_zero I_ne_zero hw0
  have harg := abs_lt.mp (arg_lt_of_re_pos hw)
  have hlog : log (I * w) = log I + log w := by
    refine (log_mul_eq_add_log_iff I_ne_zero hw0).mpr ?_
    rw [arg_I]; constructor <;> linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero hIw, cpow_def_of_ne_zero hw0, hlog, log_I, ← Complex.exp_add]
  ring_nf

theorem cpow_neg_I_mul {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    (-I * w) ^ c = cexp (-(c * (Real.pi / 2 * I))) * w ^ c := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hIw : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0
  have harg := abs_lt.mp (arg_lt_of_re_pos hw)
  have hlog : log (-I * w) = log (-I) + log w := by
    refine (log_mul_eq_add_log_iff (neg_ne_zero.mpr I_ne_zero) hw0).mpr ?_
    rw [arg_neg_I]; constructor <;> linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero hIw, cpow_def_of_ne_zero hw0, hlog, log_neg_I, ← Complex.exp_add]
  ring_nf

/-! ### Norm bounds -/

theorem norm_cpow_neg_le {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖z ^ (-w)‖ ≤ ‖z‖ ^ (-w.re) * Real.exp (Real.pi * |w.im|) := by
  have h : ‖z ^ (-w)‖ = ‖z‖ ^ (-w.re) * Real.exp (z.arg * w.im) := by
    rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
    simp
  rw [h]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  calc z.arg * w.im ≤ |z.arg * w.im| := le_abs_self _
    _ = |z.arg| * |w.im| := abs_mul _ _
    _ ≤ Real.pi * |w.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)

/-- If `‖z‖² = x² + y²` with `y > 0`, then `‖z‖ ≥ min 1 y · (1 + x²)^{1/2}`. -/
theorem norm_ge_of_sq {z : ℂ} {x y : ℝ} (hy : 0 < y) (hz : ‖z‖ ^ 2 = x ^ 2 + y ^ 2) :
    min 1 y * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ ‖z‖ := by
  have hm : 0 < min 1 y := lt_min one_pos hy
  have hm1 : min 1 y ≤ 1 := min_le_left _ _
  have hmy : min 1 y ≤ y := min_le_right _ _
  have h0 : 0 ≤ min 1 y * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by positivity
  refine (sq_le_sq₀ h0 (norm_nonneg z)).mp ?_
  rw [hz, mul_pow, ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (by positivity)]
  norm_num
  have : min 1 y ^ 2 ≤ 1 := by nlinarith
  have : min 1 y ^ 2 ≤ y ^ 2 := by nlinarith
  nlinarith [sq_nonneg x]

theorem rpow_neg_le_of_ge {ρ m X σ : ℝ} (hm : 0 < m) (hX : 0 < X) (hρ : m * X ≤ ρ)
    (hσ : 0 ≤ σ) : ρ ^ (-σ) ≤ m ^ (-σ) * X ^ (-σ) := by
  rw [← Real.mul_rpow hm.le hX.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hρ (by linarith)

/-- `‖z^{-w}‖ ≤ e^{π |Im w|} (min 1 y)^{-Re w} (1 + x²)^{-Re w / 2}` for `‖z‖² = x² + y²`,
`Re w ≥ 0`. -/
theorem norm_cpow_neg_le_of_sq {z : ℂ} {x y : ℝ} (hy : 0 < y) (hz : ‖z‖ ^ 2 = x ^ 2 + y ^ 2)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖z ^ (-w)‖ ≤ Real.exp (Real.pi * |w.im|) * min 1 y ^ (-w.re) *
      (1 + ‖x‖ ^ 2) ^ (-w.re / 2) := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; nlinarith [sq_nonneg x]
  have hm : 0 < min 1 y := lt_min one_pos hy
  have h1 := norm_cpow_neg_le hz0 w
  have h2 := rpow_neg_le_of_ge hm (by positivity) (norm_ge_of_sq hy hz) hw
  have h3 : ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (-w.re) = (1 + ‖x‖ ^ 2) ^ (-w.re / 2) := by
    rw [← Real.rpow_mul (by positivity)]; ring_nf
  rw [h3] at h2
  calc ‖z ^ (-w)‖ ≤ ‖z‖ ^ (-w.re) * Real.exp (Real.pi * |w.im|) := h1
    _ ≤ (min 1 y ^ (-w.re) * (1 + ‖x‖ ^ 2) ^ (-w.re / 2)) * Real.exp (Real.pi * |w.im|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by ring

theorem sq_norm_add_mul_I (x y : ℝ) : ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp; ring

theorem sq_norm_sub_mul_I (x y : ℝ) : ‖(x : ℂ) - y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp; ring

theorem integrable_cpow_neg {α : ℂ} (hα : 1 < α.re) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => ((y : ℂ) - x * I) ^ (-α)) := by
  have hint : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-α.re / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hα)
  refine (hint.const_mul (Real.exp (Real.pi * |α.im|) * min 1 y ^ (-α.re))).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.cpow (by fun_prop) continuous_const (fun x => ?_)
    rw [mem_slitPlane_iff]; left; simp [hy]
  · exact Eventually.of_forall (fun x =>
      norm_cpow_neg_le_of_sq hy ((sq_norm_sub_mul_I y x).trans (add_comm _ _)) (by linarith))

/-! ### The two one-dimensional integrals -/

/-- The one-sided Gamma kernel `k_γ(t) = 1_{t > 0} t^{γ-1} e^{-yt}`. -/
def gammaKernel (y : ℝ) (γ : ℂ) (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (γ - 1) * cexp (-((y : ℂ) * t))) t

theorem continuous_gammaKernel {y : ℝ} {γ : ℂ} (hγ : 1 < γ.re) : Continuous (gammaKernel y γ) :=
  Fourier.continuous_indicator_Ioi_cpow_mul_exp_neg_mul hγ

theorem integrable_gammaKernel {y : ℝ} (hy : 0 < y) {γ : ℂ} (hγ : 0 < γ.re) : Integrable
    (gammaKernel y γ) :=
  (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hγ (by simpa using hy)).integrable_indicator
    measurableSet_Ioi

/-- Fourier inversion: `∫ (y - ix)^{-α} e^{-ixτ} dx = 2π k_α(τ) / Γ(α)`. -/
theorem integral_cpow_mul_exp_I {α : ℂ} (hα : 1 < α.re) {y : ℝ} (hy : 0 < y) (τ : ℝ) :
    ∫ x : ℝ, ((y : ℂ) - x * I) ^ (-α) * cexp (-(I * x * τ)) =
      2 * Real.pi * (gammaKernel y α τ / Gamma α) := by
  have h := Fourier.fourierInv_add_two_pi_I_mul_cpow_neg hα (a := (y : ℂ)) (by simpa using hy) τ
  rw [Real.fourierInv_eq] at h
  set g : ℝ → ℂ := fun v => Real.fourierChar (inner ℝ v τ) •
    ((y : ℂ) + 2 * Real.pi * I * v) ^ (-α) with hg
  have hsub : (fun x : ℝ => ((y : ℂ) - x * I) ^ (-α) * cexp (-(I * x * τ))) =
      fun x => g (-(2 * Real.pi)⁻¹ * x) := by
    funext x
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [hg, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply', conj_trivial,
      smul_eq_mul]
    rw [mul_comm]
    congr 1
    all_goals (congr 1; push_cast; field_simp)
    ring
  rw [hsub, Measure.integral_comp_mul_left g, h]
  have h2 : |(-(2 * Real.pi)⁻¹)⁻¹| = 2 * Real.pi := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  rw [h2, real_smul]
  push_cast
  congr 1
  by_cases ht : τ ∈ Ioi (0 : ℝ)
  · simp [gammaKernel, indicator_of_mem ht]
  · simp [gammaKernel, indicator_of_notMem ht]

/-- The Gamma integral: `(y + ix)^{-β} = Γ(β)⁻¹ ∫ k_β(t) e^{-ixt} dt`. -/
theorem cpow_neg_eq_integral {β : ℂ} (hβ : 0 < β.re) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((y : ℂ) + x * I) ^ (-β) = (Gamma β)⁻¹ * ∫ t : ℝ, gammaKernel y β t * cexp (-(I * x * t)) := by
  have hz : 0 < ((y : ℂ) + x * I).re := by simpa using hy
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hβ hz
  have hΓ : Gamma β ≠ 0 := Gamma_ne_zero_of_re_pos hβ
  have heq : ∫ t : ℝ, gammaKernel y β t * cexp (-(I * x * t)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * cexp (-(((y : ℂ) + x * I) * t)) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [gammaKernel, indicator_of_mem ht]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    · simp [gammaKernel, indicator_of_notMem ht]
  rw [heq, h]; field_simp

/-! ### The convolution formula -/

theorem seed_fourier_formula {α β : ℂ} (hα : 1 < α.re) (hβ : 1 < β.re) {y : ℝ} (hy : 0 < y)
    (ξ : ℝ) :
    ∫ x : ℝ, ((x : ℂ) + y * I) ^ (-α) * ((x : ℂ) - y * I) ^ (-β) *
        cexp (-(2 * Real.pi * I * ξ * x)) =
      cexp ((β - α) * (Real.pi / 2 * I)) * (2 * Real.pi) * ((Gamma α)⁻¹ * (Gamma β)⁻¹) *
        ∫ t : ℝ, gammaKernel y β t * gammaKernel y α (t + 2 * Real.pi * ξ) := by
  have hβ0 : 0 < β.re := by linarith
  set c : ℂ := cexp (-α * (Real.pi / 2 * I)) * cexp (-(-β * (Real.pi / 2 * I)))
  set f₁ : ℝ → ℂ := fun x => ((y : ℂ) - x * I) ^ (-α)
  set F : ℝ → ℝ → ℂ := fun x t => f₁ x * gammaKernel y β t * cexp (-(I * x * (t + 2 * Real.pi * ξ)))
  have hpt : ∀ x : ℝ, ((x : ℂ) + y * I) ^ (-α) * ((x : ℂ) - y * I) ^ (-β) *
      cexp (-(2 * Real.pi * I * ξ * x)) = c * (Gamma β)⁻¹ * ∫ t : ℝ, F x t := by
    intro x
    have e1 : (x : ℂ) + y * I = I * ((y : ℂ) - x * I) := by ring_nf; rw [I_sq]; ring
    have e2 : (x : ℂ) - y * I = -I * ((y : ℂ) + x * I) := by ring_nf; rw [I_sq]; ring
    have hw1 : 0 < ((y : ℂ) - x * I).re := by simpa using hy
    have hw2 : 0 < ((y : ℂ) + x * I).re := by simpa using hy
    rw [e1, e2, cpow_I_mul hw1, cpow_neg_I_mul hw2, cpow_neg_eq_integral hβ0 hy x]
    have : ∫ t : ℝ, F x t = f₁ x * ∫ t : ℝ, gammaKernel y β t * cexp (-(I * x * t)) *
        cexp (-(2 * Real.pi * I * ξ * x)) := by
      rw [← integral_const_mul]; congr 1; funext t
      simp only [F]
      rw [mul_assoc (f₁ x), mul_assoc (gammaKernel y β t), ← Complex.exp_add]
      ring_nf
    rw [this, integral_mul_const]
    simp only [c, f₁]
    ring_nf
  -- Fubini
  have hf₁ : Integrable f₁ := integrable_cpow_neg hα hy
  have hgk : Integrable (gammaKernel y β) := integrable_gammaKernel hy hβ0
  have hf₁c : Continuous f₁ := by
    refine Continuous.cpow (by fun_prop) continuous_const (fun x => ?_)
    rw [mem_slitPlane_iff]; left; simp [hy]
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hf₁.norm.mul_prod hgk.norm).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [F, Function.uncurry_def]
      exact ((hf₁c.comp continuous_fst).mul ((continuous_gammaKernel hβ).comp continuous_snd)).mul
        (by fun_prop)
    · refine Eventually.of_forall (fun z => ?_)
      simp only [F, Function.uncurry_def, norm_mul]
      have : ‖cexp (-(I * (z.1 : ℂ) * ((z.2 : ℂ) + 2 * Real.pi * ξ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
  have hswap := integral_integral_swap hFint
  have hinner : ∀ t : ℝ, ∫ x : ℝ, F x t =
      gammaKernel y β t * (2 * Real.pi * (gammaKernel y α (t + 2 * Real.pi * ξ) / Gamma α)) := by
    intro t
    have := integral_cpow_mul_exp_I hα hy (t + 2 * Real.pi * ξ)
    push_cast at this
    rw [← this, ← integral_const_mul]
    congr 1; funext x; simp only [F, f₁]; ring
  simp_rw [hpt]
  rw [integral_const_mul, hswap]
  simp_rw [hinner]
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext t
  simp only [c]
  rw [← Complex.exp_add]
  ring_nf

/-- The convolution of two kernels: for `a ≥ 0`,
`∫ k_γ(t) k_δ(t + a) dt = e^{-ya} kerIntegral γ δ a (2y)`. -/
theorem integral_gammaKernel_mul_gammaKernel_add {y : ℝ} (γ δ : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, gammaKernel y γ t * gammaKernel y δ (t + a) = cexp (-((y : ℂ) * a)) * kerIntegral γ δ a
        (2 * y) := by
  rw [kerIntegral, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  congr 1; funext t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have hta : t + a ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi] at ht ⊢; linarith
    simp only [gammaKernel, indicator_of_mem ht, indicator_of_mem hta, kerInt]
    push_cast
    have : cexp (-((y : ℂ) * t)) * cexp (-((y : ℂ) * (t + a))) =
        cexp (-((y : ℂ) * a)) * cexp (-(2 * (y : ℂ) * t)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    linear_combination ((t : ℂ) ^ (γ - 1) * ((t : ℂ) + a) ^ (δ - 1)) * this
  · simp [gammaKernel, indicator_of_notMem ht]


end AnalyticRankExpDecay.Shimura.Confluent

end

end
