module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Complex.TaylorSeries

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TaylorCoefficients
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Summed coefficient derivatives and the exponential Taylor remainder

Summing the Cauchy estimates of `TaylorCoefficients` over the binomial combinations defining the
monomial coefficients `b_a(j, d)` bounds `∑_a |∂_d^b b_a(j, d)|`. Comparing the generating
function with its Taylor polynomial of degree `H_ρ(j)` on the disk of radius `ℛ_ρ` bounds the
exponential Taylor remainder, using the geometric decay `(1/4)^{H_ρ(j)+1} ≤ e^{-ρ j log 4}`.

## Main results

* `sum_norm_iteratedDeriv_detectorMonomialCoeff_le`: `∑_a |∂_d^b b_a(j,d)| ≪_{M,b,ρ} e^{a_ρ j}`.
* `norm_derivativeGenerator_sub_detectorTaylorPolynomial_le`: the Taylor remainder bound.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.2 (coefficient growth and
  averaging derivatives) and §11.3 (uniform approximation on the central interval).
-/

@[expose] public section

namespace AnalyticRankExpDecay

private lemma differentiableOn_derivativeGenerator (j : ℕ) (d : ℂ) :
    DifferentiableOn ℂ (derivativeGenerator j d) (Metric.ball 0 1) := by
  intro u hu
  have hu' : ‖u‖ < 1 := by simpa using hu
  have hre : 0 < (1 + u).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le u.re, Complex.abs_re_le_norm u]
  exact (hasDerivAt_derivativeGenerator j d hre).differentiableAt.differentiableWithinAt

private lemma coefficientRadius_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < coefficientRadius ρ :=
  Real.sqrt_pos.mpr hρ

private lemma coefficientRadius_le_one {ρ : ℝ} (hρϱ : ρ ≤ orderFraction) :
    coefficientRadius ρ ≤ 1 := by
  have h1 : orderFraction ≤ 1 := by
    unfold orderFraction
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  unfold coefficientRadius
  rw [Real.sqrt_le_one]
  linarith

/-- `(1/4)^(H_ρ(j)+1) ≤ e^{-ρ j log 4}`. -/
private lemma quarter_pow_degreeCutoff_succ_le (ρ : ℝ) (j : ℕ) :
    (1 / 4 : ℝ) ^ (degreeCutoff ρ j + 1) ≤ Real.exp (-(ρ * j * Real.log 4)) := by
  have hlt : ρ * (j : ℝ) < (degreeCutoff ρ j + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hq : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [hq, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  nlinarith

/-- The binomial double-sum swap `∑_{a ≤ H} ∑_{h=a}^{H} C(h,a) y_h = ∑_{h ≤ H} 2^h y_h`. -/
private lemma sum_range_sum_Icc_choose_mul (H : ℕ) (y : ℕ → ℝ) :
    ∑ a ∈ Finset.range (H + 1), ∑ h ∈ Finset.Icc a H, (h.choose a : ℝ) * y h =
      ∑ h ∈ Finset.range (H + 1), (2 : ℝ) ^ h * y h := by
  have hswap : ∑ a ∈ Finset.range (H + 1), ∑ h ∈ Finset.Icc a H, (h.choose a : ℝ) * y h =
      ∑ h ∈ Finset.range (H + 1), ∑ a ∈ Finset.range (h + 1), (h.choose a : ℝ) * y h :=
    Finset.sum_comm' (fun a h => by simp only [Finset.mem_range, Finset.mem_Icc]; omega)
  rw [hswap]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_mul]
  congr 1
  have := Nat.sum_range_choose h
  exact_mod_cast this

/-- For every fixed `M > 0`, `b ∈ ℕ` and `0 < ρ ≤ ϱ`, there is a constant `C = C_{M,b,ρ}` such
that for all `j ∈ ℕ` and all complex `d` with `|d| ≤ M`,
`∑_{a=0}^{H_ρ(j)} |∂_d^b b_a(j,d)| ≤ C e^{a_ρ j}`. -/
theorem sum_norm_iteratedDeriv_detectorMonomialCoeff_le {M : ℝ} (b : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (d : ℂ), ‖d‖ ≤ M →
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
          ‖iteratedDeriv b (detectorMonomialCoeff ρ j a) d‖ ≤
        C * Real.exp (coefficientCost ρ * j) := by
  set R := coefficientRadius ρ with hRdef
  have hR : 0 < R := coefficientRadius_pos hρ
  have hR1 : R ≤ 1 := coefficientRadius_le_one hρϱ
  set x : ℝ := 2 / R with hxdef
  have hx2 : 2 ≤ x := by
    rw [hxdef, le_div_iff₀ hR]; linarith
  have hx0 : 0 < x := by linarith
  refine ⟨2 * R ^ b * Real.exp (M * R), by positivity, ?_⟩
  intro j d hd
  set H := degreeCutoff ρ j with hHdef
  set A := Real.exp (ρ * (j : ℝ) / 2 + M * R) with hAdef
  set Y : ℕ → ℝ := fun h => R ^ b * (R ^ h)⁻¹ * A with hYdef
  have hX : ∀ h : ℕ, ‖iteratedDeriv b (fun d' : ℂ => detectorTaylorCoeff j h d') d‖ ≤ Y h := by
    intro h
    have := norm_iteratedDeriv_detectorTaylorCoeff_le j b h hρ hρϱ hd
    rw [zpow_sub₀ hR.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv] at this
    exact this
  have hstep : ∀ a : ℕ, ‖iteratedDeriv b (detectorMonomialCoeff ρ j a) d‖ ≤
      ∑ h ∈ Finset.Icc a H, (h.choose a : ℝ) * Y h := by
    intro a
    have hfun : detectorMonomialCoeff ρ j a = ∑ h ∈ Finset.Icc a H,
        fun d' : ℂ => ((-1 : ℂ) ^ (h - a) * (h.choose a : ℂ)) * detectorTaylorCoeff j h d' := by
      funext d'
      simp only [detectorMonomialCoeff, Finset.sum_apply, ← hHdef]
    rw [hfun, iteratedDeriv_sum (fun h _ =>
      ((contDiff_const.mul (contDiff_detectorTaylorCoeff j h)).of_le le_top).contDiffAt)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    rw [iteratedDeriv_const_mul_field, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hX h) (Nat.cast_nonneg _)
  calc ∑ a ∈ Finset.range (H + 1), ‖iteratedDeriv b (detectorMonomialCoeff ρ j a) d‖
      ≤ ∑ a ∈ Finset.range (H + 1), ∑ h ∈ Finset.Icc a H, (h.choose a : ℝ) * Y h :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = ∑ h ∈ Finset.range (H + 1), (2 : ℝ) ^ h * Y h := sum_range_sum_Icc_choose_mul H Y
    _ = R ^ b * A * ∑ h ∈ Finset.range (H + 1), x ^ h := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        simp only [hYdef, hxdef, div_pow]
        field_simp
    _ ≤ R ^ b * A * (2 * x ^ H) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_two_mul_pow hx2 H) (by positivity)
    _ ≤ R ^ b * A * (2 * Real.exp (ρ * j * Real.log x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← Real.exp_log (pow_pos hx0 H), Real.log_pow]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
        exact Nat.floor_le (by positivity)
    _ = 2 * R ^ b * Real.exp (M * R) * Real.exp (coefficientCost ρ * j) := by
        rw [hAdef, coefficientCost, hxdef, hRdef, coefficientRadius]
        have : Real.exp (ρ * j / 2 + M * Real.sqrt ρ) *
            Real.exp (ρ * j * Real.log (2 / Real.sqrt ρ))
            = Real.exp (M * Real.sqrt ρ) *
                Real.exp (ρ * (1 / 2 + Real.log (2 / Real.sqrt ρ)) * j) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.sqrt ρ ^ b * Real.exp (ρ * j / 2 + M * Real.sqrt ρ) *
              (2 * Real.exp (ρ * j * Real.log (2 / Real.sqrt ρ)))
            = 2 * Real.sqrt ρ ^ b * (Real.exp (ρ * j / 2 + M * Real.sqrt ρ) *
                Real.exp (ρ * j * Real.log (2 / Real.sqrt ρ))) := by ring
          _ = _ := by rw [this]; ring

/-- For every fixed `M > 0` and `0 < ρ ≤ ϱ`, there is a constant `C = C_{M,ρ}` such that for all
`j ∈ ℕ`, all complex `d` with `|d| ≤ M` and all complex `u` with `|u| ≤ ℛ_ρ / 4`,
`|E_{j,d}(u) - Q_{ρ,j,d}(u)| ≤ C e^{-(log 4 - 1/2) ρ j}`. -/
theorem norm_derivativeGenerator_sub_detectorTaylorPolynomial_le {M : ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (d u : ℂ), ‖d‖ ≤ M → ‖u‖ ≤ coefficientRadius ρ / 4 →
      ‖derivativeGenerator j d u - detectorTaylorPolynomial ρ j d u‖ ≤
        C * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) := by
  set R := coefficientRadius ρ with hRdef
  have hR : 0 < R := coefficientRadius_pos hρ
  have hR1 : R ≤ 1 := coefficientRadius_le_one hρϱ
  refine ⟨(4 / 3) * Real.exp (M * R), by positivity, ?_⟩
  intro j d u hd hu
  set H := degreeCutoff ρ j with hHdef
  set A := Real.exp (ρ * (j : ℝ) / 2 + M * R) with hAdef
  have hcoef : ∀ h : ℕ, ‖detectorTaylorCoeff j h d‖ ≤ (R ^ h)⁻¹ * A := by
    intro h
    have := norm_iteratedDeriv_detectorTaylorCoeff_le j 0 h hρ hρϱ hd
    simpa [iteratedDeriv_zero, zpow_neg, zpow_natCast] using this
  have hu1 : ‖u‖ < 1 := by linarith
  have hsum := Complex.hasSum_taylorSeries_on_ball (differentiableOn_derivativeGenerator j d)
    (z := u) (by simpa using hu1)
  set t : ℕ → ℂ := fun n => detectorTaylorCoeff j n d * u ^ n with htdef
  have ht : HasSum t (derivativeGenerator j d u) := by
    convert hsum using 1
    funext n
    simp only [htdef, detectorTaylorCoeff, sub_zero, smul_eq_mul]
    field_simp
  have htail : HasSum (fun n => t (n + (H + 1)))
      (derivativeGenerator j d u - detectorTaylorPolynomial ρ j d u) := by
    have := (hasSum_nat_add_iff' (H + 1)).mpr ht
    simpa [detectorTaylorPolynomial, htdef, ← hHdef] using this
  have hbound : ∀ n : ℕ, ‖t n‖ ≤ A * (1 / 4 : ℝ) ^ n := by
    intro n
    simp only [htdef, norm_mul, norm_pow]
    have h1 := hcoef n
    have h2 : ‖u‖ ^ n ≤ (R / 4) ^ n := pow_le_pow_left₀ (norm_nonneg _) hu n
    have hRn : 0 < R ^ n := pow_pos hR n
    calc ‖detectorTaylorCoeff j n d‖ * ‖u‖ ^ n ≤ ((R ^ n)⁻¹ * A) * (R / 4) ^ n :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = A * (1 / 4 : ℝ) ^ n := by
          rw [div_pow, one_div_pow]
          field_simp
  have hgeom : HasSum (fun n : ℕ => A * (1 / 4 : ℝ) ^ (H + 1) * (1 / 4 : ℝ) ^ n)
      (A * (1 / 4 : ℝ) ^ (H + 1) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := htail.norm_le_of_bounded hgeom (fun n => by
    calc ‖t (n + (H + 1))‖ ≤ A * (1 / 4 : ℝ) ^ (n + (H + 1)) := hbound _
      _ = A * (1 / 4 : ℝ) ^ (H + 1) * (1 / 4 : ℝ) ^ n := by rw [pow_add]; ring)
  refine hle.trans ?_
  have hq := quarter_pow_degreeCutoff_succ_le ρ j
  rw [← hHdef] at hq
  have hA : A * (1 / 4 : ℝ) ^ (H + 1) ≤
      Real.exp (M * R) * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) := by
    calc A * (1 / 4 : ℝ) ^ (H + 1) ≤ A * Real.exp (-(ρ * j * Real.log 4)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = Real.exp (M * R) * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) := by
          rw [hAdef, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  rw [this]
  nlinarith [Real.exp_pos (-(Real.log 4 - 1 / 2) * ρ * j)]

end AnalyticRankExpDecay

end
