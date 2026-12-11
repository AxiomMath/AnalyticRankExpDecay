module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.Count.BandNorm.Profiles
import AnalyticRankExpDecay.Count.BandNorm.TransferSetup
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The profile tail and the transfer profile

On the actual family the band contribution is transferred to the truncated numerator
`∑_{n ≤ 2Y} λ_f(n) ξ(n) n^{-1/2} (W^P_{w,j} - W^P_{u,j})(c, n) ψ(n / Y)`, with the numerator cutoff
`ψ`. This file bounds the tail cut off by the truncation, using the decay of the profile difference
in `n` (the band kernel vanishes below `w c_min / 2`), and identifies the class and model numerators
of the transfer profile `polynomialBandTransferProfile` with such truncated sums.

## Main results

* `norm_polynomialProfile_sub_le`:
  `|W^P_{w,j} - W^P_{u,j}|(c, n) ≪ (4/3)^κ e^{-n e^{w c_min / 2 - c} / 4}`.
* `norm_profileSeries_sub_truncation_le`: the profile series minus its truncation is
  `≪ (4/3)^κ e^{-L₂/8} (1 + 8Y/L₂)²`.
* `norm_inv_smul_coeff_le`: the coefficient bound for `G⁻¹ B_i` needed by the transfer.
* `contDiff_polynomialBandTransferProfile`, `polynomialBandTransferProfile_eq_zero`: smoothness
  and support of the transfer profile.
* `fullClassNumerator_polynomialBandTransferProfile`,
  `fullModelNumerator_polynomialBandTransferProfile`: the class and model numerators of the
  transfer profile as truncated sums.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

/-! ### Decay of the profile difference -/

private theorem polynomialProfile_sub_eq_integral (ρ D κ c cmin u w n : ℝ) (j : ℕ) (hκ : 0 < κ)
    (hc : 0 < c)
    (hcmin : 0 < cmin) (hu : 0 < u) (hw : 0 < w) (hn : 0 < n) :
    polynomialProfile ρ D κ c cmin w n j - polynomialProfile ρ D κ c cmin u n j =
      ∫ x : ℝ, bandKernel ρ D c cmin u w j (Real.log (Real.exp c * x / n)) *
        Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) *
          ((Real.log (Real.exp c * x / n) : ℝ) : ℂ)) ∂(gammaMeasure κ) := by
  simp only [polynomialProfile, ite_eq_left (show 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < w ∧ 0 < n from
      ⟨hκ, hc, hcmin, hw, hn⟩), ite_eq_left (show 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < u ∧ 0 < n from
      ⟨hκ, hc, hcmin, hu, hn⟩), gammaMeasure_restrict_Ioi]
  rw [← integral_sub (integrable_profileIntegrand ρ D κ c cmin w n j hκ hc hn)
    (integrable_profileIntegrand ρ D κ c cmin u n j hκ hc hn)]
  have hsub := fun x => profileIntegrand_sub_eq_bandKernel ρ D c cmin u w n x j hcmin hu hw
  simp only [hsub]

private theorem shortCutoff_mem_Icc (t : ℝ) : shortCutoff t ∈ Icc (0 : ℝ) 1 := by
  unfold shortCutoff detectorCutoff
  have h0 := Real.smoothTransition.nonneg (2 * |t| - 1)
  have h1 := Real.smoothTransition.le_one (2 * |t| - 1)
  constructor <;> linarith

private theorem norm_bandKernel_mul_exp_le (ρ D c cmin u w : ℝ) (j : ℕ) (X : ℝ) (hc : 0 < c)
    (hcmin : 0 < cmin) (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u)
    (huc : u * cmin ≤ c) :
    ‖bandKernel ρ D c cmin u w j X *
        Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) * (X : ℂ))‖ ≤
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ := by
  set Mk := ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖
  have hMk : 0 ≤ Mk := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : bandKernel ρ D c cmin u w j X = 0
  · rw [hk, zero_mul, norm_zero]; exact hMk
  have hmem := support_bandKernel_subset ρ D c cmin u w j hcmin hu huw hwu hk
  have hX0 : 0 ≤ X := by
    have : 0 ≤ w * cmin / 2 := by
      have : 0 < w := by linarith
      positivity
    linarith [hmem.1]
  have hXc : X / c ≤ 1 := by
    rw [div_le_one hc]; linarith [hmem.2]
  have hXc0 : 0 ≤ X / c := div_nonneg hX0 hc.le
  simp only [bandKernel, ite_eq_left hX0]
  rw [norm_mul, norm_mul, norm_mul]
  have hsc : ‖(((shortCutoff (X / (u * cmin)) - shortCutoff (X / (w * cmin)) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := shortCutoff_mem_Icc (X / (u * cmin))
    have h2 := shortCutoff_mem_Icc (X / (w * cmin))
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hP : ‖detectorPolynomial ρ D j (c : ℂ) ((X / c : ℝ) : ℂ)‖ ≤ Mk := by
    unfold detectorPolynomial
    rw [parameterDetectorPolynomial_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hXc0]
    calc ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ *
          (X / c) ^ (j + 2 * a)
        ≤ ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hXc0 hXc) (norm_nonneg _)
      _ = _ := mul_one _
  have hexp : ‖(((Real.exp (-((j : ℝ) * X / (2 * logScale D)))) : ℝ) : ℂ)‖ *
      ‖Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) * (X : ℂ))‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal, ← Real.exp_add]
    rw [show -((j : ℝ) * X / (2 * logScale D)) + (j : ℝ) / (2 * logScale D) * X = 0 by ring,
      Real.exp_zero]
  calc ‖(((shortCutoff (X / (u * cmin)) - shortCutoff (X / (w * cmin)) : ℝ) : ℂ))‖ *
        ‖detectorPolynomial ρ D j (c : ℂ) ((X / c : ℝ) : ℂ)‖ *
        ‖(((Real.exp (-((j : ℝ) * X / (2 * logScale D)))) : ℝ) : ℂ)‖ *
        ‖Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) * (X : ℂ))‖
      = ‖(((shortCutoff (X / (u * cmin)) - shortCutoff (X / (w * cmin)) : ℝ) : ℂ))‖ *
        ‖detectorPolynomial ρ D j (c : ℂ) ((X / c : ℝ) : ℂ)‖ := by
        rw [mul_assoc _ _ ‖Complex.exp _‖, hexp, mul_one]
    _ ≤ 1 * Mk := mul_le_mul hsc hP (norm_nonneg _) zero_le_one
    _ = Mk := one_mul _

private theorem integral_exp_div_four_gammaMeasure {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : ℝ => Real.exp (x / 4)) (gammaMeasure κ) ∧
      ∫ x, Real.exp (x / 4) ∂(gammaMeasure κ) = (4 / 3 : ℝ) ^ κ := by
  have hval : ∫ x, Real.exp (x / 4) ∂(gammaMeasure κ) = (4 / 3 : ℝ) ^ κ := by
    rw [gammaMeasure_integral hκ]
    have he : (∫ x in Ioi (0:ℝ), (x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ) * Real.exp (x / 4)) =
        (∫ x in Ioi (0:ℝ), x ^ (κ - 1) * Real.exp (-((3 / 4 : ℝ) * x))) / Real.Gamma κ := by
      rw [← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only
      rw [show -((3 / 4 : ℝ) * x) = -x + x / 4 by ring, Real.exp_add]
      ring
    rw [he, Real.integral_rpow_mul_exp_neg_mul_Ioi hκ (by norm_num : (0 : ℝ) < 3 / 4)]
    have hG := (Real.Gamma_pos_of_pos hκ).ne'
    field_simp
  refine ⟨?_, hval⟩
  apply Integrable.of_integral_ne_zero
  rw [hval]; positivity

private theorem norm_polynomialProfile_sub_le (ρ D κ c cmin u w n : ℝ) (j : ℕ) (hκ : 0 < κ)
    (hc : 0 < c)
    (hcmin : 0 < cmin) (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u)
    (huc : u * cmin ≤ c) (hn : 0 < n) :
    ‖polynomialProfile ρ D κ c cmin w n j - polynomialProfile ρ D κ c cmin u n j‖ ≤
      (∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
        (4 / 3 : ℝ) ^ κ * Real.exp (-(n * Real.exp (w * cmin / 2 - c)) / 4) := by
  set Mk := ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖
  have hMk : 0 ≤ Mk := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu0 : 0 < u := by linarith
  have hw0 : 0 < w := by linarith
  set z : ℝ := n * Real.exp (w * cmin / 2 - c) with hz
  rw [polynomialProfile_sub_eq_integral ρ D κ c cmin u w n j hκ hc hcmin hu0 hw0 hn]
  obtain ⟨hint, hval⟩ := integral_exp_div_four_gammaMeasure hκ
  have hg : Integrable (fun x : ℝ => Mk * Real.exp (-z / 4) * Real.exp (x / 4)) (gammaMeasure κ) :=
    hint.const_mul _
  refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
  · filter_upwards [gammaMeasure_ae_pos κ] with x hx
    set X := Real.log (Real.exp c * x / n) with hX
    by_cases hxz : x < z
    · have hXlt : X < w * cmin / 2 := by
        have hz0 : 0 < z := by positivity
        rw [hX, Real.log_div (by positivity) hn.ne', Real.log_mul (Real.exp_pos c).ne' hx.ne',
          Real.log_exp]
        have hlx : Real.log x < Real.log z := Real.log_lt_log hx hxz
        rw [hz, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hlx
        linarith
      have hk0 : bandKernel ρ D c cmin u w j X = 0 := by
        by_contra hne
        have := (support_bandKernel_subset ρ D c cmin u w j hcmin hu huw hwu hne).1
        linarith
      rw [hk0, zero_mul, norm_zero]
      positivity
    · have hb := norm_bandKernel_mul_exp_le ρ D c cmin u w j X hc hcmin hu huw hwu huc
      have h1 : 1 ≤ Real.exp (-z / 4) * Real.exp (x / 4) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        push Not at hxz
        linarith
      calc _ ≤ Mk := hb
        _ = Mk * 1 := (mul_one _).symm
        _ ≤ Mk * (Real.exp (-z / 4) * Real.exp (x / 4)) := mul_le_mul_of_nonneg_left h1 hMk
        _ = _ := by ring
  · rw [integral_const_mul, hval]
    rw [show -z / 4 = -(n * Real.exp (w * cmin / 2 - c)) / 4 by rw [hz]]
    ring

/-! ### The tail of the profile series -/

private theorem numeratorCutoff_mem_Icc (t : ℝ) : numeratorCutoff t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold numeratorCutoff
  constructor
  · linarith [Real.smoothTransition.le_one (t - 1)]
  · linarith [Real.smoothTransition.nonneg (t - 1)]

private theorem numeratorCutoff_eq_one {t : ℝ} (ht : t ≤ 1) : numeratorCutoff t = 1 := by
  unfold numeratorCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem one_div_one_sub_exp_neg_le {b : ℝ} (hb : 0 < b) :
    1 / (1 - Real.exp (-b)) ≤ 1 + 1 / b := by
  have h1 : Real.exp (-b) < 1 := by
    have := Real.exp_lt_exp.mpr (show -b < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h2 : 0 < 1 - Real.exp (-b) := by linarith
  -- 1 - e^{-b} ≥ b / (1 + b)
  have h3 : b / (1 + b) ≤ 1 - Real.exp (-b) := by
    have := Real.add_one_le_exp b
    have hexp : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
    rw [hexp, div_le_iff₀ (by linarith)]
    have hpos : 0 < Real.exp b := Real.exp_pos b
    rw [show (1 - (Real.exp b)⁻¹) * (1 + b) = (1 + b) - (1 + b) / Real.exp b by
      field_simp]
    have : (1 + b) / Real.exp b ≤ 1 := by
      rw [div_le_one hpos]; linarith
    linarith
  calc 1 / (1 - Real.exp (-b)) ≤ 1 / (b / (1 + b)) :=
        one_div_le_one_div_of_le (by positivity) h3
    _ = 1 + 1 / b := by field_simp; ring

/-- The profile series minus its truncation at `2Y` with the numerator cutoff `ψ(n / Y)` is
`≪ (4/3)^κ e^{-L₂/8} (1 + 8Y/L₂)²`, provided `L₂ ≤ Y e^{w c_min / 2 - c}`. -/
theorem norm_profileSeries_sub_truncation_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (ρ D κ c cmin u w : ℝ) (j : ℕ) (Y : ℕ) (L2 : ℝ) (hY : 1 ≤ Y) (hL2 : 0 < L2)
    (hκ : 0 < κ) (hc : 0 < c) (hcmin : 0 < cmin) (hu : 0 < u / 2) (huw : u / 2 ≤ w)
    (hwu : w < u) (huc : u * cmin ≤ c)
    (hYz : L2 ≤ Y * Real.exp (w * cmin / 2 - c)) (ξ : ℕ → ℂ) (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    ‖(∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * ξ (n + 1) *
          ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D κ c cmin w ((n + 1 : ℕ) : ℝ) j -
            polynomialProfile ρ D κ c cmin u ((n + 1 : ℕ) : ℝ) j)) -
        ∑ n ∈ Finset.Icc 1 (2 * Y), ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D κ c cmin w (n : ℝ) j -
            polynomialProfile ρ D κ c cmin u (n : ℝ) j) *
          ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ ≤
      (∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
        (4 / 3 : ℝ) ^ κ * Real.exp (-L2 / 8) * (1 + 8 * Y / L2) ^ 2 := by
  set Mk := ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
    ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ with hMkdef
  have hMk : 0 ≤ Mk := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set K : ℝ := Mk * (4 / 3 : ℝ) ^ κ with hKdef
  have hK : 0 ≤ K := by positivity
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  set b : ℝ := L2 / (4 * Y) with hbdef
  have hb : 0 < b := by positivity
  -- the terms
  set a : ℕ → ℂ := fun m => ((normalizedHeckeCoeff f m : ℝ) : ℂ) * ξ m *
      (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (polynomialProfile ρ D κ c cmin w (m : ℝ) j -
        polynomialProfile ρ D κ c cmin u (m : ℝ) j) with hadef
  have hz : ∀ m : ℕ, (m : ℝ) * b ≤ (m * Real.exp (w * cmin / 2 - c)) / 4 := by
    intro m
    have h1 : L2 / Y ≤ Real.exp (w * cmin / 2 - c) := by
      rw [div_le_iff₀ hYpos]; linarith
    rw [hbdef]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * (L2 / (4 * Y)) = (m * (L2 / Y)) / 4 := by field_simp
      _ ≤ (m * Real.exp (w * cmin / 2 - c)) / 4 := by gcongr
  have ha : ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ K * ((m : ℝ) * Real.exp (-(m * b))) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [hadef]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hm0.le _)]
    have hl := abs_normalizedHeckeCoeff_le hRP f m
    have hx := hξ m
    have hP := norm_polynomialProfile_sub_le ρ D κ c cmin u w (m : ℝ) j hκ hc hcmin hu huw hwu
         huc hm0
    have hexp : Real.exp (-((m : ℝ) * Real.exp (w * cmin / 2 - c)) / 4) ≤
        Real.exp (-((m : ℝ) * b)) := by
      apply Real.exp_le_exp.mpr
      have := hz m
      have : -((m : ℝ) * Real.exp (w * cmin / 2 - c)) / 4 =
        -((m * Real.exp (w * cmin / 2 - c)) / 4) := by ring
      linarith
    have hP' : ‖polynomialProfile ρ D κ c cmin w (m : ℝ) j -
        polynomialProfile ρ D κ c cmin u (m : ℝ) j‖ ≤ K * Real.exp (-((m : ℝ) * b)) := by
      refine hP.trans ?_
      rw [hKdef]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hr : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
    have hr0 : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hm0.le _
    calc |normalizedHeckeCoeff f m| * ‖ξ m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖polynomialProfile ρ D κ c cmin w (m : ℝ) j -
            polynomialProfile ρ D κ c cmin u (m : ℝ) j‖
        ≤ (m : ℝ) * 1 * 1 * (K * Real.exp (-((m : ℝ) * b))) := by
          gcongr
      _ = K * ((m : ℝ) * Real.exp (-(m * b))) := by ring
  -- the geometric ratio
  set r : ℝ := Real.exp (-(b / 2)) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show -(b / 2) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hgeom : HasSum (fun m : ℕ => (m : ℝ) * r ^ m) (r / (1 - r) ^ 2) := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    exact this
  -- the dominated sequence
  set g : ℕ → ℂ := fun n => a (n + 1) -
      (if n + 1 ≤ 2 * Y then a (n + 1) * ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ)
        else 0) with hgdef
  set B : ℕ → ℝ := fun n => K * Real.exp (-L2 / 8) * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) with hBdef
  have hexpsplit : ∀ m : ℕ, Y < m →
      Real.exp (-(m * b)) ≤ Real.exp (-L2 / 8) * r ^ m := by
    intro m hm
    have hmY : (Y : ℝ) < m := by exact_mod_cast hm
    rw [hrdef, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : L2 / 8 ≤ (m : ℝ) * b / 2 := by
      rw [hbdef]
      have : L2 / 8 = (Y : ℝ) * (L2 / (4 * Y)) / 2 := by field_simp; ring
      rw [this]
      gcongr
    have : (m : ℝ) * -(b / 2) = -((m : ℝ) * b / 2) := by ring
    rw [this]
    linarith
  have hgB : ∀ n, ‖g n‖ ≤ B n := by
    intro n
    have hm1 : 1 ≤ n + 1 := by omega
    have han := ha (n + 1) hm1
    have hBn : 0 ≤ B n := by simp only [hBdef]; positivity
    by_cases hY' : n + 1 ≤ Y
    · -- the cutoff is one
      have hψ : numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) = 1 := by
        apply numeratorCutoff_eq_one
        rw [div_le_one hYpos]; exact_mod_cast hY'
      have h2 : n + 1 ≤ 2 * Y := by omega
      simp only [hgdef, ite_eq_left h2, hψ, Complex.ofReal_one, mul_one, sub_self, norm_zero]
      exact hBn
    · have hYm : Y < n + 1 := by omega
      have hsplit := hexpsplit (n + 1) hYm
      have hfac : ‖g n‖ ≤ ‖a (n + 1)‖ := by
        simp only [hgdef]
        split_ifs with h2
        · rw [← mul_one_sub, norm_mul]
          have hψm := numeratorCutoff_mem_Icc (((n + 1 : ℕ) : ℝ) / (Y : ℝ))
          have : ‖(1 : ℂ) - ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_le]
            constructor <;> linarith [hψm.1, hψm.2]
          calc ‖a (n + 1)‖ * ‖(1 : ℂ) - _‖ ≤ ‖a (n + 1)‖ * 1 :=
                mul_le_mul_of_nonneg_left this (norm_nonneg _)
            _ = ‖a (n + 1)‖ := mul_one _
        · rw [sub_zero]
      refine hfac.trans (han.trans ?_)
      simp only [hBdef]
      have hm0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc K * (((n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * b)))
          ≤ K * (((n + 1 : ℕ) : ℝ) * (Real.exp (-L2 / 8) * r ^ (n + 1))) := by
            gcongr
        _ = K * Real.exp (-L2 / 8) * (((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by ring
  have hBsum : HasSum B (K * Real.exp (-L2 / 8) * (r / (1 - r) ^ 2)) := by
    have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).mpr hgeom
      simpa using this
    exact h1.mul_left (K * Real.exp (-L2 / 8))
  have hgs : Summable g := Summable.of_norm_bounded hBsum.summable hgB
  -- summability of the full series
  have has : Summable (fun n : ℕ => a (n + 1)) := by
    have hfin : Summable (fun n : ℕ => if n + 1 ≤ 2 * Y then
        a (n + 1) * ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range (2 * Y))
      intro n hn
      rw [Finset.mem_range] at hn
      rw [ite_eq_right (by omega)]
    have := hgs.add hfin
    convert this using 1
    funext n
    simp only [hgdef]; ring
  -- rewrite the finite sum as a tsum
  have hfinsum : (∑ n ∈ Finset.Icc 1 (2 * Y), a n *
        ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)) =
      ∑' n : ℕ, (if n + 1 ≤ 2 * Y then
        a (n + 1) * ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) else 0) := by
    rw [tsum_eq_sum (s := Finset.range (2 * Y))]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range (2 * Y)).filter (fun n => n + 1 ≤ 2 * Y) =
          Finset.range (2 * Y) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      have := Finset.sum_bij (s := Finset.range (2 * Y)) (t := Finset.Icc 1 (2 * Y))
        (f := fun n => a (n + 1) * ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
        (g := fun n => a n * ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ))
        (fun n _ => n + 1)
        (by intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega)
        (by intro n _ m _ h; omega)
        (by
          intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, by simp only [Finset.mem_range]; omega, by omega⟩)
        (by intro n _; rfl)
      exact this.symm
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [ite_eq_right (by omega)]
  have hgoal_eq : (∑' n : ℕ, a (n + 1)) -
      ∑ n ∈ Finset.Icc 1 (2 * Y), a n * ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) =
      ∑' n, g n := by
    have hfinS : Summable (fun n : ℕ => if n + 1 ≤ 2 * Y then
        a (n + 1) * ((numeratorCutoff (((n + 1 : ℕ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range (2 * Y))
      intro n hn
      rw [Finset.mem_range] at hn
      rw [ite_eq_right (by omega)]
    rw [hfinsum, ← has.tsum_sub hfinS]
  have hbound : ‖∑' n, g n‖ ≤ K * Real.exp (-L2 / 8) * (r / (1 - r) ^ 2) :=
    tsum_of_norm_bounded hBsum hgB
  -- final comparison
  have hr2 : r / (1 - r) ^ 2 ≤ (1 + 8 * Y / L2) ^ 2 := by
    have h1 : 1 / (1 - r) ≤ 1 + 8 * Y / L2 := by
      have := one_div_one_sub_exp_neg_le (b := b / 2) (by positivity)
      rw [← hrdef] at this
      refine this.trans (le_of_eq ?_)
      rw [hbdef]; field_simp; ring
    have h2 : 0 < 1 - r := by linarith
    calc r / (1 - r) ^ 2 ≤ 1 / (1 - r) ^ 2 := by
          gcongr
      _ = (1 / (1 - r)) ^ 2 := by rw [one_div_pow]
      _ ≤ (1 + 8 * Y / L2) ^ 2 := by
          gcongr
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
  have hgoal_eq' : (∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * ξ (n + 1) *
          ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D κ c cmin w ((n + 1 : ℕ) : ℝ) j -
            polynomialProfile ρ D κ c cmin u ((n + 1 : ℕ) : ℝ) j)) -
        ∑ n ∈ Finset.Icc 1 (2 * Y), ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D κ c cmin w (n : ℝ) j -
            polynomialProfile ρ D κ c cmin u (n : ℝ) j) *
          ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ) = ∑' n, g n := hgoal_eq
  rw [hgoal_eq']
  refine hfinal.trans (le_of_eq ?_)
  rw [hKdef]

/-! ### The transfer profile -/

/-- If `|a(n)| ≤ C₀ L d₄(n) n^{-σ}` with `σ ≥ 1/2` and `G ≥ C_G⁻¹`, then
`|G⁻¹ a(n)| ≤ C_G C₀ L log (2 + L) d₆(n) n^{-1/2}`. -/
theorem norm_inv_smul_coeff_le (C₀ L σ G CG : ℝ) (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L) (hσ : 1 / 2 ≤ σ)
    (hG : 0 < G) (hCG : 0 < CG) (hGlo : CG⁻¹ ≤ G) (a : ℕ →₀ ℂ)
    (h : ∀ n, ‖a n‖ ≤ C₀ * L * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) :
    ∀ n, ‖((G : ℂ)⁻¹ • a) n‖ ≤ (CG * C₀) * L * Real.log (2 + L) *
      (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro n
  have hGinv : G⁻¹ ≤ CG := by rw [inv_le_comm₀ hG hCG]; exact hGlo
  have hlog : 1 ≤ Real.log (2 + L) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hG]
  have hd : (divisorFunction 4 n : ℝ) ≤ divisorFunction 6 n := by
    exact_mod_cast divisorFunction_four_le_six n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := h 0
    simp only [Nat.cast_zero] at h0
    rw [Real.zero_rpow (by linarith), mul_zero] at h0
    have : a 0 = 0 := norm_le_zero_iff.mp h0
    simp [this]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hn0 : 0 ≤ (n : ℝ) ^ (-σ) := by positivity
    have hd0 : (0 : ℝ) ≤ divisorFunction 4 n := by positivity
    calc G⁻¹ * ‖a n‖ ≤ CG * (C₀ * L * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)) :=
          mul_le_mul hGinv (h n) (norm_nonneg _) hCG.le
      _ ≤ CG * (C₀ * L * Real.log (2 + L) * (divisorFunction 6 n : ℝ) *
            (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hCG.le
          have hL0 : 0 ≤ L := by linarith
          calc C₀ * L * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ)
              = (C₀ * L) * 1 * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ) := by ring
            _ ≤ (C₀ * L) * Real.log (2 + L) * (divisorFunction 6 n : ℝ) *
                (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              gcongr
      _ = _ := by ring

private theorem logConductor_natCast_div (f : HolomorphicNewform) (D : ℝ) (r : ℕ) (s : ℤ)
    (hD : 0 < D)
    (hs : s = 1 ∨ s = -1) :
    logConductor f D ((r : ℝ) / D) = nativeTwistLog f (s * r) := by
  unfold logConductor nativeTwistLog nativeTwistScale conductorScale
  have habs : |((s * r : ℤ) : ℝ)| = (r : ℝ) := by
    rcases hs with rfl | rfl <;> simp
  rw [habs]
  congr 1
  field_simp

open scoped ContDiff in
/-- The transfer profile is smooth in both variables. -/
theorem contDiff_polynomialBandTransferProfile (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₁f : a₁ < af)
    (hu : 0 < u) (hw : 0 < w) (hcmin : 0 < lowerLogScale f D a₀)
    (hpos : ∀ y : ℝ, ae / 2 < y → 0 < logConductor f D y) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry
        (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j)) := by
  have hκ : 0 < halfWeight f := by have := one_le_halfWeight f; linarith
  set U : Set (ℝ × ℝ) := {p | ae / 2 < p.1 ∧ 0 < p.2} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hsub : Set.Icc ae af ×ˢ Set.Ioi (0 : ℝ) ⊆ U := by
    rintro ⟨y, n⟩ ⟨hy, hn⟩
    exact ⟨by linarith [hy.1], hn⟩
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (logConductor f D p.1, p.2)) U := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    refine ContDiffAt.prodMk ?_ contDiffAt_snd
    have hcs : conductorScale f D p.1 ≠ 0 := by
      intro h0
      have := hpos p.1 hp.1
      unfold logConductor at this
      rw [h0, Real.log_zero] at this
      exact lt_irrefl 0 this
    unfold logConductor conductorScale
    unfold conductorScale at hcs
    exact ((contDiffAt_const.mul contDiffAt_const).mul contDiffAt_fst |>.div_const _).log hcs
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (logConductor f D p.1, p.2)) U
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
    intro p hp
    exact ⟨hpos p.1 hp.1, hp.2⟩
  have hWw := (contDiffOn_polynomialProfile ρ D (halfWeight f) (lowerLogScale f D a₀) w hκ
    hcmin hw j).comp hg hmaps
  have hWu := (contDiffOn_polynomialProfile ρ D (halfWeight f) (lowerLogScale f D a₀) u hκ
    hcmin hu j).comp hg hmaps
  have hW := hWw.sub hWu
  have := transferLift_contDiff (Y := (numeratorLength f D a₀ ae af w : ℝ)) hea₀ ha₁f
    (fun y n => polynomialProfile ρ D (halfWeight f) (logConductor f D y)
        (lowerLogScale f D a₀) w n j -
      polynomialProfile ρ D (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) u n j)
    hUo hsub hW
  exact this

/-- The transfer profile vanishes outside `[aₑ, a_f] × [1/2, 2Y]`. -/
theorem polynomialBandTransferProfile_eq_zero (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ)
    (hY : 0 < (numeratorLength f D a₀ ae af w : ℝ)) :
    ∀ t x : ℝ, ¬ (t ∈ Set.Icc ae af ∧
        x ∈ Set.Icc (1 / 2 : ℝ) (2 * (numeratorLength f D a₀ ae af w : ℝ))) →
      polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j t x = 0 := by
  intro t x h
  exact transferLift_eq_zero_of_not_mem hY _
      (fun hm => h ⟨(Set.mem_prod.mp hm).1, (Set.mem_prod.mp hm).2⟩)

/-- The class numerator of the transfer profile at `Δ = s r` with `r / D ∈ [a₀, a₁]` is the
truncated band sum at the character `χ_Δ`. -/
theorem fullClassNumerator_polynomialBandTransferProfile (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ)
    (hD : 0 < D) (hea₀ : ae < a₀) (ha₁f : a₁ < af) (s : ℤ) (hs : s = 1 ∨ s = -1) (r : ℕ)
    (hr : (r : ℝ) / D ∈ Set.Icc a₀ a₁) :
    fullClassNumerator f D (numeratorLength f D a₀ ae af w : ℝ)
        (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j) s (r : ℤ) =
      ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter (s * r) (n : ℤ) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D (halfWeight f) (nativeTwistLog f (s * r))
              (lowerLogScale f D a₀) w (n : ℝ) j -
            polynomialProfile ρ D (halfWeight f) (nativeTwistLog f (s * r))
              (lowerLogScale f D a₀) u (n : ℝ) j) *
          ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ) := by
  unfold fullClassNumerator
  rw [natFloor_two_mul_natCast]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hrr : ((r : ℤ) : ℝ) / D = (r : ℝ) / D := by push_cast; rfl
  unfold polynomialBandTransferProfile
  rw [hrr, transferLift_integer_coefficients hea₀ ha₁f _ hr hn0,
    logConductor_natCast_div f D r s hD hs]
  ring

/-- The model numerator of the transfer profile at `t ∈ [a₀, a₁]` is the truncated band sum at
the multiplicative state `ξ`. -/
theorem fullModelNumerator_polynomialBandTransferProfile (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ) (hea₀ : ae < a₀) (ha₁f : a₁ < af) (t : ℝ)
        (ht : t ∈ Set.Icc a₀ a₁)
    (ξ : ℕ → ℂ) :
    fullModelNumerator f (numeratorLength f D a₀ ae af w : ℝ) t
        (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j) ξ =
      ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (polynomialProfile ρ D (halfWeight f) (logConductor f D t)
              (lowerLogScale f D a₀) w (n : ℝ) j -
            polynomialProfile ρ D (halfWeight f) (logConductor f D t)
              (lowerLogScale f D a₀) u (n : ℝ) j) *
          ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ) := by
  unfold fullModelNumerator
  rw [natFloor_two_mul_natCast]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  unfold polynomialBandTransferProfile
  rw [transferLift_integer_coefficients hea₀ ha₁f _ ht hn0]
  ring

end AnalyticRankExpDecay

end
