module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

/-!
# Complex-analytic glue: quotients of entire functions

Two lemmas for passing from the identities `A = B F` and `C = D F` on a half-plane to an entire
`F`. If `AD = BC` for entire `A, B, C, D` with `B, D ≢ 0`, and at every point `B ≠ 0`, or `D ≠ 0`,
or `B` has a simple zero where `A` vanishes, or `D` has a simple zero where `C` vanishes, then the
quotients `A/B = C/D` extend to one entire function (removable singularities, through `dslope`).
Dividing a function of finite order by `(w - 1)(w - 1/2) twoFactor q w` keeps finite order on a
slightly narrower strip, by the maximum modulus principle on circles of radius in `[1/8, 1/4]`
that avoid the zeros `1`, `1/2` and `πim/log 2`.

## Main results

* `eq_of_eq_on_re_gt`: two entire functions that agree on a right half-plane are equal.
* `exists_entire_of_quotients`: the entire quotient.
* `finiteOrder_of_mul_twoFactor`: finite order after division by `(w - 1)(w - 1/2) twoFactor q w`.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open Filter Topology Set

/-- The identity theorem on `ℂ`: two entire functions that agree on a right half-plane
`Re w > σ` are equal. -/
theorem eq_of_eq_on_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {σ : ℝ} (h : ∀ w : ℂ, σ < w.re → f w = g w) : f = g := by
  have hU : {w : ℂ | σ < w.re} ∈ 𝓝 ((σ + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hev : f =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)] g := by
    filter_upwards [hU] with w hw using h w hw
  funext z
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) isPreconnected_univ (mem_univ _) hev (mem_univ z)

/-- `P w / Q w` equals the quotient of divided slopes away from a common zero `c`. -/
private lemma div_eq_dslope_div {P Q : ℂ → ℂ} {c w : ℂ} (hP : P c = 0) (hQ : Q c = 0)
    (hw : w ≠ c) : P w / Q w = dslope P c w / dslope Q c w := by
  have e1 := sub_smul_dslope P c w
  have e2 := sub_smul_dslope Q c w
  rw [hP, sub_zero, smul_eq_mul] at e1
  rw [hQ, sub_zero, smul_eq_mul] at e2
  rw [← e1, ← e2, mul_div_mul_left _ _ (sub_ne_zero.mpr hw)]

private lemma ne_zero_of_dslope_ne {Q : ℂ → ℂ} {c w : ℂ} (hQ : Q c = 0) (hw : w ≠ c)
    (hd : dslope Q c w ≠ 0) : Q w ≠ 0 := by
  have e2 := sub_smul_dslope Q c w
  rw [hQ, sub_zero, smul_eq_mul] at e2
  rw [← e2]; exact mul_ne_zero (sub_ne_zero.mpr hw) hd

private lemma differentiable_dslope {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (c : ℂ) :
    Differentiable ℂ (dslope Q c) := by
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  exact hQ.differentiableOn

private lemma eventually_dslope_ne {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) {c : ℂ}
    (hQ' : deriv Q c ≠ 0) : ∀ᶠ w in 𝓝 c, dslope Q c w ≠ 0 := by
  have : dslope Q c c ≠ 0 := by rwa [dslope_same]
  exact (differentiable_dslope hQ c).continuous.continuousAt.eventually_ne this

/-- The nonvanishing set of an entire function that is not identically zero is dense. -/
private lemma mem_closure_ne_zero {P : ℂ → ℂ} (hP : Differentiable ℂ P) (hP0 : ∃ w, P w ≠ 0)
    (z : ℂ) : z ∈ closure {w | P w ≠ 0} := by
  rw [mem_closure_iff_frequently]
  intro hev
  have hz : P =ᶠ[𝓝 z] 0 := by
    filter_upwards [hev] with w hw
    simpa using hw
  have := (hP.differentiableOn.analyticOnNhd isOpen_univ)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hz
  obtain ⟨w, hw⟩ := hP0
  exact hw (this (mem_univ w))

theorem exists_entire_of_quotients {A B C D : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (hB0 : ∃ w, B w ≠ 0) (hD0 : ∃ w, D w ≠ 0) (hAD : ∀ w, A w * D w = B w * C w)
    (hloc : ∀ w₀, B w₀ ≠ 0 ∨ D w₀ ≠ 0 ∨ (A w₀ = 0 ∧ deriv B w₀ ≠ 0) ∨
      (C w₀ = 0 ∧ deriv D w₀ ≠ 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ w, F w * B w = A w) ∧ (∀ w, F w * D w = C w) := by
  classical
  have hq : ∀ w, B w ≠ 0 → D w ≠ 0 → A w / B w = C w / D w := fun w hb hd => by
    rw [div_eq_div_iff hb hd]; rw [hAD w]; ring
  set F : ℂ → ℂ := fun w => if B w ≠ 0 then A w / B w else if D w ≠ 0 then C w / D w
    else if A w = 0 ∧ deriv B w ≠ 0 then deriv A w / deriv B w else deriv C w / deriv D w
    with hFdef
  have hFd : Differentiable ℂ F := by
    intro w₀
    by_cases h1 : B w₀ ≠ 0
    · refine ((hA w₀).div (hB w₀) h1).congr_of_eventuallyEq ?_
      filter_upwards [hB.continuous.continuousAt.eventually_ne h1] with w hw
      simp [hFdef, hw]
    have h1' : B w₀ = 0 := not_not.mp h1
    by_cases h2 : D w₀ ≠ 0
    · refine ((hC w₀).div (hD w₀) h2).congr_of_eventuallyEq ?_
      filter_upwards [hD.continuous.continuousAt.eventually_ne h2] with w hw
      by_cases hb : B w ≠ 0
      · simp only [hFdef, ite_eq_left hb]; exact hq w hb hw
      · simp only [hFdef, ite_eq_right hb, ite_eq_left hw]; rfl
    have h2' : D w₀ = 0 := not_not.mp h2
    by_cases h3 : A w₀ = 0 ∧ deriv B w₀ ≠ 0
    · refine (((differentiable_dslope hA w₀) w₀).div ((differentiable_dslope hB w₀) w₀)
        (by rw [dslope_same]; exact h3.2)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_dslope_ne hB h3.2] with w hw
      by_cases hww : w = w₀
      · subst hww
        simp only [hFdef, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, Pi.div_apply,
          dslope_same]
      · have hbw := ne_zero_of_dslope_ne h1' hww hw
        simp only [hFdef, ite_eq_left hbw, Pi.div_apply]
        exact div_eq_dslope_div h3.1 h1' hww
    have h4 : C w₀ = 0 ∧ deriv D w₀ ≠ 0 := by
      rcases hloc w₀ with h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h
    refine (((differentiable_dslope hC w₀) w₀).div ((differentiable_dslope hD w₀) w₀)
      (by rw [dslope_same]; exact h4.2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_dslope_ne hD h4.2] with w hw
    by_cases hww : w = w₀
    · subst hww
      simp only [hFdef, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, Pi.div_apply,
        dslope_same]
    · have hdw := ne_zero_of_dslope_ne h2' hww hw
      simp only [Pi.div_apply]
      rw [← div_eq_dslope_div h4.1 h2' hww]
      by_cases hb : B w ≠ 0
      · simp only [hFdef, ite_eq_left hb]; exact hq w hb hdw
      · simp only [hFdef, ite_eq_right hb, ite_eq_left hdw]
  refine ⟨F, hFd, fun w => ?_, fun w => ?_⟩
  · have hcl : IsClosed {w | F w * B w = A w} :=
      isClosed_eq (hFd.continuous.mul hB.continuous) hA.continuous
    have hsub : {w | B w ≠ 0} ⊆ {w | F w * B w = A w} := by
      intro w hw
      simp only [mem_ofPred_eq] at hw ⊢
      simp only [hFdef, ite_eq_left hw]
      exact div_mul_cancel₀ _ hw
    exact closure_minimal hsub hcl (mem_closure_ne_zero hB hB0 w)
  · have hcl : IsClosed {w | F w * D w = C w} :=
      isClosed_eq (hFd.continuous.mul hD.continuous) hC.continuous
    have hsub : {w | D w ≠ 0} ⊆ {w | F w * D w = C w} := by
      intro w hw
      simp only [mem_ofPred_eq] at hw ⊢
      by_cases hb : B w ≠ 0
      · simp only [hFdef, ite_eq_left hb]
        rw [hq w hb hw]; exact div_mul_cancel₀ _ hw
      · simp only [hFdef, ite_eq_right hb, ite_eq_left hw]
        exact div_mul_cancel₀ _ hw
    exact closure_minimal hsub hcl (mem_closure_ne_zero hD hD0 w)

private lemma four_rpow_neg_eighth_lt_one : (4 : ℝ) ^ (-(1 / 8 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Off the strip `|Re w| < 1/8`, `‖twoFactor q w‖ ≥ 1 - 4^{-1/8}`. -/
private lemma twoFactor_lower_re (q : ℕ) {z : ℂ} (hz : 1 / 8 ≤ |z.re|) :
    1 - (4 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ‖twoFactor q z‖ := by
  set v := (4 : ℝ) ^ (-(1 / 8 : ℝ)) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
  have hv1 : v < 1 := four_rpow_neg_eighth_lt_one
  unfold twoFactor
  split_ifs
  · simp; linarith
  · have hn : ‖(4 : ℂ) ^ (-z)‖ = (4 : ℝ) ^ (-z.re) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      simp
    have key := abs_norm_sub_norm_le (1 : ℂ) ((4 : ℂ) ^ (-z))
    rw [norm_one, hn] at key
    rcases le_abs.mp hz with h | h
    · have hx : (4 : ℝ) ^ (-z.re) ≤ v :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have : 1 - (4 : ℝ) ^ (-z.re) ≤ |1 - (4 : ℝ) ^ (-z.re)| := le_abs_self _
      linarith
    · have hx : v⁻¹ ≤ (4 : ℝ) ^ (-z.re) := by
        rw [hv, ← Real.rpow_neg (by norm_num), neg_neg]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0.ne'
      have hvi : 1 - v ≤ v⁻¹ - 1 := by nlinarith [sq_nonneg (v - 1), inv_pos.mpr hv0]
      have : (4 : ℝ) ^ (-z.re) - 1 ≤ |1 - (4 : ℝ) ^ (-z.re)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith

/-- On the horizontal lines `Im w = (m + 1/2) π / log 2`, `‖twoFactor q w‖ ≥ 1`
(there `4^{-w} = -4^{-Re w}`). -/
private lemma twoFactor_lower_im (q : ℕ) {z : ℂ} (m : ℤ)
    (hz : z.im = (m + 1 / 2) * (Real.pi / Real.log 2)) : 1 ≤ ‖twoFactor q z‖ := by
  unfold twoFactor
  split_ifs
  · simp
  · have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hL : Real.log 4 * z.im = (2 * m + 1) * Real.pi := by
      rw [hz, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; field_simp; ring
    have hlog : Complex.log 4 = (Real.log 4 : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    have hexp : (4 : ℂ) ^ (-z) = (Real.exp (-(Real.log 4 * z.re)) : ℂ) * (-1) := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog]
      have h1 : (Real.log 4 : ℂ) * (-z) =
          -((Real.log 4 * z.re : ℝ) : ℂ) - ((Real.log 4 * z.im : ℝ) : ℂ) * I := by
        conv_lhs => rw [← Complex.re_add_im z]
        push_cast; ring
      have h2 : (Real.log 4 : ℂ) * (-z) = ((-(Real.log 4 * z.re) : ℝ) : ℂ) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * I) + (-(Real.pi * I)) := by
        rw [h1, hL]; push_cast; ring
      rw [h2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_exp]
      norm_num
    rw [hexp]
    have : (1 : ℂ) - (Real.exp (-(Real.log 4 * z.re)) : ℂ) * (-1) =
        ((1 + Real.exp (-(Real.log 4 * z.re)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [Real.exp_pos (-(Real.log 4 * z.re))]

theorem finiteOrder_of_mul_twoFactor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (q : ℕ) {T A B : ℝ}
    (hb : ∀ w : ℂ, |w.re| ≤ T + 1 →
      ‖(w - 1) * (w - 1 / 2) * twoFactor q w * F w‖ ≤ B * Real.exp (‖w‖ ^ A)) :
    ∃ A' B' : ℝ, ∀ w : ℂ, |w.re| ≤ T → ‖F w‖ ≤ B' * Real.exp (‖w‖ ^ A') := by
  set c : ℝ := 1 - (4 : ℝ) ^ (-(1 / 8 : ℝ)) with hc
  have hc0 : 0 < c := by rw [hc]; linarith [four_rpow_neg_eighth_lt_one]
  have hc1 : c ≤ 1 := by
    rw [hc]; linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 4 by norm_num) (-(1 / 8 : ℝ))]
  set a : ℝ := max A 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  set R0 : ℝ := max 10 ((2 : ℝ) ^ a) with hR0
  -- the bound where the factor `(w - 1)(w - 1/2) twoFactor q w` is not small
  have core : ∀ z : ℂ, |z.re| ≤ T + 1 → 2 ≤ ‖z‖ → c ≤ ‖twoFactor q z‖ →
      ‖F z‖ ≤ |B| / c * Real.exp (‖z‖ ^ a) := by
    intro z hz hz2 htf
    have h1 : 1 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le z 1; rw [norm_one] at this; linarith
    have h2 : 1 ≤ ‖z - 1 / 2‖ := by
      have := norm_sub_norm_le z (1 / 2)
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this; linarith
    have hP : c ≤ ‖z - 1‖ * ‖z - 1 / 2‖ * ‖twoFactor q z‖ := by
      calc c = 1 * 1 * c := by ring
        _ ≤ ‖z - 1‖ * ‖z - 1 / 2‖ * ‖twoFactor q z‖ := by gcongr
    have hbz := hb z hz
    simp only [norm_mul] at hbz
    have hexp : Real.exp (‖z‖ ^ A) ≤ Real.exp (‖z‖ ^ a) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    calc ‖F z‖ * c ≤ ‖F z‖ * (‖z - 1‖ * ‖z - 1 / 2‖ * ‖twoFactor q z‖) := by gcongr
      _ = ‖z - 1‖ * ‖z - 1 / 2‖ * ‖twoFactor q z‖ * ‖F z‖ := by ring
      _ ≤ B * Real.exp (‖z‖ ^ A) := hbz
      _ ≤ |B| * Real.exp (‖z‖ ^ a) :=
          mul_le_mul (le_abs_self B) hexp (Real.exp_pos _).le (abs_nonneg B)
  -- comparison of exponents
  have hexpo : ∀ z w : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ ‖w‖ + 5 → R0 ≤ ‖w‖ → ‖z‖ ^ a ≤ ‖w‖ ^ (a + 1) := by
    intro z w hz1 hzw hw
    have hw10 : 10 ≤ ‖w‖ := (le_max_left _ _).trans hw
    have hw2a : (2 : ℝ) ^ a ≤ ‖w‖ := (le_max_right _ _).trans hw
    have hwpos : 0 < ‖w‖ := by linarith
    calc ‖z‖ ^ a ≤ (2 * ‖w‖) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha0
      _ = 2 ^ a * ‖w‖ ^ a := Real.mul_rpow (by norm_num) hwpos.le
      _ ≤ ‖w‖ * ‖w‖ ^ a := by gcongr
      _ = ‖w‖ ^ (a + 1) := by rw [Real.rpow_add_one hwpos.ne']; ring
  -- the compact part
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) R0).exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨a + 1, max M (|B| / c), fun w hw => ?_⟩
  have hE1 : 1 ≤ Real.exp (‖w‖ ^ (a + 1)) :=
    Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hwR : ‖w‖ ≤ R0
  · have hMw : ‖F w‖ ≤ M := hM w (by simpa [Metric.mem_closedBall, dist_zero_right] using hwR)
    have hB'0 : 0 ≤ max M (|B| / c) :=
      le_trans (div_nonneg (abs_nonneg B) hc0.le) (le_max_right _ _)
    calc ‖F w‖ ≤ max M (|B| / c) := hMw.trans (le_max_left _ _)
      _ = max M (|B| / c) * 1 := (mul_one _).symm
      _ ≤ max M (|B| / c) * Real.exp (‖w‖ ^ (a + 1)) := by gcongr
  push Not at hwR
  have hT : 0 ≤ T := (abs_nonneg _).trans hw
  have hw10 : 10 ≤ ‖w‖ := (le_max_left _ _).trans hwR.le
  suffices H : ‖F w‖ ≤ |B| / c * Real.exp (‖w‖ ^ (a + 1)) from
    H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hBc : 0 ≤ |B| / c := div_nonneg (abs_nonneg B) hc0.le
  by_cases hre : 1 / 8 ≤ |w.re|
  · refine (core w (by linarith) (by linarith) (twoFactor_lower_re q hre)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hexpo w w (by linarith) (by linarith) hwR.le)) hBc
  push Not at hre
  -- a rectangle around `w` whose boundary avoids the zeros of `twoFactor`
  set h : ℝ := Real.pi / Real.log 2 with hh
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hh0 : 0 < h := div_pos Real.pi_pos (by linarith)
  have hh5 : h < 4.6 := by
    rw [hh, div_lt_iff₀ (by linarith)]; linarith [Real.pi_lt_d2]
  set m : ℤ := ⌊w.im / h + 1 / 2⌋ with hm
  have hm1 : (m : ℝ) ≤ w.im / h + 1 / 2 := Int.floor_le _
  have hm2 : w.im / h + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  have him1 : (m - 1 / 2) * h ≤ w.im := by
    have := mul_le_mul_of_nonneg_right (show (m : ℝ) - 1 / 2 ≤ w.im / h by linarith) hh0.le
    rwa [div_mul_cancel₀ _ hh0.ne'] at this
  have him2 : w.im ≤ (m + 1 / 2) * h := by
    have := mul_le_mul_of_nonneg_right (show w.im / h ≤ (m : ℝ) + 1 / 2 by linarith) hh0.le
    rwa [div_mul_cancel₀ _ hh0.ne'] at this
  have hlt : (m - 1 / 2) * h < (m + 1 / 2) * h := by nlinarith
  set U : Set ℂ := Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ℂ Ioo ((m - 1 / 2) * h) ((m + 1 / 2) * h) with hU
  have hclU :
      closure U = Icc (-(1 / 4 : ℝ)) (1 / 4) ×ℂ Icc ((m - 1 / 2) * h) ((m + 1 / 2) * h) := by
    rw [hU, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo hlt.ne]
  have hre' := abs_lt.mp hre
  have hnear : ∀ z ∈ closure U, ‖z - w‖ ≤ 5 ∧ |z.re| ≤ 1 / 4 := by
    intro z hz
    rw [hclU] at hz
    obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, abs_le.mpr ⟨hz1, hz2⟩⟩
    simp only [Complex.sub_re, Complex.sub_im]
    have e1 : |z.re - w.re| ≤ 3 / 8 := by rw [abs_le]; constructor <;> linarith
    have e2 : |z.im - w.im| ≤ h := by rw [abs_le]; constructor <;> nlinarith
    linarith
  have hbdd : Bornology.IsBounded U :=
    (Metric.isBounded_closedBall (x := w) (r := 5)).subset fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (hnear z (subset_closure hz)).1
  have hwU : w ∈ closure U := by
    rw [hclU]; exact ⟨⟨by linarith, by linarith⟩, him1, him2⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hF.diffContOnCl
    (fun z hz => ?_) hwU
  obtain ⟨hzw, hzre⟩ := hnear z (frontier_subset_closure hz)
  have hzn : ‖z‖ ≤ ‖w‖ + 5 := by
    calc ‖z‖ = ‖w + (z - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + 5 := by linarith
  have hzn' : ‖w‖ - 5 ≤ ‖z‖ := by
    have := norm_sub_norm_le w z
    rw [norm_sub_rev] at this; linarith
  have htf : c ≤ ‖twoFactor q z‖ := by
    rw [hU, Complex.frontier_reProdIm, closure_Ioo (show (-(1 / 4) : ℝ) ≠ 1 / 4 by norm_num),
      closure_Ioo hlt.ne, frontier_Ioo (show (-(1 / 4) : ℝ) < 1 / 4 by norm_num),
      frontier_Ioo hlt] at hz
    rcases hz with ⟨_, hz2⟩ | ⟨hz1, _⟩
    · have hz2' : z.im = (m - 1 / 2) * h ∨ z.im = (m + 1 / 2) * h := hz2
      rcases hz2' with h' | h'
      · exact hc1.trans (twoFactor_lower_im q (m - 1) (by rw [h']; push_cast; ring))
      · exact hc1.trans (twoFactor_lower_im q m h')
    · have hz1' : z.re = -(1 / 4) ∨ z.re = 1 / 4 := hz1
      apply twoFactor_lower_re
      rcases hz1' with h' | h' <;> rw [h'] <;> norm_num
  refine (core z (by linarith) (by linarith) htf).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hexpo z w (by linarith) hzn hwR.le)) hBc


end AnalyticRankExpDecay.Shimura

end

end
