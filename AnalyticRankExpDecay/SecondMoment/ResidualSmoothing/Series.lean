module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Complex.LineIntegrals
import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleSeries
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DualKernel
import AnalyticRankExpDecay.SecondMoment.ResidualSmoothing.Analytic
import Mathlib.Tactic.Lemma

/-!
# The residual smoothing series

The double Mellin integral of the residual `Y_h(w₁, w₂, s; k₁, 1)` against the Mellin transforms of
the Li cutoff, on the lines `Re w₁ = Re w₂ = 2`, is the triple series
`∑_{r₁, r₂, r₃ ≥ 1} C_h(k₁; r) G(r₁/R₁) G(r₂/R₂) / (r₁^{i(u+t)} r₂^{i(v-t)} r₃^{2s})` of the
residual coefficients, `G = liCutoff`. The integrand decays like
`(1 + |Im w₁|)^{-3} (1 + |Im w₂|)^{-3}` on the box `0 ≤ Re w₁, Re w₂ ≤ 2` and is holomorphic in
each variable there; on `Re w₁ = Re w₂ = 2` the Dirichlet series converges absolutely, the
integrals and the sum commute, and one Mellin inversion per variable recovers the cutoffs.

## Main results

* `gaussResidualSmoothing_eq_tsum`: the exact finite-coordinate residual smoothing identity.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set MeasureTheory Filter

open scoped Topology Interval

/-! ### The residual and the double Mellin integrand -/

/-- `Y_h(α, ·, s)` is holomorphic on `Re β ≥ 0` when `Re α ≥ 0`. -/
private lemma differentiableAt_gaussEulerResidual_right (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) {s : ℂ}
    (hs : 3 / 5 ≤ s.re) {α β : ℂ} (ha : 0 ≤ α.re) (hb : 0 ≤ β.re) :
    DifferentiableAt ℂ (fun b => gaussEulerResidual g h α b s k1 1) β := by
  have hU : IsOpen {w : ℂ | -(1 / 20 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hZ := differentiableOn_gaussRegularNumerator_comp hRP g h hh hk1 hsq hU (fun w => (α, w, s))
      (by fun_prop)
    (fun w hw => ⟨by norm_num; linarith, by norm_num at hw ⊢; linarith, by norm_num; linarith⟩)
  have hZβ : DifferentiableAt ℂ (fun b => gaussRegularNumerator g h α b s k1 1) β :=
    hZ.differentiableAt (hU.mem_nhds (by change -(1 / 20 : ℝ) < β.re; linarith))
  have hre : 1 ≤ (1 + α + β).re := by simp; linarith
  obtain ⟨hPne, -⟩ := prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le (badPrimes g)
      (fun _ => g.prime_of_mem_badPrimes) hre
  unfold gaussEulerResidual
  refine ((((hZβ.mul ?_).mul (differentiableAt_const _)).mul ?_).mul ?_)
  · refine DifferentiableAt.div ?_ ?_ hPne
    · exact (differentiableAt_analyticZetaInverse hre).comp (f := fun b : ℂ => 1 + α + b) β
        (by fun_prop)
    · exact (differentiableAt_prod_one_sub_prime_cpow _ (fun _ => g.prime_of_mem_badPrimes) _).comp
        (f := fun b : ℂ => 1 + α + b) β (by fun_prop)
  · exact (differentiableAt_inv_deletedSymmetricSquareL hRP h _ hre).comp
      (f := fun b : ℂ => 1 + α + b) β
      (by fun_prop)
  · exact (differentiableAt_inv_deletedSymmetricSquareL hRP h _ (z := 1 + 2 * β)
      (by simp; linarith)).comp
      (f := fun b : ℂ => 1 + 2 * b) β (by fun_prop)

/-- `Y_h(α, β, s)` is jointly continuous on `Re α, Re β ≥ 0`. -/
private lemma continuousOn_gaussEulerResidual (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) {s : ℂ}
    (hs : 3 / 5 ≤ s.re) :
    ContinuousOn (fun x : ℂ × ℂ => gaussEulerResidual g h x.1 x.2 s k1 1)
      {x : ℂ × ℂ | 0 ≤ x.1.re ∧ 0 ≤ x.2.re} := by
  have hZ := (continuousOn_gaussRegularNumerator hRP g h hh hk1 hsq).comp
    (f := fun x : ℂ × ℂ => (x.1, x.2, s)) (s := {x : ℂ × ℂ | 0 ≤ x.1.re ∧ 0 ≤ x.2.re})
    (Continuous.continuousOn (by fun_prop))
    (fun x hx => ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2],
      by norm_num; linarith⟩)
  intro x hx
  have hre : 1 ≤ (1 + x.1 + x.2).re := by simp; linarith [hx.1, hx.2]
  obtain ⟨hPne, -⟩ := prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le (badPrimes g)
      (fun _ => g.prime_of_mem_badPrimes) hre
  unfold gaussEulerResidual
  refine ((((hZ x hx).mul ?_).mul ?_).mul ?_).mul ?_
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ ?_ hPne)
    · exact (differentiableAt_analyticZetaInverse hre).continuousAt.comp
        (f := fun y : ℂ × ℂ => 1 + y.1 + y.2) (by fun_prop)
    · exact (differentiableAt_prod_one_sub_prime_cpow _
        (fun _ => g.prime_of_mem_badPrimes) _).continuousAt.comp
        (f := fun y : ℂ × ℂ => 1 + y.1 + y.2) (by fun_prop)
  · exact ((differentiableAt_inv_deletedSymmetricSquareL hRP h _ (z := 1 + 2 * x.1)
      (by simp; linarith [hx.1])).continuousAt.comp (f := fun y : ℂ × ℂ => 1 + 2 * y.1)
        (by fun_prop)).continuousWithinAt
  · exact ((differentiableAt_inv_deletedSymmetricSquareL hRP h _ hre).continuousAt.comp
      (f := fun y : ℂ × ℂ => 1 + y.1 + y.2) (by fun_prop)).continuousWithinAt
  · exact ((differentiableAt_inv_deletedSymmetricSquareL hRP h _ (z := 1 + 2 * x.2)
      (by simp; linarith [hx.2])).continuousAt.comp (f := fun y : ℂ × ℂ => 1 + 2 * y.2)
        (by fun_prop)).continuousWithinAt

/-- `log(3+|z|) ≤ 7 (2(3+A))^{1/7} ((1+|x|)(1+|y|))^{1/7}` when `|z| ≤ A + 2|x| + 2|y|`. -/
private lemma log_three_add_abs_le {A x y z : ℝ} (hA : 0 ≤ A) (hz : |z| ≤ A + 2 * |x| + 2 * |y|) :
    Real.log (3 + |z|) ≤ 7 * ((2 * (3 + A)) ^ (1 / 7 : ℝ) *
      ((1 + |x|) * (1 + |y|)) ^ (1 / 7 : ℝ)) := by
  have h0 : 0 ≤ 3 + |z| := by positivity
  have h1 := Real.log_le_rpow_div h0 (by norm_num : (0 : ℝ) < 1 / 7)
  have h2 : 3 + |z| ≤ (2 * (3 + A)) * ((1 + |x|) * (1 + |y|)) := by
    nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h3 : (3 + |z|) ^ (1 / 7 : ℝ) ≤ ((2 * (3 + A)) * ((1 + |x|) * (1 + |y|))) ^ (1 / 7 : ℝ) :=
    Real.rpow_le_rpow h0 h2 (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h3
  calc Real.log (3 + |z|) ≤ (3 + |z|) ^ (1 / 7 : ℝ) / (1 / 7) := h1
    _ = 7 * (3 + |z|) ^ (1 / 7 : ℝ) := by ring
    _ ≤ _ := by gcongr

private lemma rpow_one_div_seven_pow_seven {X : ℝ} (hX : 0 ≤ X) : (X ^ (1 / 7 : ℝ)) ^ 7 = X := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num

/-- The integrand of the double Mellin residual smoothing. -/
private noncomputable def residualSmoothingIntegrand (g h : HolomorphicNewform) (k1 : ℤ)
    (R1 R2 t u v : ℝ) (s : ℂ)
    (w1 w2 : ℂ) : ℂ :=
  gaussEulerResidual g h (((u + t : ℝ) : ℂ) * Complex.I + w1)
      (((v - t : ℝ) : ℂ) * Complex.I + w2) s k1 1 *
    (R1 : ℂ) ^ w1 * (R2 : ℂ) ^ w2 *
    mellinTransform (fun x => (liCutoff x : ℂ)) w1 *
    mellinTransform (fun x => (liCutoff x : ℂ)) w2

private lemma re_ofReal_mul_I_add (c : ℝ) (w : ℂ) : ((c : ℂ) * Complex.I + w).re = w.re := by simp

/-- Decay of the double Mellin integrand on the box `0 ≤ Re w₁, Re w₂ ≤ 2`. -/
private lemma norm_residualSmoothingIntegrand_le (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    {R1 R2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (t u v : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w1 w2 : ℂ, 0 ≤ w1.re → w1.re ≤ 2 → 0 ≤ w2.re → w2.re ≤ 2 →
      ‖residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w2‖ ≤
        K * (((1 + |w1.im|) ^ 3)⁻¹ * ((1 + |w2.im|) ^ 3)⁻¹) := by
  obtain ⟨KY, hKY0, hKY⟩ := norm_gaussEulerResidual_le hRP g h hh hk1 hsq hs
  obtain ⟨CM, hCM0, hCM⟩ := liCutoffMellin_decay
  set A : ℝ := 2 * (|u| + |v| + |t|) with hAdef
  have hA : 0 ≤ A := by positivity
  set c : ℝ := 7 * (2 * (3 + A)) ^ (1 / 7 : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  refine ⟨KY * c ^ 7 * (R1 ^ 2 * R2 ^ 2) * (CM * CM), by positivity, ?_⟩
  intro w1 w2 h10 h12 h20 h22
  set P : ℝ := ((1 + |w1.im|) * (1 + |w2.im|)) ^ (1 / 7 : ℝ) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hlogs : ∀ z : ℝ, |z| ≤ A + 2 * |w1.im| + 2 * |w2.im| →
      0 ≤ Real.log (3 + |z|) ∧ Real.log (3 + |z|) ≤ c * P := by
    intro z hz
    refine ⟨Real.log_nonneg (by linarith [abs_nonneg z]), ?_⟩
    have := log_three_add_abs_le hA hz
    rw [hcdef, hPdef]; linarith
  set α := ((u + t : ℝ) : ℂ) * Complex.I + w1
  set β := ((v - t : ℝ) : ℂ) * Complex.I + w2
  have hαre : α.re = w1.re := re_ofReal_mul_I_add _ _
  have hβre : β.re = w2.re := re_ofReal_mul_I_add _ _
  have hαim : α.im = u + t + w1.im := by simp [α]
  have hβim : β.im = v - t + w2.im := by simp [β]
  obtain ⟨l10, l1⟩ := hlogs (1 + α + β).im (by
    simp only [Complex.add_im, Complex.one_im, hαim, hβim, zero_add]
    have := abs_add_three (u + v) w1.im w2.im
    have : |u + v| ≤ |u| + |v| := abs_add_le _ _
    rw [show u + t + w1.im + (v - t + w2.im) = u + v + w1.im + w2.im by ring]
    linarith [abs_nonneg w1.im, abs_nonneg w2.im, abs_nonneg t])
  obtain ⟨l20, l2⟩ := hlogs (1 + 2 * α).im (by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, hαim, zero_add]
    norm_num
    have := abs_add_three u t w1.im
    linarith [abs_nonneg w2.im, abs_nonneg v])
  obtain ⟨l30, l3⟩ := hlogs (1 + 2 * β).im (by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, hβim, zero_add]
    norm_num
    have := abs_add_three v (-t) w2.im
    rw [abs_neg] at this
    rw [show v - t + w2.im = v + -t + w2.im by ring]
    linarith [abs_nonneg w1.im, abs_nonneg u])
  have hY := hKY α β (by rw [hαre]; exact h10) (by rw [hαre]; exact h12)
    (by rw [hβre]; exact h20) (by rw [hβre]; exact h22)
  have hlogprod : Real.log (3 + |(1 + α + β).im|) *
      (Real.log (3 + |(1 + 2 * α).im|) ^ 2 * Real.log (3 + |(1 + α + β).im|) ^ 2 *
        Real.log (3 + |(1 + 2 * β).im|) ^ 2) ≤ c ^ 7 * ((1 + |w1.im|) * (1 + |w2.im|)) := by
    calc _ ≤ (c * P) * ((c * P) ^ 2 * (c * P) ^ 2 * (c * P) ^ 2) := by gcongr
      _ = c ^ 7 * P ^ 7 := by ring
      _ = c ^ 7 * ((1 + |w1.im|) * (1 + |w2.im|)) := by rw
          [hPdef, rpow_one_div_seven_pow_seven (by positivity)]
  have hR : ∀ {R : ℝ} {w : ℂ}, 1 ≤ R → w.re ≤ 2 → ‖(R : ℂ) ^ w‖ ≤ R ^ 2 := by
    intro R w hR hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    calc R ^ w.re ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR hw
      _ = R ^ 2 := by norm_cast
  have hM : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 →
      ‖mellinTransform (fun x => (liCutoff x : ℂ)) w‖ ≤ CM * ((1 + |w.im|) ^ 4)⁻¹ := by
    intro w h0 h2
    have := hCM w.re ⟨h0, by linarith⟩ w.im
    rwa [Complex.re_add_im] at this
  unfold residualSmoothingIntegrand
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hM1 := hM w1 h10 h12
  have hM2 := hM w2 h20 h22
  have hR1' := hR hR1 h12
  have hR2' := hR hR2 h22
  have hYb : ‖gaussEulerResidual g h α β s k1 1‖ ≤ KY * (c ^ 7 * ((1 + |w1.im|) * (1 + |w2.im|))) :=
    hY.trans (mul_le_mul_of_nonneg_left hlogprod hKY0)
  have hp1 : 0 < 1 + |w1.im| := by positivity
  have hp2 : 0 < 1 + |w2.im| := by positivity
  calc ‖gaussEulerResidual g h α β s k1 1‖ * ‖(R1 : ℂ) ^ w1‖ * ‖(R2 : ℂ) ^ w2‖ *
        ‖mellinTransform (fun x => (liCutoff x : ℂ)) w1‖ *
        ‖mellinTransform (fun x => (liCutoff x : ℂ)) w2‖
      ≤ (KY * (c ^ 7 * ((1 + |w1.im|) * (1 + |w2.im|)))) * R1 ^ 2 * R2 ^ 2 *
        (CM * ((1 + |w1.im|) ^ 4)⁻¹) * (CM * ((1 + |w2.im|) ^ 4)⁻¹) := by gcongr
    _ = _ := by field_simp

/-- Holomorphy of the integrand in each variable on `Re ≥ 0`. -/
private lemma differentiableAt_residualSmoothingIntegrand (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    {R1 R2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (t u v : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re)
    {w1 w2 : ℂ} (h1 : 0 ≤ w1.re) (h2 : 0 ≤ w2.re) :
    DifferentiableAt ℂ (fun w => residualSmoothingIntegrand g h k1 R1 R2 t u v s w w2) w1 ∧
      DifferentiableAt ℂ (fun w => residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w) w2 := by
  have hMd := liCutoff_mellin_differentiable
  have hR1' : (R1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R1 ≠ 0)
  have hR2' : (R2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R2 ≠ 0)
  have hα : 0 ≤ (((u + t : ℝ) : ℂ) * Complex.I + w1).re := by rw [re_ofReal_mul_I_add]; exact h1
  have hβ : 0 ≤ (((v - t : ℝ) : ℂ) * Complex.I + w2).re := by rw [re_ofReal_mul_I_add]; exact h2
  constructor
  · unfold residualSmoothingIntegrand
    have hY : DifferentiableAt ℂ (fun w => gaussEulerResidual g h
        (((u + t : ℝ) : ℂ) * Complex.I + w) (((v - t : ℝ) : ℂ) * Complex.I + w2) s k1 1) w1 :=
      (differentiableAt_gaussEulerResidual_left hRP g h hh hk1 hsq hs hα hβ).comp
        (f := fun w : ℂ => ((u + t : ℝ) : ℂ) * Complex.I + w) w1 (by fun_prop)
    have hRw : DifferentiableAt ℂ (fun w : ℂ => (R1 : ℂ) ^ w) w1 :=
      (differentiableAt_id).const_cpow (Or.inl hR1')
    exact ((((hY.mul hRw).mul (differentiableAt_const _)).mul (hMd w1)).mul
      (differentiableAt_const _))
  · unfold residualSmoothingIntegrand
    have hY : DifferentiableAt ℂ (fun w => gaussEulerResidual g h
        (((u + t : ℝ) : ℂ) * Complex.I + w1) (((v - t : ℝ) : ℂ) * Complex.I + w) s k1 1) w2 :=
      (differentiableAt_gaussEulerResidual_right hRP g h hh hk1 hsq hs hα hβ).comp
        (f := fun w : ℂ => ((v - t : ℝ) : ℂ) * Complex.I + w) w2 (by fun_prop)
    have hRw : DifferentiableAt ℂ (fun w : ℂ => (R2 : ℂ) ^ w) w2 :=
      (differentiableAt_id).const_cpow (Or.inl hR2')
    exact ((((hY.mul (differentiableAt_const _)).mul hRw).mul (differentiableAt_const _)).mul
      (hMd w2))

/-- Continuity of the integrand on a product of vertical lines in the box. -/
private lemma continuous_residualSmoothingIntegrand_vertical (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    {R1 R2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (t u v : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    Continuous (fun τ : ℝ × ℝ => residualSmoothingIntegrand g h k1 R1 R2 t u v s
      ((c1 : ℂ) + (τ.1 : ℂ) * Complex.I) ((c2 : ℂ) + (τ.2 : ℂ) * Complex.I)) := by
  have hY := (continuousOn_gaussEulerResidual hRP g h hh hk1 hsq hs).comp_continuous
    (f := fun τ : ℝ × ℝ => (((u + t : ℝ) : ℂ) * Complex.I + ((c1 : ℂ) + (τ.1 : ℂ) * Complex.I),
      ((v - t : ℝ) : ℂ) * Complex.I + ((c2 : ℂ) + (τ.2 : ℂ) * Complex.I))) (by fun_prop)
    (fun τ => ⟨by simpa using hc1, by simpa using hc2⟩)
  have hR1' : (R1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R1 ≠ 0)
  have hR2' : (R2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : R2 ≠ 0)
  have hM := liCutoff_mellin_differentiable.continuous
  unfold residualSmoothingIntegrand
  refine (((hY.mul ?_).mul ?_).mul ?_).mul ?_
  · exact Continuous.const_cpow (by fun_prop) (Or.inl hR1')
  · exact Continuous.const_cpow (by fun_prop) (Or.inl hR2')
  · exact hM.comp (by fun_prop)
  · exact hM.comp (by fun_prop)

/-! ### Vertical integrals -/

/-- Fubini for two vertical integrals with a product-integrable majorant. -/
private lemma verticalIntegral_comm {Ψ : ℂ → ℂ → ℂ} {c1 c2 K : ℝ}
    (hcont : Continuous (fun τ : ℝ × ℝ => Ψ ((c1 : ℂ) + (τ.1 : ℂ) * Complex.I)
      ((c2 : ℂ) + (τ.2 : ℂ) * Complex.I)))
    (hbd : ∀ τ1 τ2 : ℝ, ‖Ψ ((c1 : ℂ) + (τ1 : ℂ) * Complex.I) ((c2 : ℂ) + (τ2 : ℂ) * Complex.I)‖ ≤
      K * (((1 + |τ1|) ^ 3)⁻¹ * ((1 + |τ2|) ^ 3)⁻¹)) :
    verticalIntegral c1 (fun w1 => verticalIntegral c2 (fun w2 => Ψ w1 w2)) =
      verticalIntegral c2 (fun w2 => verticalIntegral c1 (fun w1 => Ψ w1 w2)) := by
  unfold verticalIntegral
  simp only [integral_const_mul]
  congr 1
  have hint : Integrable (Function.uncurry fun τ1 τ2 : ℝ =>
      Ψ ((c1 : ℂ) + (τ1 : ℂ) * Complex.I) ((c2 : ℂ) + (τ2 : ℂ) * Complex.I))
      (volume.prod volume) := by
    have hp := (Fourier.integrable_inv_one_add_abs_pow_three.mul_prod
      Fourier.integrable_inv_one_add_abs_pow_three).const_mul K
    refine hp.mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact hcont.aestronglyMeasurable
    · exact hbd τ.1 τ.2
  rw [integral_integral_swap hint]

/-! ### The triple series on the lines `Re w₁ = Re w₂ = 2` -/

private lemma gaussResidualCoeff_eq_zero_of_eq_zero (g h : HolomorphicNewform) (k1 : ℤ)
    {r1 r2 r3 : ℕ}
    (hr : r1 = 0 ∨ r2 = 0 ∨ r3 = 0) : gaussResidualCoeff g h k1 r1 r2 r3 = 0 := by
  classical
  unfold gaussResidualCoeff
  rw [ite_eq_left]
  rcases hr with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma natCast_cpow_neg_add {n : ℕ} (hn : n ≠ 0) (a w : ℂ) :
    (n : ℂ) ^ (-(a + w)) = (n : ℂ) ^ (-a) * (n : ℂ) ^ (-w) := by
  rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast hn)]

/-- One Mellin inversion on the line `Re w = 2`. -/
private lemma verticalIntegral_mellin_liCutoff {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (κ : ℂ) :
    verticalIntegral 2 (fun w => κ * ((n : ℂ) ^ (-w) * ((R : ℂ) ^ w *
      mellinTransform (fun x => (liCutoff x : ℂ)) w))) = κ * (liCutoff ((n : ℝ) / R) : ℂ) := by
  have hR0 : 0 < R := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ τ : ℝ, ((0 : ℕ) : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I)) = 0 := by
      intro τ
      rw [Nat.cast_zero, Complex.zero_cpow]
      intro h
      have := congrArg Complex.re h
      simp at this
    unfold verticalIntegral
    simp only [h0, zero_mul, mul_zero, MeasureTheory.integral_zero]
    simp [liCutoff_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  · have hinv := liCutoffMellin_inversion (c := 2)
      (x := (n : ℝ) / R) (by positivity)
    unfold verticalIntegral
    have e : ∀ τ : ℝ, κ * ((n : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I)) *
        ((R : ℂ) ^ ((2 : ℝ) + (τ : ℂ) * Complex.I) *
          mellinTransform (fun x => (liCutoff x : ℂ)) ((2 : ℝ) + (τ : ℂ) * Complex.I))) =
        κ * ((((n : ℝ) / R : ℝ) : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I)) *
          mellinTransform (fun x => (liCutoff x : ℂ)) ((2 : ℝ) + (τ : ℂ) * Complex.I)) := by
      intro τ; rw [natCast_div_cpow_neg hR0]; ring
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, ← hinv]
    ring

/-- The coefficient of the triple series after separating the Mellin variables. -/
private noncomputable def separatedCoeff (g h : HolomorphicNewform) (k1 : ℤ) (t u v : ℝ) (s : ℂ)
    (r : ℕ × ℕ × ℕ) : ℂ :=
  gaussResidualCoeff g h k1 r.1 r.2.1 r.2.2 * (r.1 : ℂ) ^ (-(((u + t : ℝ) : ℂ) * Complex.I)) *
    (r.2.1 : ℂ) ^ (-(((v - t : ℝ) : ℂ) * Complex.I)) * (r.2.2 : ℂ) ^ (-(2 * s))

/-- The Mellin factor `n^{-w} R^w 𝔐G(w)`. -/
private noncomputable def mellinCutoffFactor (R : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  (n : ℂ) ^ (-w) * ((R : ℂ) ^ w * mellinTransform (fun x => (liCutoff x : ℂ)) w)

/-- The absolute weights on the lines `Re = 2`. -/
private noncomputable def separatedWeight (g h : HolomorphicNewform) (k1 : ℤ) (t u v : ℝ) (s : ℂ)
    (r : ℕ × ℕ × ℕ) : ℝ :=
  ‖gaussResidualCoeff g h k1 r.1 r.2.1 r.2.2 *
    (r.1 : ℂ) ^ (-(((u + t : ℝ) : ℂ) * Complex.I + 2)) *
    (r.2.1 : ℂ) ^ (-(((v - t : ℝ) : ℂ) * Complex.I + 2)) * (r.2.2 : ℂ) ^ (-(2 * s))‖

/-- The separated Dirichlet series on `Re w₁, Re w₂ > 1`. -/
private lemma hasSum_residualSmoothingIntegrand (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    (R1 R2 t u v : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re) {w1 w2 : ℂ} (h1 : 1 < w1.re)
    (h2 : 1 < w2.re) :
    HasSum (fun r : ℕ × ℕ × ℕ => separatedCoeff g h k1 t u v s r * mellinCutoffFactor R1 r.1 w1 *
        mellinCutoffFactor R2 r.2.1 w2)
      (residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w2) := by
  have hY := hasSum_gaussResidualCoeff hRP g h hh k1 hsq hk1 (((u + t : ℝ) : ℂ) * Complex.I + w1)
    (((v - t : ℝ) : ℂ) * Complex.I + w2) s (by rw [re_ofReal_mul_I_add]; exact h1)
    (by rw [re_ofReal_mul_I_add]; exact h2) (by linarith)
  have hm := hY.mul_right ((R1 : ℂ) ^ w1 * (R2 : ℂ) ^ w2 *
    mellinTransform (fun x => (liCutoff x : ℂ)) w1 * mellinTransform (fun x => (liCutoff x : ℂ)) w2)
  have e1 : residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w2 =
      gaussEulerResidual g h (((u + t : ℝ) : ℂ) * Complex.I + w1)
        (((v - t : ℝ) : ℂ) * Complex.I + w2) s k1 1 *
      ((R1 : ℂ) ^ w1 * (R2 : ℂ) ^ w2 * mellinTransform (fun x => (liCutoff x : ℂ)) w1 *
        mellinTransform (fun x => (liCutoff x : ℂ)) w2) := by
    unfold residualSmoothingIntegrand; ring
  rw [e1]
  convert hm using 1
  funext r
  by_cases hz : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0
  · simp [separatedCoeff, gaussResidualCoeff_eq_zero_of_eq_zero g h k1 hz]
  · push Not at hz
    unfold separatedCoeff mellinCutoffFactor
    rw [natCast_cpow_neg_add hz.1, natCast_cpow_neg_add hz.2.1]
    ring

/-- The weights are summable. -/
private lemma summable_separatedWeight (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    (t u v : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re) : Summable (separatedWeight g h k1 t u v s) := by
  have hY := hasSum_gaussResidualCoeff hRP g h hh k1 hsq hk1 (((u + t : ℝ) : ℂ) * Complex.I + 2)
    (((v - t : ℝ) : ℂ) * Complex.I + 2) s (by simp) (by simp) (by linarith)
  exact summable_norm_iff.mpr hY.summable

/-- `‖D_r‖ ‖r₁^{-w₁}‖ ‖r₂^{-w₂}‖ = W_r` on the lines `Re = 2`. -/
private lemma norm_separatedCoeff_mul_eq (g h : HolomorphicNewform) (k1 : ℤ) (t u v : ℝ) (s : ℂ)
    (r : ℕ × ℕ × ℕ) {w1 w2 : ℂ} (h1 : w1.re = 2) (h2 : w2.re = 2) :
    ‖separatedCoeff g h k1 t u v s r‖ * ‖(r.1 : ℂ) ^ (-w1)‖ * ‖(r.2.1 : ℂ) ^ (-w2)‖ =
      separatedWeight g h k1 t u v s r := by
  by_cases hz : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0
  · simp [separatedCoeff, separatedWeight, gaussResidualCoeff_eq_zero_of_eq_zero g h k1 hz]
  · push Not at hz
    have p1 := Nat.pos_of_ne_zero hz.1
    have p2 := Nat.pos_of_ne_zero hz.2.1
    have p3 := Nat.pos_of_ne_zero hz.2.2
    unfold separatedCoeff separatedWeight
    simp only [norm_mul, Complex.norm_natCast_cpow_of_pos p1, Complex.norm_natCast_cpow_of_pos p2,
      Complex.norm_natCast_cpow_of_pos p3, Complex.neg_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, h1, h2]
    norm_num
    ring

/-- `|G(n/R)| ≤ (2R)² ‖n^{-2}‖`. -/
private lemma norm_liCutoff_div_le {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ‖((liCutoff ((n : ℝ) / R) : ℝ) : ℂ)‖ ≤ (2 * R) ^ 2 * ‖(n : ℂ) ^ (-(2 : ℂ))‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liCutoff_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hle : (n : ℝ) ≤ 2 * R
    · have e : (n : ℝ) ^ (-(2 : ℂ)).re = ((n : ℝ) ^ 2)⁻¹ := by
        simp [Real.rpow_neg hnR.le]
      rw [e]
      have : 1 ≤ (2 * R) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hnR.le hle 2
      linarith [liCutoff_le_one ((n : ℝ) / R)]
    · push Not at hle
      rw [liCutoff_eq_zero_of_ge (by rw [le_div_iff₀ (by linarith)]; linarith)]
      positivity

private lemma continuous_mellinCutoffFactor_vertical {R : ℝ} (hR : 0 < R) (n : ℕ) {c : ℝ}
    (hc : c ≠ 0) :
    Continuous (fun τ : ℝ => mellinCutoffFactor R n ((c : ℂ) + (τ : ℂ) * Complex.I)) := by
  unfold mellinCutoffFactor
  have hM := liCutoff_mellin_differentiable.continuous
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine Continuous.mul ?_ (Continuous.mul (Continuous.const_cpow (by fun_prop) (Or.inl hR'))
    (hM.comp (by fun_prop)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun τ : ℝ => ((0 : ℕ) : ℂ) ^ (-((c : ℂ) + (τ : ℂ) * Complex.I))) = fun _ => 0 := by
      funext τ
      rw [Nat.cast_zero, Complex.zero_cpow]
      intro h
      exact hc (by simpa using congrArg Complex.re h)
    rw [this]; exact continuous_const
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn.ne'))

/-- A vertical integral of a dominated series is the series of the vertical integrals. -/
private lemma verticalIntegral_tsum {F : ℕ × ℕ × ℕ → ℂ → ℂ} (B : ℕ × ℕ × ℕ → ℝ) (hB : Summable B)
    (hcont : ∀ r, Continuous (fun τ : ℝ => F r ((2 : ℝ) + (τ : ℂ) * Complex.I)))
    (hbd : ∀ r (τ : ℝ), ‖F r ((2 : ℝ) + (τ : ℂ) * Complex.I)‖ ≤ B r * ((1 + |τ|) ^ 3)⁻¹) :
    verticalIntegral 2 (fun w => ∑' r, F r w) = ∑' r, verticalIntegral 2 (F r) := by
  have hint : ∀ r, MeasureTheory.Integrable (fun τ : ℝ => F r ((2 : ℝ) + (τ : ℂ) * Complex.I)) :=
    fun r => (Fourier.integrable_inv_one_add_abs_pow_three.const_mul (B r)).mono'
        (hcont r).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbd r))
  set I3 : ℝ := ∫ τ : ℝ, ((1 + |τ|) ^ 3)⁻¹
  have hsum : Summable (fun r => ∫ τ : ℝ, ‖F r ((2 : ℝ) + (τ : ℂ) * Complex.I)‖) := by
    refine Summable.of_nonneg_of_le (fun r => MeasureTheory.integral_nonneg fun τ => norm_nonneg _)
      (fun r => ?_) (hB.mul_right I3)
    calc ∫ τ : ℝ, ‖F r ((2 : ℝ) + (τ : ℂ) * Complex.I)‖ ≤ ∫ τ : ℝ, B r * ((1 + |τ|) ^ 3)⁻¹ :=
          MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ => norm_nonneg _)
            (Fourier.integrable_inv_one_add_abs_pow_three.const_mul (B r))
                (Filter.Eventually.of_forall (hbd r))
      _ = B r * I3 := MeasureTheory.integral_const_mul _ _
  unfold verticalIntegral
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum, tsum_mul_left]

/-- On the lines `Re w₁ = Re w₂ = 2` the double Mellin integral is the triple series. -/
private lemma residualSmoothing_vertical_eq_tsum (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) (k1 : ℤ) (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    (R1 R2 : ℝ) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (t u v : ℝ) (s : ℂ) (hs : 3 / 5 ≤ s.re) :
    verticalIntegral 2 (fun w1 => verticalIntegral 2 (fun w2 =>
      residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w2)) =
      ∑' r : ℕ+ × ℕ+ × ℕ+,
        gaussResidualCoeff g h k1 (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ) *
          (liCutoff ((r.1 : ℕ) / R1) : ℂ) * (liCutoff ((r.2.1 : ℕ) / R2) : ℂ) /
          (((r.1 : ℕ) : ℂ) ^ (Complex.I * ((u + t : ℝ) : ℂ)) *
            ((r.2.1 : ℕ) : ℂ) ^ (Complex.I * ((v - t : ℝ) : ℂ)) *
            ((r.2.2 : ℕ) : ℂ) ^ (2 * s)) := by
  classical
  obtain ⟨CM, hCM0, hCM⟩ := liCutoffMellin_decay
  have hW := summable_separatedWeight hRP g h hh hk1 hsq t u v hs
  have hR1p : 0 < R1 := by linarith
  have hR2p : 0 < R2 := by linarith
  set M := mellinTransform (fun x => (liCutoff x : ℂ)) with hMdef
  set D := separatedCoeff g h k1 t u v s with hDdef
  set W := separatedWeight g h k1 t u v s with hWdef
  have hre2 : ∀ τ : ℝ, ((2 : ℝ) + (τ : ℂ) * Complex.I : ℂ).re = 2 := by intro τ; simp
  have him2 : ∀ τ : ℝ, ((2 : ℝ) + (τ : ℂ) * Complex.I : ℂ).im = τ := by intro τ; simp
  have hMb : ∀ τ : ℝ, ‖M ((2 : ℝ) + (τ : ℂ) * Complex.I)‖ ≤ CM * ((1 + |τ|) ^ 3)⁻¹ := by
    intro τ
    have h1 := hCM 2 ⟨by norm_num, by norm_num⟩ τ
    have h2 : ((1 + |τ|) ^ 4)⁻¹ ≤ ((1 + |τ|) ^ 3)⁻¹ := by
      have h1' : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1' (by norm_num))
    calc _ ≤ CM * ((1 + |τ|) ^ 4)⁻¹ := h1
      _ ≤ CM * ((1 + |τ|) ^ 3)⁻¹ := mul_le_mul_of_nonneg_left h2 hCM0
  have hRn : ∀ {R : ℝ}, 0 < R → ∀ τ : ℝ,
      ‖(R : ℂ) ^ ((2 : ℝ) + (τ : ℂ) * Complex.I : ℂ)‖ = R ^ (2 : ℝ) := by
    intro R hR τ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, hre2]
  -- step 0: expand the integrand into the separated series
  have step0 : verticalIntegral 2 (fun w1 => verticalIntegral 2 (fun w2 =>
      residualSmoothingIntegrand g h k1 R1 R2 t u v s w1 w2)) =
      verticalIntegral 2 (fun w1 => verticalIntegral 2 (fun w2 =>
        ∑' r, D r * mellinCutoffFactor R1 r.1 w1 * mellinCutoffFactor R2 r.2.1 w2)) := by
    refine verticalIntegral_congr fun τ1 => verticalIntegral_congr fun τ2 => ?_
    exact ((hasSum_residualSmoothingIntegrand hRP g h hh hk1 hsq R1 R2 t u v hs
        (by rw [hre2]; norm_num)
      (by rw [hre2]; norm_num)).tsum_eq).symm
  -- step 1: the inner integral
  have step1 : ∀ τ1 : ℝ, verticalIntegral 2 (fun w2 =>
      ∑' r, D r * mellinCutoffFactor R1 r.1 ((2 : ℝ) + (τ1 : ℂ) * Complex.I) *
          mellinCutoffFactor R2 r.2.1 w2) =
      ∑' r, D r * mellinCutoffFactor R1 r.1 ((2 : ℝ) + (τ1 : ℂ) * Complex.I) *
        (liCutoff ((r.2.1 : ℝ) / R2) : ℂ) := by
    intro τ1
    set w1 : ℂ := (2 : ℝ) + (τ1 : ℂ) * Complex.I
    rw [verticalIntegral_tsum (fun r => W r * (‖(R1 : ℂ) ^ w1‖ * ‖M w1‖ * (R2 ^ (2 : ℝ) * CM)))
      (hW.mul_right _)]
    · refine tsum_congr fun r => ?_
      exact verticalIntegral_mellin_liCutoff hR2 r.2.1 (D r * mellinCutoffFactor R1 r.1 w1)
    · intro r
      exact continuous_const.mul (continuous_mellinCutoffFactor_vertical hR2p r.2.1 (by norm_num))
    · intro r τ
      have hDW : ‖D r‖ * ‖(r.1 : ℂ) ^ (-w1)‖ *
          ‖(r.2.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ = W r :=
        norm_separatedCoeff_mul_eq g h k1 t u v s r (w1 := w1) (w2 := (2 : ℝ) + (τ : ℂ) * Complex.I)
          (hre2 τ1) (hre2 τ)
      unfold mellinCutoffFactor
      simp only [norm_mul]
      rw [hRn hR2p τ]
      have hb := hMb τ
      calc ‖D r‖ * (‖(r.1 : ℂ) ^ (-w1)‖ * (‖(R1 : ℂ) ^ w1‖ * ‖M w1‖)) *
            (‖(r.2.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ *
              (R2 ^ (2 : ℝ) * ‖M ((2 : ℝ) + (τ : ℂ) * Complex.I)‖))
          = (‖D r‖ * ‖(r.1 : ℂ) ^ (-w1)‖ *
              ‖(r.2.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖) *
              (‖(R1 : ℂ) ^ w1‖ * ‖M w1‖ *
                (R2 ^ (2 : ℝ) * ‖M ((2 : ℝ) + (τ : ℂ) * Complex.I)‖)) := by
            ring
        _ ≤ W r * (‖(R1 : ℂ) ^ w1‖ * ‖M w1‖ * (R2 ^ (2 : ℝ) * (CM * ((1 + |τ|) ^ 3)⁻¹))) := by
            rw [hDW]
            have : 0 ≤ W r := norm_nonneg _
            gcongr
        _ = _ := by ring
  -- step 2: the outer integral
  have step2 : verticalIntegral 2 (fun w1 => ∑' r, D r * mellinCutoffFactor R1 r.1 w1 *
      (liCutoff ((r.2.1 : ℝ) / R2) : ℂ)) =
      ∑' r, D r * (liCutoff ((r.2.1 : ℝ) / R2) : ℂ) * (liCutoff ((r.1 : ℝ) / R1) : ℂ) := by
    rw [verticalIntegral_tsum (fun r => W r * ((2 * R2) ^ 2 * (R1 ^ (2 : ℝ) * CM)))
        (hW.mul_right _)]
    · refine tsum_congr fun r => ?_
      have e : (fun w => D r * mellinCutoffFactor R1 r.1 w * (liCutoff ((r.2.1 : ℝ) / R2) : ℂ)) =
          fun w => (D r * (liCutoff ((r.2.1 : ℝ) / R2) : ℂ)) * mellinCutoffFactor R1 r.1 w := by
        funext w; ring
      rw [e]
      exact verticalIntegral_mellin_liCutoff hR1 r.1 _
    · intro r
      exact (continuous_const.mul (continuous_mellinCutoffFactor_vertical hR1p r.1
          (by norm_num))).mul continuous_const
    · intro r τ
      have hDW : ‖D r‖ * ‖(r.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ *
          ‖(r.2.1 : ℂ) ^ (-(2 : ℂ))‖ = W r :=
        norm_separatedCoeff_mul_eq g h k1 t u v s r (w1 := (2 : ℝ) + (τ : ℂ) * Complex.I) (w2 := 2)
          (hre2 τ) (by simp)
      have hG := norm_liCutoff_div_le hR2 r.2.1
      unfold mellinCutoffFactor
      simp only [norm_mul]
      rw [hRn hR1p τ]
      have hb := hMb τ
      calc ‖D r‖ * (‖(r.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ *
            (R1 ^ (2 : ℝ) * ‖M ((2 : ℝ) + (τ : ℂ) * Complex.I)‖)) *
            ‖((liCutoff ((r.2.1 : ℝ) / R2) : ℝ) : ℂ)‖
          ≤ ‖D r‖ * (‖(r.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ *
            (R1 ^ (2 : ℝ) * (CM * ((1 + |τ|) ^ 3)⁻¹))) *
            ((2 * R2) ^ 2 * ‖(r.2.1 : ℂ) ^ (-(2 : ℂ))‖) := by gcongr
        _ = (‖D r‖ * ‖(r.1 : ℂ) ^ (-((2 : ℝ) + (τ : ℂ) * Complex.I))‖ *
              ‖(r.2.1 : ℂ) ^ (-(2 : ℂ))‖) * ((2 * R2) ^ 2 * (R1 ^ (2 : ℝ) * CM)) *
              ((1 + |τ|) ^ 3)⁻¹ := by ring
        _ = _ := by rw [hDW]
  -- step 3: from `ℕ³` to `ℕ+³`
  rw [step0, verticalIntegral_congr (H := fun w1 => ∑' r, D r * mellinCutoffFactor R1 r.1 w1 *
      (liCutoff ((r.2.1 : ℝ) / R2) : ℂ)) (fun τ1 => step1 τ1), step2]
  set ι : ℕ+ × ℕ+ × ℕ+ → ℕ × ℕ × ℕ := fun r => ((r.1 : ℕ), (r.2.1 : ℕ), (r.2.2 : ℕ))
  have hι : Function.Injective ι := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hab
    simp only [ι, Prod.mk.injEq] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    simp [PNat.coe_inj.mp h1, PNat.coe_inj.mp h2, PNat.coe_inj.mp h3]
  have hsupp : Function.support (fun r : ℕ × ℕ × ℕ =>
      D r * (liCutoff ((r.2.1 : ℝ) / R2) : ℂ) * (liCutoff ((r.1 : ℝ) / R1) : ℂ)) ⊆
      Set.range ι := by
    intro r hr
    by_cases hz : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0
    · exfalso; apply hr
      simp [D, separatedCoeff, gaussResidualCoeff_eq_zero_of_eq_zero g h k1 hz]
    · push Not at hz
      exact ⟨(⟨r.1, Nat.pos_of_ne_zero hz.1⟩, ⟨r.2.1, Nat.pos_of_ne_zero hz.2.1⟩,
        ⟨r.2.2, Nat.pos_of_ne_zero hz.2.2⟩), rfl⟩
  rw [← hι.tsum_eq hsupp]
  refine tsum_congr fun r => ?_
  simp only [ι, D, separatedCoeff]
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
    mul_comm (((u + t : ℝ) : ℂ)) Complex.I, mul_comm (((v - t : ℝ) : ℂ)) Complex.I]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Exact finite-coordinate residual smoothing. For `h ∈ ℋ_g`, a signed squarefree `k₁ ≠ 0`,
`R₁, R₂ ≥ 1`, real `u, v, t` and `Re s ≥ 3/5`, the double Mellin residual smoothing equals the
absolutely convergent triple series
`∑_{r₁,r₂,r₃ ≥ 1} C_h(k₁; r₁, r₂, r₃) G(r₁/R₁) G(r₂/R₂) / (r₁^{i(u+t)} r₂^{i(v-t)} r₃^{2s})`,
with `G = liCutoff`. -/
theorem gaussResidualSmoothing_eq_tsum (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) (k1 : ℤ) (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    (R1 R2 : ℝ) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (t u v : ℝ) (s : ℂ) (hs : 3 / 5 ≤ s.re) :
    gaussResidualSmoothing g h k1 R1 R2 t u v s =
      ∑' r : ℕ+ × ℕ+ × ℕ+,
        gaussResidualCoeff g h k1 (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ) *
          (liCutoff ((r.1 : ℕ) / R1) : ℂ) * (liCutoff ((r.2.1 : ℕ) / R2) : ℂ) /
          (((r.1 : ℕ) : ℂ) ^ (Complex.I * ((u + t : ℝ) : ℂ)) *
            ((r.2.1 : ℕ) : ℂ) ^ (Complex.I * ((v - t : ℝ) : ℂ)) *
            ((r.2.2 : ℕ) : ℂ) ^ (2 * s)) := by
  obtain ⟨K, hK0, hK⟩ := norm_residualSmoothingIntegrand_le hRP g h hh hk1 hsq hR1 hR2 t u v hs
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ → ℂ, Φ = residualSmoothingIntegrand g h k1 R1 R2 t u v s := ⟨_, rfl⟩
  have hdef : gaussResidualSmoothing g h k1 R1 R2 t u v s =
      verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2)) := by
    rw [hΦ]; rfl
  have hle2 : (0 : ℝ) ≤ 2 := by norm_num
  have hbd : ∀ w1 w2 : ℂ, w1.re ∈ Set.Icc (0 : ℝ) 2 → w2.re ∈ Set.Icc (0 : ℝ) 2 →
      ‖Φ w1 w2‖ ≤ K * (((1 + |w1.im|) ^ 3)⁻¹ * ((1 + |w2.im|) ^ 3)⁻¹) := by
    intro w1 w2 h1 h2; rw [hΦ]; exact hK w1 w2 h1.1 h1.2 h2.1 h2.2
  have hdiff : ∀ w1 w2 : ℂ, 0 ≤ w1.re → 0 ≤ w2.re →
      DifferentiableAt ℂ (fun w => Φ w w2) w1 ∧ DifferentiableAt ℂ (fun w => Φ w1 w) w2 := by
    intro w1 w2 h1 h2; rw [hΦ]
    exact differentiableAt_residualSmoothingIntegrand hRP g h hh hk1 hsq hR1 hR2 t u v hs h1 h2
  have hcont : ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → Continuous (fun τ : ℝ × ℝ =>
      Φ ((c1 : ℂ) + (τ.1 : ℂ) * Complex.I) ((c2 : ℂ) + (τ.2 : ℂ) * Complex.I)) := by
    intro c1 c2 h1 h2; rw [hΦ]
    exact continuous_residualSmoothingIntegrand_vertical hRP g h hh hk1 hsq hR1 hR2 t u v hs h1 h2
  have him : ∀ (c τ : ℝ), ((c : ℂ) + (τ : ℂ) * Complex.I).im = τ := by intro c τ; simp
  have hre : ∀ (c τ : ℝ), ((c : ℂ) + (τ : ℂ) * Complex.I).re = c := by intro c τ; simp
  -- step a: move the inner line from `0` to `2`
  have stepA : verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2)) =
      verticalIntegral 0 (fun w1 => verticalIntegral 2 (fun w2 => Φ w1 w2)) := by
    refine verticalIntegral_congr fun τ1 => ?_
    refine verticalIntegral_eq_of_strip_decay (C := K * ((1 + |τ1|) ^ 3)⁻¹) hle2 (fun z hz => ?_) ?_
    · exact (hdiff ((0 : ℝ) + τ1 * Complex.I) z (by rw [hre]) hz.1).2
    · intro c hc v'
      have := hbd ((0 : ℝ) + (τ1 : ℂ) * Complex.I) ((c : ℂ) + (v' : ℂ) * Complex.I)
        (by rw [hre]; exact ⟨le_rfl, hle2⟩) (by rw [hre]; exact hc)
      rw [him, him] at this
      calc _ ≤ K * (((1 + |τ1|) ^ 3)⁻¹ * ((1 + |v'|) ^ 3)⁻¹) := this
        _ = K * ((1 + |τ1|) ^ 3)⁻¹ * ((1 + |v'|) ^ 3)⁻¹ := by ring
  -- step b: Fubini
  have stepB : verticalIntegral 0 (fun w1 => verticalIntegral 2 (fun w2 => Φ w1 w2)) =
      verticalIntegral 2 (fun w2 => verticalIntegral 0 (fun w1 => Φ w1 w2)) := by
    refine verticalIntegral_comm (K := K) (hcont 0 2 le_rfl hle2) fun τ1 τ2 => ?_
    have := hbd ((0 : ℝ) + (τ1 : ℂ) * Complex.I) ((2 : ℝ) + (τ2 : ℂ) * Complex.I)
      (by rw [hre]; exact ⟨le_rfl, hle2⟩) (by rw [hre]; exact ⟨hle2, le_rfl⟩)
    rwa [him, him] at this
  -- step c: move the other line from `0` to `2`
  have stepC : verticalIntegral 2 (fun w2 => verticalIntegral 0 (fun w1 => Φ w1 w2)) =
      verticalIntegral 2 (fun w2 => verticalIntegral 2 (fun w1 => Φ w1 w2)) := by
    refine verticalIntegral_congr fun τ2 => ?_
    refine verticalIntegral_eq_of_strip_decay (C := K * ((1 + |τ2|) ^ 3)⁻¹) hle2 (fun z hz => ?_) ?_
    · exact (hdiff z ((2 : ℝ) + τ2 * Complex.I) hz.1 (by rw [hre]; exact hle2)).1
    · intro c hc v'
      have := hbd ((c : ℂ) + (v' : ℂ) * Complex.I) ((2 : ℝ) + (τ2 : ℂ) * Complex.I)
        (by rw [hre]; exact hc) (by rw [hre]; exact ⟨hle2, le_rfl⟩)
      rw [him, him] at this
      calc _ ≤ K * (((1 + |v'|) ^ 3)⁻¹ * ((1 + |τ2|) ^ 3)⁻¹) := this
        _ = K * ((1 + |τ2|) ^ 3)⁻¹ * ((1 + |v'|) ^ 3)⁻¹ := by ring
  -- step d: Fubini back
  have stepD : verticalIntegral 2 (fun w2 => verticalIntegral 2 (fun w1 => Φ w1 w2)) =
      verticalIntegral 2 (fun w1 => verticalIntegral 2 (fun w2 => Φ w1 w2)) := by
    refine verticalIntegral_comm (Ψ := fun w2 w1 => Φ w1 w2) (K := K) ?_ fun τ2 τ1 => ?_
    · exact (hcont 2 2 hle2 hle2).comp continuous_swap
    · have := hbd ((2 : ℝ) + (τ1 : ℂ) * Complex.I) ((2 : ℝ) + (τ2 : ℂ) * Complex.I)
        (by rw [hre]; exact ⟨hle2, le_rfl⟩) (by rw [hre]; exact ⟨hle2, le_rfl⟩)
      rw [him, him] at this
      calc _ ≤ K * (((1 + |τ1|) ^ 3)⁻¹ * ((1 + |τ2|) ^ 3)⁻¹) := this
        _ = K * (((1 + |τ2|) ^ 3)⁻¹ * ((1 + |τ1|) ^ 3)⁻¹) := by ring
  rw [hdef, stepA, stepB, stepC, stepD, hΦ]
  exact residualSmoothing_vertical_eq_tsum hRP g h hh k1 hk1 hsq R1 R2 hR1 hR2 t u v s hs

end AnalyticRankExpDecay

end
