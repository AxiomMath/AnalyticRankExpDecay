module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.GammaErrorIntegrals
import AnalyticRankExpDecay.DerivativeKernel.GlobalEnvelope
import AnalyticRankExpDecay.Detector.Averaging
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The central contribution and the left tail after Gamma integration

The remaining two pieces of the absolute mixed error integral of `GammaDifferentiation`: the
central range `|t - δ log x| ≤ T_ρ j`, bounded with the central error of `CentralError`, and the
left tail `t - δ log x < -T_ρ j`, where the detector cutoff vanishes. Both are
`O_{f,ρ,b,ν}(e^{-ρ j / 2})`.

Conventions of the statements here and in the files `GammaDifferentiation`,
`GammaErrorIntegrals`.

* `f` is a fixed holomorphic newform and `0 < a_e < a₀ < a₁ < a_f` are the fixed averaging
  parameters; `I^ext = [a_e, a_f]`.  "`D` above the fixed analytic threshold" is encoded as
  `∃ D₀, ∀ D ≥ D₀`, with `D₀` depending only on `f` and the averaging parameters (it is
  chosen before `ρ`, `j`, `v`, `y`, `b`, `ν`).
* `ρ ∈ (0, ϱ]`, `J₀(f) ≤ j ≤ L/32` with `L = log D`, `0 < v ≤ 1/2`, `y ∈ I^ext`.
* The pre-convolution detector in the averaging variable is
  `F₀ y r = F_{0;ρ,j,d,γ,v}(r)` with `d = d_f(D, j, y)` and `γ = c_- / c_f(D, y)`; it is
  passed to the statements through the hypothesis `hF`.
* `∂_y^b ∂_r^ν` is `iteratedDeriv b (fun y' => iteratedDeriv ν (F₀ y') r) y`.
* Implied constants (`≪_{f,ρ,b,ν}`) are chosen after `ρ, b, ν` and before `D, j, v, y`, so
  they depend on `f`, the averaging parameters, `ρ`, `b`, `ν` only.
* Bounds on absolute integrals are stated in `ℝ≥0∞` (`lintegral`), so that they assert
  finiteness of the integral and not only a bound for a possibly non-integrable integrand.

## Main results

* `lintegral_gammaError_central_le`: the central contribution.
* `lintegral_gammaError_leftTail_le`: the left tail.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.5 (Gamma integration: the local
  region and both tails).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ## Private machinery -/

/-- The central radius is nonnegative and at most `1/32`. -/
private lemma centralRadius_mem {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    0 ≤ centralRadius ρ ∧ centralRadius ρ ≤ 1 / 32 := by
  have h1 : orderFraction ≤ 1 := by unfold orderFraction; norm_num
  unfold centralRadius coefficientRadius
  refine ⟨by positivity, ?_⟩
  have : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  linarith

/-- The uniform data along the averaging variable: the displacement curve is smooth on an open
neighbourhood of `y`, the displacement is bounded, the slope and cutoff ratio lie in
`[4/5, 5/4]`, and the derivatives of the displacement are bounded by powers of one constant. -/
private theorem averaging_setup (f : HolomorphicNewform) {ae a₀ af : ℝ} (hae : 0 < ae)
    (ha₀ : 0 < a₀) :
    ∃ D₀ M : ℝ, 0 < M ∧ ∀ b : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∃ V : Set ℝ, IsOpen V ∧ ContDiffOn ℝ (⊤ : ℕ∞) (conductorDisplacement f D j) V ∧
        (∀ z ∈ V, (j : ℝ) + conductorDisplacement f D j z ≠ 0) ∧ y ∈ V ∧
        ContinuousAt (cutoffScaleRatio f D a₀) y ∧
        |conductorDisplacement f D j y| ≤ M ∧
        4 * (j : ℝ) / 5 ≤ j + conductorDisplacement f D j y ∧
        (j : ℝ) + conductorDisplacement f D j y ≤ 5 * (j : ℝ) / 4 ∧
        4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4 ∧
        4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4 ∧
        (∀ i, 1 ≤ i → i ≤ b → ‖iteratedDeriv i (conductorDisplacement f D j) y‖ ≤ K ^ i) ∧
        0 < modelShift D j ∧ modelShift D j ≤ 1 / 32 ∧ (0 : ℝ) < j := by
  classical
  obtain ⟨D₁, hpd⟩ := exists_norm_iteratedDeriv_parameters_le f (af := af) hae ha₀
  obtain ⟨D₂, hβ⟩ := envelopeSlope_mem_Icc f (af := af) hae
  obtain ⟨D₃, hγr⟩ := cutoffScaleRatio_mem_Icc f (af := af) hae ha₀
  choose Cf hCf using hpd
  refine ⟨max D₁ (max D₂ D₃), |Cf 0| + 1, by positivity, ?_⟩
  intro b
  set K : ℝ := 1 + ∑ i ∈ Finset.range (b + 1), |Cf i| with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ i ∈ Finset.range (b + 1), |Cf i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  refine ⟨K, hK1, ?_⟩
  intro D hD j hj hjL y hy1 hy2
  have hD1 : D₁ ≤ D := (le_max_left _ _).trans hD
  have hD2 : D₂ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hD3 : D₃ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have hy : y ∈ Icc ae af := ⟨hy1, hy2⟩
  have hjpos : (0 : ℝ) < j := by
    have : 1 ≤ initialDerivativeOrder f := by unfold initialDerivativeOrder; omega
    exact_mod_cast (show 0 < j by omega)
  have hL : 0 < logScale D := by linarith
  have hδ : 0 < modelShift D j := div_pos hjpos hL
  have hδ' : modelShift D j ≤ 1 / 32 := by
    unfold modelShift
    rw [div_le_iff₀ hL]
    linarith
  obtain ⟨hβ1, hβ2⟩ := hβ D hD2 j hj hjL y hy
  obtain ⟨hγ1, hγ2⟩ := hγr D hD3 y hy
  set A : ℝ := (j : ℝ) + conductorDisplacement f D j y with hA
  have hAeq : envelopeSlope f D j y = (j : ℝ) / A := rfl
  have hApos : 0 < A := by
    by_contra hneg
    have : (j : ℝ) / A ≤ 0 := div_nonpos_of_nonneg_of_nonpos hjpos.le (not_lt.mp hneg)
    linarith
  rw [hAeq] at hβ1 hβ2
  have hA1 : 4 * (j : ℝ) / 5 ≤ A := by
    rw [div_le_iff₀ hApos] at hβ2
    linarith
  have hA2 : A ≤ 5 * (j : ℝ) / 4 := by
    rw [le_div_iff₀ hApos] at hβ1
    linarith
  -- the displacement through the logarithm of the conductor scale
  have hdisp (z : ℝ) : (j : ℝ) + conductorDisplacement f D j z =
      modelShift D j * Real.log (conductorScale f D z) := by
    unfold conductorDisplacement logConductor
    ring
  have hcs : Continuous (conductorScale f D) := by
    unfold conductorScale
    fun_prop
  set W : Set ℝ := {x : ℝ | x ≠ 0} ∩ Real.log ⁻¹' {x : ℝ | x ≠ 0} with hW
  have hWo : IsOpen W :=
    Real.continuousOn_log.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  set V : Set ℝ := conductorScale f D ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hcs
  have hyV : y ∈ V := by
    have h1 : Real.log (conductorScale f D y) ≠ 0 := by
      intro h0
      have := hdisp y
      rw [h0, mul_zero] at this
      linarith
    refine ⟨?_, h1⟩
    intro h0
    apply h1
    rw [show conductorScale f D y = 0 from h0, Real.log_zero]
  have hdC : ContDiffOn ℝ (⊤ : ℕ∞) (conductorDisplacement f D j) V := by
    have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.log (conductorScale f D z)) V := by
      refine Real.contDiffOn_log.comp ?_ (fun z hz => hz.1)
      unfold conductorScale
      exact (contDiff_const.mul contDiff_id |>.div_const _).contDiffOn
    have : conductorDisplacement f D j = fun z =>
        modelShift D j * Real.log (conductorScale f D z) - j := by
      funext z
      unfold conductorDisplacement logConductor
      ring
    rw [this]
    exact (contDiffOn_const.mul hlog).sub contDiffOn_const
  refine ⟨V, hVo, hdC, ?_, hyV, ?_, ?_, hA1, hA2, ?_, ?_, hγ1, hγ2, ?_, hδ, hδ', hjpos⟩
  · intro z hz
    rw [hdisp]
    exact mul_ne_zero hδ.ne' hz.2
  · have hlc : ContinuousAt (logConductor f D) y := by
      unfold logConductor
      exact (Real.continuousAt_log hyV.1).comp hcs.continuousAt
    have hne : logConductor f D y ≠ 0 := hyV.2
    unfold cutoffScaleRatio
    exact continuousAt_const.div hlc hne
  · have h0 := hCf 0 D hD1 j hjL y hy
    simp only [iteratedDeriv_zero] at h0
    have : |conductorDisplacement f D j y| ≤ Cf 0 := by
      have := norm_nonneg (cutoffScaleRatio f D a₀ y)
      rw [Real.norm_eq_abs] at h0
      linarith
    linarith [le_abs_self (Cf 0)]
  · rw [hAeq]; linarith
  · rw [hAeq]; linarith
  · intro i hi hib
    have h := hCf i D hD1 j hjL y hy
    have hle : |Cf i| ≤ K := by
      have := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (b + 1)) => abs_nonneg (Cf k))
        (show i ∈ Finset.range (b + 1) by simp; omega)
      linarith
    have hKi : K ≤ K ^ i := le_self_pow₀ hK1 (by omega)
    have := norm_nonneg (iteratedDeriv i (fun y' => cutoffScaleRatio f D a₀ y') y)
    calc ‖iteratedDeriv i (conductorDisplacement f D j) y‖ ≤ Cf i := by linarith
      _ ≤ |Cf i| := le_abs_self _
      _ ≤ K := hle
      _ ≤ K ^ i := hKi

open AnalyticRankExpDecay.Detector in
/-- The averaging chain rule at one point, for the actual error. -/
private theorem pointwise_chain {ρ v r : ℝ} {j b ν : ℕ} {d γ : ℝ → ℝ} {V : Set ℝ}
    {y K C : ℝ} (hV : IsOpen V) (hd : ContDiffOn ℝ (⊤ : ℕ∞) d V)
    (hA : ∀ z ∈ V, (j : ℝ) + d z ≠ 0) (hy : y ∈ V) (hγ : ContinuousAt γ y)
    (hvg : 0 < v * γ y) (hs : v * γ y < 1 - r / (j + d y))
    (hK : ∀ i, 1 ≤ i → i ≤ b → ‖iteratedDeriv i d y‖ ≤ K ^ i)
    (hC : ∀ a ≤ b,
      ‖iteratedDeriv a (fun e => iteratedDeriv ν (fun t => analyticError ρ j (e, t)) r) (d y)‖ ≤
        C) :
    ‖iteratedDeriv b (fun z => iteratedDeriv ν
        (fun t => preGammaDetector ρ j (d z) (γ z) v t - ((Real.exp (-t) : ℝ) : ℂ)) r) y‖ ≤
      (b.factorial : ℝ) * C * K ^ b := by
  rw [preGammaDetector_curve_iteratedDeriv_eq ((hd.contDiffAt (hV.mem_nhds hy)).continuousAt)
    hγ (hA y hy) hvg hs]
  exact norm_iteratedDeriv_curve_le (analyticError_contDiffOn ρ j) ν b r hV hd hA hy hC hK

/-- Constants come out of the nested lintegrals. -/
private lemma lintegral_nested_const_mul {μ : Measure ℝ} {S : Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (g : ℝ → ℝ → ℝ) :
    ∫⁻ t in S, ∫⁻ x, ENNReal.ofReal (c * g t x) ∂μ =
      ENNReal.ofReal c * ∫⁻ t in S, ∫⁻ x, ENNReal.ofReal (g t x) ∂μ := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Central contribution after Gamma integration: the integral over `t ≥ -2`, `x > 0` and
`|t - δ log x| ≤ T_ρ j` of the absolute mixed pre-convolution error
`|∂_y^b ∂_r^ν (F₀(r) - e^{-r})|_{r = t - δ log x}|`, weighted by `e^{t/2} dt dμ_κ(x)`, is
`O_{f,ρ,b,ν}(e^{-ρ j / 2})`. -/
theorem lintegral_gammaError_central_le (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ F₀ : ℝ → ℝ → ℂ,
        (∀ y' r, F₀ y' r = preGammaDetector ρ j (conductorDisplacement f D j y')
          (cutoffScaleRatio f D a₀ y') v r) →
        ∫⁻ t in Ici (-2 : ℝ),
          ∫⁻ x in {x : ℝ | 0 < x ∧ |t - modelShift D j * Real.log x| ≤ centralRadius ρ * j},
            ENNReal.ofReal (Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' => iteratedDeriv ν
                (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ))
                (t - modelShift D j * Real.log x)) y‖)
            ∂(gammaMeasure (halfWeight f)) ≤
          ENNReal.ofReal (C * Real.exp (-ρ * j / 2)) := by
  classical
  obtain ⟨Ds, M, hM, hset⟩ := averaging_setup f hae (by linarith : 0 < a₀)
  obtain ⟨Dc, hcoarse⟩ := lintegral_gammaError_le f hae hea ha haf
  refine ⟨max Ds Dc, ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  obtain ⟨K, hK1, hK⟩ := hset b
  obtain ⟨Cco, hCco⟩ := hcoarse ρ hρ hρϱ b ν hb hν
  choose Js Cs hCs hce using fun a => iteratedDeriv_preGammaDetector_sub_exp_le hM hρ hρϱ a ν
  set J : ℕ := (Finset.range (b + 1)).sup Js with hJ
  set Csum : ℝ := ∑ a ∈ Finset.range (b + 1), Cs a with hCsum
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg (fun a _ => (hCs a).le)
  have hCsle (a : ℕ) (ha : a ≤ b) : Cs a ≤ Csum :=
    Finset.single_le_sum (fun k (_ : k ∈ Finset.range (b + 1)) => (hCs k).le)
      (show a ∈ Finset.range (b + 1) by simp; omega)
  have hJle (a : ℕ) (ha : a ≤ b) : Js a ≤ J :=
    Finset.le_sup (f := Js) (show a ∈ Finset.range (b + 1) by simp; omega)
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  obtain ⟨Kg, hKg, hgamma⟩ := Detector.lintegral_gamma_exp_envelope_uniform hκ
  set Aloc : ℝ := (b.factorial : ℝ) * Csum * K ^ b with hAloc
  have hAloc0 : 0 ≤ Aloc := by positivity
  set Hc : ℝ := max Cco 0 * Real.exp ((|envelopeCost ρ| + ρ / 2) * J) with hHc
  have hHc0 : 0 ≤ Hc := by positivity
  obtain ⟨hT0, hT1⟩ := centralRadius_mem hρ hρϱ
  refine ⟨Aloc * Kg + Hc, ?_⟩
  intro D hD j hj hjL v hv hv' y hy1 hy2 F₀ hF
  have hDs : Ds ≤ D := (le_max_left _ _).trans hD
  have hDc : Dc ≤ D := (le_max_right _ _).trans hD
  by_cases hjJ : J ≤ j
  · obtain ⟨V, hVo, hdC, hAV, hyV, hγc, hdM, hA1, hA2, hβ1, hβ2, hγ1, hγ2, hjet, hδ, hδ', hjpos⟩ :=
      hK D hDs j hj hjL y hy1 hy2
    set δ := modelShift D j
    set d := conductorDisplacement f D j
    set γ := cutoffScaleRatio f D a₀
    set E : ℝ := Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) with hE
    have hE0 : 0 < E := Real.exp_pos _
    -- pointwise bound on the central region
    have hpt : ∀ r : ℝ, |r| ≤ centralRadius ρ * j →
        ‖iteratedDeriv b (fun y' => iteratedDeriv ν
          (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ)) r) y‖ ≤
          (Aloc * E) * Real.exp (-1 * r) := by
      intro r hr
      simp only [hF]
      have hApos : (0 : ℝ) < j + d y := by linarith
      have hvg : 0 < v * γ y := mul_pos hv (by linarith)
      have hs : v * γ y < 1 - r / (j + d y) := by
        have hvg' : v * γ y ≤ 5 / 8 := by nlinarith
        have hr' := (abs_le.mp hr).2
        have : r / (j + d y) < 3 / 8 := by
          rw [div_lt_iff₀ hApos]
          nlinarith
        linarith
      have h := pointwise_chain (ρ := ρ) (ν := ν) hVo hdC hAV hyV hγc hvg hs hjet
        (C := Csum * E * Real.exp (-r)) (fun a ha => by
          rw [← Detector.preGammaDetector_fixed_iteratedDeriv_eq (hAV y hyV) hvg hs]
          refine (hce a j ((hJle a ha).trans hjJ) (d y) (γ y) v r hdM hγ1 hγ2 hv hv' hr).trans ?_
          gcongr
          exact hCsle a ha)
      refine h.trans (le_of_eq ?_)
      rw [hAloc]
      ring_nf
    -- integrate
    have hmeas (t : ℝ) : MeasurableSet
        {x : ℝ | 0 < x ∧ |t - δ * Real.log x| ≤ centralRadius ρ * j} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le (f := fun x : ℝ => |t - δ * Real.log x|)
          (continuous_abs.measurable.comp
            (measurable_const.sub (measurable_const.mul Real.measurable_log)))
          measurable_const)
    calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x, ENNReal.ofReal ((Aloc * E) *
            (Real.exp (t / 2) * Real.exp (-1 * (t - δ * Real.log x))))
            ∂(gammaMeasure (halfWeight f)) := by
          apply lintegral_mono
          intro t
          refine (setLIntegral_mono' (hmeas t) (fun x hx => ?_)).trans
            (setLIntegral_le_lintegral _ _)
          apply ENNReal.ofReal_le_ofReal
          have := hpt _ hx.2
          calc Real.exp (t / 2) * _ ≤ Real.exp (t / 2) *
                ((Aloc * E) * Real.exp (-1 * (t - δ * Real.log x))) :=
                mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
            _ = _ := by ring
      _ = ENNReal.ofReal (Aloc * E) * ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x, ENNReal.ofReal
            (Real.exp (t / 2) * Real.exp (-1 * (t - δ * Real.log x)))
            ∂(gammaMeasure (halfWeight f)) :=
          lintegral_nested_const_mul (by positivity) _
      _ ≤ ENNReal.ofReal (Aloc * E) * ENNReal.ofReal Kg := by
          gcongr
          exact hgamma 1 ⟨le_rfl, by norm_num⟩ δ ⟨hδ.le, hδ'⟩
      _ = ENNReal.ofReal (Aloc * E * Kg) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((Aloc * Kg + Hc) * Real.exp (-ρ * j / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hlog : 1 ≤ Real.log 4 := by
            have heq : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_gt_d9]
          have hEle : E ≤ Real.exp (-ρ * j / 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log 4 - 1) (mul_nonneg hρ.le hjpos.le)]
          calc Aloc * E * Kg = Aloc * Kg * E := by ring
            _ ≤ Aloc * Kg * Real.exp (-ρ * j / 2) := by gcongr
            _ ≤ (Aloc * Kg + Hc) * Real.exp (-ρ * j / 2) := by gcongr; linarith
  · -- finitely many initial orders: the coarse bound
    have hjJ' : (j : ℝ) ≤ J := by exact_mod_cast (not_le.mp hjJ).le
    calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' => iteratedDeriv ν
                (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ))
                (t - modelShift D j * Real.log x)) y‖)
            ∂(gammaMeasure (halfWeight f)) := by
          apply lintegral_mono
          intro t
          exact lintegral_mono_set (fun x hx => hx.1)
      _ ≤ ENNReal.ofReal (Cco * Real.exp (envelopeCost ρ * j)) :=
          hCco D hDc j hj hjL v hv hv' y hy1 hy2 F₀ hF
      _ ≤ ENNReal.ofReal ((Aloc * Kg + Hc) * Real.exp (-ρ * j / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have hexp : Real.exp (envelopeCost ρ * j) ≤
              Real.exp ((|envelopeCost ρ| + ρ / 2) * J) * Real.exp (-ρ * j / 2) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h1 : envelopeCost ρ * j ≤ |envelopeCost ρ| * j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg j)
            have h2 : |envelopeCost ρ| * j ≤ |envelopeCost ρ| * J :=
              mul_le_mul_of_nonneg_left hjJ' (abs_nonneg _)
            have h3 : ρ / 2 * j ≤ ρ / 2 * J := mul_le_mul_of_nonneg_left hjJ' (by positivity)
            have h4 : (|envelopeCost ρ| + ρ / 2) * (J : ℝ) + -ρ * j / 2 =
                |envelopeCost ρ| * J + (ρ / 2 * J - ρ / 2 * j) := by ring
            rw [h4]
            linarith
          have hmax : Cco ≤ max Cco 0 := le_max_left _ _
          have hm0 : 0 ≤ max Cco 0 := le_max_right _ _
          have hE1 : 0 ≤ Real.exp (envelopeCost ρ * j) := (Real.exp_pos _).le
          have hAK : 0 ≤ Aloc * Kg := mul_nonneg hAloc0 hKg.le
          have hX : 0 ≤ Real.exp (-ρ * j / 2) := (Real.exp_pos _).le
          calc Cco * Real.exp (envelopeCost ρ * j) ≤ max Cco 0 * Real.exp (envelopeCost ρ * j) :=
                mul_le_mul_of_nonneg_right hmax hE1
            _ ≤ max Cco 0 * (Real.exp ((|envelopeCost ρ| + ρ / 2) * J) *
                Real.exp (-ρ * j / 2)) := mul_le_mul_of_nonneg_left hexp hm0
            _ = Hc * Real.exp (-ρ * j / 2) := by rw [hHc, mul_assoc]
            _ ≤ (Aloc * Kg + Hc) * Real.exp (-ρ * j / 2) :=
                mul_le_mul_of_nonneg_right (by linarith) hX

/-- Left tail after Gamma integration: the corresponding absolute error integral over
`t ≥ -2` and `t - δ log x < -T_ρ j` is `O_{f,ρ,b,ν}(e^{-ρ j / 2})`. -/
theorem lintegral_gammaError_leftTail_le (f : HolomorphicNewform) {ae a₀ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ F₀ : ℝ → ℝ → ℂ,
        (∀ y' r, F₀ y' r = preGammaDetector ρ j (conductorDisplacement f D j y')
          (cutoffScaleRatio f D a₀ y') v r) →
        ∫⁻ t in Ici (-2 : ℝ),
          ∫⁻ x in {x : ℝ | 0 < x ∧ t - modelShift D j * Real.log x < -(centralRadius ρ * j)},
            ENNReal.ofReal (Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' => iteratedDeriv ν
                (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ))
                (t - modelShift D j * Real.log x)) y‖)
            ∂(gammaMeasure (halfWeight f)) ≤
          ENNReal.ofReal (C * Real.exp (-ρ * j / 2)) := by
  classical
  obtain ⟨Ds, M, hM, hset⟩ := averaging_setup f hae (by linarith : 0 < a₀)
  refine ⟨Ds, ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  obtain ⟨K, hK1, hK⟩ := hset b
  have hge : ∀ a : ℕ, ∃ C : ℝ, 0 < C ∧ (a ≤ b → ∀ (f : HolomorphicNewform) (j : ℕ),
      initialDerivativeOrder f ≤ j →
      ∀ d γ v r : ℝ, |d| ≤ M → 4 * (j : ℝ) / 5 ≤ j + d → (j : ℝ) + d ≤ 5 * (j : ℝ) / 4 →
        4 / 5 ≤ γ → γ ≤ 5 / 4 → 0 < v → v ≤ 1 / 2 →
          ‖iteratedDeriv a (fun d' : ℝ => iteratedDeriv 0 (fun γ' : ℝ =>
              iteratedDeriv ν (fun r' : ℝ => preGammaDetector ρ j d' γ' v r') r) γ) d‖ ≤
            C * Real.exp (envelopeCost ρ * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d)))) := by
    intro a
    by_cases hab : a ≤ b
    · obtain ⟨C, hC, h⟩ := iteratedDeriv_preGammaDetector_le hρ hρϱ a 0 ν (by omega)
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hab⟩
  choose Ce hCe hce using hge
  set Cenv : ℝ := ∑ a ∈ Finset.range (b + 1), Ce a with hCenv
  have hCenv0 : 0 ≤ Cenv := Finset.sum_nonneg (fun a _ => (hCe a).le)
  have hCele (a : ℕ) (ha : a ≤ b) : Ce a ≤ Cenv :=
    Finset.single_le_sum (fun k (_ : k ∈ Finset.range (b + 1)) => (hCe k).le)
      (show a ∈ Finset.range (b + 1) by simp; omega)
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  obtain ⟨Kg, hKg, hgamma⟩ := Detector.lintegral_gamma_exp_envelope_uniform hκ
  obtain ⟨hT0, hT1⟩ := centralRadius_mem hρ hρϱ
  have hcost := envelopeCost_le_centralRadius_div_ten hρ hρϱ
  have hrate := half_rho_le_centralRadius_div_five hρ hρϱ
  set P : ℝ := (b.factorial : ℝ) * K ^ b with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨P * (Cenv + 1) * Kg, ?_⟩
  intro D hD j hj hjL v hv hv' y hy1 hy2 F₀ hF
  obtain ⟨V, hVo, hdC, hAV, hyV, hγc, hdM, hA1, hA2, hβ1, hβ2, hγ1, hγ2, hjet, hδ, hδ', hjpos⟩ :=
    hK D hD j hj hjL y hy1 hy2
  set δ := modelShift D j
  set d := conductorDisplacement f D j
  set γ := cutoffScaleRatio f D a₀
  set β := envelopeSlope f D j y with hβdef
  set T := centralRadius ρ
  have hβeq : β = (j : ℝ) / (j + d y) := rfl
  have hApos : (0 : ℝ) < j + d y := by linarith
  set c₁ : ℝ := P * Cenv * Real.exp (envelopeCost ρ * j) * Real.exp (-(T * j) / 2) with hc₁
  set c₂ : ℝ := P * Real.exp (-(T * j) / 2) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  -- pointwise bound on the left region
  have hpt : ∀ r : ℝ, r < -(T * j) →
      ‖iteratedDeriv b (fun y' => iteratedDeriv ν
        (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ)) r) y‖ ≤
        c₁ * Real.exp (-(β + 1 / 2) * r) + c₂ * Real.exp (-(3 / 2) * r) := by
    intro r hr
    simp only [hF]
    have hTj : 0 ≤ T * j := mul_nonneg hT0 hjpos.le
    have hr0 : r < 0 := by linarith
    have hvg : 0 < v * γ y := mul_pos hv (by linarith)
    have hs : v * γ y < 1 - r / (j + d y) := by
      have hvg' : v * γ y ≤ 5 / 8 := by nlinarith
      have : r / (j + d y) < 0 := div_neg_of_neg_of_pos hr0 hApos
      linarith
    have h := pointwise_chain (ρ := ρ) (ν := ν) hVo hdC hAV hyV hγc hvg hs hjet
      (C := Cenv * Real.exp (envelopeCost ρ * j) * Real.exp (-β * r) + Real.exp (-r))
      (fun a ha => by
        refine (Detector.norm_iteratedDeriv_analyticError_le (hAV y hyV) a ν r).trans ?_
        gcongr
        rw [← Detector.iteratedDeriv_preGammaDetector_eq_analyticMain (hAV y hyV) hvg hs]
        have h := hce a ha f j hj (d y) (γ y) v r hdM hA1 hA2 hγ1 hγ2 hv hv'
        simp only [iteratedDeriv_zero] at h
        refine h.trans ?_
        have hexp : -((j : ℝ) * r / ((j : ℝ) + d y)) = -β * r := by
          rw [hβeq]; ring
        rw [hexp]
        gcongr
        exact hCele a ha)
    refine h.trans ?_
    -- the left region gains `e^{-T j / 2}`
    have hgain : Real.exp (r / 2) ≤ Real.exp (-(T * j) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have e1 : Real.exp (-β * r) = Real.exp (-(β + 1 / 2) * r) * Real.exp (r / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-r) = Real.exp (-(3 / 2) * r) * Real.exp (r / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2, hc₁, hc₂, hP]
    have h1 : 0 ≤ Real.exp (-(β + 1 / 2) * r) := (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (-(3 / 2) * r) := (Real.exp_pos _).le
    have h3 : 0 ≤ Cenv * Real.exp (envelopeCost ρ * j) := by positivity
    have hfK : 0 ≤ (b.factorial : ℝ) * K ^ b := by positivity
    calc (b.factorial : ℝ) * (Cenv * Real.exp (envelopeCost ρ * j) *
          (Real.exp (-(β + 1 / 2) * r) * Real.exp (r / 2)) +
          Real.exp (-(3 / 2) * r) * Real.exp (r / 2)) * K ^ b
        = ((b.factorial : ℝ) * K ^ b) * ((Cenv * Real.exp (envelopeCost ρ * j) *
          Real.exp (-(β + 1 / 2) * r)) * Real.exp (r / 2) +
          Real.exp (-(3 / 2) * r) * Real.exp (r / 2)) := by ring
      _ ≤ ((b.factorial : ℝ) * K ^ b) * ((Cenv * Real.exp (envelopeCost ρ * j) *
          Real.exp (-(β + 1 / 2) * r)) * Real.exp (-(T * j) / 2) +
          Real.exp (-(3 / 2) * r) * Real.exp (-(T * j) / 2)) := by
        gcongr
      _ = _ := by ring
  -- integrate
  have hmeas (t : ℝ) : MeasurableSet
      {x : ℝ | 0 < x ∧ t - δ * Real.log x < -(T * j)} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (f := fun x : ℝ => t - δ * Real.log x)
        (measurable_const.sub (measurable_const.mul Real.measurable_log))
        measurable_const)
  have hβ1' : β + 1 / 2 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hβ2' : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmeasF (β' : ℝ) (c : ℝ) (t : ℝ) : Measurable (fun x : ℝ => ENNReal.ofReal
      (c * (Real.exp (t / 2) * Real.exp (-β' * (t - δ * Real.log x))))) := by
    apply Measurable.ennreal_ofReal
    exact measurable_const.mul (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub (measurable_const.mul Real.measurable_log)))))
  have hmeasO (β' c : ℝ) : Measurable (fun t : ℝ => ∫⁻ x, ENNReal.ofReal
      (c * (Real.exp (t / 2) * Real.exp (-β' * (t - δ * Real.log x))))
      ∂(gammaMeasure (halfWeight f))) := by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
        (c * (Real.exp (p.1 / 2) * Real.exp (-β' * (p.1 - δ * Real.log p.2))))) := by
      apply Measurable.ennreal_ofReal
      exact measurable_const.mul ((Real.measurable_exp.comp (measurable_fst.div_const 2)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub
          (measurable_const.mul (Real.measurable_log.comp measurable_snd))))))
    have : SFinite (gammaMeasure (halfWeight f)) := by unfold gammaMeasure; infer_instance
    exact hm.lintegral_prod_right'
  calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x, (ENNReal.ofReal (c₁ *
          (Real.exp (t / 2) * Real.exp (-(β + 1 / 2) * (t - δ * Real.log x)))) +
          ENNReal.ofReal (c₂ *
          (Real.exp (t / 2) * Real.exp (-(3 / 2) * (t - δ * Real.log x)))))
          ∂(gammaMeasure (halfWeight f)) := by
        apply lintegral_mono
        intro t
        refine (setLIntegral_mono' (hmeas t) (fun x hx => ?_)).trans
          (setLIntegral_le_lintegral _ _)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := hpt _ hx.2
        calc Real.exp (t / 2) * _ ≤ Real.exp (t / 2) *
              (c₁ * Real.exp (-(β + 1 / 2) * (t - δ * Real.log x)) +
                c₂ * Real.exp (-(3 / 2) * (t - δ * Real.log x))) :=
              mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
          _ = _ := by ring
    _ = (∫⁻ t in Ici (-2 : ℝ), ∫⁻ x, ENNReal.ofReal (c₁ *
          (Real.exp (t / 2) * Real.exp (-(β + 1 / 2) * (t - δ * Real.log x))))
          ∂(gammaMeasure (halfWeight f))) +
        ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x, ENNReal.ofReal (c₂ *
          (Real.exp (t / 2) * Real.exp (-(3 / 2) * (t - δ * Real.log x))))
          ∂(gammaMeasure (halfWeight f)) := by
        rw [← lintegral_add_left (hmeasO (β + 1 / 2) c₁)]
        refine lintegral_congr (fun t => ?_)
        exact lintegral_add_left (hmeasF _ _ t) _
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal Kg + ENNReal.ofReal c₂ * ENNReal.ofReal Kg := by
        rw [lintegral_nested_const_mul hc₁0, lintegral_nested_const_mul hc₂0]
        gcongr
        · exact hgamma _ hβ1' δ ⟨hδ.le, hδ'⟩
        · exact hgamma _ hβ2' δ ⟨hδ.le, hδ'⟩
    _ = ENNReal.ofReal ((c₁ + c₂) * Kg) := by
        rw [← ENNReal.ofReal_mul hc₁0, ← ENNReal.ofReal_mul hc₂0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (P * (Cenv + 1) * Kg * Real.exp (-ρ * j / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hjr := hjpos.le
        have hx1 : Real.exp (envelopeCost ρ * j) * Real.exp (-(T * j) / 2) ≤
            Real.exp (-ρ * j / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : envelopeCost ρ * j ≤ T / 10 * j := mul_le_mul_of_nonneg_right hcost hjr
          have : ρ / 2 * j ≤ T / 5 * j := mul_le_mul_of_nonneg_right hrate hjr
          have : 0 ≤ ρ * j := mul_nonneg hρ.le hjr
          linarith
        have hx2 : Real.exp (-(T * j) / 2) ≤ Real.exp (-ρ * j / 2) := by
          apply Real.exp_le_exp.mpr
          have : ρ / 2 * j ≤ T / 5 * j := mul_le_mul_of_nonneg_right hrate hjr
          have : 0 ≤ T * j := mul_nonneg hT0 hjr
          linarith
        have hc₁le : c₁ ≤ P * Cenv * Real.exp (-ρ * j / 2) := by
          rw [hc₁, mul_assoc (P * Cenv)]
          exact mul_le_mul_of_nonneg_left hx1 (by positivity)
        have hc₂le : c₂ ≤ P * Real.exp (-ρ * j / 2) := by
          rw [hc₂]
          exact mul_le_mul_of_nonneg_left hx2 hP0
        calc (c₁ + c₂) * Kg ≤ (P * Cenv * Real.exp (-ρ * j / 2) + P * Real.exp (-ρ * j / 2)) * Kg :=
              mul_le_mul_of_nonneg_right (add_le_add hc₁le hc₂le) hKg.le
          _ = P * (Cenv + 1) * Kg * Real.exp (-ρ * j / 2) := by ring

end AnalyticRankExpDecay

end
