module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.GammaDifferentiation
import AnalyticRankExpDecay.Detector.TransferLift
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The coarse Gamma-error bound and the right tail

Integrating the pointwise bound of `GammaDifferentiation` on the mixed derivatives of the error
`F₀(r) - e^{-r}` against `e^{t/2} dt dμ_κ(x)` over `t ≥ -2` gives a coarse bound for the absolute
error integral, through a separable estimate for the double integral. The decay
`e^{-β (t - δ log x)}` beyond the central radius bounds the part with `t - δ log x ≥ T_ρ j` by
`O(e^{-ρ j / 2})`.

Conventions of the statements here and in the files `GammaDifferentiation`, `GammaTails`.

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

* `lintegral_gammaError_le`: the coarse absolute Gamma-error bound.
* `lintegral_gammaError_rightTail_le`: the right tail is `O(e^{-ρ j / 2})`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.5 (Gamma integration: the local
  region and both tails).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped BigOperators ENNReal ContDiff Topology

/-! ### The absolute error integrals -/

private lemma exp_mul_log_le {h x : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 5 / 128) (hx : 0 < x) :
    Real.exp (h * Real.log x) ≤ 1 + x ^ ((5 : ℝ) / 128) := by
  rcases le_total (Real.log x) 0 with hl | hl
  · have : Real.exp (h * Real.log x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh0 hl)
    have : 0 ≤ x ^ ((5 : ℝ) / 128) := Real.rpow_nonneg hx.le _
    linarith
  · have : Real.exp (h * Real.log x) ≤ x ^ ((5 : ℝ) / 128) := by
      rw [Real.rpow_def_of_pos hx]
      apply Real.exp_le_exp.mpr
      nlinarith
    linarith

private lemma envelopeCost_nonneg {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    0 ≤ envelopeCost ρ := by
  have hρ1 : ρ ≤ 1 := by
    refine le_trans hρϱ ?_
    unfold orderFraction
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hs : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1
  have hs0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hlog : 0 ≤ Real.log (2 / Real.sqrt ρ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hs0]
    linarith
  unfold envelopeCost coefficientCost
  positivity

private lemma half_rho_le_centralRadius {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ρ / 2 ≤ centralRadius ρ / 10 := by
  have hof : orderFraction = (1 / 4096 : ℝ) ^ 2 := by
    unfold orderFraction
    norm_num
  have hs : Real.sqrt ρ ≤ 1 / 4096 := by
    rw [show (1 / 4096 : ℝ) = Real.sqrt ((1 / 4096) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hof ▸ hρϱ)
  have hs0 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  unfold centralRadius coefficientRadius
  nlinarith

/-- Coarse pointwise majorant: for `t ≥ -2`,
`e^{t/2}(K e^{-β r} + e^{-r}) ≤ (K e^{9/10} + e^{2/5}) e^{-3t/10} (1 + x^{5/128})`,
`r = t - δ log x`. -/
private lemma coarse_pointwise {β δ t x K : ℝ} (hβ0 : 4 / 5 ≤ β) (hβ1 : β ≤ 5 / 4)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 32) (hx : 0 < x) (ht : -2 ≤ t) (hK : 0 ≤ K) :
    Real.exp (t / 2) * (K * Real.exp (-(β * (t - δ * Real.log x))) +
        Real.exp (-(t - δ * Real.log x))) ≤
      (K * Real.exp (9 / 10) + Real.exp (2 / 5)) * Real.exp (-(3 / 10 * t)) *
        (1 + x ^ ((5 : ℝ) / 128)) := by
  have hX := exp_mul_log_le (h := β * δ) (mul_nonneg (by linarith) hδ0) (by nlinarith) hx
  have hY := exp_mul_log_le (h := δ) hδ0 (by linarith) hx
  have h1 : Real.exp (t / 2) * Real.exp (-(β * (t - δ * Real.log x))) ≤
      Real.exp (9 / 10) * Real.exp (-(3 / 10 * t)) * Real.exp (β * δ * Real.log x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h2 : Real.exp (t / 2) * Real.exp (-(t - δ * Real.log x)) ≤
      Real.exp (2 / 5) * Real.exp (-(3 / 10 * t)) * Real.exp (δ * Real.log x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE1 : 0 ≤ Real.exp (9 / 10) * Real.exp (-(3 / 10 * t)) := by positivity
  have hE2 : 0 ≤ Real.exp (2 / 5) * Real.exp (-(3 / 10 * t)) := by positivity
  calc Real.exp (t / 2) * (K * Real.exp (-(β * (t - δ * Real.log x))) +
        Real.exp (-(t - δ * Real.log x)))
      = K * (Real.exp (t / 2) * Real.exp (-(β * (t - δ * Real.log x)))) +
        Real.exp (t / 2) * Real.exp (-(t - δ * Real.log x)) := by ring
    _ ≤ K * (Real.exp (9 / 10) * Real.exp (-(3 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128))) +
        Real.exp (2 / 5) * Real.exp (-(3 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hX hE1)) hK)
        (h2.trans (mul_le_mul_of_nonneg_left hY hE2))
    _ = _ := by ring

/-- Right-tail pointwise majorant: for `r = t - δ log x ≥ T ≥ 0`,
`e^{t/2}(K e^{-β r} + e^{-r}) ≤ (K e^{-T/5} + e^{-2T/5}) e^{-t/10} (1 + x^{5/128})`. -/
private lemma tail_pointwise {β δ t x K T : ℝ} (hβ0 : 4 / 5 ≤ β)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 32) (hx : 0 < x) (hT : 0 ≤ T)
    (hr : T ≤ t - δ * Real.log x) (hK : 0 ≤ K) :
    Real.exp (t / 2) * (K * Real.exp (-(β * (t - δ * Real.log x))) +
        Real.exp (-(t - δ * Real.log x))) ≤
      (K * Real.exp (-(T / 5)) + Real.exp (-(2 * T / 5))) * Real.exp (-(t / 10)) *
        (1 + x ^ ((5 : ℝ) / 128)) := by
  have hX := exp_mul_log_le (h := 6 * δ / 10) (by linarith) (by linarith) hx
  have h1 : Real.exp (t / 2) * Real.exp (-(β * (t - δ * Real.log x))) ≤
      Real.exp (-(T / 5)) * Real.exp (-(t / 10)) * Real.exp (6 * δ / 10 * Real.log x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set r := t - δ * Real.log x with hrdef
    have ht : t = r + δ * Real.log x := by rw [hrdef]; ring
    rw [ht]
    nlinarith
  have h2 : Real.exp (t / 2) * Real.exp (-(t - δ * Real.log x)) ≤
      Real.exp (-(2 * T / 5)) * Real.exp (-(t / 10)) * Real.exp (6 * δ / 10 * Real.log x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set r := t - δ * Real.log x with hrdef
    have ht : t = r + δ * Real.log x := by rw [hrdef]; ring
    rw [ht]
    nlinarith
  have hE1 : 0 ≤ Real.exp (-(T / 5)) * Real.exp (-(t / 10)) := by positivity
  have hE2 : 0 ≤ Real.exp (-(2 * T / 5)) * Real.exp (-(t / 10)) := by positivity
  calc Real.exp (t / 2) * (K * Real.exp (-(β * (t - δ * Real.log x))) +
        Real.exp (-(t - δ * Real.log x)))
      = K * (Real.exp (t / 2) * Real.exp (-(β * (t - δ * Real.log x)))) +
        Real.exp (t / 2) * Real.exp (-(t - δ * Real.log x)) := by ring
    _ ≤ K * (Real.exp (-(T / 5)) * Real.exp (-(t / 10)) * (1 + x ^ ((5 : ℝ) / 128))) +
        Real.exp (-(2 * T / 5)) * Real.exp (-(t / 10)) * (1 + x ^ ((5 : ℝ) / 128)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hX hE1)) hK)
        (h2.trans (mul_le_mul_of_nonneg_left hX hE2))
    _ = _ := by ring

/-- The separable majorant integral. -/
private lemma separable_lintegral_le {κ a K : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hK : 0 ≤ K) :
    ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (K * Real.exp (-(a * t)) * (1 + x ^ ((5 : ℝ) / 128)))
        ∂(gammaMeasure κ) ≤
      ENNReal.ofReal (K * (Real.exp (2 * a) / a) *
        ∫ x in Ioi (0 : ℝ), (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure κ)) := by
  set Kμ : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure κ) with hKμ
  have hint : Integrable (fun x : ℝ => 1 + x ^ ((5 : ℝ) / 128))
      ((gammaMeasure κ).restrict (Ioi 0)) := by
    simpa using integrable_const_mul_one_add_rpow hκ 1
  have hnn : 0 ≤ᵐ[(gammaMeasure κ).restrict (Ioi 0)] fun x : ℝ => 1 + x ^ ((5 : ℝ) / 128) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 ≤ x ^ ((5 : ℝ) / 128) := Real.rpow_nonneg (le_of_lt hx) _
    change (0 : ℝ) ≤ 1 + x ^ ((5 : ℝ) / 128)
    linarith
  have hinner : ∀ t : ℝ, ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (K * Real.exp (-(a * t)) * (1 + x ^ ((5 : ℝ) / 128))) ∂(gammaMeasure κ) ≤
      ENNReal.ofReal (K * Real.exp (-(a * t))) * ENNReal.ofReal Kμ := by
    intro t
    have hc : 0 ≤ K * Real.exp (-(a * t)) := by positivity
    refine le_of_eq ?_
    calc ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (K * Real.exp (-(a * t)) * (1 + x ^ ((5 : ℝ) / 128))) ∂(gammaMeasure κ)
        = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-(a * t))) *
            ENNReal.ofReal (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure κ) := by
          apply lintegral_congr
          intro x
          rw [ENNReal.ofReal_mul hc]
      _ = ENNReal.ofReal (K * Real.exp (-(a * t))) *
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure κ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (K * Real.exp (-(a * t))) * ENNReal.ofReal Kμ := by
          rw [hKμ, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hKμ0 : 0 ≤ Kμ := integral_nonneg_of_ae hnn
  have htint : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ici (-2 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (exp_neg_integrableOn_Ioi (-2) ha)
  calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ENNReal.ofReal (K * Real.exp (-(a * t))) * ENNReal.ofReal Kμ :=
        lintegral_mono fun t => hinner t
    _ = (∫⁻ t in Ici (-2 : ℝ), ENNReal.ofReal (K * Real.exp (-a * t))) * ENNReal.ofReal Kμ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 2
        funext t
        rw [neg_mul]
    _ = ENNReal.ofReal (K * ∫ t in Ici (-2 : ℝ), Real.exp (-a * t)) * ENNReal.ofReal Kμ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (htint.const_mul K)
          (Eventually.of_forall fun t => by positivity), integral_const_mul]
    _ ≤ ENNReal.ofReal (K * (Real.exp (2 * a) / a)) * ENNReal.ofReal Kμ := by
        gcongr
        exact expNegMul_integral_Ici_le a ha
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-- Coarse absolute Gamma-error bound: for `b ≤ 32`, `ν ≤ 67`,
`∫_{-2}^∞ ∫_0^∞ e^{t/2} |∂_y^b ∂_r^ν (F₀(r) - e^{-r})|_{r = t - δ log x}| dμ_κ(x) dt
  ≪_{f,ρ,b,ν} e^{B_ρ j}`. -/
theorem lintegral_gammaError_le (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ F₀ : ℝ → ℝ → ℂ,
        (∀ y' r, F₀ y' r = preGammaDetector ρ j (conductorDisplacement f D j y')
          (cutoffScaleRatio f D a₀ y') v r) →
        ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' => iteratedDeriv ν
                (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ))
                (t - modelShift D j * Real.log x)) y‖)
            ∂(gammaMeasure (halfWeight f)) ≤
          ENNReal.ofReal (C * Real.exp (envelopeCost ρ * j)) := by
  obtain ⟨D₀, hD₀1, hRβ, hE⟩ := exists_norm_iteratedDeriv_preGammaError_le f hae hea ha haf
  refine ⟨D₀, ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  obtain ⟨C, hC0, hC⟩ := hE ρ hρ hρϱ
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  set Kμ : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure (halfWeight f))
    with hKμ
  refine ⟨(C * Real.exp (9 / 10) + Real.exp (2 / 5)) * (Real.exp (2 * (3 / 10)) / (3 / 10)) * Kμ,
    ?_⟩
  intro D hD j hj0 hj1 v hv0 hv1 y hy1 hy2 F₀ hF
  have hF' : F₀ = fun y' r => preGammaDetector ρ j (conductorDisplacement f D j y')
      (cutoffScaleRatio f D a₀ y') v r := funext fun y' => funext fun r => hF y' r
  subst hF'
  have hj1' : 1 ≤ j := le_trans (one_le_initialDerivativeOrder f) hj0
  obtain ⟨hδ0, hδ1⟩ := modelShift_nonneg_and_le hj1' hj1
  have hβ := hRβ D hD j hj0 hj1 y ⟨hy1, hy2⟩
  have hB0 := envelopeCost_nonneg hρ hρϱ
  set EB : ℝ := Real.exp (envelopeCost ρ * j) with hEB
  have hEB1 : 1 ≤ EB := Real.one_le_exp (by positivity)
  set K₀ : ℝ := (C * Real.exp (9 / 10) + Real.exp (2 / 5)) * EB with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (K₀ * Real.exp (-(3 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128)))
          ∂(gammaMeasure (halfWeight f)) := by
        apply setLIntegral_mono' measurableSet_Ici
        intro t ht
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        have hpt := hC b ν hb hν D hD j hj0 hj1 v hv0 hv1 y ⟨hy1, hy2⟩
          (t - modelShift D j * Real.log x)
        calc Real.exp (t / 2) * ‖iteratedDeriv b (fun y' => iteratedDeriv ν
              (fun r => preGammaDetector ρ j (conductorDisplacement f D j y')
                (cutoffScaleRatio f D a₀ y') v r - ((Real.exp (-r) : ℝ) : ℂ))
              (t - modelShift D j * Real.log x)) y‖
            ≤ Real.exp (t / 2) * (C * EB * Real.exp (-(envelopeSlope f D j y *
                (t - modelShift D j * Real.log x))) +
                Real.exp (-(t - modelShift D j * Real.log x))) :=
              mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
          _ ≤ (C * EB * Real.exp (9 / 10) + Real.exp (2 / 5)) * Real.exp (-(3 / 10 * t)) *
              (1 + x ^ ((5 : ℝ) / 128)) :=
              coarse_pointwise hβ.1 hβ.2 hδ0 hδ1 hx ht (by positivity)
          _ ≤ K₀ * Real.exp (-(3 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128)) := by
              have hx0 : 0 ≤ x ^ ((5 : ℝ) / 128) := Real.rpow_nonneg (le_of_lt hx) _
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [hK₀]
              have : Real.exp (2 / 5) ≤ Real.exp (2 / 5) * EB :=
                le_mul_of_one_le_right (Real.exp_pos _).le hEB1
              nlinarith [Real.exp_pos (9 / 10 : ℝ)]
    _ ≤ ENNReal.ofReal (K₀ * (Real.exp (2 * (3 / 10)) / (3 / 10)) * Kμ) :=
        separable_lintegral_le hκ (by norm_num) hK₀0
    _ = _ := by
        congr 1
        rw [hK₀]
        ring

/-- Right tail after Gamma integration: the absolute mixed error integral over `t ≥ -2`,
`x > 0` and `t - δ log x ≥ T_ρ j` is `O_{f,ρ,b,ν}(e^{-ρ j / 2})`. -/
theorem lintegral_gammaError_rightTail_le (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ F₀ : ℝ → ℝ → ℂ,
        (∀ y' r, F₀ y' r = preGammaDetector ρ j (conductorDisplacement f D j y')
          (cutoffScaleRatio f D a₀ y') v r) →
        ∫⁻ t in Ici (-2 : ℝ),
          ∫⁻ x in {x : ℝ | 0 < x ∧ centralRadius ρ * j ≤ t - modelShift D j * Real.log x},
            ENNReal.ofReal (Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' => iteratedDeriv ν
                (fun r => F₀ y' r - ((Real.exp (-r) : ℝ) : ℂ))
                (t - modelShift D j * Real.log x)) y‖)
            ∂(gammaMeasure (halfWeight f)) ≤
          ENNReal.ofReal (C * Real.exp (-ρ * j / 2)) := by
  obtain ⟨D₀, hD₀1, hRβ, hE⟩ := exists_norm_iteratedDeriv_preGammaError_le f hae hea ha haf
  refine ⟨D₀, ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  obtain ⟨C, hC0, hC⟩ := hE ρ hρ hρϱ
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  set Kμ : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x ^ ((5 : ℝ) / 128)) ∂(gammaMeasure (halfWeight f))
    with hKμ
  refine ⟨(C + 1) * (Real.exp (2 * (1 / 10)) / (1 / 10)) * Kμ, ?_⟩
  intro D hD j hj0 hj1 v hv0 hv1 y hy1 hy2 F₀ hF
  have hF' : F₀ = fun y' r => preGammaDetector ρ j (conductorDisplacement f D j y')
      (cutoffScaleRatio f D a₀ y') v r := funext fun y' => funext fun r => hF y' r
  subst hF'
  have hj1' : 1 ≤ j := le_trans (one_le_initialDerivativeOrder f) hj0
  obtain ⟨hδ0, hδ1⟩ := modelShift_nonneg_and_le hj1' hj1
  have hβ := hRβ D hD j hj0 hj1 y ⟨hy1, hy2⟩
  set EB : ℝ := Real.exp (envelopeCost ρ * j) with hEB
  have hT0 : 0 ≤ centralRadius ρ := by
    unfold centralRadius coefficientRadius; positivity
  have hBT := envelopeCost_le_centralRadius_div_ten hρ hρϱ
  have hρT := half_rho_le_centralRadius hρ hρϱ
  have hj0' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : EB * Real.exp (-(centralRadius ρ * j / 5)) ≤ Real.exp (-ρ * j / 2) := by
    rw [hEB, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have e2 : Real.exp (-(2 * (centralRadius ρ * j) / 5)) ≤ Real.exp (-ρ * j / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  set K₁ : ℝ := (C + 1) * Real.exp (-ρ * j / 2) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  calc _ ≤ ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (K₁ * Real.exp (-(1 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128)))
          ∂(gammaMeasure (halfWeight f)) := by
        apply setLIntegral_mono' measurableSet_Ici
        intro t _
        have hmeas : MeasurableSet {x : ℝ | 0 < x ∧
            centralRadius ρ * j ≤ t - modelShift D j * Real.log x} :=
          (measurableSet_lt measurable_const measurable_id).inter
            (measurableSet_le measurable_const
              (measurable_const.sub (measurable_const.mul Real.measurable_log)))
        refine le_trans (setLIntegral_mono' hmeas ?_) (lintegral_mono_set (fun x hx => hx.1))
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        have hpt := hC b ν hb hν D hD j hj0 hj1 v hv0 hv1 y ⟨hy1, hy2⟩
          (t - modelShift D j * Real.log x)
        have hx0 : 0 ≤ x ^ ((5 : ℝ) / 128) := Real.rpow_nonneg (le_of_lt hx.1) _
        calc Real.exp (t / 2) * ‖iteratedDeriv b (fun y' => iteratedDeriv ν
              (fun r => preGammaDetector ρ j (conductorDisplacement f D j y')
                (cutoffScaleRatio f D a₀ y') v r - ((Real.exp (-r) : ℝ) : ℂ))
              (t - modelShift D j * Real.log x)) y‖
            ≤ Real.exp (t / 2) * (C * EB * Real.exp (-(envelopeSlope f D j y *
                (t - modelShift D j * Real.log x))) +
                Real.exp (-(t - modelShift D j * Real.log x))) :=
              mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
          _ ≤ (C * EB * Real.exp (-(centralRadius ρ * j / 5)) +
                Real.exp (-(2 * (centralRadius ρ * j) / 5))) * Real.exp (-(t / 10)) *
              (1 + x ^ ((5 : ℝ) / 128)) :=
              tail_pointwise hβ.1 hδ0 hδ1 hx.1 (mul_nonneg hT0 hj0') hx.2 (by positivity)
          _ ≤ K₁ * Real.exp (-(1 / 10 * t)) * (1 + x ^ ((5 : ℝ) / 128)) := by
              have ht10 : -(t / 10) = -(1 / 10 * t) := by ring
              rw [ht10]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [hK₁]
              have := mul_le_mul_of_nonneg_left e1 hC0.le
              nlinarith
    _ ≤ ENNReal.ofReal (K₁ * (Real.exp (2 * (1 / 10)) / (1 / 10)) * Kμ) :=
        separable_lintegral_le hκ (by norm_num) hK₁0
    _ = _ := by
        congr 1
        rw [hK₁]
        ring

end AnalyticRankExpDecay

end
