module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Profile identities for the band norm

The band norm compares the polynomial profiles `W^P_{v,j}(c, n)` at the two edges `u = u_i`,
`w = w_i` of a band. This file proves the analytic facts shared by the model and the actual band
norm: measurability and boundedness of the model evaluations `ω ↦ 𝒫(a, ξ_ω)` and
`ω ↦ L(f, s, ξ_ω)`, the model `L²` norm in terms of `eLpNorm`, integrability against the Gamma
measure `γ_κ`, and the Fourier representation of the profile difference through the band kernel
`k = bandKernel`,
`W^P_{w,j} - W^P_{u,j} = (2π)⁻¹ ∫ k̂(t) e^{(α + it)(c - log n)} ∫ x^{α + it} dγ_κ(x) dt`.
It closes with the elementary geometry of an admissible band.

## Main results

* `lintegral_sq_norm_integral_mul_le`: Minkowski's inequality for `ω ↦ ∫ h(t) F(t, ω) dt`.
* `modelNorm_two_le_of_lintegral`, `eLpNorm_two_eq_modelNorm`: the model `L²` norm through the
  lower Lebesgue integral and through `eLpNorm`.
* `integrable_bandKernel`: the band kernel is integrable (continuous with compact support).
* `polynomialProfile_sub_eq_fourier`: the Fourier representation of the profile difference.
* `modelBandData_band_bounds`: `0 < u_i ≤ b`, `u_i / 2 ≤ w_i < u_i` and `v_* ≤ w_i` on an
  admissible band.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Minkowski's inequality in `L²` -/

/-- **Minkowski's inequality in `L²`.** If `‖F(t, ·)‖_{L²(μ)} ≤ b(t)` for every `t`, then
`‖ω ↦ ∫ h(t) F(t, ω) dt‖²_{L²(μ)} ≤ (∫ |h(t)| b(t) dt)²`. -/
theorem lintegral_sq_norm_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ]
    (h : ℝ → ℂ) (b : ℝ → ℝ) (hb : ∀ t, 0 < b t) (hbm : Measurable b) (hhm : Measurable h)
    (hhb : Integrable (fun t => ‖h t‖ * b t))
    (F : ℝ → Ω → ℂ) (hF : Measurable (Function.uncurry F))
    (hFb : ∀ t, ∫⁻ ω, ENNReal.ofReal (‖F t ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (b t ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (‖∫ t, h t * F t ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((∫ t, ‖h t‖ * b t) ^ 2) := by
  set X : ENNReal := ∫⁻ t, ENNReal.ofReal (‖h t‖ * b t) with hX
  have hXeq : X = ENNReal.ofReal (∫ t, ‖h t‖ * b t) := by
    rw [hX, ofReal_integral_eq_lintegral_ofReal hhb
      (Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (hb t).le)]
  have hFm : ∀ ω, Measurable fun t => F t ω := fun ω =>
    hF.comp (measurable_id.prodMk measurable_const)
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ ω, ENNReal.ofReal (‖∫ t, h t * F t ω‖ ^ 2) ≤
      X * ∫⁻ t, ENNReal.ofReal (‖h t‖ / b t * ‖F t ω‖ ^ 2) := by
    intro ω
    have h1 : ENNReal.ofReal ‖∫ t, h t * F t ω‖ ≤ ∫⁻ t, ENNReal.ofReal (‖h t‖ * ‖F t ω‖) := by
      rw [ofReal_norm]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      congr 1; funext t
      rw [← ofReal_norm, norm_mul]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.two_two)
      (f := fun t => ENNReal.ofReal (Real.sqrt (‖h t‖ * b t)))
      (g := fun t => ENNReal.ofReal (Real.sqrt (‖h t‖ / b t) * ‖F t ω‖))
      (by fun_prop) (by
        exact (ENNReal.measurable_ofReal.comp
          (((hhm.norm.div hbm).sqrt).mul (hFm ω).norm)).aemeasurable)
    have hfg : ∀ t, ((fun t => ENNReal.ofReal (Real.sqrt (‖h t‖ * b t))) *
        (fun t => ENNReal.ofReal (Real.sqrt (‖h t‖ / b t) * ‖F t ω‖))) t =
        ENNReal.ofReal (‖h t‖ * ‖F t ω‖) := by
      intro t
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc, ← Real.sqrt_mul
        (mul_nonneg (norm_nonneg _) (hb t).le)]
      congr 2
      have hbt := (hb t).ne'
      rw [show ‖h t‖ * b t * (‖h t‖ / b t) = ‖h t‖ * ‖h t‖ by field_simp]
      exact Real.sqrt_mul_self (norm_nonneg _)
    simp_rw [hfg] at hcs
    have hf2 : ∀ t, ENNReal.ofReal (Real.sqrt (‖h t‖ * b t)) ^ (2 : ℝ) =
        ENNReal.ofReal (‖h t‖ * b t) := by
      intro t
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sq_sqrt (mul_nonneg (norm_nonneg _) (hb t).le)]
    have hg2 : ∀ t, ENNReal.ofReal (Real.sqrt (‖h t‖ / b t) * ‖F t ω‖) ^ (2 : ℝ) =
        ENNReal.ofReal (‖h t‖ / b t * ‖F t ω‖ ^ 2) := by
      intro t
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        Real.sq_sqrt (div_nonneg (norm_nonneg _) (hb t).le)]
    simp_rw [hf2, hg2] at hcs
    have hsq := pow_le_pow_left₀ (by simp) (h1.trans hcs) 2
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    refine hsq.trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    simp only [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (by rw [hXeq]; exact ENNReal.ofReal_ne_top)]
  have hmeas : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
      ENNReal.ofReal (‖h t‖ / b t * ‖F t ω‖ ^ 2)) := by
    have : Measurable fun p : Ω × ℝ => F p.2 p.1 := hF.comp measurable_swap
    exact ENNReal.measurable_ofReal.comp
      (((hhm.norm.div hbm).comp measurable_snd).mul (this.norm.pow_const 2))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hin : ∀ t, ∫⁻ ω, ENNReal.ofReal (‖h t‖ / b t * ‖F t ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (‖h t‖ * b t) := by
    intro t
    simp_rw [ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (hb t).le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hFb t)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (hb t).le)]
    congr 1
    have := (hb t).ne'
    field_simp
  refine (mul_le_mul' le_rfl (lintegral_mono hin)).trans (le_of_eq ?_)
  rw [← hX, hXeq, ← ENNReal.ofReal_mul (integral_nonneg fun t =>
    mul_nonneg (norm_nonneg _) (hb t).le), sq]

/-! ### Evaluations at the prime model -/

private theorem measurable_prefixEuler_decodePrimeState (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ)
    (x : ℝ) (s : ℂ) :
    Measurable fun ω : ℕ → Fin 3 => prefixEuler f S eta (decodePrimeState ω) x s := by
  unfold prefixEuler finiteEuler finiteGoodEuler
  refine measurable_const.mul (Finset.measurable_prod _ fun p _ => ?_)
  exact (((reciprocalLocalPolynomial f p).continuous.measurable.comp
    ((measurable_decodePrimeState_apply p).mul measurable_const))).inv

/-- The model `L`-value `ω ↦ L(f, s, ξ_ω)` is measurable in the prime-model state. -/
theorem measurable_modelL_decodePrimeState (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (s : ℂ) :
    Measurable fun ω : ℕ → Fin 3 => modelL f S eta (decodePrimeState ω) s := by
  unfold modelL
  have hm : ∀ T : ℕ, Measurable fun ω : ℕ → Fin 3 =>
      prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s :=
    fun T => measurable_prefixEuler_decodePrimeState f S eta _ s
  have hset : MeasurableSet {ω : ℕ → Fin 3 | ∃ l : ℂ, Filter.Tendsto
      (fun T : ℕ => prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s) Filter.atTop (nhds l)} :=
    measurableSet_exists_tendsto hm
  refine Measurable.ite hset ?_ measurable_const
  exact (StronglyMeasurable.limUnder (l := Filter.atTop)
    (fun T => (hm T).stronglyMeasurable)).measurable

/-- A bound `∫ ‖A(ξ_ω)‖² ≤ K²` on the lower Lebesgue integral bounds the model `L²` norm of `A`
by `K`. -/
theorem modelNorm_two_le_of_lintegral {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
    {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)} (A : (ℕ → ℂ) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ ω, ENNReal.ofReal (‖A (decodePrimeState ω)‖ ^ 2)
        ∂(primeModelMeasure nu S eta hnu heta) ≤ ENNReal.ofReal (K ^ 2)) :
    modelNorm nu S eta hnu heta 2 A ≤ K := by
  unfold modelNorm
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow]
  by_cases hi : Integrable (fun ω => ‖A (decodePrimeState ω)‖ ^ 2)
      (primeModelMeasure nu S eta hnu heta)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
      hi.aestronglyMeasurable]
    calc Real.sqrt _ ≤ Real.sqrt (K ^ 2) := by
          apply Real.sqrt_le_sqrt
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
      _ = K := Real.sqrt_sq hK
  · rw [integral_undef hi, Real.sqrt_zero]
    exact hK

/-- For `A(ξ_ω) ∈ L²`, its `eLpNorm` is the model `L²` norm of `A`. -/
theorem eLpNorm_two_eq_modelNorm {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
    {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)} (A : (ℕ → ℂ) → ℂ)
    (hA : MemLp (fun ω => A (decodePrimeState ω)) 2 (primeModelMeasure nu S eta hnu heta)) :
    eLpNorm (fun ω => A (decodePrimeState ω)) 2 (primeModelMeasure nu S eta hnu heta) =
      ENNReal.ofReal (modelNorm nu S eta hnu heta 2 A) := by
  have hint : Integrable (fun ω => ‖A (decodePrimeState ω)‖ ^ (2 : ℝ))
      (primeModelMeasure nu S eta hnu heta) := by
    simpa only [ENNReal.toReal_ofNat] using
      hA.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hA.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  unfold modelNorm
  have hl : ∫⁻ ω, ‖A (decodePrimeState ω)‖ₑ ^ (2 : ℝ) ∂(primeModelMeasure nu S eta hnu heta) =
      ENNReal.ofReal (∫ ω, ‖A (decodePrimeState ω)‖ ^ (2 : ℝ)
        ∂(primeModelMeasure nu S eta hnu heta)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1; funext ω
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]

/-! ### The Gamma measure and the profile difference -/

private theorem continuous_detectorPolynomial (ρ D : ℝ) (j : ℕ) (c : ℂ) :
    Continuous (fun s : ℂ => detectorPolynomial ρ D j c s) := by
  unfold detectorPolynomial parameterDetectorPolynomial detectorTaylorPolynomial
  fun_prop

private theorem continuous_bandKernel (ρ D c cmin u w : ℝ) (j : ℕ) (hcmin : 0 < cmin)
    (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u) :
    Continuous (bandKernel ρ D c cmin u w j) := by
  have hw : 0 < w := by linarith
  have hpos : 0 < w * cmin / 2 := by positivity
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x < w * cmin / 2
  · have hev : bandKernel ρ D c cmin u w j =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      by_contra hne
      have := support_bandKernel_subset ρ D c cmin u w j hcmin hu huw hwu hne
      exact absurd this.1 (not_le.mpr hy)
    exact (continuousAt_congr hev).2 continuousAt_const
  · have hx0 : 0 < x := lt_of_lt_of_le hpos (not_lt.mp hx)
    have hev : bandKernel ρ D c cmin u w j =ᶠ[nhds x] fun y =>
        (((shortCutoff (y / (u * cmin)) - shortCutoff (y / (w * cmin)) : ℝ) : ℂ)) *
          detectorPolynomial ρ D j (c : ℂ) ((y / c : ℝ) : ℂ) *
          ((Real.exp (-((j : ℝ) * y / (2 * logScale D))) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      simp [bandKernel, le_of_lt (show (0:ℝ) < y from hy)]
    refine (continuousAt_congr hev).2 ?_
    have hsc : Continuous shortCutoff := by
      unfold shortCutoff detectorCutoff
      fun_prop
    have hP := continuous_detectorPolynomial ρ D j (c : ℂ)
    apply Continuous.continuousAt
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact Complex.continuous_ofReal.comp
        ((hsc.comp (continuous_id.div_const _)).sub (hsc.comp (continuous_id.div_const _)))
    · exact hP.comp (Complex.continuous_ofReal.comp (continuous_id.div_const _))
    · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))

/-- The band kernel is integrable: it is continuous with compact support. -/
theorem integrable_bandKernel (ρ D c cmin u w : ℝ) (j : ℕ) (hcmin : 0 < cmin)
    (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u) :
    Integrable (bandKernel ρ D c cmin u w j) := by
  apply (continuous_bandKernel ρ D c cmin u w j hcmin hu huw hwu
      ).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := w * cmin / 2) (b := u * cmin))
  intro x hx
  by_contra hne
  exact hx (support_bandKernel_subset ρ D c cmin u w j hcmin hu huw hwu hne)

/-- The Gamma measure `γ_κ` is carried by `(0, ∞)`. -/
theorem gammaMeasure_restrict_Ioi (κ : ℝ) :
    (gammaMeasure κ).restrict (Ioi 0) = gammaMeasure κ :=
  Measure.restrict_eq_self_of_ae_mem (gammaMeasure_ae_pos κ)

/-- The Gamma measure is s-finite. -/
instance sFinite_gammaMeasure (κ : ℝ) : SFinite (gammaMeasure κ) := by
  unfold gammaMeasure; infer_instance

/-- `x ↦ x^a` is integrable against `γ_κ` for `a > -κ`. -/
theorem integrable_rpow_gammaMeasure {κ : ℝ} (hκ : 0 < κ) {a : ℝ} (ha : -κ < a) :
    Integrable (fun x : ℝ => x ^ a) (gammaMeasure κ) := by
  apply Integrable.of_integral_ne_zero
  rw [gammaMeasure_moment hκ ha]
  exact (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hκ)).ne'

private theorem exists_norm_detectorPolynomial_le (ρ D : ℝ) (j : ℕ) (c : ℂ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∃ K : ℕ, ∀ s : ℂ, ‖detectorPolynomial ρ D j c s‖ ≤ Cp * (1 + ‖s‖) ^ K := by
  set H := degreeCutoff ρ j
  set d : ℂ := ((modelShift D j : ℝ) : ℂ) * c - (j : ℂ)
  refine ⟨∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), j + 2 * H, ?_⟩
  intro s
  have h1 : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  unfold detectorPolynomial parameterDetectorPolynomial detectorTaylorPolynomial
  rw [norm_mul]
  have hA : ‖s ^ j‖ ≤ (1 + ‖s‖) ^ j := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg s]) j
  have hB : ‖∑ h ∈ Finset.range (H + 1), detectorTaylorCoeff j h d * (s ^ 2 - 1) ^ h‖ ≤
      (∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖) * (1 + ‖s‖) ^ (2 * H) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro h hh
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_pow]
    have hb : ‖s ^ 2 - 1‖ ≤ (1 + ‖s‖) ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_one]
      nlinarith [norm_nonneg s]
    calc ‖s ^ 2 - 1‖ ^ h ≤ ((1 + ‖s‖) ^ 2) ^ h := pow_le_pow_left₀ (norm_nonneg _) hb h
      _ = (1 + ‖s‖) ^ (2 * h) := by rw [← pow_mul]
      _ ≤ (1 + ‖s‖) ^ (2 * H) := pow_le_pow_right₀ h1 (by
          have := Finset.mem_range.mp hh; omega)
  calc ‖s ^ j‖ * ‖∑ h ∈ Finset.range (H + 1), detectorTaylorCoeff j h d * (s ^ 2 - 1) ^ h‖
      ≤ (1 + ‖s‖) ^ j * ((∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖) *
          (1 + ‖s‖) ^ (2 * H)) := mul_le_mul hA hB (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem one_le_rpow_add_rpow_neg {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) :
    1 ≤ x ^ a + x ^ (-a) := by
  rcases le_or_gt 1 x with h | h
  · have := Real.one_le_rpow h ha
    have : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx.le _
    linarith
  · have h2 : 1 ≤ x ^ (-a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h.le (by linarith)
    have : 0 ≤ x ^ a := Real.rpow_nonneg hx.le _
    linarith

private theorem exists_one_add_abs_log_pow_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → (1 + |Real.log x|) ^ K ≤ C * (x ^ a + x ^ (-a)) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · refine ⟨1, zero_le_one, fun x hx => ?_⟩
    subst hK
    simpa using one_le_rpow_add_rpow_neg hx ha.le
  set ε : ℝ := a / K
  have hε : 0 < ε := div_pos ha (by exact_mod_cast hK)
  refine ⟨(2 * (1 + 1 / ε)) ^ K, by positivity, fun x hx => ?_⟩
  set S := x ^ ε + x ^ (-ε)
  have hS1 : 1 ≤ S := one_le_rpow_add_rpow_neg hx hε.le
  have hlog1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx.le hε
  have hlog2 : -Real.log x ≤ x ^ (-ε) / ε := by
    have := Real.log_le_rpow_div (inv_pos.mpr hx).le hε
    rwa [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at this
  have hp : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le _
  have hq : 0 ≤ x ^ (-ε) := Real.rpow_nonneg hx.le _
  have habs : 1 + |Real.log x| ≤ (1 + 1 / ε) * S := by
    have : |Real.log x| ≤ S / ε := by
      rw [abs_le]; constructor
      · have : x ^ (-ε) / ε ≤ S / ε := div_le_div_of_nonneg_right (by simp [S, hp]) hε.le
        linarith
      · exact hlog1.trans (div_le_div_of_nonneg_right (by simp [S, hq]) hε.le)
    have : S / ε = (1 / ε) * S := by ring
    nlinarith
  have hmax : S ≤ 2 * max (x ^ ε) (x ^ (-ε)) := by
    simp only [S]; linarith [le_max_left (x ^ ε) (x ^ (-ε)), le_max_right (x ^ ε) (x ^ (-ε))]
  have hpowK : ∀ y : ℝ, 0 < y → (y ^ ε) ^ K = y ^ a := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    simp only [ε]; field_simp
  calc (1 + |Real.log x|) ^ K ≤ ((1 + 1 / ε) * S) ^ K :=
        pow_le_pow_left₀ (by positivity) habs K
    _ ≤ ((1 + 1 / ε) * (2 * max (x ^ ε) (x ^ (-ε)))) ^ K :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax (by positivity)) K
    _ = (2 * (1 + 1 / ε)) ^ K * (max (x ^ ε) (x ^ (-ε))) ^ K := by rw [← mul_pow]; ring
    _ ≤ (2 * (1 + 1 / ε)) ^ K * (x ^ a + x ^ (-a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (x ^ ε) ^ K = x ^ a := hpowK x hx
        have h2 : (x ^ (-ε)) ^ K = x ^ (-a) := by
          rw [Real.rpow_neg hx.le, ← Real.inv_rpow hx.le, hpowK x⁻¹ (inv_pos.mpr hx),
            Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
        rcases le_total (x ^ ε) (x ^ (-ε)) with h | h
        · rw [max_eq_right h, h2]; linarith [Real.rpow_nonneg hx.le a]
        · rw [max_eq_left h, h1]; linarith [Real.rpow_nonneg hx.le (-a)]

/-- The integrand of the polynomial profile is integrable against the Gamma measure. -/
theorem integrable_profileIntegrand (ρ D κ c cmin v n : ℝ) (j : ℕ) (hκ : 0 < κ) (hc : 0 < c)
    (hn : 0 < n) :
    Integrable (fun x : ℝ =>
      ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) : ℝ) : ℂ) *
        detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ))
      (gammaMeasure κ) := by
  obtain ⟨Cp, hCp, K, hP⟩ := exists_norm_detectorPolynomial_le ρ D j (c : ℂ)
  obtain ⟨C, hC, hlog⟩ := exists_one_add_abs_log_pow_le (half_pos hκ) K
  set B : ℝ := 1 + (c + |Real.log n|) / c + 1 / c
  have hB : 0 ≤ B := by positivity
  have hint : Integrable (fun x : ℝ => Cp * B ^ K * C * (x ^ (κ / 2) + x ^ (-(κ / 2))))
      (gammaMeasure κ) :=
    ((integrable_rpow_gammaMeasure hκ (by linarith)).add
      (integrable_rpow_gammaMeasure hκ (by linarith))).const_mul _
  refine hint.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hPc := (continuous_detectorPolynomial ρ D j (c : ℂ)).measurable
    have hcut : Measurable detectorCutoff := by
      unfold detectorCutoff; exact Real.smoothTransition.continuous.measurable
    refine Measurable.mul ?_ ?_
    · exact Complex.measurable_ofReal.comp (hcut.comp (by fun_prop))
    · exact hPc.comp (Complex.measurable_ofReal.comp (by fun_prop))
  · filter_upwards [gammaMeasure_ae_pos κ] with x hx
    rw [norm_mul]
    have hcut1 : ‖((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      unfold detectorCutoff
      constructor
      · linarith [Real.smoothTransition.nonneg (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1)]
      · exact Real.smoothTransition.le_one _
    have hX : Real.log (Real.exp c * x / n) = c + Real.log x - Real.log n := by
      rw [Real.log_div (by positivity) hn.ne', Real.log_mul (Real.exp_pos c).ne' hx.ne',
        Real.log_exp]
    have hs : ‖((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ)‖ ≤ B * (1 + |Real.log x|) - 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, hX, abs_div, abs_of_pos hc]
      have h1 : |c + Real.log x - Real.log n| ≤ c + |Real.log n| + |Real.log x| := by
        have := abs_sub (c + Real.log x) (Real.log n)
        have := abs_add_le c (Real.log x)
        rw [abs_of_pos hc] at this
        linarith
      have hla : 0 ≤ |Real.log x| := abs_nonneg _
      have hb1 : B * (1 + |Real.log x|) - 1 =
          (c + |Real.log n|) / c + 1 / c + ((c + |Real.log n|) / c + 1 / c + 1) * |Real.log x| := by
        simp only [B]; ring
      rw [hb1, div_le_iff₀ hc]
      have : 0 ≤ (c + |Real.log n|) / c := by positivity
      have e1 : ((c + |Real.log n|) / c + 1 / c + ((c + |Real.log n|) / c + 1 / c + 1) *
          |Real.log x|) * c = (c + |Real.log n|) + 1 + ((c + |Real.log n|) + 1 + c) *
              |Real.log x| := by
        field_simp
      rw [e1]
      nlinarith [abs_nonneg (Real.log n)]
    calc ‖((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) : ℝ) : ℂ)‖ *
          ‖detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ)‖
        ≤ 1 * (Cp * (B * (1 + |Real.log x|)) ^ K) := by
          apply mul_le_mul hcut1 _ (norm_nonneg _) zero_le_one
          refine (hP _).trans ?_
          apply mul_le_mul_of_nonneg_left _ hCp
          exact pow_le_pow_left₀ (by positivity) (by linarith) K
      _ = Cp * B ^ K * (1 + |Real.log x|) ^ K := by rw [one_mul, mul_pow]; ring
      _ ≤ Cp * B ^ K * (C * (x ^ (κ / 2) + x ^ (-(κ / 2)))) :=
          mul_le_mul_of_nonneg_left (hlog x hx) (by positivity)
      _ = Cp * B ^ K * C * (x ^ (κ / 2) + x ^ (-(κ / 2))) := by ring

/-- Pointwise: the profile difference integrand is the band kernel times `e^{αX}`. -/
theorem profileIntegrand_sub_eq_bandKernel (ρ D c cmin u w n x : ℝ) (j : ℕ) (hcmin : 0 < cmin)
    (hu : 0 < u) (hw : 0 < w) :
    ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (w * cmin) - 1) : ℝ) : ℂ) *
        detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ) -
      ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (u * cmin) - 1) : ℝ) : ℂ) *
        detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ) =
      bandKernel ρ D c cmin u w j (Real.log (Real.exp c * x / n)) *
        Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) *
          ((Real.log (Real.exp c * x / n) : ℝ) : ℂ)) := by
  set X := Real.log (Real.exp c * x / n)
  by_cases hX : 0 ≤ X
  · have e1 : ∀ v : ℝ, 0 < v → shortCutoff (X / (v * cmin)) =
        1 - detectorCutoff (2 * X / (v * cmin) - 1) := by
      intro v hv
      unfold shortCutoff
      rw [abs_of_nonneg (div_nonneg hX (by positivity)), mul_div_assoc]
    simp only [bandKernel, ite_eq_left hX, e1 u hu, e1 w hw]
    have hexp : ((Real.exp (-((j : ℝ) * X / (2 * logScale D))) : ℝ) : ℂ) *
        Complex.exp ((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) * (X : ℂ)) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    rw [mul_assoc, hexp]
    push_cast; ring
  · have hneg : X < 0 := lt_of_not_ge hX
    have z : ∀ v : ℝ, 0 < v → detectorCutoff (2 * X / (v * cmin) - 1) = 0 := by
      intro v hv
      unfold detectorCutoff
      apply Real.smoothTransition.zero_of_nonpos
      have : 2 * X / (v * cmin) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    simp [bandKernel, hX, z u hu, z w hw]

/-- **Profile difference via the band kernel Fourier transform.** -/
theorem polynomialProfile_sub_eq_fourier (ρ D κ c cmin u w n : ℝ) (j : ℕ) (hκ : 0 < κ) (hc : 0 < c)
    (hcmin : 0 < cmin) (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u)
    (hn : 0 < n) (hα : 0 ≤ (j : ℝ) / (2 * logScale D))
    (hF : Integrable (fourierTransform (bandKernel ρ D c cmin u w j))) :
    polynomialProfile ρ D κ c cmin w n j - polynomialProfile ρ D κ c cmin u n j =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, fourierTransform (bandKernel ρ D c cmin u w j) t *
        Complex.exp (((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
          ((c - Real.log n : ℝ) : ℂ)) *
        ∫ x : ℝ, Complex.exp (((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
          ((Real.log x : ℝ) : ℂ)) ∂(gammaMeasure κ) := by
  set k := bandKernel ρ D c cmin u w j with hk
  set α : ℝ := (j : ℝ) / (2 * logScale D) with hαdef
  have hu0 : 0 < u := by linarith
  have hw : 0 < w := by linarith
  have hkc := continuous_bandKernel ρ D c cmin u w j hcmin hu huw hwu
  have hki := integrable_bandKernel ρ D c cmin u w j hcmin hu huw hwu
  have hFc := continuous_fourierTransform k
  set X : ℝ → ℝ := fun x => Real.log (Real.exp c * x / n) with hXdef
  have hXpos : ∀ x : ℝ, 0 < x → X x = (c - Real.log n) + Real.log x := by
    intro x hx
    simp only [X]
    rw [Real.log_div (by positivity) hn.ne', Real.log_mul (Real.exp_pos c).ne' hx.ne',
      Real.log_exp]; ring
  simp only [polynomialProfile, ite_eq_left (show 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < w ∧ 0 < n from
      ⟨hκ, hc, hcmin, hw, hn⟩), ite_eq_left (show 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < u ∧ 0 < n from
      ⟨hκ, hc, hcmin, hu0, hn⟩), gammaMeasure_restrict_Ioi]
  rw [← integral_sub (integrable_profileIntegrand ρ D κ c cmin w n j hκ hc hn)
    (integrable_profileIntegrand ρ D κ c cmin u n j hκ hc hn)]
  have hsub := fun x => profileIntegrand_sub_eq_bandKernel ρ D c cmin u w n x j hcmin hu0 hw
  simp only [hsub]
  -- Fourier inversion at each point
  have hinv : ∀ y : ℝ, k y = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, fourierTransform k t * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) :=
    fourier_inversion k hkc hki hF
  -- the integrand on the product space
  set G : ℝ × ℝ → ℂ := fun p => fourierTransform k p.2 *
    Complex.exp (((α : ℂ) + Complex.I * (p.2 : ℂ)) * ((X p.1 : ℝ) : ℂ)) with hG
  have hpt : ∀ x : ℝ, k (X x) * Complex.exp ((α : ℂ) * ((X x : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, G (x, t) := by
    intro x
    rw [hinv, mul_assoc, ← integral_mul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [G]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  change ∫ a, k (X a) * Complex.exp ((α : ℂ) * ((X a : ℝ) : ℂ)) ∂gammaMeasure κ = _
  simp only [hpt]
  rw [integral_const_mul]
  congr 1
  -- integrability on the product
  have hexpint : Integrable (fun x : ℝ => Real.exp (α * X x)) (gammaMeasure κ) := by
    have h0 := (integrable_rpow_gammaMeasure hκ (a := α) (by linarith)).const_mul
      (Real.exp (α * (c - Real.log n)))
    refine h0.congr ?_
    filter_upwards [gammaMeasure_ae_pos κ] with x hx
    rw [hXpos x hx, Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1; ring
  have hGint : Integrable G ((gammaMeasure κ).prod volume) := by
    have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (α * X p.1) * ‖fourierTransform k p.2‖)
        ((gammaMeasure κ).prod volume) := hexpint.mul_prod hF.norm
    refine hprod.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      simp only [G, X]
      refine Measurable.mul (hFc.measurable.comp measurable_snd) ?_
      exact Complex.measurable_exp.comp (Measurable.mul (by fun_prop)
        (Complex.measurable_ofReal.comp (Real.measurable_log.comp (by fun_prop))))
    · filter_upwards with p
      simp only [G, norm_mul, Complex.norm_exp]
      rw [mul_comm]
      apply le_of_eq
      congr 2
      simp
  rw [integral_integral_swap hGint]
  apply integral_congr_ae
  filter_upwards with t
  simp only [G]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gammaMeasure_ae_pos κ] with x hx
  rw [hXpos x hx, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-! ### Band geometry and generic `L²` facts -/

/-- The band bottom `v_* = (log D)^{-8/J}` is positive for `D > 1`. -/
theorem bandBottom_pos_of_one_lt (D : ℝ) (J : ℕ) (hD : 1 < D) : 0 < bandBottom D J := by
  unfold bandBottom
  exact Real.rpow_pos_of_pos (Real.log_pos hD) _

/-- On an admissible band, `0 < u_i ≤ b`, `u_i / 2 ≤ w_i < u_i` and `v_* ≤ w_i`. -/
theorem modelBandData_band_bounds (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) :
    0 < bandUpper i ∧ bandUpper i ≤ bandTop ∧ bandUpper i / 2 ≤ bandLower D J i ∧
      bandLower D J i < bandUpper i ∧ bandBottom D J ≤ bandLower D J i := by
  obtain ⟨hD, -, -, -, hvb, hiM⟩ := h
  have hD1 : 1 < D := by
    have : (1 : ℝ) < Real.exp (Real.exp 1) := by
      have := Real.add_one_lt_exp (show Real.exp 1 ≠ 0 by positivity)
      linarith [Real.exp_pos 1]
    linarith
  have hv : 0 < bandBottom D J := bandBottom_pos_of_one_lt D J hD1
  have hb : (0 : ℝ) < bandTop := by unfold bandTop; norm_num
  have hu : 0 < bandUpper i := by unfold bandUpper; positivity
  have hub : bandUpper i ≤ bandTop := by
    unfold bandUpper
    exact div_le_self hb.le (one_le_pow₀ (by norm_num))
  -- the dyadic position of the bottom
  set r : ℝ := Real.log (bandTop / bandBottom D J) / Real.log 2 with hr
  have hratio : 1 < bandTop / bandBottom D J := by rw [one_lt_div hv]; exact hvb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpos : 0 < r := div_pos (Real.log_pos hratio) hlog2
  have h2r : (2 : ℝ) ^ r = bandTop / bandBottom D J := by
    rw [Real.rpow_def_of_pos (by norm_num), hr, mul_div_cancel₀ _ hlog2.ne',
      Real.exp_log (by linarith)]
  have hM : bandCount D J = ⌈r⌉₊ := rfl
  have key : ∀ m : ℕ, (m : ℝ) < r → bandBottom D J < bandTop / 2 ^ m := by
    intro m hm
    have : (2 : ℝ) ^ (m : ℝ) < 2 ^ r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm
    rw [Real.rpow_natCast, h2r] at this
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ hv] at this
    linarith
  have key2 : ∀ m : ℕ, r ≤ (m : ℝ) → bandTop / 2 ^ m ≤ bandBottom D J := by
    intro m hm
    have : (2 : ℝ) ^ r ≤ 2 ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    rw [Real.rpow_natCast, h2r] at this
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hv] at this
    linarith
  unfold bandLower
  split_ifs with hi
  · refine ⟨hu, hub, le_rfl, by linarith, ?_⟩
    -- i + 1 < M, so i + 1 < r
    have hi1 : ((i + 1 : ℕ) : ℝ) < r := by
      by_contra hcon
      push Not at hcon
      have : ⌈r⌉₊ ≤ i + 1 := Nat.ceil_le.mpr hcon
      omega
    have := key (i + 1) hi1
    unfold bandUpper
    rw [pow_succ, ← div_div] at this
    exact this.le
  · have hiM' : i + 1 = bandCount D J := by omega
    have hi_lt : (i : ℝ) < r := by
      have h1 : i < ⌈r⌉₊ := by omega
      exact Nat.lt_ceil.mp h1
    have hr_le : r ≤ ((i + 1 : ℕ) : ℝ) := by
      rw [hiM', hM]; exact Nat.le_ceil r
    refine ⟨hu, hub, ?_, ?_, le_rfl⟩
    · have := key2 (i + 1) hr_le
      unfold bandUpper
      rw [pow_succ, ← div_div] at this
      exact this
    · exact key i hi_lt

/-- If `w ≥ L^{-8/J}` with `J ≥ 256` and `c_min ≥ L - C` with `L ≥ 2C + 4`, then
`w c_min ≥ 1`. -/
theorem one_le_mul_lowerScale (J : ℕ) (hJ : 256 ≤ J) (L C cmin w : ℝ) (hC : 0 ≤ C)
    (hL : 2 * C + 4 ≤ L) (hcmin : L - C ≤ cmin) (hw : L ^ (-8 / (J : ℝ)) ≤ w) :
    1 ≤ w * cmin := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hJr : (256 : ℝ) ≤ J := by exact_mod_cast hJ
  have hexp : (-1 / 2 : ℝ) ≤ -8 / (J : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hw' : L ^ (-1 / 2 : ℝ) ≤ w :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 hexp) hw
  have hcm : L / 2 ≤ cmin := by linarith
  have hsq : L ^ (-1 / 2 : ℝ) * (L / 2) = Real.sqrt L / 2 := by
    rw [Real.sqrt_eq_rpow]
    have : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hL0.le]
    have hp : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    field_simp
    nth_rewrite 1 [this]
    ring
  have hsqrt : 2 ≤ Real.sqrt L := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp : 0 ≤ L ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  calc (1 : ℝ) ≤ Real.sqrt L / 2 := by linarith
    _ = L ^ (-1 / 2 : ℝ) * (L / 2) := hsq.symm
    _ ≤ w * cmin := mul_le_mul hw' hcm (by positivity) (le_trans hp hw')

/-- The prime-model measure depends only on the prime probabilities, not on the proofs of the
side conditions. -/
theorem primeModelMeasure_congr_nu {nu nu' : ℕ → ℝ} (e : nu = nu') {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (hnu' : ∀ p, Nat.Prime p → p ∉ S → nu' p ∈ Set.Icc (0 : ℝ) 1)
    (heta heta' : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    primeModelMeasure nu S eta hnu heta = primeModelMeasure nu' S eta hnu' heta' := by
  subst e; rfl

/-- A bounded measurable function is in `L²` of a finite measure. -/
theorem memLp_two_of_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℂ} (hg : Measurable g) (C : ℝ) (hC : ∀ ω, ‖g ω‖ ≤ C) : MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- `∫⁻ ‖g‖² dμ = ‖g‖²_{L²(μ)}`. -/
theorem lintegral_sq_norm_eq_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℂ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  norm_num

end AnalyticRankExpDecay

end
