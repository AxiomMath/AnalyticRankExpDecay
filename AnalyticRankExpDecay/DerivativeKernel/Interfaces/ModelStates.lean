module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.DerivativeKernel.Interfaces.Basic
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Passing the detector to the arithmetic interfaces: truncations and model states

The smooth, finite and short versions of the polynomial detector of a twist differ by
coefficient-weighted sums of monomial truncation errors; this file proves these expansions,
exchanging the heat sum with the integral. It also proves the arithmetic facts about the prime
model needed in `Interfaces/PolynomialProfile`: the convergence of `∑ m^{-τ}` over the integers
whose valuations outside a finite set `S` are even (`τ > 1/2`), the divisor bound
`d(n) ≪_δ n^δ`, and the reality of multiplicative states on decoded prime states.

## Main results

* `polynomialSmooth_sub_polynomialFinite`, `polynomialShort_sub_eq_sum`: the truncation
  expansions.
* `pos_and_one_lt_nativeTwistScale`, `monomialDegree_le_logScale`: the parameter ranges for a twist.
* `exists_sum_rpow_neg_le_of_isSquareOffSet`: `∑ m^{-τ}` over `IsSquareOffSet S m` is bounded.
* `exists_card_divisors_le_rpow`: the divisor bound `d(n) ≤ C n^δ`.
* `conj_multiplicativeState_decodePrimeState`: multiplicative states of decoded prime states are
  real.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

private lemma summable_succ_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr'
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr'
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr'
  have := (h2.add (h1.mul_left 2)).add h0
  refine this.congr fun n => ?_
  ring

/-- **Heat-sum ↔ coefficient-sum identity.** For a twist with `C_Δ > 1` and a bounded measurable
weight `φ` vanishing on `(-∞, 0]`, the weighted monomial heat integral over `(1, ∞)` is
absolutely convergent and equals the coefficient sum
`∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} ∫ φ(log(e^{c} x/n)) (log(e^{c} x/n)/c)^m dμ_κ(x)`
(the substitution `x = n w / C_Δ` in each summand). -/
private lemma integrableOn_heatSum_weighted (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (Δ : ℤ)
    (hC1 : 1 < nativeTwistScale f Δ) (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ t, |φ t| ≤ 1)
    (hφ0 : ∀ t ≤ 0, φ t = 0) (m : ℕ) :
    IntegrableOn (fun w : ℝ => ((φ (Real.log w) : ℝ) : ℂ) *
        ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ)))
      (Ioi (1 : ℝ)) ∧
    HasSum (fun n : ℕ => ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
        quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) * ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∫ x in Ioi (0 : ℝ), φ (Real.log (Real.exp (nativeTwistLog f Δ) * x / ((n + 1 : ℕ) : ℝ))) *
            (Real.log (Real.exp (nativeTwistLog f Δ) * x / ((n + 1 : ℕ) : ℝ)) /
              nativeTwistLog f Δ) ^ m ∂(gammaMeasure (halfWeight f)) : ℝ) : ℂ))
      (∫ w in Ioi (1 : ℝ), ((φ (Real.log w) : ℝ) : ℂ) *
        ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ))) := by
  set C := nativeTwistScale f Δ with hCdef
  set c := nativeTwistLog f Δ with hcdef
  have hCpos : 0 < C := by linarith
  have hcC : Real.exp c = C := by rw [hcdef]; exact Real.exp_log hCpos
  have hc : 0 < c := by rw [hcdef]; exact Real.log_pos hC1
  have hκ := halfWeight_pos f
  obtain ⟨A0, hA0, hA⟩ := norm_heatTerm_le hRP f Δ hCpos
  set r := Real.exp (-(1 / (2 * C))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 1 / (2 * C) := by positivity
    linarith)
  have hS := summable_succ_sq_mul_pow hr0 hr1
  set M : ℝ := |1 / c| ^ m * (m : ℝ) ^ m with hM
  have hM0 : 0 ≤ M := by positivity
  set F : ℕ → ℝ → ℂ := fun n w => ((φ (Real.log w) : ℝ) : ℂ) *
      ((((Real.log w / c : ℝ) : ℂ) ^ m * heatTerm f Δ w n) / (w : ℂ)) with hF
  set full : ℝ → ℂ := fun w => ((φ (Real.log w) : ℝ) : ℂ) *
      ((((Real.log w / c : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ)) with hfull
  set bound : ℕ → ℝ → ℝ := fun n w =>
      M * (A0 * ((((n : ℝ) + 1) ^ 2 * r ^ n) * Real.exp (-(w / (2 * C))))) with hbound
  -- pointwise facts on `w > 1`
  have hpt : ∀ w : ℝ, 1 < w → (∀ n, ‖F n w‖ ≤ bound n w) ∧ HasSum (fun n => F n w) (full w) := by
    intro w hw
    have hw0 : 0 < w := by linarith
    have hterm : ∀ n, ‖heatTerm f Δ w n‖ ≤
        A0 * ((((n : ℝ) + 1) ^ 2 * r ^ n) * Real.exp (-(w / (2 * C)))) := fun n => hA n w hw.le
    have hlog0 : 0 ≤ Real.log w := Real.log_nonneg hw.le
    have hLm : |Real.log w / c| ^ m ≤ M * w := by
      rw [hM, div_eq_mul_one_div, abs_mul, mul_pow, abs_of_nonneg hlog0, mul_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_pow_le_mul m hw.le) (by positivity)
    constructor
    · intro n
      simp only [hF, hbound]
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
      calc |φ (Real.log w)| * (|Real.log w / c| ^ m * ‖heatTerm f Δ w n‖ / w)
          ≤ 1 * (M * w * (A0 * ((((n : ℝ) + 1) ^ 2 * r ^ n) * Real.exp (-(w / (2 * C))))) / w) := by
            gcongr
            · exact hφb _
            · exact hterm n
        _ = M * (A0 * ((((n : ℝ) + 1) ^ 2 * r ^ n) * Real.exp (-(w / (2 * C))))) := by
            field_simp
    · have hsumm : Summable (fun n => heatTerm f Δ w n) :=
        Summable.of_norm_bounded ((hS.mul_right (Real.exp (-(w / (2 * C))))).mul_left A0)
          (fun n => (hterm n).trans_eq (by ring))
      have h1 := hsumm.hasSum
      rw [← heatSum_eq_tsum_heatTerm] at h1
      exact ((h1.mul_left (((Real.log w / c : ℝ) : ℂ) ^ m)).div_const (w : ℂ)).mul_left
        ((φ (Real.log w) : ℝ) : ℂ)
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF]
    unfold heatTerm
    fun_prop
  have hbint : Integrable (fun w => ∑' n, bound n w) (volume.restrict (Ioi (1 : ℝ))) := by
    have heq : (fun w => ∑' n, bound n w) = fun w =>
        (M * (A0 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * r ^ n)) * Real.exp (-(1 / (2 * C)) * w) := by
      funext w
      simp only [hbound]
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_right]
      have : -(w / (2 * C)) = -(1 / (2 * C)) * w := by ring
      rw [this]
      ring
    rw [heq]
    exact (exp_neg_integrableOn_Ioi 1 (by positivity : 0 < 1 / (2 * C))).const_mul _
  have hae : ∀ᵐ w ∂(volume.restrict (Ioi (1 : ℝ))), 1 < w :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw => hw)
  have hHas := hasSum_integral_of_dominated_convergence bound hFmeas
    (fun n => hae.mono fun w hw => (hpt w hw).1 n)
    (hae.mono fun w hw => by
      simp only [hbound]
      exact ((hS.mul_right _).mul_left A0).mul_left M)
    hbint (hae.mono fun w hw => (hpt w hw).2)
  constructor
  · -- integrability of the full integrand
    have hmeas : AEStronglyMeasurable full (volume.restrict (Ioi (1 : ℝ))) := by
      refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
        (f := fun N w => ∑ n ∈ Finset.range N, F n w) ?_ ?_
      · intro N
        exact Finset.aestronglyMeasurable_fun_sum _ fun n _ => hFmeas n
      · exact hae.mono fun w hw => (hpt w hw).2.tendsto_sum_nat
    refine Integrable.mono' hbint hmeas (hae.mono fun w hw => ?_)
    have hbs : HasSum (fun n => bound n w) (∑' n, bound n w) := by
      apply Summable.hasSum
      simp only [hbound]
      exact ((hS.mul_right _).mul_left A0).mul_left M
    exact (hpt w hw).2.norm_le_of_bounded hbs (hpt w hw).1
  · -- identify each summand
    have hint : ∀ n : ℕ, ∫ w in Ioi (1 : ℝ), F n w =
        ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
          ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((∫ x in Ioi (0 : ℝ), φ (Real.log (Real.exp c * x / ((n + 1 : ℕ) : ℝ))) *
              (Real.log (Real.exp c * x / ((n + 1 : ℕ) : ℝ)) / c) ^ m
              ∂(gammaMeasure (halfWeight f)) : ℝ) : ℂ) := by
      intro n
      have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← setIntegral_log_gammaDensity_subst φ hφ0 hCpos hκ hN hcC m, ← integral_complex_ofReal,
          ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      simp only [hF]
      unfold heatTerm
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
      ring
    rw [funext hint] at hHas
    exact hHas

private lemma shortCutoff_abs_le (t : ℝ) : |shortCutoff t| ≤ 1 := by
  unfold shortCutoff detectorCutoff
  have h0 := Real.smoothTransition.nonneg (2 * |t| - 1)
  have h1 := Real.smoothTransition.le_one (2 * |t| - 1)
  rw [abs_le]
  constructor <;> linarith

private lemma detectorCutoff_weight_props (s : ℝ) (hs : 0 < s) :
    Measurable (fun t : ℝ => detectorCutoff (2 * t / s - 1)) ∧
      (∀ t, |detectorCutoff (2 * t / s - 1)| ≤ 1) ∧
      (∀ t ≤ 0, detectorCutoff (2 * t / s - 1) = 0) := by
  refine ⟨?_, fun t => ?_, fun t ht => ?_⟩
  · unfold detectorCutoff
    exact Real.smoothTransition.continuous.measurable.comp (by fun_prop)
  · unfold detectorCutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · unfold detectorCutoff
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 * t / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    linarith

/-- `1 - η_cut(t/s) = ρ_cut(2t/s - 1)` for `t, s > 0`. -/
private lemma one_sub_shortCutoff {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    1 - shortCutoff (t / s) = detectorCutoff (2 * t / s - 1) := by
  unfold shortCutoff
  rw [abs_of_pos (div_pos ht hs), mul_div_assoc]
  ring

/-- The base monomial heat integrand is integrable on `(1, ∞)`. -/
private lemma integrableOn_heatSum_logPow (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (Δ : ℤ)
    (hC1 : 1 < nativeTwistScale f Δ) (m : ℕ) :
    IntegrableOn (fun w : ℝ =>
        (((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ))
      (Ioi (1 : ℝ)) := by
  have h := (integrableOn_heatSum_weighted hRP f Δ hC1 (fun t => if 0 < t then 1 else 0)
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    (fun t => by split_ifs <;> norm_num) (fun t ht => by simp [not_lt.mpr ht]) m).1
  refine IntegrableOn.congr_fun h (fun w hw => ?_) measurableSet_Ioi
  have : 0 < Real.log w := Real.log_pos hw
  simp [this]

/-- `𝒟_m(Δ) - R_{v,m}(Δ) = ∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} W_{v,m}(c_Δ, n)`. -/
private lemma derivative_sub_short_hasSum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (Δ : ℤ) (hC1 : 1 < nativeTwistScale f Δ) (D a₀ v : ℝ) (hcmin : 0 < lowerLogScale f D a₀)
    (hv : 0 < v) (m : ℕ) :
    HasSum (fun n : ℕ => ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
        quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) * ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v m
          ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      (positiveDerivativeIntegral f Δ m - shortMonomial f D a₀ v m Δ) := by
  set cmin := lowerLogScale f D a₀ with hcmindef
  have hs : 0 < v * cmin := mul_pos hv hcmin
  obtain ⟨hφm, hφb, hφ0⟩ := detectorCutoff_weight_props (v * cmin) hs
  obtain ⟨-, hGL⟩ := integrableOn_heatSum_weighted hRP f Δ hC1 _ hφm hφb hφ0 m
  have hc : 0 < nativeTwistLog f Δ := Real.log_pos hC1
  have hκ := halfWeight_pos f
  have hbase := integrableOn_heatSum_logPow hRP f Δ hC1 m
  have hshort : IntegrableOn (fun w : ℝ => ((shortCutoff (Real.log w / (v * cmin)) : ℝ) : ℂ) *
      ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ)))
      (Ioi (1 : ℝ)) := by
    refine Integrable.bdd_mul (c := 1) hbase ?_ (Filter.Eventually.of_forall fun w => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      unfold shortCutoff detectorCutoff
      exact Complex.measurable_ofReal.comp
        (measurable_const.sub (Real.smoothTransition.continuous.measurable.comp (by fun_prop)))
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact shortCutoff_abs_le _
  have heq : positiveDerivativeIntegral f Δ m - shortMonomial f D a₀ v m Δ =
      ∫ w in Ioi (1 : ℝ), ((detectorCutoff (2 * Real.log w / (v * cmin) - 1) : ℝ) : ℂ) *
        ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ w) / (w : ℂ)) := by
    unfold positiveDerivativeIntegral shortMonomial
    rw [← integral_sub hbase hshort]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hlog : 0 < Real.log w := Real.log_pos hw
    rw [← one_sub_shortCutoff hlog hs]
    push_cast
    ring
  rw [heq]
  convert hGL using 2 with n
  unfold monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcmin, hv, by positivity⟩]

/-- `R_{u,m}(Δ) - R_{w,m}(Δ) = ∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} (W_{w,m} - W_{u,m})(c_Δ, n)`. -/
private lemma short_sub_short_hasSum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (Δ : ℤ) (hC1 : 1 < nativeTwistScale f Δ) (D a₀ u w : ℝ) (hcmin : 0 < lowerLogScale f D a₀)
    (hu : 0 < u) (hw : 0 < w) (m : ℕ) :
    HasSum (fun n : ℕ => ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
        quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) * ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w m
          ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
         ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u m
          ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)))
      (shortMonomial f D a₀ u m Δ - shortMonomial f D a₀ w m Δ) := by
  set cmin := lowerLogScale f D a₀ with hcmindef
  have hsu : 0 < u * cmin := mul_pos hu hcmin
  have hsw : 0 < w * cmin := mul_pos hw hcmin
  obtain ⟨hφmu, hφbu, hφ0u⟩ := detectorCutoff_weight_props (u * cmin) hsu
  obtain ⟨hφmw, hφbw, hφ0w⟩ := detectorCutoff_weight_props (w * cmin) hsw
  set φ : ℝ → ℝ := fun t => detectorCutoff (2 * t / (w * cmin) - 1) -
      detectorCutoff (2 * t / (u * cmin) - 1) with hφ
  have hφm : Measurable φ := hφmw.sub hφmu
  have hφb : ∀ t, |φ t| ≤ 1 := by
    intro t
    simp only [hφ]
    have h1 := hφbu t
    have h2 := hφbw t
    have h3 : 0 ≤ detectorCutoff (2 * t / (u * cmin) - 1) := Real.smoothTransition.nonneg _
    have h4 : 0 ≤ detectorCutoff (2 * t / (w * cmin) - 1) := Real.smoothTransition.nonneg _
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hφ0 : ∀ t ≤ 0, φ t = 0 := by
    intro t ht
    simp only [hφ]
    rw [hφ0u t ht, hφ0w t ht, sub_zero]
  obtain ⟨-, hGL⟩ := integrableOn_heatSum_weighted hRP f Δ hC1 φ hφm hφb hφ0 m
  have hc : 0 < nativeTwistLog f Δ := Real.log_pos hC1
  have hκ := halfWeight_pos f
  have hbase := integrableOn_heatSum_logPow hRP f Δ hC1 m
  have hshort : ∀ v : ℝ, IntegrableOn (fun x : ℝ =>
      ((shortCutoff (Real.log x / (v * cmin)) : ℝ) : ℂ) *
      ((((Real.log x / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ x) / (x : ℂ)))
      (Ioi (1 : ℝ)) := by
    intro v
    refine Integrable.bdd_mul (c := 1) hbase ?_ (Filter.Eventually.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      unfold shortCutoff detectorCutoff
      exact Complex.measurable_ofReal.comp
        (measurable_const.sub (Real.smoothTransition.continuous.measurable.comp (by fun_prop)))
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact shortCutoff_abs_le _
  have heq : shortMonomial f D a₀ u m Δ - shortMonomial f D a₀ w m Δ =
      ∫ x in Ioi (1 : ℝ), ((φ (Real.log x) : ℝ) : ℂ) *
        ((((Real.log x / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ x) / (x : ℂ)) := by
    unfold shortMonomial
    rw [← integral_sub (hshort u) (hshort w)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [hφ]
    have e1 := one_sub_shortCutoff hlog hsu
    have e2 := one_sub_shortCutoff hlog hsw
    rw [← e1, ← e2]
    push_cast
    ring
  rw [heq]
  convert hGL using 2 with n
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcmin, hw, hN⟩, ite_eq_left ⟨hκ, hc, hcmin, hu, hN⟩,
      ← Complex.ofReal_sub,
    ← integral_sub ((profile_integrand_integrable (cmin := cmin) (v := w) hκ hc hN m).restrict)
      ((profile_integrand_integrable (cmin := cmin) (v := u) hκ hc hN m).restrict)]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [hφ]
  ring

/-- Monomial expansion of `𝒟^P_{Δ,j}` for a twist with `C_Δ > 1`. -/
private lemma polynomialDerivative_eq_sum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (ρ D : ℝ) (j : ℕ) (Δ : ℤ) (hC1 : 1 < nativeTwistScale f Δ) :
    polynomialDerivative f ρ D j Δ =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          positiveDerivativeIntegral f Δ (j + 2 * a) := by
  unfold polynomialDerivative
  have hexp : ∀ w : ℝ, detectorPolynomial ρ D j (nativeTwistLog f Δ : ℂ)
        ((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) * heatSum f Δ w / (w : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ (j + 2 * a) * heatSum f Δ w) /
            (w : ℂ)) := by
    intro w
    rw [detectorPolynomial_eq_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold nativeTwistDisplacement
    push_cast
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    rfl
  · intro a _
    exact (integrableOn_heatSum_logPow hRP f Δ hC1 (j + 2 * a)).const_mul _

/-- The smooth-minus-finite polynomial difference as a coefficient-weighted sum of monomial
truncation errors. -/
lemma polynomialSmooth_sub_polynomialFinite (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (ρ D a₀ ae af v : ℝ) (j : ℕ) (Δ : ℤ) (hC1 : 1 < nativeTwistScale f Δ)
    (hcmin : 0 < lowerLogScale f D a₀) (hv : 0 < v) :
    polynomialSmooth f ρ D a₀ v j Δ - polynomialFinite f ρ D a₀ ae af v j Δ =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          ((∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
              quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
                (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
              ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
                  (j + 2 * a) (n : ℝ) : ℝ) : ℂ) *
                ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ)) := by
  have hc : 0 < nativeTwistLog f Δ := Real.log_pos hC1
  have hκ := halfWeight_pos f
  unfold polynomialSmooth polynomialFinite polynomialShort
  rw [polynomialDerivative_eq_sum hRP f ρ D j Δ hC1, ← Finset.sum_sub_distrib]
  have hfin : ∀ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
          (n : ℝ) j *
        ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          (((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
            (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
              (j + 2 * a) (n : ℝ) : ℝ) : ℂ) *
            ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast this
    rw [polynomialProfile_eq_sum_of_pos ρ D (halfWeight f) (nativeTwistLog f Δ)
      (lowerLogScale f D a₀) v n j hκ hc hcmin hv hn0, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold nativeTwistDisplacement
    push_cast
    ring
  rw [Finset.sum_congr rfl hfin, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(derivative_sub_short_hasSum hRP f Δ hC1 D a₀ v hcmin hv (j + 2 * a)).tsum_eq,
    mul_sub, mul_sub, Finset.mul_sum]

lemma logConductor_abs_div_eq_nativeTwistLog (f : HolomorphicNewform) {D : ℝ} (hD : 0 < D) (Δ : ℤ) :
    logConductor f D (|(Δ : ℝ)| / D) = nativeTwistLog f Δ := by
  unfold logConductor nativeTwistLog nativeTwistScale conductorScale
  congr 1
  field_simp

lemma norm_detectorMonomialCoeff_twist_le_envelope (f : HolomorphicNewform) (ρ : ℝ) {D ae af : ℝ}
    (hD : 0 < D) (hae : 0 < ae) (j a : ℕ) (Δ : ℤ)
    (hy : |(Δ : ℝ)| / D ∈ Icc ae af) :
    ‖detectorMonomialCoeff ρ j a ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)‖ ≤
      coefficientEnvelope f ρ D ae af j a 0 := by
  have hdisp : conductorDisplacement f D j (|(Δ : ℝ)| / D) = nativeTwistDisplacement f D j Δ := by
    unfold conductorDisplacement nativeTwistDisplacement
    rw [logConductor_abs_div_eq_nativeTwistLog f hD Δ]
  unfold coefficientEnvelope
  simp only [iteratedDeriv_zero]
  apply le_csSup
  · apply IsCompact.bddAbove_image isCompact_Icc
    have hq : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.mpr (by
      have : 1 ≤ level f := f.one_le_q
      exact_mod_cast this)
    have hcs : ContinuousOn (fun y : ℝ => logConductor f D y) (Icc ae af) := by
      unfold logConductor conductorScale
      refine ContinuousOn.log (by fun_prop) fun y hy => ?_
      have : 0 < y := lt_of_lt_of_le hae hy.1
      positivity
    have hb := (contDiff_detectorMonomialCoeff_real ρ j a).continuous
    unfold conductorDisplacement
    exact (hb.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.mul hcs).sub continuousOn_const))).norm
  · exact ⟨|(Δ : ℝ)| / D, hy, by simp only [hdisp]⟩

lemma monomialDegree_le_logScale {ρ D : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ orderFraction) {j a : ℕ}
    (hjL : (j : ℝ) ≤ logScale D / 32) (ha : a ∈ Finset.range (degreeCutoff ρ j + 1)) :
    ((j + 2 * a : ℕ) : ℝ) ≤ logScale D / 16 := by
  have ha' : a ≤ degreeCutoff ρ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hfl : (degreeCutoff ρ j : ℝ) ≤ ρ * j := Nat.floor_le (by positivity)
  have haR : (a : ℝ) ≤ ρ * j := (Nat.cast_le.mpr ha').trans hfl
  have hρ2 : ρ ≤ 1 / 2 := by
    have : orderFraction ≤ 1 / 2 := by norm_num [orderFraction]
    linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  nlinarith

lemma pos_and_one_lt_nativeTwistScale (f : HolomorphicNewform) {ae a₀ D : ℝ} (hae : 0 < ae)
    (hea : ae < a₀) (hD : 2 * Real.pi / ae + 1 ≤ D) {Δ : ℤ} (hΔ : ae * D ≤ |(Δ : ℝ)|) :
    0 < D ∧ 1 < nativeTwistScale f Δ ∧ 0 < lowerLogScale f D a₀ := by
  have hpi : 0 < 2 * Real.pi / ae := by positivity
  have hD0 : 0 < D := by linarith
  have hq : 1 ≤ Real.sqrt (level f : ℝ) := by
    rw [Real.one_le_sqrt]
    have : 1 ≤ level f := f.one_le_q
    exact_mod_cast this
  have haeD : 2 * Real.pi < ae * D := by
    have h1 : ae * (2 * Real.pi / ae + 1) ≤ ae * D := mul_le_mul_of_nonneg_left hD hae.le
    have h2 : ae * (2 * Real.pi / ae + 1) = 2 * Real.pi + ae := by field_simp
    linarith
  have hpi0 : 0 < 2 * Real.pi := by positivity
  refine ⟨hD0, ?_, ?_⟩
  · unfold nativeTwistScale conductorScale
    rw [one_lt_div hpi0]
    have : |(Δ : ℝ)| ≤ Real.sqrt (level f : ℝ) * 1 * |(Δ : ℝ)| := by
      rw [mul_one]; exact le_mul_of_one_le_left (abs_nonneg _) hq
    linarith
  · unfold lowerLogScale logConductor conductorScale
    apply Real.log_pos
    rw [one_lt_div hpi0]
    have h1 : ae * D < a₀ * D := mul_lt_mul_of_pos_right hea hD0
    have h2 : a₀ * D ≤ Real.sqrt (level f : ℝ) * D * a₀ := by
      have ha0 : 0 < a₀ := hae.trans hea
      rw [mul_comm a₀ D, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hq
    linarith

/-- The band difference minus its finite truncation, as a coefficient-weighted sum of monomial
band truncation errors. -/
lemma polynomialShort_sub_eq_sum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (ρ D a₀ ae af u w : ℝ) (j : ℕ) (Δ : ℤ) (hC1 : 1 < nativeTwistScale f Δ)
    (hcmin : 0 < lowerLogScale f D a₀) (hu : 0 < u) (hw : 0 < w) :
    (polynomialShort f ρ D a₀ u j Δ - polynomialShort f ρ D a₀ w j Δ) -
        ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
          ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
            (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
                (lowerLogScale f D a₀) w (n : ℝ) j -
              polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
                (lowerLogScale f D a₀) u (n : ℝ) j) *
            ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          ((∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
              quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w
                  (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
                ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u
                  (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) -
            ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
              ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w
                    (j + 2 * a) (n : ℝ) : ℝ) : ℂ) -
                  ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u
                    (j + 2 * a) (n : ℝ) : ℝ) : ℂ)) *
                ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)) := by
  have hc : 0 < nativeTwistLog f Δ := Real.log_pos hC1
  have hκ := halfWeight_pos f
  unfold polynomialShort
  rw [← Finset.sum_sub_distrib]
  have hfin : ∀ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
        (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
            (lowerLogScale f D a₀) w (n : ℝ) j -
          polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
            (lowerLogScale f D a₀) u (n : ℝ) j) *
        ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)) *
          (((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
            (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w
                (j + 2 * a) (n : ℝ) : ℝ) : ℂ) -
              ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u
                (j + 2 * a) (n : ℝ) : ℝ) : ℂ)) *
            ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast this
    rw [polynomialProfile_eq_sum_of_pos ρ D (halfWeight f) (nativeTwistLog f Δ)
      (lowerLogScale f D a₀) w n j hκ hc hcmin hw hn0,
      polynomialProfile_eq_sum_of_pos ρ D (halfWeight f) (nativeTwistLog f Δ)
      (lowerLogScale f D a₀) u n j hκ hc hcmin hu hn0, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold nativeTwistDisplacement
    push_cast
    ring
  rw [Finset.sum_congr rfl hfin, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(short_sub_short_hasSum hRP f Δ hC1 D a₀ u w hcmin hu hw (j + 2 * a)).tsum_eq,
    mul_sub, mul_sub, Finset.mul_sum]

/-- The divisor bound: for every `δ > 0`, `d(n) ≤ C n^δ` for all `n ≠ 0`. -/
lemma exists_card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := max 1 (1 / (δ * Real.log 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMa : ∀ a : ℕ, (a : ℝ) + 1 ≤ M * (2 : ℝ) ^ ((a : ℝ) * δ) := by
    intro a
    have h1 : 1 + (a : ℝ) * δ * Real.log 2 ≤ (2 : ℝ) ^ ((a : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * δ))
      nlinarith
    have h2 : 1 ≤ M * (δ * Real.log 2) := by
      have : 1 / (δ * Real.log 2) ≤ M := le_max_right _ _
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hP0
  refine ⟨M ^ P0, one_le_pow₀ hM1, fun n hn => ?_⟩
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (if p < P0 then M else 1) * ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set a := n.factorization p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    split_ifs with hlt
    · calc (a : ℝ) + 1 ≤ M * (2 : ℝ) ^ ((a : ℝ) * δ) := hMa a
        _ ≤ M * (p : ℝ) ^ ((a : ℝ) * δ) := by
            gcongr
    · have hpP : (2 : ℝ) ^ (1 / δ) ≤ p := by
        have := Nat.le_ceil ((2 : ℝ) ^ (1 / δ))
        have h2 : (P0 : ℝ) ≤ p := by exact_mod_cast not_lt.mp hlt
        linarith
      have hpd : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hpP hδ.le
      have h2a : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
        have := Nat.lt_two_pow_self (n := a)
        exact_mod_cast this
      calc (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := h2a
        _ ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by norm_num) hpd a
        _ = 1 * (p : ℝ) ^ ((a : ℝ) * δ) := by
            rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn_eq : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rfl
  rw [hcard, hn_eq]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P0 then M else 1) *
          ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < P0 then M else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := Finset.prod_mul_distrib
    _ ≤ M ^ P0 * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (fun p => p < P0)).card ≤ (Finset.range P0).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = P0 := Finset.card_range P0

/-- `m` has even valuation at every prime outside `S`. -/
def IsSquareOffSet (S : Finset ℕ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, p ∉ S → Even (m.factorization p)

/-- The `S`-part of `m`. -/
private noncomputable def setSmoothPart (S : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∈ S), p ^ m.factorization p

/-- The square root of the part of `m` outside `S` (meaningful when `IsSquareOffSet S m`). -/
private noncomputable def setSquareRootPart (S : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ∉ S), p ^ (m.factorization p / 2)

private lemma eq_setSmoothPart_mul_setSquareRootPart_sq (S : Finset ℕ) {m : ℕ} (hm : m ≠ 0)
    (hQ : IsSquareOffSet S m) :
    m = setSmoothPart S m * setSquareRootPart S m ^ 2 := by
  unfold setSmoothPart setSquareRootPart
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ∈ S), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  obtain ⟨j, hj⟩ := hQ p hp.1 hp.2
  rw [← pow_mul, hj]
  congr 1
  omega

private lemma setSmoothPart_mem_smoothNumbers (S : Finset ℕ) (m : ℕ) :
    setSmoothPart S m ∈ (S.sup id + 1).smoothNumbers := by
  unfold setSmoothPart
  rw [Nat.mem_smoothNumbers_iff_forall_le]
  constructor
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero
  · intro q _ hq hdvd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    simp only [Finset.mem_filter] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
    subst this
    have : q ≤ S.sup id := Finset.le_sup (f := id) hp.2
    omega

/-- The completely multiplicative weight `n ↦ n^{-τ}`. -/
private noncomputable def rpowMonoidHom (τ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-τ)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `τ > 1/2`, the sums `∑ m^{-τ}` over finite sets of integers that are squares off `S` are
uniformly bounded. -/
lemma exists_sum_rpow_neg_le_of_isSquareOffSet (S : Finset ℕ) {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ F : Finset ℕ, (∀ m ∈ F, m ≠ 0 ∧ IsSquareOffSet S m) →
      ∑ m ∈ F, (m : ℝ) ^ (-τ) ≤ Z := by
  set B := S.sup id + 1 with hB
  have hτ0 : 0 < τ := by linarith
  have hsm := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := rpowMonoidHom τ) (fun {p} hp => by
      change ‖((p : ℝ) ^ (-τ))‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)) B).1
  have hsm' : Summable (B.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-τ))) := by
    rw [← summable_subtype_iff_indicator]
    refine hsm.congr fun m => ?_
    change ‖((m : ℕ) : ℝ) ^ (-τ)‖ = _
    rw [Real.norm_of_nonneg (by positivity)]
    rfl
  have hk : Summable (fun k : ℕ => (k : ℝ) ^ (-(2 * τ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  set Z1 := ∑' n : ℕ, B.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-τ)) n with hZ1
  set Z2 := ∑' k : ℕ, (k : ℝ) ^ (-(2 * τ)) with hZ2
  have hZ10 : 0 ≤ Z1 := tsum_nonneg fun n => by
    unfold Set.indicator; split_ifs <;> positivity
  have hZ20 : 0 ≤ Z2 := tsum_nonneg fun k => by positivity
  refine ⟨Z1 * Z2, mul_nonneg hZ10 hZ20, fun F hF => ?_⟩
  set φ : ℕ → ℕ × ℕ := fun m => (setSmoothPart S m, setSquareRootPart S m) with hφ
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    have e1 := eq_setSmoothPart_mul_setSquareRootPart_sq S (hF m hm).1 (hF m hm).2
    have e2 := eq_setSmoothPart_mul_setSquareRootPart_sq S (hF m' hm').1 (hF m' hm').2
    simp only [hφ, Prod.mk.injEq] at h
    rw [e1, e2, h.1, h.2]
  have hterm : ∀ m ∈ F, (m : ℝ) ^ (-τ) =
      ((φ m).1 : ℝ) ^ (-τ) * ((φ m).2 : ℝ) ^ (-(2 * τ)) := by
    intro m hm
    have e1 := eq_setSmoothPart_mul_setSquareRootPart_sq S (hF m hm).1 (hF m hm).2
    simp only [hφ]
    conv_lhs => rw [e1]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast
    ring
  calc ∑ m ∈ F, (m : ℝ) ^ (-τ)
      = ∑ m ∈ F, ((φ m).1 : ℝ) ^ (-τ) * ((φ m).2 : ℝ) ^ (-(2 * τ)) :=
        Finset.sum_congr rfl hterm
    _ = ∑ x ∈ F.image φ, (x.1 : ℝ) ^ (-τ) * (x.2 : ℝ) ^ (-(2 * τ)) :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => (x.1 : ℝ) ^ (-τ) * (x.2 : ℝ) ^ (-(2 * τ)))
          hinj).symm
    _ ≤ ∑ x ∈ (F.image (fun m => (φ m).1)) ×ˢ (F.image (fun m => (φ m).2)),
          (x.1 : ℝ) ^ (-τ) * (x.2 : ℝ) ^ (-(2 * τ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨m, hm, rfl⟩ := hx
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hm, Finset.mem_image_of_mem _ hm⟩
        · intro x _ _
          positivity
    _ = (∑ s ∈ F.image (fun m => (φ m).1), (s : ℝ) ^ (-τ)) *
          ∑ k ∈ F.image (fun m => (φ m).2), (k : ℝ) ^ (-(2 * τ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    _ ≤ Z1 * Z2 := by
        apply mul_le_mul _ _ (Finset.sum_nonneg fun k _ => by positivity) hZ10
        · calc ∑ s ∈ F.image (fun m => (φ m).1), (s : ℝ) ^ (-τ)
              = ∑ s ∈ F.image (fun m => (φ m).1),
                  B.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-τ)) s := by
                refine Finset.sum_congr rfl fun s hs => ?_
                rw [Finset.mem_image] at hs
                obtain ⟨m, _, rfl⟩ := hs
                rw [Set.indicator_of_mem (setSmoothPart_mem_smoothNumbers S m)]
            _ ≤ Z1 := hsm'.sum_le_tsum _ (fun n _ => by
                unfold Set.indicator; split_ifs <;> positivity)
        · exact hk.sum_le_tsum _ (fun k _ => by positivity)

/-- A multiplicative state built from a decoded prime state is real. -/
lemma conj_multiplicativeState_decodePrimeState (ω : ℕ → Fin 3) (n : ℕ) :
    (starRingEnd ℂ) (multiplicativeState (decodePrimeState ω) n) =
      multiplicativeState (decodePrimeState ω) n := by
  rw [multiplicativeState_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow]
  congr 1
  unfold decodePrimeState
  simp

end AnalyticRankExpDecay

end
