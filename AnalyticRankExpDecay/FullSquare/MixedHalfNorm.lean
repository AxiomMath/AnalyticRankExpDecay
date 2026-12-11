module

public import AnalyticRankExpDecay.FullSquare.FourthMoment

import AnalyticRankExpDecay.FullSquare.CharacterValues
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.HalfRatioNorm
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The finite mixed half-product norm

The fourth-moment norm of `P_X(σ) L_H(1/2 + δ/2 + it)^{1/2}` in the prime model, for
`σ = 1/2 + δ`, is bounded by `C (1 + |t|/δ)^{18}`. The proof shifts the cutoff integral to the
line `Re w = 1/log X`, where the cutoff kernel is `O(log X (1 + |w| log X)^{-20})`, writes the
product as an integral over that line of ratios of Euler half powers, and combines Hölder's
inequality in the contour variable with Tonelli (`lintegral_rpow_four_le_of_le_lintegral`) and the
fourth moments of the half powers of `FullSquare.HalfPower.ModelNorm`.

The file also provides the comparison of Bochner and lower Lebesgue integrals of `‖A‖^r`, the
kernel volume `V = ∫ (1 + |v|)^{-2} dv`, and elementary bounds for the fixed and Euler half
powers.

## Main results

* `finite_half_mixed_norm`: `‖P_X(σ) L_H(1/2 + δ/2 + it)^{1/2}‖_{4,ν} ≤ C (1 + |t|/δ)^{18}`.
* `lintegral_rpow_four_le_of_le_lintegral`: Hölder in the contour variable followed by Tonelli.
* `lintegral_weight_le`: `∫ ℓ E(t)^{-2} dt ≤ V` when `E(t) ≥ 1 + |ℓ t|`.
* `norm_fixedEulerHalf_div_le`: ratios of fixed half powers on `Re s ≥ 1/2` are bounded.
-/

@[expose] public section

open scoped ContDiff

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Bochner versus Lebesgue integrals of powers of norms -/

/-- The Bochner integral of `‖A‖^r` is at most the real part of the corresponding lower
Lebesgue integral. -/
lemma integral_norm_rpow_le_toReal_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ϖ, ‖A ϖ‖ ^ r ∂μ ≤ (∫⁻ ϖ, ‖A ϖ‖ₑ ^ r ∂μ).toReal := by
  by_cases hi : Integrable (fun ϖ => ‖A ϖ‖ ^ r) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => by positivity)) hi.1]
    apply le_of_eq
    congr 1
    apply lintegral_congr
    intro ϖ
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]
  · rw [integral_undef hi]
    exact ENNReal.toReal_nonneg

/-- For a bounded measurable `A`, an `L^r` bound `(∫ ‖A‖^r)^{1/r} ≤ B` gives
`∫⁻ ‖A‖ₑ^r ≤ B^r`. -/
lemma lintegral_enorm_rpow_le_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → ℂ) (hA : Measurable A) (K : ℝ)
    (hK : ∀ ϖ, ‖A ϖ‖ ≤ K) {r : ℝ} (hr : 0 < r) {B : ℝ}
    (h : (∫ ϖ, ‖A ϖ‖ ^ r ∂μ) ^ (1 / r) ≤ B) :
    ∫⁻ ϖ, ‖A ϖ‖ₑ ^ r ∂μ ≤ ENNReal.ofReal (B ^ r) := by
  have hmeas : AEStronglyMeasurable (fun ϖ => ‖A ϖ‖ ^ r) μ :=
    (hA.norm.pow_const r).aestronglyMeasurable
  have hi : Integrable (fun ϖ => ‖A ϖ‖ ^ r) μ := by
    refine Integrable.of_bound hmeas (K ^ r) (ae_of_all _ (fun ϖ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hK ϖ) hr.le
  have h0 : 0 ≤ ∫ ϖ, ‖A ϖ‖ ^ r ∂μ := integral_nonneg (fun _ => by positivity)
  have hle : ∫ ϖ, ‖A ϖ‖ ^ r ∂μ ≤ B ^ r := by
    have := Real.rpow_le_rpow (by positivity) h hr.le
    rwa [one_div, Real.rpow_inv_rpow h0 hr.ne'] at this
  calc ∫⁻ ϖ, ‖A ϖ‖ₑ ^ r ∂μ = ∫⁻ ϖ, ENNReal.ofReal (‖A ϖ‖ ^ r) ∂μ := by
        apply lintegral_congr
        intro ϖ
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    _ = ENNReal.ofReal (∫ ϖ, ‖A ϖ‖ ^ r ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by positivity))).symm
    _ ≤ ENNReal.ofReal (B ^ r) := ENNReal.ofReal_le_ofReal hle

/-- `V = ∫ (1 + |v|)^{-2} dv`. -/
noncomputable def kernelVolume : ℝ := ∫ v : ℝ, (1 + ‖v‖) ^ (-(2 : ℝ))

/-- `(1 + |v|)^{-2}` is integrable on `ℝ`. -/
lemma integrable_one_add_norm_two :
    Integrable (fun v : ℝ => (1 + ‖v‖) ^ (-(2 : ℝ))) :=
  integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)

/-- `V ≥ 0`. -/
lemma kernelVolume_nonneg : 0 ≤ kernelVolume :=
  integral_nonneg (fun _ => by positivity)

/-- `‖e^u / e^v‖ ≤ e^{‖u‖ + ‖v‖}`. -/
lemma norm_exp_div_exp_le (u v : ℂ) :
    ‖Complex.exp u / Complex.exp v‖ ≤ Real.exp (‖u‖ + ‖v‖) := by
  rw [← Complex.exp_sub, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (u - v).re ≤ ‖u - v‖ := Complex.re_le_norm _
    _ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _

/-- Half of the good-prime Euler logarithm is bounded by `∑_{p ∈ H} B_p` on `Re s ≥ 1/2`. -/
lemma norm_half_sum_localEulerLogSeries_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {H : Finset ℕ}
    (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ} (hξ : ∀ p ∈ H, ‖ξ p‖ ≤ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (ξ p) s‖ ≤ ∑ p ∈ H, seriesBound p := by
  rw [norm_mul]
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 := norm_goodEulerLog_le hRP f hH hξ hs
  unfold goodEulerLog at h2
  have h3 : 0 ≤ ∑ p ∈ H, seriesBound p := Finset.sum_nonneg (fun p _ => seriesBound_nonneg p)
  rw [h1]
  linarith

/-- The ratio of the fixed half powers at two points of `Re s ≥ 1/2` is bounded by
`exp(2 ∑_{p ∈ S} B_p)`. -/
lemma norm_fixedEulerHalf_div_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {eta : ℕ → ℂ} (heta : ∀ p ∈ S, ‖eta p‖ ≤ 1)
    {s₁ s₂ : ℂ} (h₁ : 1 / 2 ≤ s₁.re) (h₂ : 1 / 2 ≤ s₂.re) :
    ‖fixedEulerHalf f S eta s₂ / fixedEulerHalf f S eta s₁‖ ≤
      Real.exp (∑ p ∈ S, seriesBound p + ∑ p ∈ S, seriesBound p) := by
  unfold fixedEulerHalf
  refine (norm_exp_div_exp_le _ _).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_add (norm_half_sum_localEulerLogSeries_le hRP f hS heta h₂)
      (norm_half_sum_localEulerLogSeries_le hRP f hS heta h₁)

/-- The good-prime Euler logarithm at the decoded state is measurable in the state. -/
lemma measurable_goodEulerLog_decode_fixed (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {H : Finset ℕ} (hH : ∀ p ∈ H, p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Measurable (fun ϖ : ℕ → Fin 3 => goodEulerLog f H (decodePrimeState ϖ) s) := by
  have h1 := measurable_goodEulerLog_decode hRP f hH (g := fun _ => s) continuous_const
    (fun _ => hs)
  have h2 : Measurable (fun ϖ : ℕ → Fin 3 => (ϖ, (0 : ℝ))) :=
    measurable_id.prodMk measurable_const
  have heq : (fun ϖ : ℕ → Fin 3 => goodEulerLog f H (decodePrimeState ϖ) s) =
      (fun q : (ℕ → Fin 3) × ℝ => goodEulerLog f H (decodePrimeState q.1) s) ∘
        (fun ϖ : ℕ → Fin 3 => (ϖ, (0 : ℝ))) := by
    funext ϖ; rfl
  rw [heq]
  exact h1.comp h2

/-- The fixed half power does not vanish. -/
lemma fixedEulerHalf_ne_zero (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (s : ℂ) : fixedEulerHalf f S eta s ≠ 0 := Complex.exp_ne_zero _

/-- The Euler half power does not vanish. -/
lemma eulerHalfPower_ne_zero (f : HolomorphicNewform) (H : Finset ℕ) (ξ : ℕ → ℂ)
    (s : ℂ) : eulerHalfPower f H ξ s ≠ 0 := Complex.exp_ne_zero _

/-! ### Measurability of the decoded multiplicative state -/

/-- `ϖ ↦ ξ_ϖ(n)` is measurable for the decoded state. -/
lemma measurable_multiplicativeState_decode (n : ℕ) :
    Measurable (fun ϖ : ℕ → Fin 3 => multiplicativeState (decodePrimeState ϖ) n) := by
  unfold multiplicativeState Finsupp.prod
  exact Finset.measurable_prod _ (fun p _ =>
    ((measurable_pi_apply p).comp measurable_decodePrimeState).pow_const _)

/-! ### Hölder in the contour variable and Tonelli (fourth moment) -/

/-- Hölder: `(∫⁻ h)^4 ≤ (∫⁻ h^4) ν(ℝ)^3`. -/
lemma lintegral_rpow_four_le {ν : Measure ℝ} {h : ℝ → ENNReal} (hh : Measurable h) :
    (∫⁻ t, h t ∂ν) ^ (4 : ℝ) ≤ (∫⁻ t, h t ^ (4 : ℝ) ∂ν) * ν Set.univ ^ (3 : ℝ) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hh.aemeasurable
    (aemeasurable_const (b := (1 : ENNReal)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at H
  calc (∫⁻ t, h t ∂ν) ^ (4 : ℝ)
      ≤ ((∫⁻ t, h t ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) * ν Set.univ ^ (1 / (4 / 3) : ℝ)) ^ (4 : ℝ) :=
        ENNReal.rpow_le_rpow H (by norm_num)
    _ = (∫⁻ t, h t ^ (4 : ℝ) ∂ν) * ν Set.univ ^ (3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- Hölder in the contour variable and Tonelli: if `G ≤ c ∫⁻ h(·, t) dν`, `ν(ℝ) ≤ V` and every
fourth moment `∫⁻ h(·, t)^4 dμ` is at most `A^4`, then `∫⁻ G^4 dμ ≤ (c V A)^4`. -/
lemma lintegral_rpow_four_le_of_le_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure ℝ) [SFinite ν] (G : Ω → ENNReal)
    (h : Ω → ℝ → ENNReal) (hh : Measurable (Function.uncurry h))
    {c V A : ℝ} (hc : 0 ≤ c) (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hG : ∀ ϖ, G ϖ ≤ ENNReal.ofReal c * (∫⁻ t, h ϖ t ∂ν))
    (hν : ν Set.univ ≤ ENNReal.ofReal V)
    (hhA : ∀ t, ∫⁻ ϖ, h ϖ t ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (A ^ (4 : ℝ))) :
    ∫⁻ ϖ, G ϖ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal ((c * V * A) ^ (4 : ℝ)) := by
  have hsec : ∀ ϖ, Measurable (h ϖ) := fun ϖ => hh.comp (measurable_const.prodMk measurable_id)
  have hνtop : ν Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν
  have hmeas2 : Measurable (Function.uncurry fun ϖ t => h ϖ t ^ (4 : ℝ)) := hh.pow_const _
  calc ∫⁻ ϖ, G ϖ ^ (4 : ℝ) ∂μ
      ≤ ∫⁻ ϖ, ENNReal.ofReal c ^ (4 : ℝ) * ν Set.univ ^ (3 : ℝ) *
          ∫⁻ t, h ϖ t ^ (4 : ℝ) ∂ν ∂μ := by
        refine lintegral_mono (fun ϖ => ?_)
        calc G ϖ ^ (4 : ℝ) ≤ (ENNReal.ofReal c * (∫⁻ t, h ϖ t ∂ν)) ^ (4 : ℝ) :=
              ENNReal.rpow_le_rpow (hG ϖ) (by norm_num)
          _ = ENNReal.ofReal c ^ (4 : ℝ) * (∫⁻ t, h ϖ t ∂ν) ^ (4 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          _ ≤ ENNReal.ofReal c ^ (4 : ℝ) *
                ((∫⁻ t, h ϖ t ^ (4 : ℝ) ∂ν) * ν Set.univ ^ (3 : ℝ)) := by
              gcongr
              exact lintegral_rpow_four_le (hsec ϖ)
          _ = _ := by ring
    _ = ENNReal.ofReal c ^ (4 : ℝ) * ν Set.univ ^ (3 : ℝ) *
          ∫⁻ t, ∫⁻ ϖ, h ϖ t ^ (4 : ℝ) ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hνtop))]
        rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    _ ≤ ENNReal.ofReal c ^ (4 : ℝ) * ν Set.univ ^ (3 : ℝ) *
          ∫⁻ _t, ENNReal.ofReal (A ^ (4 : ℝ)) ∂ν := by
        gcongr with t
        exact hhA t
    _ = ENNReal.ofReal c ^ (4 : ℝ) * ν Set.univ ^ (4 : ℝ) * ENNReal.ofReal (A ^ (4 : ℝ)) := by
        rw [lintegral_const]
        have : ν Set.univ ^ (4 : ℝ) = ν Set.univ ^ (3 : ℝ) * ν Set.univ := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            ENNReal.rpow_natCast, ENNReal.rpow_natCast, pow_succ]
        rw [this]
        ring
    _ ≤ ENNReal.ofReal c ^ (4 : ℝ) * ENNReal.ofReal V ^ (4 : ℝ) *
          ENNReal.ofReal (A ^ (4 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal ((c * V * A) ^ (4 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hV (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hc hV,
          ← Real.mul_rpow (by positivity) hA]

/-! ### The contour weight -/

/-- `∫ ℓ E(t)^{-2} dt ≤ V` whenever `E(t) ≥ 1 + |ℓ t|`. -/
lemma lintegral_weight_le {ℓ : ℝ} (hℓ : 0 < ℓ) {E : ℝ → ℝ}
    (hE : ∀ t, 1 + ‖ℓ * t‖ ≤ E t) :
    ∫⁻ t : ℝ, ENNReal.ofReal (ℓ * E t ^ (-(2 : ℝ))) ≤ ENNReal.ofReal kernelVolume := by
  have hint : Integrable (fun t : ℝ => ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm_two.comp_mul_left' hℓ.ne').const_mul ℓ
  calc _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) := by
        refine lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (hE t)
          (by norm_num)) hℓ.le
    _ = ENNReal.ofReal (∫ t : ℝ, ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun _ => by positivity))).symm
    _ = ENNReal.ofReal kernelVolume := by
        congr 1
        rw [integral_const_mul, Measure.integral_comp_mul_left
          (fun v : ℝ => (1 + ‖v‖) ^ (-(2 : ℝ))) ℓ, kernelVolume, smul_eq_mul,
          abs_inv, abs_of_pos hℓ]
        field_simp

/-! ### The cutoff kernel on the line `Re w = 1 / log X` -/

private lemma norm_cutoffKernel_pos_line_le {CF : ℝ}
    (hCF : ∀ z : ℂ, ‖cutoffTransform z‖ ≤
      CF * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-((20 : ℕ) : ℤ)))
    {X : ℝ} (hX : 1 < X) (u : ℝ) :
    ‖cutoffKernel X (((1 / Real.log X : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      CF * Real.exp 1 * Real.log X *
        (1 + ‖(((1 / Real.log X : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (Real.log X : ℂ)‖) ^
          (-(20 : ℝ)) := by
  rw [cutoffKernel]
  set ℓ := Real.log X with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos hX
  set w : ℂ := ((1 / ℓ : ℝ) : ℂ) + (u : ℂ) * Complex.I with hw
  set z : ℂ := w * (ℓ : ℂ) with hz
  have hzre : z.re = 1 := by
    simp only [hz, hw, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
    field_simp
    ring
  have hz1 : 1 ≤ ‖z‖ := by
    have := Complex.re_le_norm z
    rw [hzre] at this
    exact this
  have hwz : ‖w‖ = ‖z‖ / ℓ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
    field_simp
  have hw0 : 0 < ‖w‖ := by rw [hwz]; exact div_pos (by linarith) hℓ
  have hF := hCF z
  have hmax : max (z.re / 2) z.re = 1 := by
    rw [hzre]; norm_num
  rw [hmax] at hF
  have hpow : (1 + ‖z‖) ^ (-((20 : ℕ) : ℤ)) = (1 + ‖z‖) ^ (-(20 : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; ring_nf
  rw [hpow] at hF
  have hFn : 0 ≤ ‖cutoffTransform z‖ := norm_nonneg _
  rw [norm_div, div_le_iff₀ hw0, hwz]
  have hpos : 0 ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(20 : ℝ)) := le_trans hFn hF
  calc ‖cutoffTransform z‖ ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(20 : ℝ)) := hF
    _ ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(20 : ℝ)) * ‖z‖ :=
        le_mul_of_one_le_right hpos hz1
    _ = CF * Real.exp 1 * ℓ * (1 + ‖z‖) ^ (-(20 : ℝ)) * (‖z‖ / ℓ) := by
        field_simp

/-! ### The finite mixed half-product norm -/

/-- **Finite mixed half-product norm.** Fix a newform `f` and an admissible class `(s₀, a)`.
There is a constant `C` such that for `D > 1`, integers `256 ≤ J ≤ j` with `j ≤ L / 64`
(`L = log D`), every real `t`, every finite set `H` of good primes containing every good prime
at most `X = D^{1/256}`, and either zero-mass law,
`‖P_X(σ) L_H(1/2 + δ/2 + it)_E^{1/2}‖_{4,ν} ≤ C (1 + |t| / δ)^18`, with `σ = 1/2 + δ` and
`δ = j / L`. -/
theorem finite_half_mixed_norm (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) :
    ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∀ J j : ℕ, 256 ≤ J → J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∀ t : ℝ, ∀ H : Finset ℕ, (∀ p ∈ H, Nat.Prime p ∧ p ∉ badPrimes f) →
      (∀ p : ℕ, Nat.Prime p → p ∉ badPrimes f → (p : ℝ) ≤ fullLength D → p ∈ H) →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
        (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s₀ a) hnu heta 4
          (fun xi =>
            finitePolynomialEval
                (halfReciprocalPolynomial f (badPrimes f) (fixedClassState f s₀ a)
                  (modelSigma D j) (fullLength D)) (multiplicativeState xi) *
              finiteEulerHalf f (badPrimes f) H (fixedClassState f s₀ a) xi
                ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) ≤
          C * (1 + |t| / modelShift D j) ^ 18 := by
  classical
  have hSprime : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hη : ∀ p ∈ badPrimes f, fixedClassState f s₀ a p ∈ ({-1, 0, 1} : Set ℂ) :=
    fun p hp => fixedClassState_mem_neg_one_zero_one f s₀ a hp
  have hηn : ∀ p ∈ badPrimes f, ‖fixedClassState f s₀ a p‖ ≤ 1 :=
    fun p hp => norm_le_one_of_mem_states (hη p hp)
  obtain ⟨Cr, hCr0, hCr⟩ :=
    finiteEulerHalf_ratio_modelNorm_le hRP f (fixedClassState f s₀ a) hη 4 (by norm_num)
  obtain ⟨CF, hCF⟩ := cutoffTransform_decay 20
  have hCF0 : 0 ≤ CF := by
    have h0 := hCF 0
    have hpos : 0 < Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) *
        (1 + ‖(0 : ℂ)‖) ^ (-((20 : ℕ) : ℤ)) := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have : CF * Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) *
        (1 + ‖(0 : ℂ)‖) ^ (-((20 : ℕ) : ℤ)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hpos
    linarith [norm_nonneg (cutoffTransform 0)]
  set M : ℝ := Real.exp (∑ p ∈ badPrimes f, seriesBound p + ∑ p ∈ badPrimes f, seriesBound p)
    with hMdef
  have hM0 : 0 < M := Real.exp_pos _
  set c : ℝ := 1 / (2 * Real.pi) * (CF * Real.exp 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set A0 : ℝ := M * Cr * (4 : ℝ) ^ (18 : ℝ) with hA0def
  have hA00 : 0 ≤ A0 := by positivity
  refine ⟨c * kernelVolume * A0, ?_⟩
  intro D hD1 J j hJ hJj hjL t H hH hXH nu hnulaw hnu heta
  have hj256 : (256 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hJj
  have hL : 0 < logScale D := by linarith
  have hδ : 0 < modelShift D j := div_pos (by linarith) hL
  have hδ4 : modelShift D j / 2 ≤ 1 / 4 := by
    unfold modelShift
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hL]
    linarith
  have hX : 1 < fullLength D := Real.one_lt_rpow hD1 (by norm_num)
  have hℓeq : Real.log (fullLength D) = logScale D / 256 := by
    unfold fullLength logScale
    rw [Real.rpow_eq_pow, Real.log_rpow (by linarith)]
    ring
  have hℓ : 0 < Real.log (fullLength D) := Real.log_pos hX
  have hδℓeq : modelShift D j * Real.log (fullLength D) = (j : ℝ) / 256 := by
    rw [hℓeq]
    unfold modelShift
    field_simp
  have hδℓ : 1 ≤ modelShift D j * Real.log (fullLength D) := by
    rw [hδℓeq, le_div_iff₀ (by norm_num)]
    linarith
  set S := badPrimes f with hSdef
  set η := fixedClassState f s₀ a with hηdef
  set X := fullLength D with hXdef
  set ℓ := Real.log X with hℓdef
  set σ := modelSigma D j with hσdef
  set δ := modelShift D j with hδdef
  have hσδ : σ = 1 / 2 + δ := rfl
  have hσ0 : 0 < σ := by rw [hσδ]; linarith
  set a0 : ℝ := 1 / ℓ with ha0def
  have ha0 : 0 < a0 := by positivity
  have ha0ℓ : a0 * ℓ = 1 := by rw [ha0def]; field_simp
  have ha0δ : a0 ≤ δ := by
    rw [ha0def, div_le_iff₀ hℓ]
    linarith
  have hXH' : ∀ p ∈ goodPrimePrefix S X, p ∈ H := by
    intro p hp
    unfold goodPrimePrefix at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hpX⟩, hpp, hpS⟩ := hp
    refine hXH p hpp hpS ?_
    have hX0 : 0 ≤ X := by linarith
    exact le_trans (by exact_mod_cast hpX) (Nat.floor_le hX0)
  have hHprime : ∀ p ∈ H, p.Prime := fun p hp => (hH p hp).1
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  -- the contour points
  set s : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 + δ / 2 := by simp [hsdef]
  have hsre' : 1 / 2 ≤ s.re := by rw [hsre]; linarith
  let s₂ : ℝ → ℂ := fun u => (σ : ℂ) + (a0 : ℂ) + (u : ℂ) * Complex.I
  have hs₂re : ∀ u : ℝ, (s₂ u).re = σ + a0 := by
    intro u
    simp [s₂]
  have hs₂re' : ∀ u : ℝ, 1 / 2 ≤ (s₂ u).re := fun u => by rw [hs₂re]; linarith
  have hs₂c : Continuous s₂ := by
    simp only [s₂]
    fun_prop
  have hσre : 1 / 2 ≤ ((σ : ℂ)).re := by simp only [Complex.ofReal_re]; linarith
  set sq : ℂ := ((Real.sqrt (fixedReciprocal f S η σ) : ℝ) : ℂ) with hsqdef
  have hanchor : sq * fixedEulerHalf f S η (σ : ℂ) = 1 :=
    sqrt_fixedReciprocal_mul_fixedEulerHalf hRP f S hSprime η hη hσ0
  let Rf : ℝ → (ℕ → ℂ) → ℂ := fun u ξ =>
    sq * fixedEulerHalf f S η s * (eulerHalfPower f H ξ s / eulerHalfPower f H ξ (s₂ u))
  let Qf : ℝ → (ℕ → ℂ) → ℂ := fun u ξ =>
    finiteEulerHalf f S H η ξ s / finiteEulerHalf f S H η ξ (s₂ u)
  let wpt : ℝ → ℂ := fun u => ((1 / ℓ : ℝ) : ℂ) + (u : ℂ) * Complex.I
  -- the exact positive contour identity, state by state
  have hpt : ∀ ϖ : ℕ → Fin 3,
      finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ϖ)) *
        finiteEulerHalf f S H η (decodePrimeState ϖ) s =
      (((1 / (2 * Real.pi) : ℝ)) : ℂ) *
        ∫ u : ℝ, cutoffKernel X (wpt u) * Rf u (decodePrimeState ϖ) := by
    intro ϖ
    rw [halfReciprocalPolynomial_positive_contour hRP f η H hH X a0 hX ha0 hXH' σ hσ0 s
       (decodePrimeState ϖ) (fun p _ => decodePrimeState_mem ϖ p)]
    have hint : (fun u : ℝ => cutoffKernel X (wpt u) * Rf u (decodePrimeState ϖ)) =
        fun u : ℝ => (sq * fixedEulerHalf f S η s) *
          (cutoffKernel X ((a0 : ℂ) + (u : ℂ) * Complex.I) *
            (eulerHalfPower f H (decodePrimeState ϖ) s /
              eulerHalfPower f H (decodePrimeState ϖ)
                  ((σ : ℂ) + (a0 : ℂ) + (u : ℂ) * Complex.I))) := by
      funext u
      simp only [Rf, wpt, s₂, ha0def]
      ring
    rw [hint, integral_const_mul]
    ring
  -- the weight in the contour variable
  let E : ℝ → ℝ := fun u => 1 + ‖wpt u * (ℓ : ℂ)‖
  have hE1 : ∀ u, 1 ≤ E u := fun u => by
    have := norm_nonneg (wpt u * (ℓ : ℂ))
    simp only [E]
    linarith
  have hE0 : ∀ u, 0 < E u := fun u => lt_of_lt_of_le one_pos (hE1 u)
  have hEc : Continuous E := by
    simp only [E, wpt]
    fun_prop
  have hEt : ∀ u, 1 + ‖ℓ * u‖ ≤ E u := by
    intro u
    simp only [E]
    have : ‖ℓ * u‖ ≤ ‖wpt u * (ℓ : ℂ)‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      simp [wpt, Complex.mul_im, Real.norm_eq_abs, mul_comm]
    linarith
  let ρ : ℝ → ENNReal := fun u => ENNReal.ofReal (ℓ * E u ^ (-(2 : ℝ)))
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_const.mul (hEc.rpow_const (fun u => Or.inl (hE0 u).ne'))
  let ν : Measure ℝ := volume.withDensity ρ
  -- measurability
  have hRm : Measurable (fun q : (ℕ → Fin 3) × ℝ => Rf q.2 (decodePrimeState q.1)) := by
    have h1 : Measurable (fun q : (ℕ → Fin 3) × ℝ =>
        goodEulerLog f H (decodePrimeState q.1) s) :=
      (measurable_goodEulerLog_decode_fixed hRP f hHprime hsre').comp measurable_fst
    have h2 := measurable_goodEulerLog_decode hRP f hHprime hs₂c hs₂re'
    simp only [Rf, eulerHalfPower]
    exact ((Complex.measurable_exp.comp (h1.const_mul _)).div
      (Complex.measurable_exp.comp (h2.const_mul _))).const_mul _
  let h : (ℕ → Fin 3) → ℝ → ENNReal := fun ϖ u =>
    ‖Rf u (decodePrimeState ϖ)‖ₑ * ENNReal.ofReal (E u ^ (-(18 : ℝ)))
  have hhm : Measurable (Function.uncurry h) := by
    have hEm : Measurable (fun q : (ℕ → Fin 3) × ℝ => ENNReal.ofReal (E q.2 ^ (-(18 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((hEc.rpow_const (fun u => Or.inl (hE0 u).ne')).measurable.comp measurable_snd)
    exact hRm.eNorm.mul hEm
  -- the kernel bound gives the pointwise domination by `ρ · h`
  have hG : ∀ ϖ : ℕ → Fin 3,
      ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ϖ)) *
        finiteEulerHalf f S H η (decodePrimeState ϖ) s‖ₑ ≤
      ENNReal.ofReal c * (∫⁻ u, h ϖ u ∂ν) := by
    intro ϖ
    have hcn : ‖(((1 / (2 * Real.pi) : ℝ)) : ℂ)‖ₑ = ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [← ofReal_norm]
      congr 1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hpt ϖ, eNorm_mul, hcn]
    have hsec : Measurable (h ϖ) := by
      have h2 : Measurable (fun u : ℝ => (ϖ, u)) := measurable_const.prodMk measurable_id
      have heq : h ϖ = Function.uncurry h ∘ (fun u : ℝ => (ϖ, u)) := by funext u; rfl
      rw [heq]
      exact hhm.comp h2
    rw [show (∫⁻ u, h ϖ u ∂ν) = ∫⁻ u,
        (ρ * h ϖ) u from lintegral_withDensity_eq_lintegral_mul _ hρm hsec]
    calc ENNReal.ofReal (1 / (2 * Real.pi)) *
          ‖∫ u : ℝ, cutoffKernel X (wpt u) * Rf u (decodePrimeState ϖ)‖ₑ
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ u, ‖cutoffKernel X (wpt u) * Rf u (decodePrimeState ϖ)‖ₑ := by
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ u, ENNReal.ofReal (CF * Real.exp 1) * (ρ * h ϖ) u := by
          gcongr with u
          rw [eNorm_mul]
          have hK := norm_cutoffKernel_pos_line_le hCF hX u
          have hsplitE : E u ^ (-(20 : ℝ)) = E u ^ (-(2 : ℝ)) * E u ^ (-(18 : ℝ)) := by
            rw [← Real.rpow_add (hE0 u)]; norm_num
          calc ‖cutoffKernel X (wpt u)‖ₑ * ‖Rf u (decodePrimeState ϖ)‖ₑ
              ≤ ENNReal.ofReal (CF * Real.exp 1 * ℓ * E u ^ (-(20 : ℝ))) *
                  ‖Rf u (decodePrimeState ϖ)‖ₑ := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal hK
            _ = ENNReal.ofReal (CF * Real.exp 1) * (ρ * h ϖ) u := by
                simp only [Pi.mul_apply, ρ, h]
                rw [hsplitE, show CF * Real.exp 1 * ℓ * (E u ^ (-(2 : ℝ)) * E u ^ (-(18 : ℝ))) =
                  (CF * Real.exp 1) * ((ℓ * E u ^ (-(2 : ℝ))) * E u ^ (-(18 : ℝ))) by ring]
                have h2 : 0 ≤ ℓ * E u ^ (-(2 : ℝ)) :=
                  mul_nonneg hℓ.le (Real.rpow_pos_of_pos (hE0 u) _).le
                have hCFe : 0 ≤ CF * Real.exp 1 := mul_nonneg hCF0 (Real.exp_pos _).le
                rw [ENNReal.ofReal_mul hCFe, ENNReal.ofReal_mul h2]
                ring
      _ = ENNReal.ofReal (1 / (2 * Real.pi)) *
            (ENNReal.ofReal (CF * Real.exp 1) * ∫⁻ u, (ρ * h ϖ) u) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal c * ∫⁻ u, (ρ * h ϖ) u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- the total mass of the weight
  have hν : ν Set.univ ≤ ENNReal.ofReal kernelVolume := by
    simp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_weight_le hℓ hEt
  -- the half ratio
  have hQnorm : ∀ (u : ℝ) (ϖ : ℕ → Fin 3), ‖Qf u (decodePrimeState ϖ)‖ ≤
      Real.exp ((∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p) +
        (∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p)) := by
    intro u ϖ
    simp only [Qf, finiteEulerHalf, fixedEulerHalf, eulerHalfPower, goodEulerLog]
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine (norm_exp_div_exp_le _ _).trans (Real.exp_le_exp.mpr ?_)
    have a1 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn hsre'
    have a2 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn (hs₂re' u)
    have b1 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ϖ p) hsre'
    have b2 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ϖ p)
      (hs₂re' u)
    have c1 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p) s)
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ϖ p) s)
    have c2 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p) (s₂ u))
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ϖ p) (s₂ u))
    linarith
  have hQm : ∀ u : ℝ, Measurable (fun ϖ : ℕ → Fin 3 => Qf u (decodePrimeState ϖ)) := by
    intro u
    have h1 := measurable_goodEulerLog_decode_fixed hRP f hHprime hsre'
    have h2 := measurable_goodEulerLog_decode_fixed hRP f hHprime (hs₂re' u)
    simp only [Qf, finiteEulerHalf, eulerHalfPower]
    exact ((Complex.measurable_exp.comp (h1.const_mul _)).const_mul _).div
      ((Complex.measurable_exp.comp (h2.const_mul _)).const_mul _)
  have hRQ : ∀ (u : ℝ) (ξ : ℕ → ℂ), ‖Rf u ξ‖ ≤ M * ‖Qf u ξ‖ := by
    intro u ξ
    have hsq : sq = (fixedEulerHalf f S η (σ : ℂ))⁻¹ := eq_inv_of_mul_eq_one_left hanchor
    have hid : Rf u ξ = Qf u ξ *
        (fixedEulerHalf f S η (s₂ u) / fixedEulerHalf f S η (σ : ℂ)) := by
      simp only [Rf, Qf, finiteEulerHalf]
      rw [hsq]
      have := fixedEulerHalf_ne_zero f S η (σ : ℂ)
      have := fixedEulerHalf_ne_zero f S η (s₂ u)
      have := eulerHalfPower_ne_zero f H ξ (s₂ u)
      field_simp
    rw [hid, norm_mul, mul_comm M]
    gcongr
    exact norm_fixedEulerHalf_div_le hRP f hSprime hηn hσre (hs₂re' u)
  have hQb : ∀ u : ℝ, modelNorm nu S η hnu heta 4 (Qf u) ≤
      Cr * (1 + ‖s - s₂ u‖ / (δ / 2)) ^ (2 + 4 * (4 : ℝ)) := by
    intro u
    refine hCr H hH (δ / 2) s (s₂ u) (by positivity) hδ4 (by rw [hsre]) ?_ nu hnulaw hnu
    rw [hs₂re, hσδ]
    linarith
  set T : ℝ := 1 + |t| / δ with hTdef
  have hT1 : 1 ≤ T := by
    have : 0 ≤ |t| / δ := by positivity
    linarith
  set A : ℝ := A0 * T ^ (18 : ℝ) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hhA : ∀ u : ℝ, ∫⁻ ϖ, h ϖ u ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (A ^ (4 : ℝ)) := by
    intro u
    set v : ℝ := 1 + ‖s - s₂ u‖ / (δ / 2) with hv
    have hv0 : 0 ≤ v := by positivity
    have hvE : v ≤ 4 * (T * E u) := by
      have hdiff : s - s₂ u = ((-(δ / 2) - a0 : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * Complex.I := by
        simp only [hsdef, s₂, hσδ]
        push_cast
        ring
      have hn : ‖s - s₂ u‖ ≤ δ / 2 + a0 + |t| + |u| := by
        rw [hdiff]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hre : (((-(δ / 2) - a0 : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * Complex.I).re =
            -(δ / 2) - a0 := by simp
        have him : (((-(δ / 2) - a0 : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * Complex.I).im = t - u := by
          simp
        rw [hre, him, abs_of_neg (by linarith)]
        have := abs_sub t u
        linarith
      have hEu : 1 + ℓ * |u| ≤ E u := by
        have := hEt u
        rwa [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hℓ] at this
      have hx : 0 ≤ |t| / δ := by positivity
      have hy : 0 ≤ ℓ * |u| := by positivity
      have hu1 : |u| / δ ≤ ℓ * |u| := by
        rw [div_le_iff₀ hδ]
        nlinarith [abs_nonneg u]
      have hva : v ≤ 4 + 2 * (|t| / δ) + 2 * (ℓ * |u|) := by
        simp only [hv]
        have h2 : ‖s - s₂ u‖ / (δ / 2) ≤ (δ / 2 + a0 + |t| + |u|) / (δ / 2) :=
          div_le_div_of_nonneg_right hn (by positivity)
        have h3 : (δ / 2 + a0 + |t| + |u|) / (δ / 2) =
            1 + 2 * (a0 / δ) + 2 * (|t| / δ) + 2 * (|u| / δ) := by
          field_simp
        have h4 : a0 / δ ≤ 1 := by rw [div_le_one hδ]; exact ha0δ
        linarith
      have hTE : (1 + |t| / δ) * (1 + ℓ * |u|) ≤ T * E u := by
        rw [hTdef]
        exact mul_le_mul_of_nonneg_left hEu (by positivity)
      have hxy : 4 + 2 * (|t| / δ) + 2 * (ℓ * |u|) ≤ 4 * ((1 + |t| / δ) * (1 + ℓ * |u|)) := by
        have := mul_nonneg hx hy
        linarith [show (1 + |t| / δ) * (1 + ℓ * |u|) =
          1 + |t| / δ + ℓ * |u| + (|t| / δ) * (ℓ * |u|) by ring]
      linarith
    have hQint : ∫⁻ ϖ, ‖Qf u (decodePrimeState ϖ)‖ₑ ^ (4 : ℝ) ∂μ ≤
        ENNReal.ofReal ((Cr * v ^ (2 + 4 * (4 : ℝ))) ^ (4 : ℝ)) :=
      lintegral_enorm_rpow_le_of_norm_le μ _ (hQm u) _ (hQnorm u) (by norm_num) (hQb u)
    have hEm : 0 ≤ M * E u ^ (-(18 : ℝ)) := by have := hE0 u; positivity
    calc ∫⁻ ϖ, h ϖ u ^ (4 : ℝ) ∂μ
        ≤ ∫⁻ ϖ, ENNReal.ofReal ((M * E u ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ‖Qf u (decodePrimeState ϖ)‖ₑ ^ (4 : ℝ) ∂μ := by
          refine lintegral_mono (fun ϖ => ?_)
          simp only [h]
          rw [← ENNReal.ofReal_rpow_of_nonneg hEm (by norm_num),
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hEm]
          apply ENNReal.ofReal_le_ofReal
          have := hRQ u (decodePrimeState ϖ)
          have hE18 : 0 ≤ E u ^ (-(18 : ℝ)) := by have := hE0 u; positivity
          calc ‖Rf u (decodePrimeState ϖ)‖ * E u ^ (-(18 : ℝ))
              ≤ M * ‖Qf u (decodePrimeState ϖ)‖ * E u ^ (-(18 : ℝ)) := by gcongr
            _ = M * E u ^ (-(18 : ℝ)) * ‖Qf u (decodePrimeState ϖ)‖ := by ring
      _ = ENNReal.ofReal ((M * E u ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ∫⁻ ϖ, ‖Qf u (decodePrimeState ϖ)‖ₑ ^ (4 : ℝ) ∂μ :=
          lintegral_const_mul _ ((hQm u).eNorm.pow_const _)
      _ ≤ ENNReal.ofReal ((M * E u ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ENNReal.ofReal ((Cr * v ^ (2 + 4 * (4 : ℝ))) ^ (4 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((M * E u ^ (-(18 : ℝ)) * (Cr * v ^ (2 + 4 * (4 : ℝ)))) ^ (4 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hEm (by positivity)]
      _ ≤ ENNReal.ofReal (A ^ (4 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have hv18 : v ^ (2 + 4 * (4 : ℝ)) ≤
              (4 : ℝ) ^ (18 : ℝ) * T ^ (18 : ℝ) * E u ^ (18 : ℝ) := by
            rw [show (2 + 4 * (4 : ℝ)) = 18 by norm_num, ← Real.mul_rpow (by norm_num)
              (by positivity), ← Real.mul_rpow (by positivity) (hE0 u).le]
            refine Real.rpow_le_rpow hv0 ?_ (by norm_num)
            linarith
          have hEE : E u ^ (-(18 : ℝ)) * E u ^ (18 : ℝ) = 1 := by
            rw [← Real.rpow_add (hE0 u)]; norm_num
          calc M * E u ^ (-(18 : ℝ)) * (Cr * v ^ (2 + 4 * (4 : ℝ)))
              ≤ M * E u ^ (-(18 : ℝ)) *
                  (Cr * ((4 : ℝ) ^ (18 : ℝ) * T ^ (18 : ℝ) * E u ^ (18 : ℝ))) := by
                gcongr
            _ = M * Cr * (4 : ℝ) ^ (18 : ℝ) * T ^ (18 : ℝ) *
                  (E u ^ (-(18 : ℝ)) * E u ^ (18 : ℝ)) := by ring
            _ = A := by rw [hEE, mul_one]
  -- assembly
  have hmain := lintegral_rpow_four_le_of_le_lintegral μ ν
    (fun ϖ => ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
        (multiplicativeState (decodePrimeState ϖ)) *
      finiteEulerHalf f S H η (decodePrimeState ϖ) s‖ₑ)
    h hhm hc0 kernelVolume_nonneg hA0 hG hν hhA
  have hcVA : 0 ≤ c * kernelVolume * A := by
    have := kernelVolume_nonneg
    positivity
  unfold modelNorm
  refine le_trans (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_norm_rpow_le_toReal_lintegral μ _ (by norm_num)).trans
      (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hcVA _) hmain)) (by norm_num)) ?_
  rw [← Real.rpow_mul hcVA]
  norm_num
  rw [hAdef, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply le_of_eq
  ring


end AnalyticRankExpDecay

end
