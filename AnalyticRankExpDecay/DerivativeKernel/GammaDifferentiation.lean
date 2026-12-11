module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Calculus.MixedPartials
import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.GlobalEnvelope
import AnalyticRankExpDecay.Detector.PreGammaSmooth
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Differentiation under the Gamma convolution

The gamma-convolved detector is `F_Γ(t) = ∫_0^∞ F₀(t - δ log x) dμ_κ(x)`. The global envelope of
`GlobalEnvelope` bounds `|∂_y^b ∂_r^ν F₀(r)|` by `C e^{a_ρ j} e^{-β r}` uniformly for `y` near
`I^ext`; against the majorant `1 + x^{5/128}`, integrable for the gamma measure, dominated
differentiation moves `∂_y^b ∂_t^ν` inside the integral. The pointwise bound on the mixed
derivatives of the error `F₀(r) - e^{-r}` is also proved here, for use in `GammaErrorIntegrals` and
`GammaTails`.

Conventions of the statements here and in the files `GammaErrorIntegrals`, `GammaTails`.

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

* `iteratedDeriv_gammaDetector_eq_integral`: differentiation under the Gamma convolution.
* `exists_norm_iteratedDeriv_preGammaError_le`: the pointwise bound on the mixed derivatives of
  `F₀(r) - e^{-r}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.5 (Gamma integration: the local
  region and both tails).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped BigOperators ENNReal

/-- For `a > 0`, `∫ t in Ici (-2), e^{-a t} ≤ e^{2a}/a`. -/
lemma expNegMul_integral_Ici_le (a : ℝ) (ha : 0 < a) :
    (∫ t : ℝ in Ici (-2 : ℝ), Real.exp (-a * t)) ≤ Real.exp (2 * a) / a := by
  have hae : {t : ℝ | t ≠ -2} ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff]
    simp
  have heq' : (∫ t : ℝ in Ici (-2 : ℝ), Real.exp (-a * t)) =
      (∫ t : ℝ in Ioi (-2 : ℝ), Real.exp (-a * t)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hae] with t ht
    by_cases h2 : -2 < t
    · simp [h2, le_of_lt h2]
    · have ht2 : t < -2 := lt_of_le_of_ne (le_of_not_gt h2) (by intro h; exact ht h)
      simp [ht2, h2]
  calc
    (∫ t : ℝ in Ici (-2 : ℝ), Real.exp (-a * t))
        ≤ ∫ t : ℝ in Ioi (-2 : ℝ), Real.exp (-a * t) := le_of_eq heq'
    _ = Real.exp (2 * a) / a := by
      rw [integral_exp_mul_Ioi (by linarith : -a < 0) (-2)]
      rw [show -a * -2 = 2 * a by ring]
      field_simp [ha.ne']

/-! ### Ranges and smoothness of the averaging parameters -/

open scoped ContDiff Topology

lemma one_le_initialDerivativeOrder (f : HolomorphicNewform) :
    1 ≤ initialDerivativeOrder f := by
  unfold initialDerivativeOrder
  have : 1 ≤ 2 ^ 40 := Nat.one_le_two_pow
  omega

/-- The uniform ranges of the slope, the cutoff ratio and the parameter derivatives on the
enlarged interval `[a_e/2, a_f + 1]`. -/
private lemma envelope_parameter_ranges (f : HolomorphicNewform) {ae a₀ af : ℝ} (hae : 0 < ae)
    (ha₀ : 0 < a₀)
    (haeaf : ae ≤ af) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∃ Md : ℕ → ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ y ∈ Icc (ae / 2) (af + 1),
        (4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4) ∧
        (4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4) ∧
        ∀ i : ℕ, ‖iteratedDeriv i (fun y' : ℝ => conductorDisplacement f D j y') y‖ +
          ‖iteratedDeriv i (fun y' : ℝ => cutoffScaleRatio f D a₀ y') y‖ ≤ Md i := by
  have h2 : 0 < ae / 2 := by positivity
  have h3 : ae / 2 ≤ af + 1 := by linarith
  obtain ⟨D1, hD1⟩ := envelopeSlope_mem_Icc f h2
  obtain ⟨D2, hD2⟩ := cutoffScaleRatio_mem_Icc f h2 ha₀
  obtain ⟨D3, hD3⟩ := exists_norm_iteratedDeriv_parameters_le f h2 ha₀
  choose Md hMd using hD3
  refine ⟨max (max D1 D2) (max D3 1), le_max_of_le_right (le_max_right _ _), Md, ?_⟩
  intro D hD j hj0 hj1 y hy
  have hD1' : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD2' : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD3' : D3 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  exact ⟨hD1 D hD1' j hj0 hj1 y hy, hD2 D hD2' y hy, fun i => hMd i D hD3' j hj1 y hy⟩

/-- From the slope range: `j + d > 0` and `4j/5 ≤ j + d ≤ 5j/4`. -/
private lemma natCast_add_conductorDisplacement_bounds (f : HolomorphicNewform) {D y : ℝ} {j : ℕ}
    (hj : 1 ≤ j)
    (h1 : 4 / 5 ≤ envelopeSlope f D j y) (h2 : envelopeSlope f D j y ≤ 5 / 4) :
    0 < (j : ℝ) + conductorDisplacement f D j y ∧
      4 * (j : ℝ) / 5 ≤ j + conductorDisplacement f D j y ∧
      (j : ℝ) + conductorDisplacement f D j y ≤ 5 * (j : ℝ) / 4 := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  set A := (j : ℝ) + conductorDisplacement f D j y with hA
  have hβ : envelopeSlope f D j y = (j : ℝ) / A := rfl
  have hApos : 0 < A := by
    by_contra hneg
    rw [not_lt] at hneg
    have : (j : ℝ) / A ≤ 0 := div_nonpos_of_nonneg_of_nonpos hjpos.le hneg
    rw [← hβ] at this
    linarith
  have hprod : envelopeSlope f D j y * A = j := by
    rw [hβ]; field_simp
  refine ⟨hApos, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Smoothness of `d_f(D, j, ·)` and `γ = c₋ / c_f(D, ·)` on a set of positive points where
`c_f(D, ·) ≠ 0`. -/
private lemma contDiffOn_conductorDisplacement_cutoffScaleRatio (f : HolomorphicNewform) {D a₀ : ℝ}
    (j : ℕ) (hD : 0 < D)
    {J : Set ℝ} (hJ : ∀ y ∈ J, 0 < y) (hc : ∀ y ∈ J, logConductor f D y ≠ 0) :
    ContDiffOn ℝ ∞ (conductorDisplacement f D j) J ∧
      ContDiffOn ℝ ∞ (cutoffScaleRatio f D a₀) J := by
  constructor
  · intro y hy
    have h := (contDiffAt_const (c := modelShift D j)).mul (contDiffAt_logConductor f hD (hJ y hy))
    exact (h.sub (contDiffAt_const (c := (j : ℝ)))).contDiffWithinAt
  · intro y hy
    exact ((contDiffAt_const (c := lowerLogScale f D a₀)).div
      (contDiffAt_logConductor f hD (hJ y hy)) (hc y hy)).contDiffWithinAt

/-- The iterated `r`-derivatives of the detector are jointly smooth in `((d, γ), r)`. -/
private lemma contDiffOn_detector_rderiv (ρ : ℝ) (j : ℕ) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      iteratedDeriv k (fun r' => preGammaDetector ρ j q.1.1 q.1.2 v r') q.2)
      ({p : ℝ × ℝ | 0 < (j : ℝ) + p.1 ∧ 0 < p.2} ×ˢ univ) := by
  have hopen : IsOpen ({p : ℝ × ℝ | 0 < (j : ℝ) + p.1 ∧ 0 < p.2} ×ˢ (univ : Set ℝ)) := by
    apply IsOpen.prod _ isOpen_univ
    exact (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
      (isOpen_lt continuous_const continuous_snd)
  have h := MixedPartials.contDiffOn_uncurry_iteratedDeriv (E := ℝ × ℝ)
    (f := fun p r => preGammaDetector ρ j p.1 p.2 v r) hopen
    (Detector.contDiffOn_preGammaDetector ρ j hv) k
  exact h

/-- **Key pointwise bound.** -/
private lemma exists_preGammaDetector_derivative_bound (f : HolomorphicNewform) {ae a₀ af : ℝ}
    (hae : 0 < ae) (ha₀ : 0 < a₀)
    (haeaf : ae ≤ af) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧
      (∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
        ∀ y ∈ Icc (ae / 2) (af + 1),
          (4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4) ∧
          (4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4)) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∃ C : ℝ, 0 < C ∧
        ∀ m k : ℕ, m ≤ 32 → k ≤ 67 → ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
        (j : ℝ) ≤ logScale D / 32 → ∀ v : ℝ, 0 < v → v ≤ 1 / 2 →
        ∀ y ∈ Ioo (ae / 2) (af + 1), ∀ r : ℝ,
          ‖iteratedDeriv m (fun y' => iteratedDeriv k (fun r' => preGammaDetector ρ j
              (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r') r) y‖ ≤
            C * Real.exp (envelopeCost ρ * j) * Real.exp (-(envelopeSlope f D j y * r)) := by
  obtain ⟨D₀, hD₀1, Md, hR⟩ := envelope_parameter_ranges f hae ha₀ haeaf
  refine ⟨D₀, hD₀1, fun D hD j hj0 hj1 y hy => ⟨(hR D hD j hj0 hj1 y hy).1,
    (hR D hD j hj0 hj1 y hy).2.1⟩, ?_⟩
  intro ρ hρ hρϱ
  set M : ℝ := |Md 0| + 1 with hMdef
  have hM : 0 < M := by positivity
  set Mm : ℝ := ∑ i ∈ Finset.range 33, |Md i| with hMm
  have hmk : ∀ m k : ℕ, ∃ C : ℝ, 0 < C ∧ (m ≤ 32 → k ≤ 67 → ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y ∈ Ioo (ae / 2) (af + 1), ∀ r : ℝ,
        ‖iteratedDeriv m (fun y' => iteratedDeriv k (fun r' => preGammaDetector ρ j
            (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r') r) y‖ ≤
          C * Real.exp (envelopeCost ρ * j) * Real.exp (-(envelopeSlope f D j y * r))) := by
    intro m k
    by_cases hmk : m ≤ 32 ∧ k ≤ 67
    swap
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hmk⟩
    obtain ⟨B, hB0, hB⟩ := MixedPartials.norm_iteratedDeriv_comp_le (F := ℂ) m Mm
    have hG : ∀ a c : ℕ, ∃ C : ℝ, 0 < C ∧ (a + c ≤ m →
        ∀ (j : ℕ), initialDerivativeOrder f ≤ j →
        ∀ d γ v r : ℝ, |d| ≤ M → 4 * (j : ℝ) / 5 ≤ j + d → (j : ℝ) + d ≤ 5 * (j : ℝ) / 4 →
          4 / 5 ≤ γ → γ ≤ 5 / 4 → 0 < v → v ≤ 1 / 2 →
            ‖iteratedDeriv a (fun d' : ℝ => iteratedDeriv c (fun γ' : ℝ =>
                iteratedDeriv k (fun r' : ℝ => preGammaDetector ρ j d' γ' v r') r) γ) d‖ ≤
              C * Real.exp (envelopeCost ρ * j) *
                Real.exp (-((j : ℝ) * r / ((j : ℝ) + d)))) := by
      intro a c
      by_cases hac : a + c ≤ m
      · obtain ⟨C, hC0, hC⟩ := iteratedDeriv_preGammaDetector_le hρ hρϱ a c k (by omega)
        exact ⟨C, hC0, fun _ j hj => hC f j hj⟩
      · exact ⟨1, one_pos, fun h => absurd h hac⟩
    choose Cg hCg0 hCg using hG
    set Csum : ℝ := ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1), Cg a c with hCsum
    have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => (hCg0 a c).le
    refine ⟨B * Csum + 1, by positivity, ?_⟩
    intro _ _ D hD j hj0 hj1 v hv0 hv1 y hy r
    have hj1' : 1 ≤ j := le_trans (one_le_initialDerivativeOrder f) hj0
    have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_trans hD₀1 hD)
    set J : Set ℝ := Ioo (ae / 2) (af + 1) with hJdef
    set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < (j : ℝ) + p.1 ∧ 0 < p.2} with hUdef
    have hJopen : IsOpen J := isOpen_Ioo
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
        (isOpen_lt continuous_const continuous_snd)
    have hJpos : ∀ y ∈ J, 0 < y := fun y hy => lt_trans (by positivity) hy.1
    have hRJ : ∀ y ∈ J, _ := fun y hy => hR D hD j hj0 hj1 y (Ioo_subset_Icc_self hy)
    have hc : ∀ y ∈ J, logConductor f D y ≠ 0 := by
      intro y hy h0
      have h := (hRJ y hy).2.1.1
      have : cutoffScaleRatio f D a₀ y = 0 := by
        unfold cutoffScaleRatio; rw [h0, div_zero]
      linarith
    obtain ⟨hu, hw⟩ := contDiffOn_conductorDisplacement_cutoffScaleRatio f (a₀ := a₀) j hDpos
        hJpos hc
    have hmap : MapsTo (fun y => (conductorDisplacement f D j y, cutoffScaleRatio f D a₀ y))
        J U := by
      intro y hy
      have hsb := natCast_add_conductorDisplacement_bounds f hj1' (hRJ y hy).1.1 (hRJ y hy).1.2
      exact ⟨hsb.1, lt_of_lt_of_le (by norm_num) (hRJ y hy).2.1.1⟩
    have hΨ : ContDiffOn ℝ ∞ (Function.uncurry fun d γ =>
        iteratedDeriv k (fun r' => preGammaDetector ρ j d γ v r') r) U := by
      have h := contDiffOn_detector_rderiv ρ j hv0 k
      have hc2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p, r)) U :=
        (contDiff_id.prodMk contDiff_const).contDiffOn
      exact (h.comp hc2 (fun p hp => ⟨hp, mem_univ _⟩)).congr (fun p _ => rfl)
    set E : ℝ := Real.exp (envelopeCost ρ * j) * Real.exp (-(envelopeSlope f D j y * r))
      with hEdef
    have hE0 : 0 ≤ E := by positivity
    have hsb := natCast_add_conductorDisplacement_bounds f hj1' (hRJ y hy).1.1 (hRJ y hy).1.2
    have hdM : |conductorDisplacement f D j y| ≤ M := by
      have h := hR D hD j hj0 hj1 y (Ioo_subset_Icc_self hy) |>.2.2 0
      simp only [iteratedDeriv_zero, Real.norm_eq_abs] at h
      have : |conductorDisplacement f D j y| ≤ |Md 0| :=
        le_trans (by linarith [abs_nonneg (cutoffScaleRatio f D a₀ y)]) (le_abs_self _)
      linarith
    have key := hB _ U J _ _ y (Csum * E) hUopen hJopen hΨ hu hw hmap hy ?_ ?_
    · calc _ ≤ B * (Csum * E) := key
        _ ≤ (B * Csum + 1) * E := by nlinarith
        _ = _ := by rw [hEdef]; ring
    · intro i hi1 hi2
      have h := hR D hD j hj0 hj1 y (Ioo_subset_Icc_self hy) |>.2.2 i
      have hle : |Md i| ≤ Mm := by
        rw [hMm]
        exact Finset.single_le_sum (f := fun i => |Md i|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      constructor
      · linarith [norm_nonneg (iteratedDeriv i (fun y' : ℝ => cutoffScaleRatio f D a₀ y') y),
          le_abs_self (Md i)]
      · linarith [norm_nonneg (iteratedDeriv i (fun y' : ℝ => conductorDisplacement f D j y') y),
          le_abs_self (Md i)]
    · intro a c hac
      have h := hCg a c hac j hj0 (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v r
        hdM hsb.2.1 hsb.2.2 (hRJ y hy).2.1.1 (hRJ y hy).2.1.2 hv0 hv1
      have hexp : (j : ℝ) * r / ((j : ℝ) + conductorDisplacement f D j y) =
          envelopeSlope f D j y * r := by
        unfold envelopeSlope scaledLogConductor
        ring
      rw [hexp] at h
      have hCle : Cg a c ≤ Csum := by
        rw [hCsum]
        have h1 : Cg a c ≤ ∑ c' ∈ Finset.range (m + 1), Cg a c' :=
          Finset.single_le_sum (f := fun c' => Cg a c') (fun c' _ => (hCg0 a c').le)
            (Finset.mem_range.mpr (by omega))
        have h2 : ∑ c' ∈ Finset.range (m + 1), Cg a c' ≤
            ∑ a' ∈ Finset.range (m + 1), ∑ c' ∈ Finset.range (m + 1), Cg a' c' :=
          Finset.single_le_sum (f := fun a' => ∑ c' ∈ Finset.range (m + 1), Cg a' c')
            (fun a' _ => Finset.sum_nonneg fun c' _ => (hCg0 a' c').le)
            (Finset.mem_range.mpr (by omega))
        linarith
      calc _ ≤ Cg a c * Real.exp (envelopeCost ρ * j) *
            Real.exp (-(envelopeSlope f D j y * r)) := h
        _ ≤ Csum * E := by rw [hEdef, mul_assoc]; exact mul_le_mul_of_nonneg_right hCle hE0
  choose Cmk hCmk0 hCmk using hmk
  set Ct : ℝ := ∑ m ∈ Finset.range 33, ∑ k ∈ Finset.range 68, Cmk m k with hCt
  refine ⟨Ct, ?_, ?_⟩
  · rw [hCt]
    apply Finset.sum_pos (fun m _ => Finset.sum_pos (fun k _ => hCmk0 m k) ⟨0, by simp⟩)
        ⟨0, by simp⟩
  intro m k hm hk D hD j hj0 hj1 v hv0 hv1 y hy r
  have h := hCmk m k hm hk D hD j hj0 hj1 v hv0 hv1 y hy r
  have hle : Cmk m k ≤ Ct := by
    rw [hCt]
    have h1 : Cmk m k ≤ ∑ k' ∈ Finset.range 68, Cmk m k' :=
      Finset.single_le_sum (f := fun k' => Cmk m k') (fun k' _ => (hCmk0 m k').le)
        (Finset.mem_range.mpr (by omega))
    have h2 : ∑ k' ∈ Finset.range 68, Cmk m k' ≤
        ∑ m' ∈ Finset.range 33, ∑ k' ∈ Finset.range 68, Cmk m' k' :=
      Finset.single_le_sum (f := fun m' => ∑ k' ∈ Finset.range 68, Cmk m' k')
        (fun m' _ => Finset.sum_nonneg fun k' _ => (hCmk0 m' k').le)
        (Finset.mem_range.mpr (by omega))
    linarith
  calc _ ≤ _ := h
    _ ≤ Ct * Real.exp (envelopeCost ρ * j) * Real.exp (-(envelopeSlope f D j y * r)) := by
      gcongr

/-! ### Domination and differentiation under the Gamma integral -/

private lemma natCast_lt_infty' (n : ℕ) : (n : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast ENat.natCast_lt_top n

/-- `e^{-β (t - δ log x)} ≤ e^{5T/4} (1 + x^{5/128})` for `0 ≤ β ≤ 5/4`, `0 ≤ δ ≤ 1/32`,
`x > 0`, `|t| ≤ T`. -/
private lemma exp_slope_le {β δ t T x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 5 / 4) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 32) (hx : 0 < x) (ht : |t| ≤ T) :
    Real.exp (-(β * (t - δ * Real.log x))) ≤
      Real.exp (5 / 4 * T) * (1 + x ^ ((5 : ℝ) / 128)) := by
  have hsplit : -(β * (t - δ * Real.log x)) = -(β * t) + β * δ * Real.log x := by ring
  rw [hsplit, Real.exp_add]
  have hT : 0 ≤ T := le_trans (abs_nonneg t) ht
  have h1 : Real.exp (-(β * t)) ≤ Real.exp (5 / 4 * T) := by
    apply Real.exp_le_exp.mpr
    have : -(β * t) ≤ β * |t| := by
      have := neg_abs_le t
      nlinarith
    nlinarith
  have hβδ : β * δ ≤ 5 / 128 := by nlinarith
  have hβδ0 : 0 ≤ β * δ := mul_nonneg hβ0 hδ0
  have h2 : Real.exp (β * δ * Real.log x) ≤ 1 + x ^ ((5 : ℝ) / 128) := by
    rcases le_total (Real.log x) 0 with hl | hl
    · have : Real.exp (β * δ * Real.log x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβδ0 hl)
      have : 0 ≤ x ^ ((5 : ℝ) / 128) := Real.rpow_nonneg hx.le _
      linarith
    · have : Real.exp (β * δ * Real.log x) ≤ x ^ ((5 : ℝ) / 128) := by
        rw [Real.rpow_def_of_pos hx]
        apply Real.exp_le_exp.mpr
        nlinarith
      linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le

/-- The dominating function `K (1 + x^{5/128})` is integrable on `(0, ∞)` for `μ_κ`. -/
lemma integrable_const_mul_one_add_rpow {κ : ℝ} (hκ : 0 < κ) (K : ℝ) :
    Integrable (fun x : ℝ => K * (1 + x ^ ((5 : ℝ) / 128)))
      ((gammaMeasure κ).restrict (Ioi 0)) := by
  have h0 : Integrable (fun x : ℝ => x ^ (0 : ℝ)) (gammaMeasure κ) :=
    gammaMeasure_integrable_rpow hκ (by linarith)
  have h1 : Integrable (fun x : ℝ => x ^ ((5 : ℝ) / 128)) (gammaMeasure κ) :=
    gammaMeasure_integrable_rpow hκ (by linarith)
  simp only [Real.rpow_zero] at h0
  exact ((h0.add h1).const_mul K).restrict

private lemma aestronglyMeasurable_comp_log {μ : Measure ℝ} {Q : ℝ → ℂ} (hQ : Continuous Q)
    (t δ : ℝ) : AEStronglyMeasurable (fun x : ℝ => Q (t - δ * Real.log x)) μ :=
  (hQ.measurable.comp (measurable_const.sub
    (measurable_const.mul Real.measurable_log))).aestronglyMeasurable

/-- Integrability of `x ↦ Q(t - δ log x)` from an exponential bound on `Q`. -/
private lemma integrable_comp_of_bound {κ δ t A β : ℝ} (hκ : 0 < κ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 5 / 4) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 32) {Q : ℝ → ℂ} (hQ : Continuous Q)
    (hb : ∀ r, ‖Q r‖ ≤ A * Real.exp (-(β * r))) :
    Integrable (fun x : ℝ => Q (t - δ * Real.log x)) ((gammaMeasure κ).restrict (Ioi 0)) := by
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hb 0)
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp h
  refine Integrable.mono' (integrable_const_mul_one_add_rpow hκ (A * Real.exp (5 / 4 * |t|)))
    (aestronglyMeasurable_comp_log hQ t δ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  calc ‖Q (t - δ * Real.log x)‖ ≤ A * Real.exp (-(β * (t - δ * Real.log x))) := hb _
    _ ≤ A * (Real.exp (5 / 4 * |t|) * (1 + x ^ ((5 : ℝ) / 128))) :=
      mul_le_mul_of_nonneg_left (exp_slope_le hβ0 hβ1 hδ0 hδ1 hx le_rfl) hA
    _ = _ := by ring

/-- Differentiation in `t` under the Gamma integral. -/
private lemma iteratedDeriv_gammaIntegral_eq_integral {κ δ : ℝ} (hκ : 0 < κ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 32) (G : ℝ → ℂ)
    (hG : ContDiff ℝ ∞ G) (ν : ℕ) {A β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 5 / 4)
    (hb : ∀ k ≤ ν, ∀ r, ‖iteratedDeriv k G r‖ ≤ A * Real.exp (-(β * r))) :
    ∀ k ≤ ν, ∀ t, iteratedDeriv k
        (fun t' => ∫ x in Ioi (0 : ℝ), G (t' - δ * Real.log x) ∂(gammaMeasure κ)) t =
      ∫ x in Ioi (0 : ℝ), iteratedDeriv k G (t - δ * Real.log x) ∂(gammaMeasure κ) := by
  intro k
  induction k with
  | zero => intro _ t; simp
  | succ k ih =>
    intro hk t
    have hfun : iteratedDeriv k
        (fun t' => ∫ x in Ioi (0 : ℝ), G (t' - δ * Real.log x) ∂(gammaMeasure κ)) =
        fun t' => ∫ x in Ioi (0 : ℝ), iteratedDeriv k G (t' - δ * Real.log x)
          ∂(gammaMeasure κ) := funext (ih (by omega))
    rw [iteratedDeriv_succ, hfun]
    have hcont : ∀ n : ℕ, Continuous (iteratedDeriv n G) := fun n =>
      hG.continuous_iteratedDeriv n (MixedPartials.natCast_le_infty n)
    have hdiff : Differentiable ℝ (iteratedDeriv k G) :=
      hG.differentiable_iteratedDeriv k (natCast_lt_infty' k)
    have hA : 0 ≤ A := by
      have h := (norm_nonneg _).trans (hb 0 (by omega) 0)
      exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp h
    have hbnd : ∀ᵐ x ∂((gammaMeasure κ).restrict (Ioi 0)), ∀ t' ∈ Metric.ball t 1,
        ‖iteratedDeriv (k + 1) G (t' - δ * Real.log x)‖ ≤
          A * Real.exp (5 / 4 * (|t| + 1)) * (1 + x ^ ((5 : ℝ) / 128)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t' ht'
      have ht'' : |t'| ≤ |t| + 1 := by
        have h1 : dist t' t < 1 := ht'
        rw [Real.dist_eq] at h1
        have := abs_sub_abs_le_abs_sub t' t
        have := le_abs_self (t' - t)
        linarith [abs_lt.mp h1]
      calc ‖iteratedDeriv (k + 1) G (t' - δ * Real.log x)‖
          ≤ A * Real.exp (-(β * (t' - δ * Real.log x))) := hb (k + 1) hk _
        _ ≤ A * (Real.exp (5 / 4 * (|t| + 1)) * (1 + x ^ ((5 : ℝ) / 128))) :=
          mul_le_mul_of_nonneg_left (exp_slope_le hβ0 hβ1 hδ0 hδ1 hx ht'') hA
        _ = _ := by ring
    have hdf : ∀ᵐ x ∂((gammaMeasure κ).restrict (Ioi 0)), ∀ t' ∈ Metric.ball t 1,
        HasDerivAt (fun t'' => iteratedDeriv k G (t'' - δ * Real.log x))
          (iteratedDeriv (k + 1) G (t' - δ * Real.log x)) t' := by
      filter_upwards with x
      intro t' _
      rw [iteratedDeriv_succ]
      exact (hdiff _).hasDerivAt.comp_sub_const t' (δ * Real.log x)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (gammaMeasure κ).restrict (Ioi 0))
      (F := fun t' x => iteratedDeriv k G (t' - δ * Real.log x))
      (F' := fun t' x => iteratedDeriv (k + 1) G (t' - δ * Real.log x)) (x₀ := t)
      (bound := fun x => A * Real.exp (5 / 4 * (|t| + 1)) * (1 + x ^ ((5 : ℝ) / 128)))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun t' => aestronglyMeasurable_comp_log (hcont k) t' δ)
      (integrable_comp_of_bound hκ hβ0 hβ1 hδ0 hδ1 (hcont k) (hb k (by omega)))
      (aestronglyMeasurable_comp_log (hcont (k + 1)) t δ) hbnd
      (integrable_const_mul_one_add_rpow hκ _) hdf
    exact key.2.deriv

/-- Iterated derivatives in the first variable of a jointly smooth function on `J × ℝ` are
jointly smooth. -/
private lemma contDiffOn_iteratedDeriv_uncurry_fst {J : Set ℝ} (hJ : IsOpen J) {H : ℝ → ℝ → ℂ}
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (J ×ˢ univ)) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv m (fun Y => H Y q.2) q.1) (J ×ˢ univ) := by
  have hsw : ContDiffOn ℝ ∞ (Function.uncurry fun (r Y : ℝ) => H Y r) (univ ×ˢ J) :=
    (hH.comp (s := univ ×ˢ J) (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun q (hq : q ∈ univ ×ˢ J) => (⟨hq.2, mem_univ _⟩ : (q.2, q.1) ∈ J ×ˢ univ))).congr
      (fun q _ => rfl)
  have h := MixedPartials.contDiffOn_uncurry_iteratedDeriv (E := ℝ) (isOpen_univ.prod hJ) hsw m
  exact (h.comp (s := J ×ˢ univ) (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun q (hq : q ∈ J ×ˢ univ) => (⟨mem_univ _, hq.1⟩ : (q.2, q.1) ∈ univ ×ˢ J))).congr
    (fun q _ => rfl)

/-- Differentiation in the averaging variable under the Gamma integral. -/
private lemma iteratedDeriv_param_gammaIntegral_eq_integral {κ δ t : ℝ} (hκ : 0 < κ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 32) {J : Set ℝ}
    (hJ : IsOpen J) (H : ℝ → ℝ → ℂ) (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (J ×ˢ univ))
    (b : ℕ) {A : ℝ} {β : ℝ → ℝ} (hβ : ∀ Y ∈ J, 0 ≤ β Y ∧ β Y ≤ 5 / 4)
    (hb : ∀ m ≤ b, ∀ Y ∈ J, ∀ r, ‖iteratedDeriv m (fun Y' => H Y' r) Y‖ ≤
      A * Real.exp (-(β Y * r))) :
    ∀ m ≤ b, ∀ Y ∈ J, iteratedDeriv m
        (fun Y' => ∫ x in Ioi (0 : ℝ), H Y' (t - δ * Real.log x) ∂(gammaMeasure κ)) Y =
      ∫ x in Ioi (0 : ℝ), iteratedDeriv m (fun Y' => H Y' (t - δ * Real.log x)) Y
        ∂(gammaMeasure κ) := by
  have hE := contDiffOn_iteratedDeriv_uncurry_fst hJ hH
  have hcontE : ∀ (n : ℕ) (Y : ℝ), Y ∈ J →
      Continuous (fun r => iteratedDeriv n (fun Y' => H Y' r) Y) := by
    intro n Y hY
    rw [← continuousOn_univ]
    exact (hE n).continuousOn.comp
      ((continuous_const.prodMk continuous_id : Continuous fun r : ℝ => (Y, r)).continuousOn)
      (fun r _ => (⟨hY, mem_univ _⟩ : (Y, r) ∈ J ×ˢ univ))
  have hdiffE : ∀ (n : ℕ) (r Y : ℝ), Y ∈ J →
      DifferentiableAt ℝ (fun Y'' => iteratedDeriv n (fun Y' => H Y' r) Y'') Y := by
    intro n r Y hY
    have h : ContDiffOn ℝ ∞ (fun Y'' => iteratedDeriv n (fun Y' => H Y' r) Y'') J :=
      ((hE n).comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
        (fun Y hY => ⟨hY, mem_univ _⟩)).congr (fun _ _ => rfl)
    exact MixedPartials.differentiableAt_of_contDiffOn hJ h hY
  intro m
  induction m with
  | zero => intro _ Y _; simp
  | succ m ih =>
    intro hm Y hY
    have hev : iteratedDeriv m
        (fun Y' => ∫ x in Ioi (0 : ℝ), H Y' (t - δ * Real.log x) ∂(gammaMeasure κ)) =ᶠ[𝓝 Y]
        fun Y' => ∫ x in Ioi (0 : ℝ), iteratedDeriv m (fun Y'' => H Y'' (t - δ * Real.log x)) Y'
          ∂(gammaMeasure κ) := by
      filter_upwards [hJ.mem_nhds hY] with Y' hY'
      exact ih (by omega) Y' hY'
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hA : 0 ≤ A := by
      have h := (norm_nonneg _).trans (hb 0 (by omega) Y hY 0)
      exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp h
    have hbnd : ∀ᵐ x ∂((gammaMeasure κ).restrict (Ioi 0)), ∀ Y' ∈ J,
        ‖iteratedDeriv (m + 1) (fun Y'' => H Y'' (t - δ * Real.log x)) Y'‖ ≤
          A * Real.exp (5 / 4 * |t|) * (1 + x ^ ((5 : ℝ) / 128)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro Y' hY'J
      calc ‖iteratedDeriv (m + 1) (fun Y'' => H Y'' (t - δ * Real.log x)) Y'‖
          ≤ A * Real.exp (-(β Y' * (t - δ * Real.log x))) := hb (m + 1) hm Y' hY'J _
        _ ≤ A * (Real.exp (5 / 4 * |t|) * (1 + x ^ ((5 : ℝ) / 128))) :=
          mul_le_mul_of_nonneg_left
            (exp_slope_le (hβ Y' hY'J).1 (hβ Y' hY'J).2 hδ0 hδ1 hx le_rfl) hA
        _ = _ := by ring
    have hdf : ∀ᵐ x ∂((gammaMeasure κ).restrict (Ioi 0)), ∀ Y' ∈ J,
        HasDerivAt (fun Y'' => iteratedDeriv m (fun Y3 => H Y3 (t - δ * Real.log x)) Y'')
          (iteratedDeriv (m + 1) (fun Y'' => H Y'' (t - δ * Real.log x)) Y') Y' := by
      filter_upwards with x
      intro Y' hY'
      rw [iteratedDeriv_succ]
      exact (hdiffE m _ Y' hY').hasDerivAt
    have hmeasF : ∀ᶠ Y' in 𝓝 Y, AEStronglyMeasurable
        (fun x => iteratedDeriv m (fun Y'' => H Y'' (t - δ * Real.log x)) Y')
        ((gammaMeasure κ).restrict (Ioi 0)) := by
      filter_upwards [hJ.mem_nhds hY] with Y' hY'
      exact aestronglyMeasurable_comp_log (hcontE m Y' hY') t δ
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (gammaMeasure κ).restrict (Ioi 0))
      (F := fun Y' x => iteratedDeriv m (fun Y'' => H Y'' (t - δ * Real.log x)) Y')
      (F' := fun Y' x => iteratedDeriv (m + 1) (fun Y'' => H Y'' (t - δ * Real.log x)) Y')
      (x₀ := Y)
      (bound := fun x => A * Real.exp (5 / 4 * |t|) * (1 + x ^ ((5 : ℝ) / 128)))
      (hJ.mem_nhds hY) hmeasF
      (integrable_comp_of_bound hκ (hβ Y hY).1 (hβ Y hY).2 hδ0 hδ1 (hcontE m Y hY)
        (hb m (by omega) Y hY))
      (aestronglyMeasurable_comp_log (hcontE (m + 1) Y hY) t δ) hbnd
      (integrable_const_mul_one_add_rpow hκ _) hdf
    exact key.2.deriv

/-! ### The mixed derivatives of the pre-gamma error -/

/-- Smoothness of the detector along the averaging parameters, on `J = (a_e/2, a_f + 1)`. -/
private lemma contDiff_preGammaDetector_actual (f : HolomorphicNewform) {ae a₀ af D : ℝ}
    (hae : 0 < ae) (j : ℕ)
    (hD : 0 < D) (hj : 1 ≤ j) (ρ : ℝ) {v : ℝ} (hv : 0 < v)
    (hR : ∀ y ∈ Ioo (ae / 2) (af + 1),
      (4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4) ∧
      (4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4)) :
    (∀ y' ∈ Ioo (ae / 2) (af + 1), ContDiff ℝ ∞ (fun r => preGammaDetector ρ j
        (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r)) ∧
      ∀ ν : ℕ, ContDiffOn ℝ ∞ (Function.uncurry fun Y r => iteratedDeriv ν (fun r' =>
        preGammaDetector ρ j (conductorDisplacement f D j Y) (cutoffScaleRatio f D a₀ Y) v r') r)
        (Ioo (ae / 2) (af + 1) ×ˢ univ) := by
  set J : Set ℝ := Ioo (ae / 2) (af + 1) with hJdef
  have hJpos : ∀ y ∈ J, 0 < y := fun y hy => lt_trans (by positivity) hy.1
  have hc : ∀ y ∈ J, logConductor f D y ≠ 0 := by
    intro y hy h0
    have h := (hR y hy).2.1
    have : cutoffScaleRatio f D a₀ y = 0 := by
      unfold cutoffScaleRatio; rw [h0, div_zero]
    linarith
  obtain ⟨hu, hw⟩ := contDiffOn_conductorDisplacement_cutoffScaleRatio f (a₀ := a₀) j hD hJpos hc
  have hmapU : ∀ y ∈ J, (0 < (j : ℝ) + conductorDisplacement f D j y ∧
      0 < cutoffScaleRatio f D a₀ y) := by
    intro y hy
    exact ⟨(natCast_add_conductorDisplacement_bounds f hj (hR y hy).1.1 (hR y hy).1.2).1,
      lt_of_lt_of_le (by norm_num) (hR y hy).2.1⟩
  constructor
  · intro y' hy'
    have h := Detector.contDiffOn_preGammaDetector ρ j hv
    have h2 : ContDiffOn ℝ ∞ (fun r : ℝ => ((conductorDisplacement f D j y',
        cutoffScaleRatio f D a₀ y'), r)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    rw [← contDiffOn_univ]
    exact (h.comp h2 (fun r _ => ⟨hmapU y' hy', mem_univ _⟩)).congr (fun _ _ => rfl)
  · intro ν
    have h := contDiffOn_detector_rderiv ρ j hv ν
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((conductorDisplacement f D j q.1,
        cutoffScaleRatio f D a₀ q.1), q.2)) (J ×ˢ univ) := by
      refine ContDiffOn.prodMk (ContDiffOn.prodMk ?_ ?_) contDiff_snd.contDiffOn
      · exact hu.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
      · exact hw.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    exact (h.comp h2 (fun q hq => ⟨hmapU q.1 hq.1, mem_univ _⟩)).congr (fun _ _ => rfl)

/-- `r ↦ e^{-r}`, as a complex-valued function, is smooth. -/
lemma contDiff_ofReal_exp_neg : ContDiff ℝ ∞ (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)

/-- `δ = j / L ∈ [0, 1/32]` and `D > 0`. -/
lemma modelShift_nonneg_and_le {D : ℝ} {j : ℕ} (hj : 1 ≤ j) (hj1 : (j : ℝ) ≤ logScale D / 32) :
    0 ≤ modelShift D j ∧ modelShift D j ≤ 1 / 32 := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hL : 0 < logScale D := by linarith
  unfold modelShift
  refine ⟨div_nonneg hjpos.le hL.le, ?_⟩
  rw [div_le_iff₀ hL]
  linarith

/-- Pointwise bound for the mixed derivatives of the error `F₀(r) - e^{-r}`. -/
lemma exists_norm_iteratedDeriv_preGammaError_le (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧
      (∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
        ∀ y ∈ Icc ae af, 4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∃ C : ℝ, 0 < C ∧
        ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 → ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
        (j : ℝ) ≤ logScale D / 32 → ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y ∈ Icc ae af, ∀ r₀ : ℝ,
          ‖iteratedDeriv b (fun y' => iteratedDeriv ν (fun r => preGammaDetector ρ j
              (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r -
                ((Real.exp (-r) : ℝ) : ℂ)) r₀) y‖ ≤
            C * Real.exp (envelopeCost ρ * j) * Real.exp (-(envelopeSlope f D j y * r₀)) +
              Real.exp (-r₀) := by
  have haeaf : ae ≤ af := by linarith
  obtain ⟨D₀, hD₀1, hR, hK⟩ := exists_preGammaDetector_derivative_bound f hae
      (lt_trans hae hea) haeaf
  have hsub : Icc ae af ⊆ Ioo (ae / 2) (af + 1) := fun y hy => ⟨by linarith [hy.1], by
    linarith [hy.2]⟩
  refine ⟨D₀, hD₀1, fun D hD j hj0 hj1 y hy => (hR D hD j hj0 hj1 y
    (Ioo_subset_Icc_self (hsub hy))).1, ?_⟩
  intro ρ hρ hρϱ
  obtain ⟨C, hC0, hC⟩ := hK ρ hρ hρϱ
  refine ⟨C, hC0, ?_⟩
  intro b ν hb hν D hD j hj0 hj1 v hv0 hv1 y hy r₀
  have hj1' : 1 ≤ j := le_trans (one_le_initialDerivativeOrder f) hj0
  have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_trans hD₀1 hD)
  obtain ⟨hG, _⟩ := contDiff_preGammaDetector_actual f (a₀ := a₀) hae j hDpos hj1' ρ hv0
    (fun y hy => hR D hD j hj0 hj1 y (Ioo_subset_Icc_self hy))
  set c₀ : ℂ := iteratedDeriv ν (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ)) r₀ with hc₀
  set H : ℝ → ℂ := fun Y => iteratedDeriv ν (fun r' => preGammaDetector ρ j
    (conductorDisplacement f D j Y) (cutoffScaleRatio f D a₀ Y) v r') r₀ with hHdef
  have hev : (fun y' => iteratedDeriv ν (fun r => preGammaDetector ρ j
      (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r -
        ((Real.exp (-r) : ℝ) : ℂ)) r₀) =ᶠ[𝓝 y] fun Y => H Y - c₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds (hsub hy)] with y' hy'
    have h1 : ContDiffAt ℝ ν (fun r => preGammaDetector ρ j (conductorDisplacement f D j y')
        (cutoffScaleRatio f D a₀ y') v r) r₀ :=
      ((hG y' hy').of_le (MixedPartials.natCast_le_infty ν)).contDiffAt
    have h2 : ContDiffAt ℝ ν (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ)) r₀ :=
      (contDiff_ofReal_exp_neg.of_le (MixedPartials.natCast_le_infty ν)).contDiffAt
    exact iteratedDeriv_sub h1 h2
  have hc₀n : ‖c₀‖ = Real.exp (-r₀) := by
    rw [hc₀, iteratedDeriv_ofReal_exp_neg]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound := hC b ν hb hν D hD j hj0 hj1 v hv0 hv1 y (hsub hy) r₀
  rw [hev.iteratedDeriv_eq]
  cases b with
  | zero =>
    simp only [iteratedDeriv_zero] at hbound ⊢
    calc ‖H y - c₀‖ ≤ ‖H y‖ + ‖c₀‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hc₀n]; linarith
  | succ b =>
    have hconst : iteratedDeriv (b + 1) (fun Y => H Y - c₀) =
        iteratedDeriv (b + 1) (fun Y => H Y) := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext Y
      exact deriv_sub_const c₀
    rw [hconst]
    exact le_trans hbound (le_add_of_nonneg_right (Real.exp_pos _).le)

/-! ### Differentiation under the Gamma convolution -/

/-- Differentiation under the Gamma convolution: for `b ≤ 32`, `ν ≤ 67` and every real `t`,
`∂_y^b ∂_t^ν F_Γ(t) = ∫_0^∞ ∂_y^b ∂_r^ν F₀(t - δ log x) dμ_κ(x)`, where the integrand is
`μ_κ`-integrable on `(0, ∞)`. -/
theorem iteratedDeriv_gammaDetector_eq_integral (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∀ F₀ : ℝ → ℝ → ℂ,
        (∀ y' r, F₀ y' r = preGammaDetector ρ j (conductorDisplacement f D j y')
          (cutoffScaleRatio f D a₀ y') v r) →
      ∀ t : ℝ,
        IntegrableOn
          (fun x : ℝ => iteratedDeriv b
            (fun y' => iteratedDeriv ν (F₀ y') (t - modelShift D j * Real.log x)) y)
          (Ioi 0) (gammaMeasure (halfWeight f)) ∧
        iteratedDeriv b
          (fun y' => iteratedDeriv ν
            (fun t' => gammaDetector (F₀ y') (halfWeight f) (modelShift D j) t') t) y =
          ∫ x in Ioi (0 : ℝ),
            iteratedDeriv b
              (fun y' => iteratedDeriv ν (F₀ y') (t - modelShift D j * Real.log x)) y
            ∂(gammaMeasure (halfWeight f)) := by
  obtain ⟨D₀, hD₀1, hR, hK⟩ := exists_preGammaDetector_derivative_bound f hae (lt_trans hae hea)
      (by linarith : ae ≤ af)
  refine ⟨D₀, ?_⟩
  intro D hD ρ hρ hρϱ j hj0 hj1 v hv0 hv1 y hy1 hy2 b ν hb hν F₀ hF t
  obtain ⟨C, hC0, hC⟩ := hK ρ hρ hρϱ
  have hF' : F₀ = fun y' r => preGammaDetector ρ j (conductorDisplacement f D j y')
      (cutoffScaleRatio f D a₀ y') v r := funext fun y' => funext fun r => hF y' r
  subst hF'
  have hj1' : 1 ≤ j := le_trans (one_le_initialDerivativeOrder f) hj0
  have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_trans hD₀1 hD)
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  obtain ⟨hδ0, hδ1⟩ := modelShift_nonneg_and_le hj1' hj1
  set J : Set ℝ := Ioo (ae / 2) (af + 1) with hJdef
  have hJ : IsOpen J := isOpen_Ioo
  have hyJ : y ∈ J := ⟨by linarith, by linarith⟩
  have hRJ : ∀ y ∈ J, (4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4) ∧
      (4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4) :=
    fun y hy => hR D hD j hj0 hj1 y (Ioo_subset_Icc_self hy)
  obtain ⟨hG, hHs⟩ := contDiff_preGammaDetector_actual f (a₀ := a₀) hae j hDpos hj1' ρ hv0 hRJ
  have hβ : ∀ Y ∈ J, 0 ≤ envelopeSlope f D j Y ∧ envelopeSlope f D j Y ≤ 5 / 4 :=
    fun Y hY => ⟨by linarith [(hRJ Y hY).1.1], (hRJ Y hY).1.2⟩
  set A : ℝ := C * Real.exp (envelopeCost ρ * j) with hAdef
  set H : ℝ → ℝ → ℂ := fun Y r => iteratedDeriv ν (fun r' => preGammaDetector ρ j
    (conductorDisplacement f D j Y) (cutoffScaleRatio f D a₀ Y) v r') r with hHdef
  have hbY : ∀ m ≤ b, ∀ Y ∈ J, ∀ r, ‖iteratedDeriv m (fun Y' => H Y' r) Y‖ ≤
      A * Real.exp (-(envelopeSlope f D j Y * r)) := by
    intro m hm Y hY r
    exact hC m ν (by omega) hν D hD j hj0 hj1 v hv0 hv1 Y hY r
  have hY := iteratedDeriv_param_gammaIntegral_eq_integral hκ hδ0 hδ1 (t := t) hJ H (hHs ν) b hβ
      hbY b le_rfl y hyJ
  have hev : (fun y' => iteratedDeriv ν (fun t' => gammaDetector (fun r =>
      preGammaDetector ρ j (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r)
        (halfWeight f) (modelShift D j) t') t) =ᶠ[𝓝 y]
      fun y' => ∫ x in Ioi (0 : ℝ), H y' (t - modelShift D j * Real.log x)
        ∂(gammaMeasure (halfWeight f)) := by
    filter_upwards [hJ.mem_nhds hyJ] with y' hy'
    have hbT : ∀ k ≤ ν, ∀ r, ‖iteratedDeriv k (fun r => preGammaDetector ρ j
        (conductorDisplacement f D j y') (cutoffScaleRatio f D a₀ y') v r) r‖ ≤
          A * Real.exp (-(envelopeSlope f D j y' * r)) := by
      intro k hk r
      have h := hC 0 k (by omega) (by omega) D hD j hj0 hj1 v hv0 hv1 y' hy' r
      simpa only [iteratedDeriv_zero] using h
    exact iteratedDeriv_gammaIntegral_eq_integral hκ hδ0 hδ1 _ (hG y' hy') ν (hβ y' hy').1
        (hβ y' hy').2 hbT ν le_rfl t
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun r => iteratedDeriv b (fun Y' => H Y' r) y) := by
      rw [← continuousOn_univ]
      exact (contDiffOn_iteratedDeriv_uncurry_fst hJ (hHs ν) b).continuousOn.comp
        ((continuous_const.prodMk continuous_id : Continuous fun r : ℝ => (y, r)).continuousOn)
        (fun r _ => (⟨hyJ, mem_univ _⟩ : (y, r) ∈ J ×ˢ univ))
    exact integrable_comp_of_bound hκ (hβ y hyJ).1 (hβ y hyJ).2 hδ0 hδ1 hcont
      (hbY b le_rfl y hyJ)
  · rw [hev.iteratedDeriv_eq, hY]

end AnalyticRankExpDecay

end
