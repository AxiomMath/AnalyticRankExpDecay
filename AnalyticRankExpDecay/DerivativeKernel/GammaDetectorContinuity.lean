module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.TransferLift
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Continuity and integrability of the gamma detector

Analytic facts about the gamma-convolved detector `F_Γ(t) = ∫_0^∞ F₀(t - δ log x) dμ_κ(x)` with
the actual parameters, used in the exact coefficient identity of `CoefficientIdentity`. The log
conductor is positive for `D` above a threshold; the parameter polynomial grows at most
polynomially, so the pre-gamma detector is bounded by a polynomial in `log x`; the gamma measure has
finite logarithmic moments of all orders; and dominated convergence then shows that `F_Γ` is
continuous.

## Main results

* `exists_logConductor_pos`: the log conductor is positive for `y ≥ a_e` and `D` large.
* `continuous_parameterPolynomial`: continuity of the parameter polynomial.
* `gammaDetector_continuousAt`: continuity of the gamma detector.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.6 (Fourier inversion and the exact
  coefficient identity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped ENNReal Topology

open MeasureTheory Filter Set Real

/-! ### Positivity of the logarithmic conductor -/

/-- For `D` above a threshold (depending on `f`, `a_e`) the logarithmic conductor
`c_f(D, y) = log C_f(D, y)` is positive for every `y ≥ a_e > 0`, and `log D > 0`. -/
lemma exists_logConductor_pos (f : HolomorphicNewform) {ae : ℝ} (hae : 0 < ae) :
    ∃ D₀ : ℝ, (1 : ℝ) < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ y : ℝ, ae ≤ y → 0 < logConductor f D y := by
  -- 𝒞_f(D, y) = √q_f · D · y / (2π): for √q_f · D · y > 2π the logarithm is positive.
  have hq : (1 : ℝ) ≤ Real.sqrt (level f : ℝ) := by
    simpa [Real.sqrt_one] using
      (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (level f : ℝ) by exact_mod_cast f.one_le_q))
  let D₀ : ℝ := 1 + 2 * Real.pi * Real.exp 1 / ae
  refine ⟨D₀, ?gtone, ?_⟩
  · dsimp [D₀]
    have hpos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 / ae := by positivity
    linarith
  intro D hD y hy
  have hDgt : (2 * Real.pi * Real.exp 1 / ae) < D := by
    dsimp [D₀] at hD
    linarith
  have hposD : 0 < D := by
    have hD₀ : (0 : ℝ) < D₀ := by
      dsimp [D₀]
      positivity
    linarith
  have hposy : 0 < y := lt_of_lt_of_le hae hy
  have hDae : (2 * Real.pi * Real.exp 1) < D * ae := by
    have h₀ : (2 * Real.pi * Real.exp 1 / ae) * ae < D * ae :=
      mul_lt_mul_of_pos_right hDgt hae
    simpa [div_mul_cancel₀ _ hae.ne'] using h₀
  have hDy : D * ae ≤ D * y := mul_le_mul_of_nonneg_left hy (le_of_lt hposD)
  have hsub : (2 * Real.pi * Real.exp 1) < D * y := by linarith
  have hbig : (2 * Real.pi) < Real.sqrt (level f : ℝ) * D * y := by
    have h₁ : D * y ≤ Real.sqrt (level f : ℝ) * (y * D) := by
      have h₂ : (1 * (D * y) : ℝ) ≤ Real.sqrt (level f : ℝ) * (D * y) :=
        mul_le_mul_of_nonneg_right hq (le_of_lt (mul_pos hposD hposy))
      nlinarith [h₂]
    have h₀ : (2 * Real.pi) < Real.exp 1 * (2 * Real.pi) := by
      have he : (1 : ℝ) < Real.exp 1 := by
        simp
      nlinarith [Real.pi_pos]
    nlinarith
  rw [logConductor]
  exact Real.log_pos
    ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).2 (by nlinarith [hbig]))

/-! ### The polynomial growth of the parameter polynomial -/

/-- The parameter polynomial grows at most polynomially: for fixed `ρ, j, d` there is `B ≥ 0`
with `|P^♯_{ρ,j,d}(s)| ≤ B (1 + ‖s‖)^{j+2H_ρ(j)}` for all complex `s`. -/
private lemma paramPoly_bound {ρ : ℝ} (j : ℕ) (d : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ s : ℂ, ‖parameterDetectorPolynomial ρ j d s‖ ≤ B *
          (1 + ‖s‖) ^ (j + 2 * degreeCutoff ρ j) := by
  classical
  let H : ℕ := degreeCutoff ρ j
  let Q : ℝ := ∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖
  have hQ₀ : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg (fun h hm => norm_nonneg (detectorTaylorCoeff j h d))
  have hQb (u : ℂ) : ‖detectorTaylorPolynomial ρ j d u‖ ≤ Q * (1 + ‖u‖) ^ H := by
    unfold detectorTaylorPolynomial
    calc
      ‖∑ h ∈ Finset.range (H + 1), detectorTaylorCoeff j h d * u ^ h‖ ≤
          ∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d * u ^ h‖ :=
        norm_sum_le _ _
      _ = ∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖ * ‖u‖ ^ h := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [norm_mul, norm_pow]
      _ ≤ ∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖ * (1 + ‖u‖) ^ h := by
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith [le_abs_self ‖u‖]) h) (norm_nonneg _)
      _ ≤ ∑ h ∈ Finset.range (H + 1), ‖detectorTaylorCoeff j h d‖ * (1 + ‖u‖) ^ H := by
        apply Finset.sum_le_sum
        intro h hh
        have hhH : h ≤ H := by
          simpa using (Finset.mem_range.mp hh)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg u]) hhH)
          (norm_nonneg _)
      _ = Q * (1 + ‖u‖) ^ H := by
        dsimp [Q]
        rw [Finset.sum_mul]
  have hB : 0 ≤ (Q + 1) * (4 ^ H + 1) := by
    exact mul_nonneg (by linarith [hQ₀]) (by positivity)
  refine ⟨(Q + 1) * (4 ^ H + 1), hB, ?_⟩
  intro s
  let t : ℝ := ‖s‖
  have ht0 : 0 ≤ t := norm_nonneg s
  have ht1 : 1 ≤ 1 + t := by linarith
  have hsu : ‖s ^ 2 - 1‖ ≤ 3 * (1 + t) ^ 2 := by
    have h₁ : ‖s ^ 2 - 1‖ ≤ ‖s ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le (s ^ 2) (1 : ℂ)
    have h₂ : ‖s ^ 2‖ = t ^ 2 := by
      dsimp [t]
      rw [norm_pow]
    have h₃ : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
    have h₁' : ‖s ^ 2 - 1‖ ≤ ‖s ^ 2‖ + 1 := by simpa [norm_one] using h₁
    nlinarith [h₁', h₂, h₃]
  have h₁sq : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
  have hb2 : ‖detectorTaylorPolynomial ρ j d (s ^ 2 - 1)‖ ≤ Q * 4 ^ H * (1 + t) ^ (2 * H) := by
    have h₁ := hQb (s ^ 2 - 1)
    have hsub : (1 + ‖s ^ 2 - 1‖) ^ H ≤ (1 + 3 * (1 + t) ^ 2) ^ H := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) H
    have hsl : (1 + 3 * (1 + t) ^ 2) ^ H ≤ 4 ^ H * (1 + t) ^ (2 * H) := by
      have h34 : (1 : ℝ) + 3 * (1 + t) ^ 2 ≤ 4 * (1 + t) ^ 2 := by
        nlinarith [h₁sq]
      have hp : (1 + 3 * (1 + t) ^ 2) ^ H ≤ (4 * (1 + t) ^ 2) ^ H :=
        pow_le_pow_left₀ (by positivity) h34 H
      rwa [mul_pow, ← pow_mul] at hp
    exact (le_trans (le_trans h₁ (mul_le_mul_of_nonneg_left hsub hQ₀))
      (by simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hsl hQ₀)))
  have ht_le : t ≤ 1 + t := by linarith
  have hpp : ‖s‖ ^ j ≤ (1 + t) ^ j := by
    simpa [t] using pow_le_pow_left₀ ht0 ht_le j
  have hpow : (1 + t) ^ j * (1 + t) ^ (2 * H) = (1 + t) ^ (j + 2 * H) := by
    exact (pow_add (1 + t) j (2 * H)).symm
  have hmain : ‖parameterDetectorPolynomial ρ j d s‖ ≤ (Q + 1) * (4 ^ H + 1) *
      (1 + t) ^ (j + 2 * H) := by
    rw [show parameterDetectorPolynomial ρ j d s = s ^ j *
        detectorTaylorPolynomial ρ j d (s ^ 2 - 1) by rfl,
      norm_mul, norm_pow]
    have h₁ : ‖s‖ ^ j * ‖detectorTaylorPolynomial ρ j d (s ^ 2 - 1)‖ ≤
        (1 + t) ^ j * (Q * 4 ^ H * (1 + t) ^ (2 * H)) := by
      exact mul_le_mul hpp hb2 (by positivity) (by positivity)
    have h₂ : (1 + t) ^ j * (Q * 4 ^ H * (1 + t) ^ (2 * H)) ≤
        (Q + 1) * (4 ^ H + 1) * (1 + t) ^ (j + 2 * H) := by
      have hQ1 : Q ≤ Q + 1 := by linarith
      have h41 : (4 : ℝ) ^ H ≤ 4 ^ H + 1 := by linarith
      have hq41 : Q * 4 ^ H ≤ (Q + 1) * (4 ^ H + 1) := by
        exact mul_le_mul hQ1 h41 (pow_nonneg (by norm_num) H) (by positivity)
      calc
        (1 + t) ^ j * (Q * 4 ^ H * (1 + t) ^ (2 * H))
            = Q * 4 ^ H * ((1 + t) ^ j * (1 + t) ^ (2 * H)) := by ring
        _ = Q * 4 ^ H * (1 + t) ^ (j + 2 * H) := by rw [hpow]
        _ ≤ (Q + 1) * (4 ^ H + 1) * (1 + t) ^ (j + 2 * H) := by
          exact mul_le_mul_of_nonneg_right hq41 (pow_nonneg (by linarith) _)
    exact le_trans h₁ h₂
  simpa [t, H] using hmain

/-! ### Logarithmic moments of the gamma measure -/

/-! ### Continuity of the gamma detector -/

/-- The parameter polynomial is continuous in its last argument. -/
lemma continuous_parameterPolynomial (ρ : ℝ) (j : ℕ) (d : ℂ) :
    Continuous (fun s : ℂ => parameterDetectorPolynomial ρ j d s) := by
  unfold parameterDetectorPolynomial
  refine (continuous_id.pow j).mul ?_
  unfold detectorTaylorPolynomial
  continuity

/-- The pre-gamma detector is continuous in `r` away from the singular points (the actual
parameters satisfy `j + d ≠ 0`, `v ≠ 0`, `γ ≠ 0`). -/
private lemma preGammaDetector_continuous {ρ : ℝ} (j : ℕ) {d γ v : ℝ} : Continuous
    (preGammaDetector ρ j d γ v) := by
  have hc1 : Continuous (fun r : ℝ => detectorCutoff
      (2 * (1 - r / ((j : ℝ) + d)) / (v * γ) - 1)) := by
    unfold detectorCutoff
    refine (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp ?_
    have hlin : Continuous (fun r : ℝ => (1 - r / ((j : ℝ) + d) : ℝ)) :=
      continuous_const.sub (continuous_id.div_const ((j : ℝ) + d))
    exact (((continuous_const.mul hlin).div_const (v * γ)).sub continuous_const)
  have hc2 : Continuous (fun r : ℝ => parameterDetectorPolynomial ρ j (d : ℂ)
      (((1 - r / ((j : ℝ) + d) : ℝ)) : ℂ)) := by
    refine (continuous_parameterPolynomial ρ j (d : ℂ)).comp ?_
    exact ((Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp
      (continuous_const.sub (continuous_id.div_const ((j : ℝ) + d))))
  unfold preGammaDetector
  exact ((Complex.ofRealCLM.contDiff (n := (0 : ℕ∞))).continuous.comp hc1).mul hc2

/-- The pre-gamma detector is bounded by a fixed polynomial in `|r|`: for `A = j + d ≠ 0` there is
`C ≥ 0` with `|F_{0;ρ,j,d,γ,v}(r)| ≤ C (1 + |r|)^N`. -/
private lemma preGammaDetector_bound {ρ : ℝ} (j : ℕ) {d γ v : ℝ} (hA : (j : ℝ) + d ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      ‖preGammaDetector ρ j d γ v r‖ ≤ C * (1 + |r|) ^ (j + 2 * degreeCutoff ρ j) := by
  classical
  obtain ⟨B, hB0, hB⟩ := paramPoly_bound (ρ := ρ) j (d : ℂ)
  let A : ℝ := (j : ℝ) + d
  have hAabs : 0 < |A| := abs_pos.mpr hA
  let C : ℝ := B * (2 + 1 / |A|) ^ (j + 2 * degreeCutoff ρ j)
  refine ⟨C, by positivity, ?_⟩
  intro r
  have hcut : ‖((detectorCutoff (2 * (1 - r / A) / (v * γ) - 1) : ℝ) : ℂ)‖ ≤ 1 := by
    have h₁ : ‖((detectorCutoff (2 * (1 - r / A) / (v * γ) - 1) : ℝ) : ℂ)‖ =
        |(detectorCutoff (2 * (1 - r / A) / (v * γ) - 1) : ℝ)| :=
      RCLike.norm_ofReal _
    rw [h₁]
    exact (abs_of_nonneg (detectorCutoff_mem_Icc _).1).trans_le (detectorCutoff_mem_Icc _).2
  have hpin : ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ ≤
      B * (2 + |r| / |A|) ^ (j + 2 * degreeCutoff ρ j) := by
    have hs : ‖(((1 - r / A : ℝ)) : ℂ)‖ ≤ 1 + |r| / |A| := by
      have h₁ : ‖(((1 - r / A : ℝ)) : ℂ)‖ = |1 - r / A| := RCLike.norm_ofReal _
      rw [h₁]
      calc
        |1 - r / A| ≤ |1| + |r / A| := norm_sub_le (1 : ℝ) (r / A)
        _ = 1 + |r| / |A| := by
          rw [abs_div]
          norm_num
    have hp : (1 + ‖((1 - r / A : ℝ) : ℂ)‖) ^ (j + 2 * degreeCutoff ρ j) ≤
        (2 + |r| / |A|) ^ (j + 2 * degreeCutoff ρ j) := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (hB ((1 - r / A : ℝ) : ℂ)).trans (mul_le_mul_of_nonneg_left hp hB0)
  have hpoly : ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ ≤
      C * (1 + |r|) ^ (j + 2 * degreeCutoff ρ j) := by
    have hlin : (2 : ℝ) + |r| / |A| ≤ (2 + 1 / |A|) * (1 + |r|) := by
      field_simp [ne_of_gt hAabs]
      nlinarith [abs_nonneg r]
    have hp : (2 + |r| / |A|) ^ (j + 2 * degreeCutoff ρ j) ≤
        (2 + 1 / |A|) ^ (j + 2 * degreeCutoff ρ j) * (1 + |r|) ^ (j + 2 * degreeCutoff ρ j) := by
      have hp' := pow_le_pow_left₀ (by positivity : 0 ≤ 2 + |r| / |A|) hlin
          (j + 2 * degreeCutoff ρ j)
      rwa [mul_pow] at hp'
    calc
      ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ ≤
          B * (2 + |r| / |A|) ^ (j + 2 * degreeCutoff ρ j) := hpin
      _ ≤ B * ((2 + 1 / |A|) ^ (j + 2 * degreeCutoff ρ j) *
          (1 + |r|) ^ (j + 2 * degreeCutoff ρ j)) := by
        exact mul_le_mul_of_nonneg_left hp hB0
      _ = C * (1 + |r|) ^ (j + 2 * degreeCutoff ρ j) := by
        dsimp [C]
        rw [mul_assoc]
  calc
    ‖preGammaDetector ρ j d γ v r‖ ≤
        ‖((detectorCutoff (2 * (1 - r / A) / (v * γ) - 1) : ℝ) : ℂ)‖ *
          ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ := by
      unfold preGammaDetector
      rw [norm_mul]
    _ ≤ 1 * ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ := by
      exact mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
    _ = ‖parameterDetectorPolynomial ρ j (d : ℂ) ((1 - r / A : ℝ) : ℂ)‖ := by simp
    _ ≤ C * (1 + |r|) ^ (j + 2 * degreeCutoff ρ j) := hpoly

/-- The gamma detector `t ↦ F_Γ(t)` is continuous at every point `t₀` for the actual parameters of
the profile identity, for `D` above a threshold. -/
lemma gammaDetector_continuousAt (f : HolomorphicNewform) (ae a₀ _a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀)
    (ρ : ℝ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ y : ℝ, ae ≤ y → y ≤ af →
      ∀ t₀ : ℝ, ContinuousAt
        (gammaDetector
          (preGammaDetector ρ j (conductorDisplacement f D j y) (cutoffScaleRatio f D a₀ y) v)
          (halfWeight f) (modelShift D j)) t₀ := by
  classical
  obtain ⟨Dc, hDcgt, hDc⟩ := exists_logConductor_pos f hae
  refine ⟨Dc, ?_⟩
  intro D hD j hj hjL v hv hv' y hy hyf t₀
  have hord : (1 : ℕ) ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    omega
  have hjp : 0 < j := le_trans (by exact_mod_cast hord) hj
  have hDgt1 : (1 : ℝ) < D := by
    have : 1 < Dc := hDcgt
    nlinarith
  have hLs : 0 < logScale D := Real.log_pos hDgt1
  have hδ : 0 < modelShift D j := div_pos (by exact_mod_cast hjp) hLs
  have hδge : 0 ≤ modelShift D j := hδ.le
  have hcy : 0 < logConductor f D y := hDc D hD y hy
  have hc₀ : 0 < logConductor f D a₀ := hDc D hD a₀ (by linarith : ae ≤ a₀)
  have hκ : 0 < halfWeight f := by
    have : 1 ≤ halfWeight f := one_le_halfWeight f
    linarith
  let d : ℝ := conductorDisplacement f D j y
  let γ : ℝ := cutoffScaleRatio f D a₀ y
  let A : ℝ := (j : ℝ) + d
  have hγ : 0 < γ := by
    dsimp [γ, cutoffScaleRatio]
    exact div_pos hc₀ hcy
  have hAlog : A = modelShift D j * logConductor f D y := by
    dsimp [A, d, conductorDisplacement]
    ring
  have hA : 0 < A := by
    rw [hAlog]
    exact mul_pos hδ hcy
  have hAne : A ≠ 0 := ne_of_gt hA
  have hAEns : (j : ℝ) + d ≠ 0 := by simpa [A] using hAne
  let H : ℕ := degreeCutoff ρ j
  let N : ℕ := j + 2 * H
  obtain ⟨C0, hC00, hC0⟩ := preGammaDetector_bound (ρ := ρ) j (d := d) (γ := γ) (v := v)
    hAEns
  let C : ℝ := C0 * (2 + |t₀| + modelShift D j) ^ N
  have hC0n : 0 ≤ C := by
    dsimp [C]
    positivity
  have hlogm : Integrable (fun x : ℝ => (1 + |Real.log x|) ^ N)
      (gammaMeasure (halfWeight f)) := by
    exact gammaMeasure_integrable_log_poly (κ := halfWeight f) hκ N
  have hbound : Integrable (fun x : ℝ => C * (1 + |Real.log x|) ^ N)
      (gammaMeasure (halfWeight f)) := hlogm.const_mul C
  have hptb : ∀ t : ℝ, |t - t₀| ≤ 1 → ∀ x : ℝ,
      ‖(Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
          preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x‖ ≤
        C * (1 + |Real.log x|) ^ N := by
    intro t ht x
    by_cases hx : 0 < x
    · have hrr : |t - modelShift D j * Real.log x| ≤ (1 + |t₀|) + modelShift D j *
        |Real.log x| := by
        have h₀ : |t - modelShift D j * Real.log x| ≤ |t| + |modelShift D j * Real.log x| :=
          norm_sub_le t (modelShift D j * Real.log x)
        have hδz : |modelShift D j * Real.log x| = modelShift D j * |Real.log x| := by
          rw [abs_mul, abs_of_nonneg hδge]
        have ht₁ : |t| ≤ 1 + |t₀| := by
          have : |t| ≤ |t₀| + |t - t₀| := by
            simpa [abs_sub_comm] using (norm_add_le t₀ (t - t₀))
          nlinarith
        nlinarith
      have hr₀ : (1 + |t - modelShift D j * Real.log x|) ≤ (2 + |t₀| + modelShift D j) *
          (1 + |Real.log x|) := by
        nlinarith [hrr, hδge, abs_nonneg (Real.log x), abs_nonneg t₀]
      have hpowr : (1 + |t - modelShift D j * Real.log x|) ^ N ≤
          (2 + |t₀| + modelShift D j) ^ N * (1 + |Real.log x|) ^ N := by
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 +
                                          |t - modelShift D j * Real.log x|) hr₀ N
        rwa [mul_pow] at hp
      calc
        ‖(Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
            preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x‖
            = ‖preGammaDetector ρ j d γ v (t - modelShift D j * Real.log x)‖ := by
              simp [Set.indicator_of_mem, hx]
        _ ≤ C0 * (1 + |t - modelShift D j * Real.log x|) ^ N := by
          exact hC0 (t - modelShift D j * Real.log x)
        _ ≤ C0 * ((2 + |t₀| + modelShift D j) ^ N * (1 + |Real.log x|) ^ N) := by
          exact mul_le_mul_of_nonneg_left hpowr hC00
        _ = C * (1 + |Real.log x|) ^ N := by
          dsimp [C]
          rw [mul_assoc]
    · rw [Set.indicator_of_notMem (by simpa using hx), norm_zero]
      exact mul_nonneg hC0n (by positivity)
  have hboundF : ∀ᶠ t in 𝓝 t₀, ∀ᵐ x : ℝ ∂(gammaMeasure (halfWeight f)),
      ‖(Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
          preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x‖ ≤
        C * (1 + |Real.log x|) ^ N := by
    filter_upwards [isOpen_Ioo.mem_nhds (by constructor <;> linarith : t₀ ∈ Set.Ioo (t₀ - 1)
                                              (t₀ + 1))] with t ht
    filter_upwards [] with x
    exact hptb t (by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]) x
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator
      (fun y : ℝ => preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)))
          (gammaMeasure (halfWeight f)) := by
    filter_upwards [] with t
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact (preGammaDetector_continuous (ρ := ρ) j (d := d) (γ := γ) (v := v)).measurable.comp
      (measurable_const.sub (measurable_const.mul (measurable_id.log)))
  have hcontp : ∀ᵐ x : ℝ ∂(gammaMeasure (halfWeight f)), ContinuousAt (fun t : ℝ =>
      (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
          preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x) t₀ := by
    filter_upwards [] with x
    by_cases hx : 0 < x
    · have hc₁ : Continuous (fun r : ℝ => preGammaDetector ρ j d γ v r) :=
        preGammaDetector_continuous (ρ := ρ) j (d := d) (γ := γ) (v := v)
      have hc₂ : Continuous (fun t : ℝ => (t - modelShift D j * Real.log x : ℝ)) :=
        (continuous_id.sub (continuous_const : Continuous
            (fun _ : ℝ => modelShift D j * Real.log x)))
      simpa [hx, Function.comp_def] using (hc₁.comp hc₂).continuousAt
    · simpa [hx] using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℂ)).continuousAt
  have hdc := MeasureTheory.continuousAt_of_dominated
    (F := fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator
      (fun y : ℝ => preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)))
    (x₀ := t₀) (bound := fun x : ℝ => C * (1 + |Real.log x|) ^ N)
    hmeas hboundF hbound hcontp
  have heq : gammaDetector (preGammaDetector ρ j d γ v) (halfWeight f) (modelShift D j) =
      fun t : ℝ => ∫ x : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
            preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x
        ∂(gammaMeasure (halfWeight f)) := by
    funext t
    unfold gammaDetector
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hdc' : ContinuousAt
      (fun t : ℝ => ∫ x : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ =>
            preGammaDetector ρ j d γ v (t - modelShift D j * Real.log y)) x
        ∂(gammaMeasure (halfWeight f))) t₀ := by
    simpa [d, γ] using hdc
  simpa [d, γ, heq] using hdc'

end AnalyticRankExpDecay

end
