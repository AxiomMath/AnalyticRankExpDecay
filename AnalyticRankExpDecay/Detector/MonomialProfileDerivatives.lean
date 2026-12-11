module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Detector.BandTail
import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Derivatives of the monomial profile

After the substitution `x = e^w`, the monomial profile is
`W_{v,m}(c, n) = Γ(κ)⁻¹ ∫ G(u) Ψ_0(u + log n - c) du`, where `G(u) = ρ(2u/(v c_-) - 1) (u/c)^m` and
`Ψ_0(w) = e^{κw - e^w}`. The derivatives of `Ψ_0` are `Ψ_r(w) = Q_r(e^w) e^{κw - e^w}` for the
polynomials `Q_0 = 1`, `Q_{r+1} = (κ - X) Q_r + X Q_r'`, and they decay like `e^{-|w|}` when
`κ ≥ 1`. Differentiating under the integral sign, the logarithmic `n`-derivatives of the profile are
`Γ(κ)⁻¹ ∫ G(u) Ψ_j(u + log n - c) du`; in terms of `J_r(ζ) = ∫ ρ(2u/(v c_-) - 1) u^m Ψ_r(u + ζ) du`
they are the slices `c ↦ c^{-m} J_j(log n - c)`, whose derivatives are bounded uniformly in the
parameters, and Faà di Bruno bounds the derivatives of `s ↦ F(log(β s))`.

## Main results

* `profileSlice_contDiffOn`: smoothness of the slice `c ↦ c^{-m} J_j(λ - c)` on `(0, ∞)`.
* `iteratedDerivWithin_profileSlice_comp_log_le`: uniform bounds for the derivatives of
  `s ↦ F(log(β s))`.
* `monomialProfile_contDiffOn_Ioi`: `n ↦ W_{v,m}(c, n)` is smooth on `(0, ∞)`.
* `logarithmicDerivative_iterate_lowerNumeratorCutoff_mul`: the logarithmic derivatives of
  `m₂ · W_{v,m}(c, ·)` as a binomial sum of slices.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 9.1 (truncation and derivative
  estimates).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology Polynomial

/-- `Q_0 = 1`, `Q_{r+1} = (κ - X) Q_r + X Q_r'`: `Ψ^{(r)}(w) = Q_r(e^w) e^{κw - e^w}`. -/
noncomputable def profilePoly (κ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 => (C κ - X) * profilePoly κ r + X * derivative (profilePoly κ r)

/-- `Ψ_r(w) = Q_r(e^w) e^{κ w - e^w}`, the `r`-th derivative of `w ↦ e^{κw} e^{-e^w}`. -/
noncomputable def profilePsi (κ : ℝ) (r : ℕ) (w : ℝ) : ℝ :=
  (profilePoly κ r).eval (Real.exp w) * Real.exp (κ * w - Real.exp w)

private lemma profilePsi_hasDerivAt (κ : ℝ) (r : ℕ) (w : ℝ) :
    HasDerivAt (profilePsi κ r) (profilePsi κ (r + 1) w) w := by
  have h1 : HasDerivAt (fun w => (profilePoly κ r).eval (Real.exp w))
      ((derivative (profilePoly κ r)).eval (Real.exp w) * Real.exp w) w :=
    ((profilePoly κ r).hasDerivAt (Real.exp w)).comp w (Real.hasDerivAt_exp w)
  have h2 : HasDerivAt (fun w => Real.exp (κ * w - Real.exp w))
      (Real.exp (κ * w - Real.exp w) * (κ - Real.exp w)) w := by
    have := ((hasDerivAt_id w).const_mul κ).sub (Real.hasDerivAt_exp w)
    simpa using this.exp
  have hf : profilePsi κ r = fun w => (profilePoly κ r).eval (Real.exp w) * Real.exp
      (κ * w - Real.exp w) := rfl
  rw [hf]
  convert h1.mul h2 using 1
  rw [profilePsi, profilePoly]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

private lemma profilePsi_continuous (κ : ℝ) (r : ℕ) : Continuous (profilePsi κ r) :=
  continuous_iff_continuousAt.mpr fun w => (profilePsi_hasDerivAt κ r w).continuousAt

/-- `z^a z^i e^{-z}` is bounded on `z ≥ 0` for `a ≥ 0`. -/
private lemma rpow_mul_pow_mul_exp_neg_le {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, 0 ≤ z → z ^ a * z ^ i * Real.exp (-z) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := rpow_mul_exp_neg_mul_pow_le (show 0 < a + 1 by linarith) i
  refine ⟨(i.factorial : ℝ) + M, by positivity, fun z hz => ?_⟩
  have hza : z ^ a ≤ 1 + z ^ (a + 1) := by
    rcases le_or_gt z 1 with h1 | h1
    · have : z ^ a ≤ 1 := Real.rpow_le_one hz h1 ha
      have : 0 ≤ z ^ (a + 1) := Real.rpow_nonneg hz _
      linarith
    · have : z ^ a ≤ z ^ (a + 1) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      linarith
  have h1 : z ^ i * Real.exp (-z) ≤ i.factorial := by
    have h := Real.pow_div_factorial_le_exp z hz i
    have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    rw [div_le_iff₀ hf] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]
    linarith
  have h2 : z ^ (a + 1) * Real.exp (-z) * z ^ i ≤ M := by
    refine (hM z hz).trans ?_
    have : Real.exp (-z / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hzi : 0 ≤ z ^ i * Real.exp (-z) := by positivity
  calc z ^ a * z ^ i * Real.exp (-z) = z ^ a * (z ^ i * Real.exp (-z)) := by ring
    _ ≤ (1 + z ^ (a + 1)) * (z ^ i * Real.exp (-z)) := mul_le_mul_of_nonneg_right hza hzi
    _ = z ^ i * Real.exp (-z) + z ^ (a + 1) * Real.exp (-z) * z ^ i := by ring
    _ ≤ _ := by linarith

/-- `|P(z)| z^a e^{-z}` is bounded on `z ≥ 0` for a polynomial `P` and `a ≥ 0`. -/
private lemma abs_eval_mul_rpow_mul_exp_neg_le (P : ℝ[X]) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ, 0 ≤ z → |P.eval z| * z ^ a * Real.exp (-z) ≤ K := by
  choose M hM0 hM using fun i => rpow_mul_pow_mul_exp_neg_le ha i
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * M i,
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hM0 i), fun z hz => ?_⟩
  rw [eval_eq_sum_range]
  have habs : |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i| ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * z ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hz i)]
  have hza : 0 ≤ z ^ a * Real.exp (-z) := by positivity
  calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i| * z ^ a * Real.exp (-z)
      = |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i| *
          (z ^ a * Real.exp (-z)) := by ring
    _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * z ^ i) * (z ^ a * Real.exp (-z)) :=
        mul_le_mul_of_nonneg_right habs hza
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (z ^ a * z ^ i * Real.exp (-z)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i z hz) (abs_nonneg _)

/-- `|Ψ_r(w)| ≤ K e^{-qw}` whenever `κ + q ≥ 0`. -/
private lemma abs_profilePsi_le_exp (κ : ℝ) (r : ℕ) {q : ℝ} (hq : 0 ≤ κ + q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, |profilePsi κ r w| ≤ K * Real.exp (-(q * w)) := by
  obtain ⟨K, hK0, hK⟩ := abs_eval_mul_rpow_mul_exp_neg_le (profilePoly κ r) hq
  refine ⟨K, hK0, fun w => ?_⟩
  have hz := hK (Real.exp w) (Real.exp_pos w).le
  have hpow : Real.exp w ^ (κ + q) = Real.exp ((κ + q) * w) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hpow] at hz
  have e : Real.exp (κ * w - Real.exp w) = Real.exp ((κ + q) * w) * Real.exp (-Real.exp w) *
      Real.exp (-(q * w)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have : |profilePsi κ r w| = |(profilePoly κ r).eval (Real.exp w)| * Real.exp ((κ + q) * w) *
      Real.exp (-Real.exp w) * Real.exp (-(q * w)) := by
    simp only [profilePsi, abs_mul, abs_of_pos (Real.exp_pos _), e]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le

/-- For `κ ≥ 1`: `|Ψ_r(w)| ≤ K e^{-|w|}`. -/
private lemma abs_profilePsi_le_exp_neg_abs {κ : ℝ} (hκ : 1 ≤ κ) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, |profilePsi κ r w| ≤ K * Real.exp (-|w|) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := abs_profilePsi_le_exp κ r (q := 1) (by linarith)
  obtain ⟨K₂, hK₂0, hK₂⟩ := abs_profilePsi_le_exp κ r (q := -1) (by linarith)
  refine ⟨K₁ + K₂, by positivity, fun w => ?_⟩
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    have h1 := hK₁ w
    simp only [one_mul] at h1
    have : 0 ≤ K₂ * Real.exp (-w) := by positivity
    nlinarith [this]
  · rw [abs_of_neg hw, neg_neg]
    have h1 := hK₂ w
    simp only [neg_mul, one_mul, neg_neg] at h1
    have : 0 ≤ K₁ * Real.exp w := by positivity
    nlinarith

/-- Uniform domination of `G(u) Ψ_r(u + ζ')` for `|ζ' - ζ| < 1`. -/
private lemma norm_mul_profilePsi_le {κ : ℝ} (hκ : 0 < κ) (r : ℕ) {G : ℝ → ℝ}
    (hG0 : ∀ u, u < 0 → G u = 0)
    {A : ℝ} {p : ℕ} (hGb : ∀ u, |G u| ≤ A * (1 + |u|) ^ p) (ζ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ζ' : ℝ, |ζ' - ζ| < 1 →
      |G u * profilePsi κ r (u + ζ')| ≤ K * Real.exp (-(2 * |u|)) := by
  obtain ⟨K, hK0, hK⟩ := abs_profilePsi_le_exp κ r (q := p + 2) (by positivity)
  have hA : 0 ≤ A := by
    have := hGb 0; simp at this; linarith [abs_nonneg (G 0)]
  refine ⟨A * K * Real.exp ((p + 2) * (1 - ζ)), by positivity, fun u ζ' hζ' => ?_⟩
  rcases lt_or_ge u 0 with hu | hu
  · rw [hG0 u hu, zero_mul, abs_zero]; positivity
  rw [abs_mul, abs_of_nonneg hu]
  have h1 := hGb u
  rw [abs_of_nonneg hu] at h1
  have h2 := hK (u + ζ')
  have hpow : (1 + u) ^ p ≤ Real.exp (p * u) := by
    calc (1 + u) ^ p ≤ Real.exp u ^ p := pow_le_pow_left₀ (by linarith) (by
          linarith [Real.add_one_le_exp u]) p
      _ = Real.exp (p * u) := by rw [← Real.exp_nat_mul]
  have hζ1 : ζ - 1 < ζ' := by have := (abs_lt.mp hζ').1; linarith
  have h3 : Real.exp (-((p + 2) * (u + ζ'))) ≤ Real.exp ((p + 2) * (1 - ζ)) * Real.exp
      (-((p+2) * u)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc |G u| * |profilePsi κ r (u + ζ')| ≤ (A * (1 + u) ^ p) *
      (K * Real.exp (-((p + 2) * (u + ζ')))) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ (A * Real.exp (p * u)) * (K * (Real.exp ((p + 2) * (1 - ζ)) * Real.exp
        (-((p+2) * u)))) := by
        gcongr
    _ = A * K * Real.exp ((p + 2) * (1 - ζ)) *
        (Real.exp (p * u) * Real.exp (-((p+2) * u))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Differentiation under the integral: `∂_ζ ∫ G(u) Ψ_r(u+ζ) du = ∫ G(u) Ψ_{r+1}(u+ζ) du`. -/
private lemma hasDerivAt_integral_mul_profilePsi {κ : ℝ} (hκ : 0 < κ) (r : ℕ) {G : ℝ → ℝ}
    (hGm : Measurable G)
    (hG0 : ∀ u, u < 0 → G u = 0) {A : ℝ} {p : ℕ} (hGb : ∀ u, |G u| ≤ A * (1 + |u|) ^ p) (ζ : ℝ) :
    Integrable (fun u => G u * profilePsi κ r (u + ζ)) ∧
      HasDerivAt (fun ζ => ∫ u, G u * profilePsi κ r (u + ζ))
          (∫ u, G u * profilePsi κ (r + 1) (u + ζ)) ζ := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := norm_mul_profilePsi_le hκ r hG0 hGb ζ
  obtain ⟨K₁, hK₁0, hK₁⟩ := norm_mul_profilePsi_le hκ (r + 1) hG0 hGb ζ
  have hbi : Integrable (fun u : ℝ => K₁ * Real.exp (-(2 * |u|))) :=
    (integrable_exp_neg_mul_abs two_pos).const_mul K₁
  have hmeas : ∀ r' ζ', AEStronglyMeasurable (fun u => G u * profilePsi κ r' (u + ζ')) :=
    fun r' ζ' => (hGm.mul ((profilePsi_continuous κ r').comp
        (continuous_id.add continuous_const)).measurable).aestronglyMeasurable
  have hint0 : Integrable (fun u => G u * profilePsi κ r (u + ζ)) :=
    ((integrable_exp_neg_mul_abs two_pos).const_mul K₀).mono' (hmeas r ζ)
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact hK₀ u ζ (by simp))
  refine ⟨hint0, ?_⟩
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ζ u => G u * profilePsi κ r (u + ζ)) (F' := fun ζ u => G u * profilePsi κ (r + 1)
        (u + ζ))
    (x₀ := ζ) (bound := fun u => K₁ * Real.exp (-(2 * |u|))) (Metric.ball_mem_nhds ζ one_pos)
    (Eventually.of_forall fun ζ' => hmeas r ζ') hint0 (hmeas (r + 1) ζ)
    (Eventually.of_forall fun u ζ' hζ' => by
      rw [Real.norm_eq_abs]; exact hK₁ u ζ'
          (by rw [Metric.mem_ball, Real.dist_eq] at hζ'; exact hζ'))
    hbi
    (Eventually.of_forall fun u ζ' _ => by
      have := (profilePsi_hasDerivAt κ r (u + ζ')).comp ζ' ((hasDerivAt_id ζ').const_add u)
      simpa using this.const_mul (G u))
  exact this.2

/-- The `u`-integrand of the monomial profile: `ρ(2u/(v c_-) - 1) (u/c)^m`. -/
noncomputable def profileIntegrand (c cmin v : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  detectorCutoff (2 * u / (v * cmin) - 1) * (u / c) ^ m

private lemma profileIntegrand_measurable (c cmin v : ℝ) (m : ℕ) : Measurable
    (profileIntegrand c cmin v m) := by
  unfold profileIntegrand
  exact (detectorCutoff_contDiff.continuous.measurable.comp (by fun_prop)).mul
    (by fun_prop)

private lemma profileIntegrand_of_neg {c cmin v : ℝ} (hcmin : 0 < cmin) (hv : 0 < v) (m : ℕ) {u : ℝ}
    (hu : u < 0) :
    profileIntegrand c cmin v m u = 0 := by
  unfold profileIntegrand
  rw [detectorCutoff_eq_zero, zero_mul]
  have : 2 * u / (v * cmin) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma profileIntegrand_bound {c cmin v : ℝ} (hc : 0 < c) (m : ℕ) (u : ℝ) :
    |profileIntegrand c cmin v m u| ≤ (1 / c) ^ m * (1 + |u|) ^ m := by
  unfold profileIntegrand
  rw [abs_mul, abs_pow, abs_div, abs_of_pos hc]
  have h1 := detectorCutoff_mem_Icc (2 * u / (v * cmin) - 1)
  rw [abs_of_nonneg h1.1]
  have : (|u| / c) ^ m ≤ (1 / c) ^ m * (1 + |u|) ^ m := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_one_div, mul_comm]; gcongr; linarith
  calc detectorCutoff (2 * u / (v * cmin) - 1) * (|u| / c) ^ m ≤ 1 * (|u| / c) ^ m :=
        mul_le_mul_of_nonneg_right h1.2 (by positivity)
    _ ≤ _ := by rw [one_mul]; exact this

/-- `W_{v,m}(c, n) = Γ(κ)⁻¹ ∫ G(u) Ψ_0(u + log n - c) du`. -/
private lemma monomialProfile_eq_integral_profilePsi {κ c cmin v : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hcmin : 0 < cmin)
    (hv : 0 < v) (m : ℕ) {n : ℝ} (hn : 0 < n) :
    monomialProfile κ c cmin v m n =
      (Real.Gamma κ)⁻¹ * ∫ u, profileIntegrand c cmin v m u * profilePsi κ 0
          (u + (Real.log n - c)) := by
  rw [monomialProfile, ite_eq_left ⟨hκ, hc, hcmin, hv, hn⟩, setIntegral_gammaMeasure hκ]
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hder : ∀ w ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp w) univ w :=
    fun w _ => (Real.hasDerivAt_exp w).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder
    Real.exp_injective.injOn, Measure.restrict_univ]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun w : ℝ => (Real.Gamma κ)⁻¹ * (profileIntegrand c cmin v m (c + w - Real.log n) * profilePsi
        κ 0 w))
    (Real.log n - c)
  rw [← integral_const_mul]
  have e1 : ∀ w : ℝ, |Real.exp w| • (gammaDensity κ (Real.exp w) *
      (detectorCutoff (2 * Real.log (Real.exp c * Real.exp w / n) / (v * cmin) - 1) *
        (Real.log (Real.exp c * Real.exp w / n) / c) ^ m)) =
      (Real.Gamma κ)⁻¹ * (profileIntegrand c cmin v m (c + w - Real.log n) * profilePsi κ 0 w) := by
    intro w
    have hl : Real.log (Real.exp c * Real.exp w / n) = c + w - Real.log n := by
      rw [Real.log_div (by positivity) hn.ne', Real.log_mul (Real.exp_pos c).ne'
          (Real.exp_pos w).ne',
        Real.log_exp, Real.log_exp]
    rw [hl, abs_of_pos (Real.exp_pos w), smul_eq_mul]
    simp only [gammaDensity, profileIntegrand, profilePsi, profilePoly, eval_one, one_mul]
    rw [Real.rpow_def_of_pos (Real.exp_pos w), Real.log_exp]
    have : Real.exp (w * κ - Real.exp w) =
        Real.exp w * Real.exp (w * (κ - 1)) * Real.exp (-Real.exp w) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    field_simp
    rw [this]; ring
  simp_rw [e1]
  rw [← hshift]
  congr 1; funext u
  congr 3; ring

/-- `𝒟_n^j W_{v,m}(c, ·)(x) = Γ(κ)⁻¹ ∫ G(u) Ψ_j(u + log x - c) du` for `x > 0`. -/
private lemma logarithmicDerivative_iterate_monomialProfile {κ c cmin v : ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hcmin : 0 < cmin)
    (hv : 0 < v) (m j : ℕ) :
    EqOn (logarithmicDerivative^[j] (fun n => ((monomialProfile κ c cmin v m n : ℝ) : ℂ)))
      (fun x => (((Real.Gamma κ)⁻¹ * ∫ u, profileIntegrand c cmin v m u * profilePsi κ j
          (u + (Real.log x - c)) : ℝ) : ℂ))
      (Ioi 0) := by
  have hGb := profileIntegrand_bound (cmin := cmin) (v := v) hc m
  have hG0 := fun u (hu : u < 0) => profileIntegrand_of_neg (c := c) hcmin hv m hu
  induction j with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id]
    rw [monomialProfile_eq_integral_profilePsi hκ hc hcmin hv m hx]
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hev : (logarithmicDerivative^[j]
        (fun n => ((monomialProfile κ c cmin v m n : ℝ) : ℂ))) =ᶠ[𝓝 x]
        (fun x => (((Real.Gamma κ)⁻¹ * ∫ u, profileIntegrand c cmin v m u * profilePsi κ j
            (u + (Real.log x - c)) : ℝ) : ℂ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) ih
    change ((x : ℝ) : ℂ) * deriv (logarithmicDerivative^[j]
      (fun n => ((monomialProfile κ c cmin v m n : ℝ) : ℂ))) x = _
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_integral_mul_profilePsi hκ j (profileIntegrand_measurable c cmin v m) hG0
        hGb (Real.log x - c)).2
    have hlog : HasDerivAt (fun x => Real.log x - c) (1 / x) x := by
      simpa [one_div] using (Real.hasDerivAt_log hx.ne').sub_const c
    have hcomp := (hd.comp x hlog).const_mul (Real.Gamma κ)⁻¹
    have hc' := hcomp.ofReal_comp
    simp only [Function.comp_def] at hc'
    rw [hc'.deriv]
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    push_cast
    field_simp

/-- `J_r(ζ) = ∫ ρ(2u/(v c_-) - 1) u^m Ψ_r(u + ζ) du`. -/
noncomputable def profileIntegral (κ cmin v : ℝ) (m r : ℕ) (ζ : ℝ) : ℝ :=
  ∫ u, profileIntegrand 1 cmin v m u * profilePsi κ r (u + ζ)

private lemma profileIntegral_hasDerivAt {κ cmin v : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin) (hv : 0 < v)
    (m r : ℕ) (ζ : ℝ) : HasDerivAt (profileIntegral κ cmin v m r)
        (profileIntegral κ cmin v m (r + 1) ζ) ζ :=
  (hasDerivAt_integral_mul_profilePsi hκ r (profileIntegrand_measurable 1 cmin v m)
      (fun _ hu => profileIntegrand_of_neg hcmin hv m hu)
    (profileIntegrand_bound one_pos m) ζ).2

private lemma profileIntegral_iteratedDeriv {κ cmin v : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin)
    (hv : 0 < v)
    (m r i : ℕ) : iteratedDeriv i (profileIntegral κ cmin v m r) = profileIntegral κ cmin v m
        (r + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext ζ
    rw [(profileIntegral_hasDerivAt hκ hcmin hv m (r + i) ζ).deriv, add_assoc]

private lemma profileIntegral_contDiff {κ cmin v : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin) (hv : 0 < v)
    (m r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (profileIntegral κ cmin v m r) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro i _
  rw [profileIntegral_iteratedDeriv hκ hcmin hv]
  exact fun ζ => (profileIntegral_hasDerivAt hκ hcmin hv m (r + i) ζ).differentiableAt

private lemma profileIntegrand_eq_mul {c cmin v : ℝ} (hc : 0 < c) (m : ℕ) (u : ℝ) :
    profileIntegrand c cmin v m u = (c ^ m)⁻¹ * profileIntegrand 1 cmin v m u := by
  simp only [profileIntegrand, div_one, div_pow]; field_simp

/-- The key uniform bound: `∫ |G_c(u)| |Ψ_r(u + λ - c)| du ≤ M_r` for `c ≥ 8m`, `λ ≥ -log 2`. -/
private lemma integral_profileIntegrand_mul_profilePsi_le {κ : ℝ} (hκ : 1 ≤ κ) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (cmin v c lam : ℝ) (m : ℕ), 0 < cmin → 0 < v → 0 < c →
      8 * (m : ℝ) ≤ c → -Real.log 2 ≤ lam →
      Integrable (fun u => profileIntegrand c cmin v m u * profilePsi κ r (u + (lam - c))) ∧
      |∫ u, profileIntegrand c cmin v m u * profilePsi κ r (u + (lam - c))| ≤ M := by
  obtain ⟨K, hK0, hK⟩ := abs_profilePsi_le_exp_neg_abs hκ r
  have hI := integrable_exp_neg_mul_abs (show (0:ℝ) < 7 / 8 by norm_num)
  refine ⟨3 * K * ∫ w : ℝ, Real.exp (-(7 / 8 * |w|)), by
    have := integral_nonneg (μ := volume) (fun w : ℝ => (Real.exp_pos (-(7 / 8 * |w|))).le)
    positivity, ?_⟩
  intro cmin v c lam m hcmin hv hc hmc hlam
  have hpt : ∀ u : ℝ, |profileIntegrand c cmin v m u * profilePsi κ r (u + (lam - c))| ≤
      3 * K * Real.exp (-(7 / 8 * |u + (lam - c)|)) := by
    intro u
    rcases lt_or_ge u 0 with hu | hu
    · rw [profileIntegrand_of_neg hcmin hv m hu, zero_mul, abs_zero]; positivity
    set w := u + (lam - c) with hw
    have hG : |profileIntegrand c cmin v m u| ≤ 1 + 2 * Real.exp (w / 8) := by
      unfold profileIntegrand
      rw [abs_mul, abs_of_nonneg (detectorCutoff_mem_Icc _).1, abs_of_nonneg (by positivity)]
      have h1 := (detectorCutoff_mem_Icc (2 * u / (v * cmin) - 1)).2
      have hpow : (u / c) ^ m ≤ 1 + 2 * Real.exp (w / 8) := by
        rcases le_or_gt u c with huc | huc
        · have : (u / c) ^ m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hc).mpr huc)
          have : 0 ≤ 2 * Real.exp (w / 8) := by positivity
          linarith
        · have h2 : (u / c) ^ m ≤ Real.exp (m * (u / c - 1)) := by
            have : u / c ≤ Real.exp (u / c - 1) := by
              have := Real.add_one_le_exp (u / c - 1); linarith
            calc (u / c) ^ m ≤ Real.exp (u / c - 1) ^ m := pow_le_pow_left₀ (by positivity) this m
              _ = Real.exp (m * (u / c - 1)) := by rw [← Real.exp_nat_mul]
          have h3 : (m : ℝ) * (u / c - 1) ≤ (u - c) / 8 := by
            have : u / c - 1 = (u - c) / c := by field_simp
            rw [this]
            have hpos : 0 < u - c := by linarith
            rw [mul_div_assoc', div_le_div_iff₀ hc (by norm_num)]
            nlinarith
          have h4 : (u - c) / 8 ≤ w / 8 + Real.log 2 / 8 := by rw [hw]; linarith
          have h5 : Real.exp (w / 8 + Real.log 2 / 8) ≤ 2 * Real.exp (w / 8) := by
            rw [Real.exp_add]
            have : Real.exp (Real.log 2 / 8) ≤ 2 := by
              calc Real.exp (Real.log 2 / 8) ≤ Real.exp (Real.log 2) :=
                    Real.exp_le_exp.mpr (by
                      have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith)
                _ = 2 := Real.exp_log (by norm_num)
            nlinarith [Real.exp_pos (w / 8)]
          calc (u / c) ^ m ≤ Real.exp (m * (u / c - 1)) := h2
            _ ≤ Real.exp (w / 8 + Real.log 2 / 8) := Real.exp_le_exp.mpr (h3.trans h4)
            _ ≤ 2 * Real.exp (w / 8) := h5
            _ ≤ 1 + 2 * Real.exp (w / 8) := by linarith
      calc detectorCutoff (2 * u / (v * cmin) - 1) * (u / c) ^ m ≤ 1 * (u / c) ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := by rw [one_mul]; exact hpow
    have hE : (1 + 2 * Real.exp (w / 8)) * Real.exp (-|w|) ≤ 3 * Real.exp (-(7 / 8 * |w|)) := by
      have h1 : Real.exp (w / 8) ≤ Real.exp (|w| / 8) := Real.exp_le_exp.mpr (by
        have := le_abs_self w; linarith)
      have h2 : 1 ≤ Real.exp (|w| / 8) := Real.one_le_exp (by positivity)
      have h3 : Real.exp (|w| / 8) * Real.exp (-|w|) = Real.exp (-(7 / 8 * |w|)) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : 0 < Real.exp (-|w|) := Real.exp_pos _
      nlinarith
    rw [abs_mul]
    calc |profileIntegrand c cmin v m u| * |profilePsi κ r w| ≤ (1 + 2 * Real.exp (w / 8)) *
        (K * Real.exp (-|w|)) :=
          mul_le_mul hG (hK w) (abs_nonneg _) (by positivity)
      _ = K * ((1 + 2 * Real.exp (w / 8)) * Real.exp (-|w|)) := by ring
      _ ≤ K * (3 * Real.exp (-(7 / 8 * |w|))) := mul_le_mul_of_nonneg_left hE hK0
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun u => profileIntegrand c cmin v m u * profilePsi κ r
      (u + (lam - c))) :=
    ((profileIntegrand_measurable c cmin v m).mul ((profilePsi_continuous κ r).comp
      (continuous_id.add continuous_const)).measurable).aestronglyMeasurable
  have hdomI : Integrable (fun u : ℝ => 3 * K * Real.exp (-(7 / 8 * |u + (lam - c)|))) :=
    (hI.comp_add_right (lam - c)).const_mul (3 * K)
  have hint : Integrable (fun u => profileIntegrand c cmin v m u * profilePsi κ r
      (u + (lam - c))) :=
    hdomI.mono' hmeas (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hpt u)
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdomI (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact hpt u)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun w : ℝ => Real.exp (-(7 / 8 * |w|))) (lam - c)

private lemma profileIntegral_eq_integral {κ c cmin v : ℝ} (hc : 0 < c) (m r : ℕ) (ζ : ℝ) :
    (c ^ m)⁻¹ * profileIntegral κ cmin v m r ζ = ∫ u, profileIntegrand c cmin v m u * profilePsi κ r
        (u + ζ) := by
  rw [profileIntegral, ← integral_const_mul]
  congr 1; funext u
  rw [profileIntegrand_eq_mul hc]; ring

/-- Derivatives of `F(c) = c^{-m} J_j(λ - c)` are bounded by `2^i M`. -/
private lemma iteratedDeriv_profileSlice_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (cmin v c lam : ℝ) (m j i : ℕ), 0 < cmin → 0 < v → 0 < c →
      8 * (m : ℝ) ≤ c → (m : ℝ) + i ≤ c → -Real.log 2 ≤ lam → j ≤ 12 → i ≤ 32 →
      ‖iteratedDeriv i (fun c => c ^ (-(m : ℤ)) * profileIntegral κ cmin v m j (lam - c)) c‖ ≤ 2 ^
          i * M := by
  choose M hM0 hM using fun r => integral_profileIntegrand_mul_profilePsi_le hκ r
  refine ⟨∑ r ∈ Finset.range 45, M r, Finset.sum_nonneg fun r _ => hM0 r, ?_⟩
  intro cmin v c lam m j i hcmin hv hc hmc hmic hlam hj hi
  have hκ0 : 0 < κ := by linarith
  set A : ℝ → ℝ := fun c => c ^ (-(m : ℤ))
  set B : ℝ → ℝ := fun c => profileIntegral κ cmin v m j (lam - c)
  have hAc : ContDiffOn ℝ (⊤ : ℕ∞) A (Ioi 0) :=
    fun y hy => by
      have hA' : A = fun c => (c ^ m)⁻¹ := by funext c; simp [A, zpow_neg, zpow_natCast]
      rw [hA']
      exact ((contDiffAt_id.pow m).inv (pow_ne_zero _ (ne_of_gt hy))).contDiffWithinAt
  have hBc : ContDiffOn ℝ (⊤ : ℕ∞) B (Ioi 0) :=
    ((profileIntegral_contDiff hκ0 hcmin hv m j).comp (contDiff_const.sub contDiff_id)).contDiffOn
  have hL := norm_iteratedFDerivWithin_mul_le hAc hBc isOpen_Ioi.uniqueDiffOn
    (show c ∈ Ioi (0:ℝ) from hc) (n := i) (WithTop.coe_le_coe.mpr le_top)
  have hc' : c ∈ Ioi (0:ℝ) := hc
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hc',
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
  refine hL.trans ?_
  have hterm : ∀ a ∈ Finset.range (i + 1),
      ‖iteratedDeriv a A c‖ * ‖iteratedDeriv (i - a) B c‖ ≤ ∑ r ∈ Finset.range 45, M r := by
    intro a ha
    have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hA : ‖iteratedDeriv a A c‖ = (∏ k ∈ Finset.range a, ((m : ℝ) + k)) * (c ^ m)⁻¹ *
        (c ^ a)⁻¹ := by
      rw [iteratedDeriv_eq_iterate, iter_deriv_zpow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Finset.abs_prod]
      have h1 : ∏ k ∈ Finset.range a, |((-(m : ℤ) : ℤ) : ℝ) - k| = ∏ k ∈ Finset.range a,
          ((m : ℝ) + k) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        push_cast
        rw [show -(m : ℝ) - k = -((m : ℝ) + k) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [h1, abs_of_pos (zpow_pos hc _), show (-(m : ℤ) - a : ℤ) =
          -((m + a : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_add, mul_inv]
      ring
    have hB : ‖iteratedDeriv (i - a) B c‖ = |profileIntegral κ cmin v m (j + (i - a))
        (lam - c)| := by
      have := congrFun (iteratedDeriv_comp_const_sub (i - a) (profileIntegral κ cmin v m j) lam) c
      simp only [B]
      rw [this, profileIntegral_iteratedDeriv hκ0 hcmin hv, norm_smul, norm_pow, norm_neg, norm_one,
          one_pow,
        one_mul, Real.norm_eq_abs]
    rw [hA, hB]
    have hprod : (∏ k ∈ Finset.range a, ((m : ℝ) + k)) ≤ c ^ a := by
      calc (∏ k ∈ Finset.range a, ((m : ℝ) + k)) ≤ ∏ _k ∈ Finset.range a, c :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k hk => by
              have : (k : ℝ) ≤ i := by
                have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k ≤ i)
              linarith)
        _ = c ^ a := by rw [Finset.prod_const, Finset.card_range]
    have hr : j + (i - a) < 45 := by omega
    have hJ := (hM (j + (i - a)) cmin v c lam m hcmin hv hc hmc hlam).2
    rw [← profileIntegral_eq_integral hc] at hJ
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hc m))] at hJ
    have hMr : M (j + (i - a)) ≤ ∑ r ∈ Finset.range 45, M r :=
      Finset.single_le_sum (fun r _ => hM0 r) (Finset.mem_range.mpr hr)
    have hca : 0 < c ^ a := pow_pos hc a
    calc (∏ k ∈ Finset.range a, ((m : ℝ) + k)) * (c ^ m)⁻¹ * (c ^ a)⁻¹ *
          |profileIntegral κ cmin v m (j + (i - a)) (lam - c)|
        = ((∏ k ∈ Finset.range a, ((m : ℝ) + k)) / c ^ a) *
          ((c ^ m)⁻¹ * |profileIntegral κ cmin v m (j + (i - a)) (lam - c)|) := by ring
      _ ≤ 1 * M (j + (i - a)) := by
          apply mul_le_mul ((div_le_one hca).mpr hprod) hJ (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hMr
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ‖iteratedDeriv a A c‖ *
      ‖iteratedDeriv (i - a) B c‖
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ∑ r ∈ Finset.range 45, M r := by
        apply Finset.sum_le_sum
        intro a ha
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
    _ = 2 ^ i * ∑ r ∈ Finset.range 45, M r := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i

/-- `c ↦ c^{-m} J_j(λ - c)`. -/
noncomputable def profileSlice (κ cmin v : ℝ) (m j : ℕ) (lam c : ℝ) : ℝ :=
  c ^ (-(m : ℤ)) * profileIntegral κ cmin v m j (lam - c)

lemma profileSlice_contDiffOn {κ cmin v : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin) (hv : 0 < v)
    (m j : ℕ) (lam : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (profileSlice κ cmin v m j lam) (Ioi 0) := by
  intro y hy
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) (fun c : ℝ => c ^ (-(m : ℤ))) y := by
    have hA' : (fun c : ℝ => c ^ (-(m : ℤ))) = fun c => (c ^ m)⁻¹ := by
      funext c; simp [zpow_neg, zpow_natCast]
    rw [hA']
    exact (contDiffAt_id.pow m).inv (pow_ne_zero _ (ne_of_gt hy))
  exact (hA.mul ((profileIntegral_contDiff hκ hcmin hv m j).comp
    (contDiff_const.sub contDiff_id)).contDiffAt).contDiffWithinAt

/-- Derivatives of `log(β s)` for `s ≥ τ > 0`. -/
private lemma iteratedDerivWithin_log_mul_le {β τ t : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (ht : τ ≤ t)
    {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 32) :
    ‖iteratedDeriv i (fun s => Real.log (β * s)) t‖ ≤ (32 / τ) ^ i := by
  have htpos : 0 < t := lt_of_lt_of_le hτ ht
  have hev : (fun s => Real.log (β * s)) =ᶠ[𝓝 t] fun s => Real.log β + Real.log s := by
    filter_upwards [isOpen_Ioi.mem_nhds htpos] with s hs
    exact Real.log_mul hβ.ne' (ne_of_gt hs)
  rw [hev.iteratedDeriv_eq]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [iteratedDeriv_succ', show deriv (fun s => Real.log β + Real.log s) = fun s => s ^ (-1 : ℤ) by
    funext s; rw [deriv_const_add, Real.deriv_log, zpow_neg_one]]
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Finset.abs_prod, abs_of_pos (zpow_pos htpos _)]
  have h1 : ∏ l ∈ Finset.range k, |((-1 : ℤ) : ℝ) - l| = ∏ l ∈ Finset.range k, ((l : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    push_cast
    rw [show (-1 : ℝ) - l = -((l : ℝ) + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, show ((-1 : ℤ) - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have h2 : ∏ l ∈ Finset.range k, ((l : ℝ) + 1) ≤ 32 ^ (k + 1) := by
    calc ∏ l ∈ Finset.range k, ((l : ℝ) + 1) ≤ ∏ _l ∈ Finset.range k, (32 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun l hl => by
            have : (l : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hl
            have : (k : ℝ) + 1 ≤ 32 := by exact_mod_cast hi
            linarith)
      _ = 32 ^ k := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ 32 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (t ^ (k + 1))⁻¹ ≤ (τ ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hτ _) (pow_le_pow_left₀ hτ.le ht _)
  calc (∏ l ∈ Finset.range k, ((l : ℝ) + 1)) * (t ^ (k + 1))⁻¹ ≤ 32 ^ (k + 1) * (τ ^ (k + 1))⁻¹ :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = (32 / τ) ^ (k + 1) := by rw [div_pow]; ring

/-- Faà di Bruno: derivatives of `s ↦ F(log(β s))`. -/
lemma iteratedDerivWithin_profileSlice_comp_log_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (cmin v β τ s₀ t lam : ℝ) (m j i : ℕ), 0 < cmin → 0 < v → 0 < β →
      0 < τ → 0 < s₀ → 1 ≤ β * s₀ → s₀ < t → τ ≤ t →
      8 * (m : ℝ) ≤ Real.log (β * t) → (m : ℝ) + 32 ≤ Real.log (β * t) →
      -Real.log 2 ≤ lam → j ≤ 12 → i ≤ 32 →
      ‖iteratedDerivWithin i (fun s => profileSlice κ cmin v m j lam (Real.log (β * s)))
          (Ioi s₀) t‖ ≤
        (i.factorial : ℝ) * (2 ^ 32 * M) * (32 / τ + 1) ^ i := by
  obtain ⟨M, hM0, hM⟩ := iteratedDeriv_profileSlice_le hκ
  refine ⟨M, hM0, ?_⟩
  intro cmin v β τ s₀ t lam m j i hcmin hv hβ hτ hs₀ hβs₀ hst hτt hc8 hc32 hlam hj hi
  have hκ0 : 0 < κ := by linarith
  have htS : t ∈ Ioi s₀ := hst
  have hmaps : MapsTo (fun s => Real.log (β * s)) (Ioi s₀) (Ioi 0) := by
    intro s hs
    have : 1 < β * s := lt_of_le_of_lt hβs₀ (mul_lt_mul_of_pos_left hs hβ)
    exact Real.log_pos this
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Real.log (β * s)) (Ioi s₀) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hs₀ hs
    exact ((Real.contDiffAt_log.mpr (mul_pos hβ hs0).ne').comp s
      (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt
  have hct : 0 < Real.log (β * t) := hmaps htS
  have key := norm_iteratedFDerivWithin_comp_le (profileSlice_contDiffOn hκ0 hcmin hv m j lam) hφ
    (n := i) (WithTop.coe_le_coe.mpr le_top) isOpen_Ioi.uniqueDiffOn isOpen_Ioi.uniqueDiffOn
    hmaps htS (C := 2 ^ 32 * M) (D := 32 / τ + 1) ?_ ?_
  · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at key
    exact key
  · intro i' hi'
    have hct' : Real.log (β * t) ∈ Ioi (0:ℝ) := hct
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi hct', norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have := hM cmin v (Real.log (β * t)) lam m j i' hcmin hv hct hc8
      (by have : (i' : ℝ) ≤ 32 := by exact_mod_cast hi'.trans hi
          linarith) hlam hj (hi'.trans hi)
    refine (le_of_eq_of_le ?_ this).trans ?_
    · rfl
    · have : (2:ℝ) ^ i' ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (hi'.trans hi)
      exact mul_le_mul_of_nonneg_right this hM0
  · intro i' hi1 hi'
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi htS, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (iteratedDerivWithin_log_mul_le hβ hτ hτt hi1 (hi'.trans hi)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) i'

/-- A product `h · g` with `h` smooth and vanishing on `(-∞, δ)`, `δ > 0`, and `g` smooth on
`(0, ∞)`, is smooth on `ℝ`. -/
lemma contDiff_mul_of_eq_zero_of_lt {h g : ℝ → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ y, y < δ → h y = 0) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi 0)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => h y * g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge 0 y with hy | hy
  · exact hh.contDiffAt.mul (hg.contDiffAt (isOpen_Ioi.mem_nhds hy))
  · have hev : (fun y => h y * g y) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds (show y ∈ Iio δ from lt_of_le_of_lt hy hδ)] with z hz'
      rw [hz z hz', zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma monomialProfile_contDiffOn_Ioi {κ c cmin v : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hcmin : 0 < cmin)
    (hv : 0 < v) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun n => ((monomialProfile κ c cmin v m n : ℝ) : ℂ)) (Ioi 0) := by
  have h2 := monomialProfile_contDiffOn hκ hcmin hv m
  have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun n : ℝ => monomialProfile κ c cmin v m n) (Ioi 0) := by
    have := h2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (s := Ioi 0) (fun n hn => ⟨hc, hn⟩)
    exact this
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h3

/-- `m₂(y) = χ_low(y) ψ_num(y/Y)`. -/
noncomputable def lowerNumeratorCutoff (Y y : ℝ) : ℂ :=
  (lowerCoefficientCutoff y : ℂ) * (numeratorCutoff (y / Y) : ℂ)

lemma lowerNumeratorCutoff_contDiff (Y : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (lowerNumeratorCutoff Y) := by
  unfold lowerNumeratorCutoff
  exact (Complex.ofRealCLM.contDiff.comp lowerCoefficientCutoff_contDiff).mul
    (Complex.ofRealCLM.contDiff.comp (numeratorCutoff_contDiff.comp (contDiff_id.div_const Y)))

lemma lowerNumeratorCutoff_of_lt (Y : ℝ) {y : ℝ} (hy : y < 1 / 2) : lowerNumeratorCutoff Y y =
    0 := by
  unfold lowerNumeratorCutoff lowerCoefficientCutoff
  rw [detectorCutoff_eq_zero (by linarith)]; simp

/-- `χ₂(y) = ρ(12 y - 3)`: zero for `y ≤ 1/4`, one for `y ≥ 1/3`. -/
private noncomputable def quarterCutoff (y : ℝ) : ℝ := detectorCutoff (12 * y - 3)

private lemma quarterCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun y => (quarterCutoff y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (detectorCutoff_contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The `n`-logarithmic derivatives of `m₂ · W(s, ·)` at `x ≥ 1/2`. -/
lemma logarithmicDerivative_iterate_lowerNumeratorCutoff_mul {κ c cmin v : ℝ} (hκ : 0 < κ)
    (hc : 0 < c) (hcmin : 0 < cmin)
    (hv : 0 < v) (m k : ℕ) (Y : ℝ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    (logarithmicDerivative^[k] (fun y => lowerNumeratorCutoff Y y *
        ((monomialProfile κ c cmin v m y : ℝ) : ℂ))) x =
      ∑ b ∈ Finset.range (k + 1), (k.choose b : ℂ) *
          (logarithmicDerivative^[b] (lowerNumeratorCutoff Y)) x *
        (((Real.Gamma κ)⁻¹ * profileSlice κ cmin v m (k - b) (Real.log x) c : ℝ) : ℂ) := by
  set W : ℝ → ℂ := fun n => ((monomialProfile κ c cmin v m n : ℝ) : ℂ)
  set Wt : ℝ → ℂ := fun y => (quarterCutoff y : ℂ) * W y
  have hWt : ContDiff ℝ (⊤ : ℕ∞) Wt :=
    contDiff_mul_of_eq_zero_of_lt quarterCutoff_contDiff (δ := 1 / 4) (by norm_num)
      (fun y hy => by simp only [quarterCutoff]; rw [detectorCutoff_eq_zero (by linarith)]; simp)
      (monomialProfile_contDiffOn_Ioi hκ hc hcmin hv m)
  have heq : (fun y => lowerNumeratorCutoff Y y * W y) = fun y => lowerNumeratorCutoff Y y *
      Wt y := by
    funext y
    rcases lt_or_ge y (1 / 3) with hy | hy
    · rw [lowerNumeratorCutoff_of_lt Y (by linarith), zero_mul, zero_mul]
    · simp only [Wt, quarterCutoff]
      rw [detectorCutoff_eq_one (by linarith)]; simp
  rw [heq, LogJet.logarithmicDerivative_iterate_mul (lowerNumeratorCutoff_contDiff Y) hWt]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hx0 : 0 < x := by linarith
  have h1 := LogJet.logarithmicDerivative_iterate_eqOn (f := Wt) (g := W) (U := Ioi (1 / 3))
    (fun y hy => by
      simp only [Wt, quarterCutoff]
      rw [detectorCutoff_eq_one (by simp only [mem_Ioi] at hy; linarith)]; simp)
    isOpen_Ioi (k - b) (show x ∈ Ioi (1 / 3 : ℝ) by simp only [mem_Ioi]; linarith)
  rw [h1, logarithmicDerivative_iterate_monomialProfile hκ hc hcmin hv m (k - b)
      (show x ∈ Ioi (0:ℝ) from hx0)]
  simp only
  rw [← profileIntegral_eq_integral hc, profileSlice, zpow_neg, zpow_natCast]

end AnalyticRankExpDecay
