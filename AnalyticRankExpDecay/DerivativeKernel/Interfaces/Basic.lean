module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.PositiveHalfMellin
import AnalyticRankExpDecay.Detector.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.NumberTheory.Divisors.Bounds
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma

/-!
# Passing the detector to the arithmetic interfaces: heat terms and substitutions

The polynomial profile is a finite sum of monomial profiles with coefficients `b_a(j, ·)`, each
an integral of the detector cutoff against the gamma measure. This file proves the integrability
statements and the change of variables `x = n w / C_Δ` that identify these integrals with
integrals against the heat sum `B_Δ(v)` of a twist, and the geometric bound on the summands of the
heat sum used to exchange sum and integral.

Conventions of the statements below and in the files `Interfaces/ModelStates` and
`Interfaces/PolynomialProfile`.

* `f` is a fixed holomorphic newform, `0 < a_e < a₀ < a₁ < a_f` are the fixed averaging
  parameters (`I^ext = [a_e, a_f]`).  "`D` above the fixed analytic threshold" is
  `∃ D₀, ∀ D ≥ D₀` with `D₀` depending on `f` and the averaging parameters only.
* `0 < ρ ≤ ϱ` is the fixed order proportion; it is a hypothesis wherever the degree bound
  `(1 + 2ρ) j < L / 16` is used.
* Implied constants and exponents (`≪_{f,ρ}`, `C_f`) are chosen before `D, j, v, u, w, Δ`.
* A twist `Δ` of the family is an integer with `|Δ| / D ∈ I^ext`.

## Main results

* `polynomialProfile_eq_sum_of_pos`: the monomial expansion of the polynomial profile.
* `profile_integrand_integrable`, `monomial_heat_integrableOn`: integrability of the profile
  and heat-sum integrands.
* `norm_heatTerm_le`: geometric domination of the heat-sum summands on `v ≥ 1`.
* `setIntegral_log_gammaDensity_subst`: the substitution `x = n w / C_Δ`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

open Metric Filter

open scoped Topology Interval Real

/-- The monomial coefficients `b_a(j, ·)` are smooth (as real-variable maps `ℂ → ℂ`). -/
lemma contDiff_detectorMonomialCoeff_real (ρ : ℝ) (j a : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (detectorMonomialCoeff ρ j a) := by
  unfold detectorMonomialCoeff
  apply ContDiff.sum
  intro h _
  exact contDiff_const.mul
    (((differentiable_detectorTaylorCoeff j h).contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ)

/-- The monomial-profile integrand is integrable against the gamma measure. -/
lemma profile_integrand_integrable {κ c cmin v n : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hn : 0 < n) (m : ℕ) :
    Integrable (fun x : ℝ => detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
      (Real.log (Real.exp c * x / n) / c) ^ m) (gammaMeasure κ) := by
  set K : ℝ := (1 + |c - Real.log n|) ^ m / c ^ m with hK
  refine Integrable.mono ((gammaMeasure_integrable_log_poly hκ m).const_mul K) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold detectorCutoff
    exact (Real.smoothTransition.continuous.measurable.comp (by fun_prop)).mul (by fun_prop)
  · filter_upwards [gammaMeasure_ae_pos κ] with x hx
    have hlog : Real.log (Real.exp c * x / n) = (c - Real.log n) + Real.log x := by
      rw [Real.log_div (mul_ne_zero (Real.exp_pos c).ne' hx.ne') hn.ne',
        Real.log_mul (Real.exp_pos c).ne' hx.ne', Real.log_exp]
      ring
    have hcut : |detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1)| ≤ 1 := by
      unfold detectorCutoff
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hK0 : 0 ≤ K := by positivity
    have hpow : |(c - Real.log n) + Real.log x| ^ m ≤
        (1 + |c - Real.log n|) ^ m * (1 + |Real.log x|) ^ m := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have := abs_add_le (c - Real.log n) (Real.log x)
      nlinarith [abs_nonneg (c - Real.log n), abs_nonneg (Real.log x)]
    rw [hlog] at hcut
    calc ‖detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
          (Real.log (Real.exp c * x / n) / c) ^ m‖
        = |detectorCutoff (2 * ((c - Real.log n) + Real.log x) / (v * cmin) - 1)| *
          (|(c - Real.log n) + Real.log x| ^ m / c ^ m) := by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, hlog, abs_div, abs_of_pos hc, div_pow]
      _ ≤ 1 * ((1 + |c - Real.log n|) ^ m * (1 + |Real.log x|) ^ m / c ^ m) := by
          apply mul_le_mul hcut _ (by positivity) (by norm_num)
          exact div_le_div_of_nonneg_right hpow (by positivity)
      _ = K * (1 + |Real.log x|) ^ m := by rw [hK]; ring
      _ ≤ ‖K * (1 + |Real.log x|) ^ m‖ := Real.le_norm_self _

/-- On the positive quadrant the polynomial profile is the coefficient-weighted sum of
monomial profiles. -/
lemma polynomialProfile_eq_sum_of_pos (ρ D κ c cmin v n : ℝ) (j : ℕ) (hκ : 0 < κ)
    (hc : 0 < c) (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n) :
    polynomialProfile ρ D κ c cmin v n j =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
          ((monomialProfile κ c cmin v (j + 2 * a) n : ℝ) : ℂ) := by
  unfold polynomialProfile monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcmin, hv, hn⟩]
  simp only [ite_eq_left (show 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < v ∧ 0 <
      n from ⟨hκ, hc, hcmin, hv, hn⟩)]
  have hpt : ∀ x : ℝ,
      ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) : ℝ) : ℂ) *
        detectorPolynomial ρ D j (c : ℂ) ((Real.log (Real.exp c * x / n) / c : ℝ) : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
          ((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
            (Real.log (Real.exp c * x / n) / c) ^ (j + 2 * a) : ℝ) : ℂ) := by
    intro x
    rw [detectorPolynomial_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  · intro a _
    exact ((profile_integrand_integrable hκ hc hn (j + 2 * a)).restrict.ofReal).const_mul _

lemma log_pow_le_mul (m : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    Real.log v ^ m ≤ (m : ℝ) ^ m * v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hv
  have hv0 : 0 ≤ v := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log v := Real.log_nonneg hv
  have h1 : Real.log v ≤ v ^ ((m : ℝ)⁻¹) / (m : ℝ)⁻¹ :=
    Real.log_le_rpow_div hv0 (by positivity)
  rw [div_inv_eq_mul] at h1
  calc Real.log v ^ m ≤ (v ^ ((m : ℝ)⁻¹) * m) ^ m := pow_le_pow_left₀ hlog0 h1 m
    _ = (m : ℝ) ^ m * (v ^ ((m : ℝ)⁻¹)) ^ m := by ring
    _ = (m : ℝ) ^ m * v := by rw [Real.rpow_inv_natCast_pow hv0 (by omega)]

/-- Integrability of the monomial heat-sum integrand `(log v / c_Δ)^m B_Δ(v) / v` on `(1, ∞)`,
deduced from the positive-half Mellin identity at `z = 1` (`Detector.PositiveHalfMellin`). -/
lemma monomial_heat_integrableOn (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s a : ℤ} (hs : s = 1 ∨ s = -1) (ha : IsCoprime a (classModulus f : ℤ))
    (hsa : s * a ≡ 1 [ZMOD 4]) {Δ : ℤ} (hΔ : Δ ∈ localClass f s a) (m : ℕ)
    (hm : primitiveRootNumber f Δ = 1 ∨ (primitiveRootNumber f Δ = -1 ∧ 1 ≤ m)) :
    IntegrableOn (fun v : ℝ =>
        (((Real.log v / nativeTwistLog f Δ : ℝ) : ℂ) ^ m * heatSum f Δ v) / (v : ℂ))
      (Ioi (1 : ℝ)) := by
  obtain ⟨hint, -⟩ := completion_eq_integral_heatSum hRP f hs ha hsa hΔ 1
  simp only [Complex.cpow_one, Complex.cpow_neg_one] at hint
  set ε := primitiveRootNumber f Δ with hε
  set c := nativeTwistLog f Δ with hc
  set h : ℝ → ℂ := fun v => ((Real.log v / c : ℝ) : ℂ) ^ m / ((v : ℂ) + ε * (v : ℂ)⁻¹) with hh
  have hmeas : Measurable h := by
    rw [hh]
    fun_prop
  set K : ℝ := |1 / c| ^ m * (1 + 2 * (m : ℝ) ^ m) with hK
  have hbound : ∀ v ∈ Ioi (1 : ℝ), ‖h v‖ ≤ K := by
    intro v hv
    have hv1 : 1 < v := hv
    have hv0 : 0 < v := by linarith
    have hlog0 : 0 ≤ Real.log v := Real.log_nonneg hv1.le
    have hpow := log_pow_le_mul m hv1.le
    have hmm : 0 ≤ (m : ℝ) ^ m := by positivity
    have hcm : 0 ≤ |1 / c| ^ m := by positivity
    have hnum : |Real.log v / c| ^ m = |1 / c| ^ m * Real.log v ^ m := by
      rw [div_eq_mul_one_div, abs_mul, mul_pow, abs_of_nonneg hlog0, mul_comm]
    rcases hm with h1 | ⟨h1, hm1⟩
    · have hden : (v : ℂ) + ε * (v : ℂ)⁻¹ = ((v + 1 / v : ℝ) : ℂ) := by
        rw [h1]; push_cast; ring
      have hpos : 0 < v + 1 / v := by positivity
      have heq : ‖h v‖ = |Real.log v / c| ^ m / (v + 1 / v) := by
        simp only [hh]
        rw [hden, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hpos]
      rw [heq, hnum, div_le_iff₀ hpos]
      calc |1 / c| ^ m * Real.log v ^ m ≤ |1 / c| ^ m * ((m : ℝ) ^ m * v) :=
            mul_le_mul_of_nonneg_left hpow hcm
        _ ≤ K * (v + 1 / v) := by
            rw [hK]
            have : (m : ℝ) ^ m * v ≤ (1 + 2 * (m : ℝ) ^ m) * (v + 1 / v) := by
              have : 0 < 1 / v := by positivity
              nlinarith
            calc |1 / c| ^ m * ((m : ℝ) ^ m * v) ≤ |1 / c| ^ m *
                ((1 + 2 * (m : ℝ) ^ m) * (v + 1 / v)) :=
                  mul_le_mul_of_nonneg_left this hcm
              _ = _ := by ring
    · have hden : (v : ℂ) + ε * (v : ℂ)⁻¹ = ((v - 1 / v : ℝ) : ℂ) := by
        rw [h1]; push_cast; ring
      have hpos : 0 < v - 1 / v := by
        have : 1 / v < 1 := by rw [div_lt_one hv0]; exact hv1
        linarith
      have heq : ‖h v‖ = |Real.log v / c| ^ m / (v - 1 / v) := by
        simp only [hh]
        rw [hden, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hpos]
      rw [heq, hnum, div_le_iff₀ hpos]
      have key : Real.log v ^ m ≤ (1 + 2 * (m : ℝ) ^ m) * (v - 1 / v) := by
        rcases le_or_gt v 2 with hv2 | hv2
        · have hl1 : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv0
          have hl2 : Real.log v ≤ 1 := by linarith
          have h3 : Real.log v ^ m ≤ Real.log v := pow_le_of_le_one hlog0 hl2 (by omega)
          have h4 : v - 1 ≤ v - 1 / v := by
            have : 1 / v ≤ 1 := by rw [div_le_one hv0]; exact hv1.le
            linarith
          nlinarith
        · have h4 : v / 2 ≤ v - 1 / v := by
            have : 1 / v ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
            linarith
          nlinarith
      calc |1 / c| ^ m * Real.log v ^ m ≤ |1 / c| ^ m * ((1 + 2 * (m : ℝ) ^ m) * (v - 1 / v)) :=
            mul_le_mul_of_nonneg_left key hcm
        _ = K * (v - 1 / v) := by rw [hK]; ring
  have hprod := hint.bdd_mul (c := K) hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound))
  refine IntegrableOn.congr_fun hprod (fun v hv => ?_) measurableSet_Ioi
  have hv1 : 1 < v := hv
  have hv0 : (0 : ℝ) < v := by linarith
  have hden : (v : ℂ) + ε * (v : ℂ)⁻¹ ≠ 0 := by
    rcases hm with h1 | ⟨h1, -⟩
    · rw [h1]
      have : ((v + 1 / v : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < v + 1 / v))
      push_cast at this
      simpa using this
    · rw [h1]
      have hpos : 0 < v - 1 / v := by
        have : 1 / v < 1 := by rw [div_lt_one hv0]; exact hv1
        linarith
      have : ((v - 1 / v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
      push_cast at this
      simpa [sub_eq_add_neg] using this
  have hv0' : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  simp only [hh]
  calc ((Real.log v / c : ℝ) : ℂ) ^ m / ((v : ℂ) + ε * (v : ℂ)⁻¹) *
        (((v : ℂ) + ε * (v : ℂ)⁻¹) * heatSum f Δ v / (v : ℂ))
      = ((Real.log v / c : ℝ) : ℂ) ^ m * heatSum f Δ v / (v : ℂ) *
          (((v : ℂ) + ε * (v : ℂ)⁻¹) / ((v : ℂ) + ε * (v : ℂ)⁻¹)) := by ring
    _ = _ := by rw [div_self hden, mul_one]

/-- `|λ_f(n)| ≤ n²` for `n ≥ 1` (from the divisor bound `|λ_f(n)| ≤ d₂(n)`). -/
private lemma abs_normalizedHeckeCoeff_le_sq (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (n : ℕ) (hn : 1 ≤ n) :
    |normalizedHeckeCoeff f n| ≤ (n : ℝ) ^ 2 :=
  (abs_normalizedHeckeCoeff_le_divisorFunction hRP f n hn).trans (divisorFunction_two_le_sq n)

/-- `x^κ e^{-x} ≤ K e^{-x/2}` on `x ≥ 0`. -/
private lemma exists_rpow_mul_exp_neg_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ κ * Real.exp (-x) ≤ K * Real.exp (-(x / 2)) := by
  set N : ℕ := ⌈κ⌉₊ with hN
  refine ⟨(N.factorial : ℝ) * 2 ^ N + 1, by positivity, fun x hx => ?_⟩
  have h1 : x ^ κ ≤ x ^ N + 1 := by
    rcases le_or_gt 1 x with hx1 | hx1
    · have : x ^ κ ≤ x ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil κ)
      rw [Real.rpow_natCast] at this
      linarith
    · have : x ^ κ ≤ 1 := Real.rpow_le_one hx hx1.le hκ
      have : 0 ≤ x ^ N := pow_nonneg hx N
      linarith
  have h2 : x ^ N ≤ (N.factorial : ℝ) * 2 ^ N * Real.exp (x / 2) := by
    have h := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) N
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
    nlinarith [Real.exp_pos (x / 2)]
  set E := Real.exp (-(x / 2)) with hEdef
  have h3 : Real.exp (-x) = E * E := by rw [hEdef, ← Real.exp_add]; congr 1; ring
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 : 0 < E := Real.exp_pos _
  have hE : Real.exp (x / 2) * E = 1 := by rw [hEdef, ← Real.exp_add]; simp
  set A := (N.factorial : ℝ) * 2 ^ N with hA
  have hA0 : 0 ≤ A := by positivity
  calc x ^ κ * Real.exp (-x) ≤ (x ^ N + 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (A * Real.exp (x / 2) + 1) * Real.exp (-x) := by
        gcongr
    _ = A * (Real.exp (x / 2) * E) * E + E * E := by rw [h3]; ring
    _ = A * E + E * E := by rw [hE, mul_one]
    _ ≤ (A + 1) * E := by nlinarith

/-- The `n`-th summand of the heat sum `B_Δ(v)` (the summand of `heatSum`, indexed from `0`). -/
noncomputable def heatTerm (f : HolomorphicNewform) (Δ : ℤ) (v : ℝ) (n : ℕ) : ℂ :=
  ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
    (((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
      (((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ) ^ halfWeight f *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ)) /
      Real.Gamma (halfWeight f) : ℝ)) : ℂ)

lemma heatSum_eq_tsum_heatTerm (f : HolomorphicNewform) (Δ : ℤ) (v : ℝ) :
    heatSum f Δ v = ∑' n : ℕ, heatTerm f Δ v n := rfl

lemma halfWeight_pos (f : HolomorphicNewform) : 0 < halfWeight f := by
  unfold halfWeight weight
  have : (2 : ℝ) ≤ (f.k : ℝ) := by exact_mod_cast f.two_le_k
  positivity

/-- Geometric domination of the heat-sum summands on `v ≥ 1`. -/
lemma norm_heatTerm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (Δ : ℤ)
    (hCpos : 0 < nativeTwistScale f Δ) :
    ∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ n : ℕ, ∀ w : ℝ, 1 ≤ w →
      ‖heatTerm f Δ w n‖ ≤
        A0 * ((((n : ℝ) + 1) ^ 2 * Real.exp (-(1 / (2 * nativeTwistScale f Δ))) ^ n) *
          Real.exp (-(w / (2 * nativeTwistScale f Δ)))) := by
  set C := nativeTwistScale f Δ with hCdef
  have hκ := halfWeight_pos f
  obtain ⟨K, hK0, hK⟩ := exists_rpow_mul_exp_neg_le (halfWeight f) hκ.le
  have hΓ : 0 < Real.Gamma (halfWeight f) := Real.Gamma_pos_of_pos hκ
  refine ⟨K / Real.Gamma (halfWeight f), by positivity, fun n w hw => ?_⟩
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hX0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * w / C := by positivity
  have hlam := abs_normalizedHeckeCoeff_le_sq hRP f (n + 1) (by omega)
  have hchi := norm_quadraticCharacter_le_one Δ ((n + 1 : ℕ) : ℤ)
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hpow0 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hexp : Real.exp (-((((n + 1 : ℕ) : ℝ) * w / C) / 2)) ≤
      Real.exp (-(1 / (2 * C))) ^ n * Real.exp (-(w / (2 * C))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have : (n : ℝ) * 1 ≤ (n : ℝ) * w := mul_le_mul_of_nonneg_left hw (by positivity)
    rw [show -(((n : ℝ) + 1) * w / C / 2) = -((n : ℝ) * w / (2 * C)) - w / (2 * C) by
      field_simp; ring]
    rw [show (n : ℝ) * -(1 / (2 * C)) + -(w / (2 * C)) = -((n : ℝ) * 1 / (2 * C)) - w / (2 * C) by
      field_simp; ring]
    have h2C : 0 < 2 * C := by positivity
    have : (n : ℝ) * 1 / (2 * C) ≤ (n : ℝ) * w / (2 * C) := div_le_div_of_nonneg_right this h2C.le
    linarith
  have hreal : |((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
      (((n + 1 : ℕ) : ℝ) * w / C) ^ halfWeight f *
      Real.exp (-(((n + 1 : ℕ) : ℝ) * w / C)) / Real.Gamma (halfWeight f)| ≤
      K / Real.Gamma (halfWeight f) *
        (Real.exp (-(1 / (2 * C))) ^ n * Real.exp (-(w / (2 * C)))) := by
    rw [abs_of_nonneg (by positivity)]
    have h1 := hK _ hX0
    rw [div_le_iff₀ hΓ]
    calc ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) * w / C) ^ halfWeight f *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * w / C))
        = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((((n + 1 : ℕ) : ℝ) * w / C) ^ halfWeight f *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * w / C))) := by ring
      _ ≤ 1 * (K * Real.exp (-((((n + 1 : ℕ) : ℝ) * w / C) / 2))) :=
          mul_le_mul hpow h1 (by positivity) (by norm_num)
      _ ≤ 1 * (K * (Real.exp (-(1 / (2 * C))) ^ n * Real.exp (-(w / (2 * C))))) := by
          gcongr
      _ = K / Real.Gamma (halfWeight f) *
            (Real.exp (-(1 / (2 * C))) ^ n * Real.exp (-(w / (2 * C)))) *
            Real.Gamma (halfWeight f) := by
          field_simp
  unfold heatTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hn2 : ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [← hn2]
  calc |normalizedHeckeCoeff f (n + 1)| * ‖quadraticCharacter Δ ((n + 1 : ℕ) : ℤ)‖ *
        |((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) * w / C) ^ halfWeight f *
          Real.exp (-(((n + 1 : ℕ) : ℝ) * w / C)) / Real.Gamma (halfWeight f)|
      ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * 1 *
        (K / Real.Gamma (halfWeight f) *
          (Real.exp (-(1 / (2 * C))) ^ n * Real.exp (-(w / (2 * C))))) := by
        gcongr
    _ = _ := by ring

/-- The substitution `x = n w / C_Δ` turning a `w`-integral against one heat-sum summand into a
gamma-measure integral. -/
lemma setIntegral_log_gammaDensity_subst (φ : ℝ → ℝ) (hφ0 : ∀ t ≤ 0, φ t = 0) {C κ N c : ℝ}
    (hC : 0 < C)
    (hκ : 0 < κ) (hN : 0 < N) (hcC : Real.exp c = C) (m : ℕ) :
    ∫ w in Ioi (1 : ℝ), φ (Real.log w) * (Real.log w / c) ^ m *
        ((N * w / C) ^ κ * Real.exp (-(N * w / C)) / Real.Gamma κ) / w =
      ∫ x in Ioi (0 : ℝ), φ (Real.log (Real.exp c * x / N)) *
        (Real.log (Real.exp c * x / N) / c) ^ m ∂(gammaMeasure κ) := by
  set G : ℝ → ℝ := fun w => φ (Real.log w) * (Real.log w / c) ^ m *
      ((N * w / C) ^ κ * Real.exp (-(N * w / C)) / Real.Gamma κ) / w with hG
  set h : ℝ → ℝ := fun x => φ (Real.log (Real.exp c * x / N)) *
      (Real.log (Real.exp c * x / N) / c) ^ m with hh
  -- extend the `w`-integral to `(0, ∞)`
  have h01 : ∫ w in Ioi (0 : ℝ), G w = ∫ w in Ioi (1 : ℝ), G w := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one)
    intro w hw
    have hw0 : 0 < w := hw.1
    have hw1 : w ≤ 1 := not_lt.mp hw.2
    simp only [hG]
    rw [hφ0 _ (Real.log_nonpos hw0.le hw1)]
    ring
  -- substitution
  set b : ℝ := C / N with hb
  have hb0 : 0 < b := div_pos hC hN
  have hsub := integral_comp_mul_left_Ioi G 0 hb0
  rw [mul_zero] at hsub
  have hL : ∫ w in Ioi (0 : ℝ), G w = ∫ x in Ioi (0 : ℝ), b * G (b * x) := by
    rw [integral_const_mul, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  -- the gamma measure on `(0, ∞)`
  have hdens_meas : Measurable (fun x : ℝ => ENNReal.ofReal
      (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0)) := by
    simp only [Real.rpow_eq_pow]
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hR : ∫ x in Ioi (0 : ℝ), h x ∂(gammaMeasure κ) =
      ∫ x in Ioi (0 : ℝ), (x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ) * h x := by
    unfold gammaMeasure
    rw [restrict_withDensity measurableSet_Ioi,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    simp only [ite_eq_left hx0, smul_eq_mul, Real.rpow_eq_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [← h01, hL, hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  simp only [hG, hh]
  have hbx : N * (b * x) / C = x := by rw [hb]; field_simp
  have hlog : Real.exp c * x / N = b * x := by rw [hcC, hb]; ring
  rw [hbx, hlog, Real.rpow_sub_one hx0.ne']
  field_simp

end AnalyticRankExpDecay

end
