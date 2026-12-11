module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.DeletedFE.DualSide
import AnalyticRankExpDecay.SecondMoment.Deletion.DyadicSum
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleSeries
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DyadicWeight
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma

/-!
# Deletion: the conditional length estimate

The ingredients of the long-length case of the conditional length estimate. Under the weak range
hypothesis `WeakLiRange g A₀ M*`, the square-sum over a dyadic window of fundamental `e` of the
dual `n`-sums of the deleted functional equation is bounded, via the dual kernel bound, a dyadic
decomposition of the dual length and a weighted AM–GM inequality, by
`A₀ (1 + |t|)² {E' + 𝒦 log(2 + 𝒦 / E')}` with `E' = max E 1`. The fixed-prime weights
`c_b = d₂(b) b^{-1/2}` on `S_g`-smooth `b` are summable, and weighted Cauchy–Schwarz turns the
deleted functional equation into a bound for `P_h(m; N, t)` by these dual sums.

## Main results

* `sum_dualSum_sq_le`: the dual moment bound.
* `fixedPrimeWeight`, `summable_fixedPrimeWeight`: the fixed-prime weights and their summability.
* `dualSumNorm_le`: a bound for the dual `n`-sum uniform in `b`.
* `tsum_mul_sq_le_tsum_mul_tsum`: weighted Cauchy–Schwarz for nonnegative series.
* `norm_liPolynomialG_le_dualSumNorm`: the deleted functional equation, keeping the dual sums.
* `max_add_mul_log_le`: the elementary length comparison of the long-length case.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Tools for the conditional length estimate -/

/-- If `Y ≤ λ P + Q/λ` for every `λ > 0`, then `Y² ≤ 4 P Q`. -/
private lemma sq_le_four_mul_of_forall_le_mul_add_div {Y P Q : ℝ} (hY : 0 ≤ Y) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q)
    (h : ∀ l : ℝ, 0 < l → Y ≤ l * P + Q / l) : Y ^ 2 ≤ 4 * P * Q := by
  rcases hP.eq_or_lt with hP0 | hPpos
  · subst hP0
    have : Y ≤ 0 := by
      by_contra hc
      push Not at hc
      have h1 := h (2 * (Q + 1) / Y) (by positivity)
      have e : Q / (2 * (Q + 1) / Y) = Q * Y / (2 * (Q + 1)) := by field_simp
      rw [mul_zero, zero_add, e, le_div_iff₀ (by positivity)] at h1
      nlinarith
    nlinarith
  rcases hQ.eq_or_lt with hQ0 | hQpos
  · subst hQ0
    have : Y ≤ 0 := by
      by_contra hc
      push Not at hc
      have h1 := h (Y / (2 * P)) (by positivity)
      have e : Y / (2 * P) * P = Y / 2 := by field_simp
      rw [zero_div, add_zero, e] at h1
      linarith
    nlinarith
  set l := Real.sqrt (Q / P)
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hl2 : l ^ 2 = Q / P := Real.sq_sqrt (by positivity)
  have h1 := h l hl
  have hlP : l * P = Real.sqrt (P * Q) := by
    rw [show P * Q = (l * P) ^ 2 by rw [mul_pow, hl2]; field_simp]
    rw [Real.sqrt_sq (by positivity)]
  have hQl : Q / l = l * P := by
    rw [div_eq_iff hl.ne']
    nlinarith [hl2, show l ^ 2 * P = Q by rw [hl2]; field_simp]
  rw [hQl, hlP] at h1
  have hs : Real.sqrt (P * Q) ^ 2 = P * Q := Real.sq_sqrt (by positivity)
  nlinarith

/-- The Li polynomial is continuous in the height. -/
private lemma continuous_liPolynomial_sub (g h : HolomorphicNewform) (W : ℝ → ℂ) (m : ℤ)
    (N t : ℝ) : Continuous (fun u : ℝ => liPolynomial g h W m N (u - t)) := by
  unfold liPolynomial
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  split_ifs
  · refine Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
  · exact continuous_const

/-- Extending the range of the Li polynomial past `4N` adds only zero terms. -/
private lemma liPolynomial_eq_sum_Icc_of_le (g h : HolomorphicNewform) (W : ℝ → ℂ)
    (hW : ∀ x, 4 < x → W x = 0) (m : ℤ) {N : ℝ} (hN : 0 < N) (s : ℝ) {K : ℕ}
    (hK : ⌊4 * N⌋₊ ≤ K) :
    liPolynomial g h W m N s = ∑ n ∈ Finset.Icc 1 K,
      if Nat.Coprime n (badProduct g) then
        ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
          (n : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) * W ((n : ℝ) / N)
      else 0 := by
  unfold liPolynomial
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hK)
  intro n hnK hn
  simp only [Finset.mem_Icc, not_and, not_le] at hn hnK
  have h1 : ⌊4 * N⌋₊ < n := hn hnK.1
  have h2 : 4 * N < n := by
    have := Nat.lt_floor_add_one (4 * N)
    have : (⌊4 * N⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
    linarith
  have h3 : 4 < (n : ℝ) / N := by rw [lt_div_iff₀ hN]; linarith
  split_ifs <;> simp [hW _ h3]

/-- `P^V(e;U,s) = P(e;U/2,s) + P(e;U,s) + P(e;2U,s)`. -/
private lemma liPolynomial_liCompanionCutoff_eq (g h : HolomorphicNewform) (e : ℤ) {U : ℝ}
    (hU : 0 < U) (s : ℝ) :
    liPolynomial g h (fun x => (liCompanionCutoff x : ℂ)) e U s =
      liPolynomialG g h e (U / 2) s + liPolynomialG g h e U s + liPolynomialG g h e (2 * U) s := by
  have hG : ∀ x, 4 < x → ((liCutoff x : ℝ) : ℂ) = 0 := fun x hx => by
    rw [liCutoff_eq_zero_of_ge (by linarith)]; simp
  have hV : ∀ x, 4 < x → ((liCompanionCutoff x : ℝ) : ℂ) = 0 := fun x hx => by
    unfold liCompanionCutoff
    rw [liCutoff_eq_zero_of_ge (by linarith), liCutoff_eq_zero_of_ge (by linarith),
      liCutoff_eq_zero_of_ge (by linarith)]; simp
  have hK1 : ⌊4 * U⌋₊ ≤ ⌊8 * U⌋₊ := Nat.floor_mono (by linarith)
  have hK2 : ⌊4 * (U / 2)⌋₊ ≤ ⌊8 * U⌋₊ := Nat.floor_mono (by linarith)
  have hK3 : ⌊4 * (2 * U)⌋₊ ≤ ⌊8 * U⌋₊ := le_of_eq (by ring_nf)
  unfold liPolynomialG
  rw [liPolynomial_eq_sum_Icc_of_le g h _ hV e hU s hK1,
    liPolynomial_eq_sum_Icc_of_le g h _ hG e (by positivity) s hK2,
    liPolynomial_eq_sum_Icc_of_le g h _ hG e hU s hK1,
    liPolynomial_eq_sum_Icc_of_le g h _ hG e (by positivity) s hK3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs
  · unfold liCompanionCutoff
    have e1 : (n : ℝ) / (U / 2) = 2 * ((n : ℝ) / U) := by field_simp
    have e2 : (n : ℝ) / (2 * U) = (n : ℝ) / U / 2 := by field_simp
    rw [e1, e2]; push_cast; ring
  · simp

private lemma log_two_add_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2 + 2 * x) ≤ 2 * Real.log (2 + x) := by
  rw [← Real.log_rpow (by linarith)]
  apply Real.log_le_log (by linarith)
  rw [show ((2 + x) ^ (2 : ℝ)) = (2 + x) ^ 2 by norm_cast]
  nlinarith

/-- The weak-range hypothesis bounds the dual moment over any set of fundamental `e` in a dyadic
window, with the companion cutoff `V`. -/
private lemma sum_norm_liPolynomial_liCompanionCutoff_sq_le (g : HolomorphicNewform) {A0 Mstar : ℝ}
    (hA0 : 0 ≤ A0)
    (hW : WeakLiRange g A0 Mstar) {k : HolomorphicNewform} (hk : k ∈ fixedTwistOrbit g)
    {E : ℝ} (hE : 0 < E) (hEM : max E 1 ≤ Mstar) (Es : Finset ℤ)
    (hEs : ∀ e ∈ Es, IsFundamental e ∧ E ≤ |(e : ℝ)| ∧ |(e : ℝ)| < 2 * E) {U : ℝ} (hU : 0 < U)
    (s : ℝ) :
    ∑ e ∈ Es, ‖liPolynomial g k (fun x => (liCompanionCutoff x : ℂ)) e U s‖ ^ 2 ≤
      18 * A0 * (1 + |s|) ^ 2 * (max E 1 + U * Real.log (2 + U / max E 1)) := by
  classical
  set E' := max E 1 with hE'
  have hE'1 : 1 ≤ E' := le_max_right _ _
  have hE'pos : 0 < E' := by linarith
  have hsub : Es ⊆ (liDyadicRange E').filter (fun m => IsFundamental m) := by
    intro e he
    obtain ⟨hf, h1, h2⟩ := hEs e he
    have he0 : e ≠ 0 := IsFundamental.ne_zero hf
    have habs1 : (1 : ℝ) ≤ |(e : ℝ)| := by
      have : (1 : ℤ) ≤ |e| := Int.one_le_abs he0
      exact_mod_cast this
    have hlo : E' ≤ |(e : ℝ)| := max_le h1 habs1
    have hhi : |(e : ℝ)| < 2 * E' := by
      have : E ≤ E' := le_max_left _ _
      linarith
    refine Finset.mem_filter.mpr ⟨?_, hf⟩
    unfold liDyadicRange
    refine Finset.mem_filter.mpr ⟨?_, hlo, hhi⟩
    have hc : (|(e : ℝ)|) ≤ (⌈2 * E'⌉ : ℝ) := hhi.le.trans (Int.le_ceil _)
    have hc' : |e| ≤ ⌈2 * E'⌉ := by exact_mod_cast hc
    rw [Finset.mem_Icc]
    constructor <;> [linarith [neg_abs_le e]; linarith [le_abs_self e]]
  have hmom : ∀ U' : ℝ, 0 < U' → ∑ e ∈ Es, ‖liPolynomialG g k e U' s‖ ^ 2 ≤
      A0 * (1 + |s|) ^ 2 * (E' + U' * Real.log (2 + U' / E')) := by
    intro U' hU'
    have h1 := hW k hk E' hE'1 hEM U' hU' s
    refine le_trans ?_ h1
    unfold liMoment
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsplit : ∀ e ∈ Es, ‖liPolynomial g k (fun x => (liCompanionCutoff x : ℂ)) e U s‖ ^ 2 ≤
      3 * (‖liPolynomialG g k e (U / 2) s‖ ^ 2 + ‖liPolynomialG g k e U s‖ ^ 2 +
        ‖liPolynomialG g k e (2 * U) s‖ ^ 2) := by
    intro e _
    rw [liPolynomial_liCompanionCutoff_eq g k e hU s]
    have h := norm_add₃_le (a := liPolynomialG g k e (U / 2) s) (b := liPolynomialG g k e U s)
      (c := liPolynomialG g k e (2 * U) s)
    have h0 := norm_nonneg (liPolynomialG g k e (U / 2) s + liPolynomialG g k e U s +
      liPolynomialG g k e (2 * U) s)
    nlinarith [sq_nonneg (‖liPolynomialG g k e (U / 2) s‖ - ‖liPolynomialG g k e U s‖),
      sq_nonneg (‖liPolynomialG g k e (U / 2) s‖ - ‖liPolynomialG g k e (2 * U) s‖),
      sq_nonneg (‖liPolynomialG g k e U s‖ - ‖liPolynomialG g k e (2 * U) s‖),
      norm_nonneg (liPolynomialG g k e (U / 2) s), norm_nonneg (liPolynomialG g k e U s),
      norm_nonneg (liPolynomialG g k e (2 * U) s)]
  have hL0 : 0 ≤ Real.log (2 + U / E') :=
    Real.log_nonneg (le_add_of_le_of_nonneg (by norm_num) (by positivity))
  have hl1 : Real.log (2 + U / 2 / E') ≤ Real.log (2 + U / E') :=
    Real.log_le_log (by positivity) (by
      have : U / 2 / E' ≤ U / E' := by
        rw [div_div, div_le_div_iff₀ (by positivity) hE'pos]; nlinarith
      linarith)
  have hl2 : Real.log (2 + 2 * U / E') ≤ 2 * Real.log (2 + U / E') := by
    rw [mul_div_assoc]; exact log_two_add_two_mul_le (by positivity)
  have hs2 : 0 ≤ A0 * (1 + |s|) ^ 2 := by positivity
  calc ∑ e ∈ Es, ‖liPolynomial g k (fun x => (liCompanionCutoff x : ℂ)) e U s‖ ^ 2
      ≤ ∑ e ∈ Es, 3 * (‖liPolynomialG g k e (U / 2) s‖ ^ 2 + ‖liPolynomialG g k e U s‖ ^ 2 +
        ‖liPolynomialG g k e (2 * U) s‖ ^ 2) := Finset.sum_le_sum hsplit
    _ = 3 * (∑ e ∈ Es, ‖liPolynomialG g k e (U / 2) s‖ ^ 2 +
          ∑ e ∈ Es, ‖liPolynomialG g k e U s‖ ^ 2 +
          ∑ e ∈ Es, ‖liPolynomialG g k e (2 * U) s‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 3 * (A0 * (1 + |s|) ^ 2 * (E' + U / 2 * Real.log (2 + U / 2 / E')) +
          A0 * (1 + |s|) ^ 2 * (E' + U * Real.log (2 + U / E')) +
          A0 * (1 + |s|) ^ 2 * (E' + 2 * U * Real.log (2 + 2 * U / E'))) := by
        gcongr
        · exact hmom _ (by positivity)
        · exact hmom _ hU
        · exact hmom _ (by positivity)
    _ ≤ 18 * A0 * (1 + |s|) ^ 2 * (E' + U * Real.log (2 + U / E')) := by
        have h1 : U / 2 * Real.log (2 + U / 2 / E') ≤ U / 2 * Real.log (2 + U / E') :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
        have h2 : 2 * U * Real.log (2 + 2 * U / E') ≤ 2 * U * (2 * Real.log (2 + U / E')) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
        have hUL : 0 ≤ U * Real.log (2 + U / E') := mul_nonneg hU.le hL0
        have key : 3 * ((E' + U / 2 * Real.log (2 + U / 2 / E')) +
            (E' + U * Real.log (2 + U / E')) +
            (E' + 2 * U * Real.log (2 + 2 * U / E'))) ≤ 18 * (E' + U * Real.log (2 + U / E')) := by
          nlinarith
        calc 3 * (A0 * (1 + |s|) ^ 2 * (E' + U / 2 * Real.log (2 + U / 2 / E')) +
              A0 * (1 + |s|) ^ 2 * (E' + U * Real.log (2 + U / E')) +
              A0 * (1 + |s|) ^ 2 * (E' + 2 * U * Real.log (2 + 2 * U / E')))
            = (A0 * (1 + |s|) ^ 2) * (3 * ((E' + U / 2 * Real.log (2 + U / 2 / E')) +
              (E' + U * Real.log (2 + U / E')) + (E' + 2 * U * Real.log (2 + 2 * U / E')))) := by
              ring
          _ ≤ (A0 * (1 + |s|) ^ 2) * (18 * (E' + U * Real.log (2 + U / E'))) :=
              mul_le_mul_of_nonneg_left key hs2
          _ = _ := by ring

private lemma integrable_inv_one_add_abs_pow_six :
    MeasureTheory.Integrable (fun u : ℝ => 1 / (1 + |u|) ^ 6) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := MeasureTheory.volume) (r := 6) (by simp)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), one_div]
  congr 1
  exact_mod_cast Real.rpow_natCast (1 + |u|) 6

private lemma integrable_div_one_add_abs_pow_eight_of_bdd (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ}
    (hB : ∀ u, |f u| ≤ B) : MeasureTheory.Integrable (fun u => f u / (1 + |u|) ^ 8) := by
  refine (integrable_inv_one_add_abs_pow_eight.const_mul B).mono' ?_
      (Filter.Eventually.of_forall fun u => ?_)
  · exact (hf.div (by fun_prop) (fun u => by positivity)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + |u|) ^ 8),
      mul_one_div]
    exact div_le_div_of_nonneg_right (hB u) (by positivity)

/-- Pointwise AM–GM under the weight `(1+|u|)^{-8}`. -/
private lemma integral_div_one_add_abs_pow_eight_le_amgm (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφ0 : ∀ u, 0 ≤ φ u) {B : ℝ}
    (hB : ∀ u, φ u ≤ B) {c : ℝ} (hc : 0 < c) :
    ∫ u, φ u / (1 + |u|) ^ 8 ≤
      c * (∫ u : ℝ, 1 / (1 + |u|) ^ 8) / 2 + (∫ u, φ u ^ 2 / (1 + |u|) ^ 8) / (2 * c) := by
  have hi1 : MeasureTheory.Integrable (fun u => φ u / (1 + |u|) ^ 8) :=
    integrable_div_one_add_abs_pow_eight_of_bdd φ hφ
        (fun u => by rw [abs_of_nonneg (hφ0 u)]; exact hB u)
  have hi2 : MeasureTheory.Integrable (fun u => φ u ^ 2 / (1 + |u|) ^ 8) :=
    integrable_div_one_add_abs_pow_eight_of_bdd (fun u => φ u ^ 2) (hφ.pow 2) (B := B ^ 2)
        (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hφ0 u) (hB u) 2)
  have hR : MeasureTheory.Integrable (fun u => c / 2 * (1 / (1 + |u|) ^ 8) +
      (1 / (2 * c)) * (φ u ^ 2 / (1 + |u|) ^ 8)) :=
    (integrable_inv_one_add_abs_pow_eight.const_mul _).add (hi2.const_mul _)
  calc ∫ u, φ u / (1 + |u|) ^ 8
      ≤ ∫ u, (c / 2 * (1 / (1 + |u|) ^ 8) + (1 / (2 * c)) * (φ u ^ 2 / (1 + |u|) ^ 8)) := by
        apply MeasureTheory.integral_mono hi1 hR
        intro u
        have hρ : 0 < (1 + |u|) ^ 8 := by positivity
        have key : φ u ≤ c / 2 + φ u ^ 2 / (2 * c) := by
          rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (φ u - c)]
        calc φ u / (1 + |u|) ^ 8 ≤ (c / 2 + φ u ^ 2 / (2 * c)) / (1 + |u|) ^ 8 :=
              div_le_div_of_nonneg_right key hρ.le
          _ = _ := by ring
    _ = c / 2 * (∫ u : ℝ, 1 / (1 + |u|) ^ 8) + (1 / (2 * c)) * ∫ u, φ u ^ 2 / (1 + |u|) ^ 8 := by
        rw [MeasureTheory.integral_add (integrable_inv_one_add_abs_pow_eight.const_mul _)
            (hi2.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = _ := by ring

/-- The dyadic AM–GM step: from `Y ≤ C_D ∑ w_j X_j` and `X_j ≤ l β_j I/2 + J_j/(2 l β_j)`,
`Y² ≤ 4 (C_D I/2 ∑ w β) (C_D ∑ w J/(2β))`. -/
private lemma sq_le_of_le_tsum_amgm {w β X J : ℕ → ℝ} {I : ℝ} (hI : 0 ≤ I) (hw : ∀ j, 0 ≤ w j)
    (hβ : ∀ j, 1 ≤ β j) (hJ : ∀ j, 0 ≤ J j)
    (hXJ : ∀ j, ∀ l : ℝ, 0 < l → X j ≤ l * β j * I / 2 + J j / (2 * (l * β j)))
    (hs1 : Summable (fun j => w j * β j)) (hs2 : Summable (fun j => w j * (J j / (2 * β j))))
    (hs3 : Summable (fun j => w j * X j)) {CD Y : ℝ} (hCD : 0 ≤ CD) (hY0 : 0 ≤ Y)
    (hY : Y ≤ CD * ∑' j, w j * X j) :
    Y ^ 2 ≤ 4 * (CD * (I / 2 * ∑' j, w j * β j)) * (CD * ∑' j, w j * (J j / (2 * β j))) := by
  apply sq_le_four_mul_of_forall_le_mul_add_div hY0
  · have : 0 ≤ ∑' j, w j * β j :=
      tsum_nonneg fun j => mul_nonneg (hw j) (by linarith [hβ j] : 0 ≤ β j)
    positivity
  · have : 0 ≤ ∑' j, w j * (J j / (2 * β j)) :=
      tsum_nonneg fun j => mul_nonneg (hw j) (div_nonneg (hJ j) (by linarith [hβ j]))
    positivity
  intro l hl
  refine hY.trans ?_
  have hterm : ∀ j, w j * X j ≤
      (l * (I / 2)) * (w j * β j) + (1 / l) * (w j * (J j / (2 * β j))) := by
    intro j
    have hb : 0 < β j := by linarith [hβ j]
    have h1 := hXJ j l hl
    have e : J j / (2 * (l * β j)) = (1 / l) * (J j / (2 * β j)) := by field_simp
    calc w j * X j ≤ w j * (l * β j * I / 2 + J j / (2 * (l * β j))) :=
          mul_le_mul_of_nonneg_left h1 (hw j)
      _ = _ := by rw [e]; ring
  have hS : Summable (fun j => (l * (I / 2)) * (w j * β j) + (1 / l) * (w j * (J j / (2 * β j)))) :=
    (hs1.mul_left _).add (hs2.mul_left _)
  calc CD * ∑' j, w j * X j ≤ CD * ∑' j, ((l * (I / 2)) * (w j * β j) +
        (1 / l) * (w j * (J j / (2 * β j)))) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm hs3 hS) hCD
    _ = l * (CD * (I / 2 * ∑' j, w j * β j)) + CD * (∑' j, w j * (J j / (2 * β j))) / l := by
        rw [Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
        field_simp

/-- **Dual moment bound.** The square-sum over `e` of the dual `n`-sums is
`≪_g A₀ (1+|t|)² {E' + 𝒦 log(2 + 𝒦/E')}`, `E' = max E 1`, under the weak range hypothesis. -/
lemma sum_dualSum_sq_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A0 Mstar : ℝ, 0 ≤ A0 → WeakLiRange g A0 Mstar →
      ∀ h ∈ fixedTwistOrbit g, ∀ δ ∈ fixedDiscriminants g, ∀ E : ℝ, 0 < E → max E 1 ≤ Mstar →
      ∀ Es : Finset ℤ, (∀ e ∈ Es, IsFundamental e ∧ Odd e ∧ Int.gcd e (badProduct g) = 1 ∧
          IsFundamental (δ * e) ∧ E ≤ |(e : ℝ)| ∧ |(e : ℝ)| < 2 * E) →
      ∀ N t : ℝ, 0 < N →
      ∀ a : ℕ, 1 ≤ a → a ∣ badProduct g ^ 2 →
      ∀ b : ℕ, 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) →
        ∑ e ∈ Es, ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
            ((normalizedHeckeCoeff (primitiveTwist h δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
                (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
              liDualKernel (weight (primitiveTwist h δ)) t
                (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
                  ((a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2)) 2
          else 0‖ ^ 2 ≤
          C * A0 * (1 + |t|) ^ 2 * (max E 1 + dualNumeratorScale a b (primitiveTwist h δ) E N t *
            Real.log (2 + dualNumeratorScale a b (primitiveTwist h δ) E N t / max E 1)) := by
  obtain ⟨CD, hCD0, hCD⟩ := exists_norm_sum_dualKernel_le hRP g
  obtain ⟨Cg, hCg⟩ := exists_tsum_dualLengthEnvelope_dyadic_le
  obtain ⟨CS, hCS0, hCS⟩ := summable_dualLengthEnvelope_two_pow_mul
  set I8 : ℝ := ∫ u : ℝ, 1 / (1 + |u|) ^ 8 with hI8def
  set I6 : ℝ := ∫ u : ℝ, 1 / (1 + |u|) ^ 6 with hI6def
  have hI8 : 0 ≤ I8 := MeasureTheory.integral_nonneg fun u => by positivity
  have hI6 : 0 ≤ I6 := MeasureTheory.integral_nonneg fun u => by positivity
  set Cg' := max Cg 0
  refine ⟨4 * (CD * (I8 / 2 * Cg')) * (CD * (9 * I6 * Cg')), by positivity, ?_⟩
  intro A0 Mstar hA0 hW h hh δ hδ E hE hEM Es hEs N t hN a ha had b hb hbS
  set k := primitiveTwist h δ with hkdef
  have hk : k ∈ fixedTwistOrbit g :=
    primitiveTwist_mem_fixedTwistOrbit g h hh hδ
  set E' := max E 1 with hE'def
  have hE'1 : 1 ≤ E' := le_max_right _ _
  have hE'pos : 0 < E' := by linarith
  set K := dualNumeratorScale a b k E N t with hKdef
  have hK : 0 < K := by
    have hq : (1 : ℝ) ≤ (level k : ℝ) := by exact_mod_cast k.one_le_q
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [hKdef]; unfold dualNumeratorScale
    have : 0 < 1 + |t| := by positivity
    positivity
  set LK := Real.log (2 + K / E') with hLKdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLK : Real.log 2 ≤ LK :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (div_pos hK hE'pos).le)
  have hLKpos : 0 < LK := lt_of_lt_of_le hlog2 hLK
  set w : ℕ → ℝ := fun j => dualLengthEnvelope ((2 : ℝ) ^ j / K) with hwdef
  set β : ℕ → ℝ := fun j => 1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') / (K * LK)
    with hβdef
  have hw0 : ∀ j, 0 ≤ w j := fun j => dualLengthEnvelope_nonneg _
  have hLj : ∀ j : ℕ, Real.log 2 ≤ Real.log (2 + (2 : ℝ) ^ j / E') := fun j =>
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hβ1 : ∀ j, 1 ≤ β j := by
    intro j
    have : 0 ≤ (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') / (K * LK) :=
      div_nonneg (mul_nonneg (by positivity) (hlog2.le.trans (hLj j))) (mul_pos hK hLKpos).le
    simp only [β]; linarith
  obtain ⟨hsWB, hWB⟩ := hCg K E' hK hE'pos
  have hsWB' : Summable (fun j => w j * β j) := hsWB
  have hWB' : ∑' j, w j * β j ≤ Cg' := hWB.trans (le_max_left _ _)
  have hsW : Summable w := Summable.of_nonneg_of_le hw0
    (fun j => by have := hβ1 j; have := hw0 j; nlinarith) hsWB'
  have hW' : ∑' j, w j ≤ Cg' :=
    (Summable.tsum_le_tsum (fun j => by have := hβ1 j; have := hw0 j; nlinarith) hsW
      hsWB').trans hWB'
  obtain ⟨hs2j, -⟩ := hCS K hK
  -- the pieces for each `e`
  have hV : ∀ x, ‖((liCompanionCutoff x : ℝ) : ℂ)‖ ≤ 3 := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, liCompanionCutoff]
    have := liCutoff_nonneg (2 * x); have := liCutoff_nonneg x
    have := liCutoff_nonneg (x / 2); have := liCutoff_le_one (2 * x)
    have := liCutoff_le_one x; have := liCutoff_le_one (x / 2)
    rw [abs_le]; constructor <;> linarith
  set F : ℤ → ℕ → ℝ → ℂ := fun e j u =>
    liPolynomial g k (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j) (u - t) with hFdef
  have hFb : ∀ e j u, ‖F e j u‖ ≤ 24 * (2 : ℝ) ^ j := fun e j u => by
    have := norm_liPolynomial_le hRP g k _ (by norm_num) hV e
      (by positivity : (0 : ℝ) ≤ 2 ^ j) (u - t)
    simp only [F]; linarith
  have hFc : ∀ e j, Continuous (fun u => ‖F e j u‖) := fun e j =>
    (continuous_liPolynomial_sub g k _ e _ t).norm
  set X : ℤ → ℕ → ℝ := fun e j => ∫ u, ‖F e j u‖ / (1 + |u|) ^ 8 with hXdef
  set J : ℤ → ℕ → ℝ := fun e j => ∫ u, ‖F e j u‖ ^ 2 / (1 + |u|) ^ 8 with hJdef
  have hX0 : ∀ e j, 0 ≤ X e j := fun e j => MeasureTheory.integral_nonneg fun u => by positivity
  have hJ0 : ∀ e j, 0 ≤ J e j := fun e j => MeasureTheory.integral_nonneg fun u => by positivity
  have hXb : ∀ e j, X e j ≤ 24 * (2 : ℝ) ^ j * I8 := fun e j =>
    integral_norm_div_one_add_abs_pow_eight_le _ (hFb e j)
  have hJb : ∀ e j, J e j ≤ (24 * (2 : ℝ) ^ j) ^ 2 * I8 := by
    intro e j
    have := integral_norm_div_one_add_abs_pow_eight_le (fun u => (F e j u) ^ 2)
        (B := (24 * (2 : ℝ) ^ j) ^ 2)
      (fun u => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hFb e j u) 2)
    simpa only [norm_pow] using this
  have hs3 : ∀ e, Summable (fun j => w j * X e j) := fun e =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hw0 j) (hX0 e j))
      (fun j => by
        calc w j * X e j ≤ w j * (24 * (2 : ℝ) ^ j * I8) :=
              mul_le_mul_of_nonneg_left (hXb e j) (hw0 j)
          _ = (24 * I8) * (w j * (2 : ℝ) ^ j) := by ring)
      (hs2j.mul_left _)
  have hs2 : ∀ e, Summable (fun j => w j * (J e j / (2 * β j))) := by
    intro e
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (hw0 j) (div_nonneg (hJ0 e j) (by linarith [hβ1 j])))
      (fun j => ?_) (hs2j.mul_left (288 * I8 * (K * LK / Real.log 2)))
    have hb0 : 0 < β j := by linarith [hβ1 j]
    have hβlow : (2 : ℝ) ^ j * Real.log 2 / (K * LK) ≤ β j := by
      have h1 : (2 : ℝ) ^ j * Real.log 2 / (K * LK) ≤
          (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') / (K * LK) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLj j) (by positivity))
          (mul_pos hK hLKpos).le
      simp only [β]; linarith
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have key : J e j / (2 * β j) ≤ 288 * I8 * (K * LK / Real.log 2) * (2 : ℝ) ^ j := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := hJb e j
      have h3 : (2 : ℝ) ^ j * Real.log 2 ≤ β j * (K * LK) := by
        rwa [div_le_iff₀ (by positivity)] at hβlow
      have e4 : (24 * (2 : ℝ) ^ j) ^ 2 * I8 = 576 * I8 * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
      rw [e4] at h1
      have h5 : 288 * I8 * (K * LK / Real.log 2) * (2 : ℝ) ^ j * (2 * β j) =
          576 * I8 * (2 : ℝ) ^ j * (β j * (K * LK)) / Real.log 2 := by
        field_simp; ring
      rw [h5, le_div_iff₀ hlog2]
      have h6 : 576 * I8 * (2 : ℝ) ^ j * ((2 : ℝ) ^ j * Real.log 2) ≤
          576 * I8 * (2 : ℝ) ^ j * (β j * (K * LK)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    calc w j * (J e j / (2 * β j)) ≤ w j * (288 * I8 * (K * LK / Real.log 2) * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left key (hw0 j)
      _ = 288 * I8 * (K * LK / Real.log 2) * (w j * (2 : ℝ) ^ j) := by ring
  have hXJ : ∀ e j, ∀ l : ℝ, 0 < l → X e j ≤ l * β j * I8 / 2 + J e j / (2 * (l * β j)) := by
    intro e j l hl
    have hb0 : 0 < β j := by linarith [hβ1 j]
    have := integral_div_one_add_abs_pow_eight_le_amgm (fun u => ‖F e j u‖) (hFc e j)
        (fun u => norm_nonneg _)
      (hFb e j) (c := l * β j) (by positivity)
    simp only [X, J]
    linarith
  -- the per-`e` bound
  have hYe : ∀ e ∈ Es, ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
            ((normalizedHeckeCoeff k n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
                (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
              liDualKernel (weight k) t
                (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
                  ((a : ℝ) * (level k : ℝ) * (e : ℝ) ^ 2)) 2
          else 0‖ ^ 2 ≤
        4 * (CD * (I8 / 2 * ∑' j, w j * β j)) * (CD * ∑' j, w j * (J e j / (2 * β j))) := by
    intro e he
    obtain ⟨hf, ho, hg, hδe, h1, h2⟩ := hEs e he
    have hY := hCD h hh δ hδ k rfl e hf ho hg hδe E N t hE hN h1 h2 a ha had b hb hbS 2
      (by norm_num)
    exact sq_le_of_le_tsum_amgm hI8 hw0 hβ1 (hJ0 e) (hXJ e) hsWB' (hs2 e) (hs3 e) hCD0
      (norm_nonneg _) hY
  -- summing over `e`
  have hJsum : ∀ j, ∑ e ∈ Es, J e j ≤
      18 * A0 * (E' + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E')) * (1 + |t|) ^ 2 * I6 := by
    intro j
    have hint : ∀ e ∈ Es, MeasureTheory.Integrable (fun u => ‖F e j u‖ ^ 2 / (1 + |u|) ^ 8) :=
      fun e _ => integrable_div_one_add_abs_pow_eight_of_bdd _ ((hFc e j).pow 2)
          (B := (24 * (2 : ℝ) ^ j) ^ 2)
        (fun u => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hFb e j u) 2)
    simp only [J]
    rw [← MeasureTheory.integral_finsetSum _ hint]
    set R : ℝ := 18 * A0 * (E' + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E'))
    have hR0 : 0 ≤ R :=
      mul_nonneg (by positivity) (add_nonneg hE'pos.le
        (mul_nonneg (by positivity) (hlog2.le.trans (hLj j))))
    have hpt : ∀ u : ℝ, ∑ e ∈ Es, ‖F e j u‖ ^ 2 / (1 + |u|) ^ 8 ≤
        R * (1 + |t|) ^ 2 * (1 / (1 + |u|) ^ 6) := by
      intro u
      rw [← Finset.sum_div]
      have h1 := sum_norm_liPolynomial_liCompanionCutoff_sq_le g hA0 hW hk hE hEM Es
        (fun e he => ⟨(hEs e he).1, (hEs e he).2.2.2.2.1, (hEs e he).2.2.2.2.2⟩)
        (by positivity : (0 : ℝ) < 2 ^ j) (u - t)
      have h2 : (1 + |u - t|) ^ 2 ≤ (1 + |u|) ^ 2 * (1 + |t|) ^ 2 := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have := abs_sub (u) (t)
        nlinarith [abs_nonneg u, abs_nonneg t]
      have hρ : 0 < (1 + |u|) ^ 2 := by positivity
      calc (∑ e ∈ Es, ‖F e j u‖ ^ 2) / (1 + |u|) ^ 8
          ≤ (R * ((1 + |u|) ^ 2 * (1 + |t|) ^ 2)) / (1 + |u|) ^ 8 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            calc ∑ e ∈ Es, ‖F e j u‖ ^ 2 ≤ 18 * A0 * (1 + |u - t|) ^ 2 *
                  (E' + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E')) := h1
              _ = R * (1 + |u - t|) ^ 2 := by simp only [R]; ring
              _ ≤ R * ((1 + |u|) ^ 2 * (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left h2 hR0
        _ = R * (1 + |t|) ^ 2 * (1 / (1 + |u|) ^ 6) := by
            field_simp
    calc ∫ u, ∑ e ∈ Es, ‖F e j u‖ ^ 2 / (1 + |u|) ^ 8
        ≤ ∫ u, R * (1 + |t|) ^ 2 * (1 / (1 + |u|) ^ 6) := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun u =>
              Finset.sum_nonneg fun e _ => by positivity
          · exact integrable_inv_one_add_abs_pow_six.const_mul _
          · exact Filter.Eventually.of_forall hpt
      _ = R * (1 + |t|) ^ 2 * I6 := by rw [MeasureTheory.integral_const_mul]
  have hβbig : ∀ j, (E' + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E')) ≤ β j * (E' + K * LK) := by
    intro j
    have hKL : 0 < K * LK := by positivity
    simp only [β]
    have : (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') / (K * LK) * (E' + K * LK) ≥
        (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hKL]
      have := hLj j
      have : 0 ≤ (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / E') :=
        mul_nonneg (by positivity) (hlog2.le.trans (hLj j))
      nlinarith
    nlinarith
  have hQsum : ∑ e ∈ Es, ∑' j, w j * (J e j / (2 * β j)) ≤
      9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK) * Cg' := by
    rw [← Summable.tsum_finsetSum (fun e _ => hs2 e)]
    have hterm : ∀ j, ∑ e ∈ Es, w j * (J e j / (2 * β j)) ≤
        (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK)) * w j := by
      intro j
      have hb0 : 0 < β j := by linarith [hβ1 j]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have h1 := hJsum j
      have h2 := hβbig j
      have hT : 0 ≤ 18 * A0 * (1 + |t|) ^ 2 * I6 := by positivity
      calc w j * ((∑ e ∈ Es, J e j) / (2 * β j))
          ≤ w j * ((18 * A0 * (β j * (E' + K * LK)) * (1 + |t|) ^ 2 * I6) / (2 * β j)) := by
            apply mul_le_mul_of_nonneg_left _ (hw0 j)
            apply div_le_div_of_nonneg_right _ (by linarith)
            refine h1.trans ?_
            have h3 : 0 ≤ 18 * A0 := by positivity
            have h4 : 0 ≤ (1 + |t|) ^ 2 * I6 := by positivity
            have := mul_le_mul_of_nonneg_left h2 h3
            nlinarith
        _ = (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK)) * w j := by
            field_simp; ring
    have hsL : Summable (fun j => ∑ e ∈ Es, w j * (J e j / (2 * β j))) :=
      summable_sum fun e _ => hs2 e
    calc ∑' j, ∑ e ∈ Es, w j * (J e j / (2 * β j))
        ≤ ∑' j, (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK)) * w j :=
          Summable.tsum_le_tsum hterm hsL (hsW.mul_left _)
      _ = (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK)) * ∑' j, w j := tsum_mul_left
      _ ≤ (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK)) * Cg' := by
          apply mul_le_mul_of_nonneg_left hW'
          have : 0 ≤ K * LK := by positivity
          positivity
  have hQ0 : 0 ≤ ∑ e ∈ Es, ∑' j, w j * (J e j / (2 * β j)) :=
    Finset.sum_nonneg fun e _ => tsum_nonneg fun j =>
      mul_nonneg (hw0 j) (div_nonneg (hJ0 e j) (by linarith [hβ1 j]))
  have hWB0 : 0 ≤ ∑' j, w j * β j :=
    tsum_nonneg fun j => mul_nonneg (hw0 j) (by linarith [hβ1 j])
  calc ∑ e ∈ Es, _ ≤ ∑ e ∈ Es,
        4 * (CD * (I8 / 2 * ∑' j, w j * β j)) * (CD * ∑' j, w j * (J e j / (2 * β j))) :=
        Finset.sum_le_sum hYe
    _ = 4 * (CD * (I8 / 2 * ∑' j, w j * β j)) * CD *
          ∑ e ∈ Es, ∑' j, w j * (J e j / (2 * β j)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_; ring
    _ ≤ 4 * (CD * (I8 / 2 * Cg')) * CD * (9 * A0 * (1 + |t|) ^ 2 * I6 * (E' + K * LK) * Cg') := by
        have hCg' : 0 ≤ Cg' := le_max_right _ _
        have h1 : CD * (I8 / 2 * ∑' j, w j * β j) ≤ CD * (I8 / 2 * Cg') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWB' (by positivity)) hCD0
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
          hCD0) hQsum hQ0 (by positivity)
    _ = _ := by ring

open Classical in
/-- The fixed-prime weights `c_b = 1_{b ≥ 1, p ∣ b ⇒ p ∈ S_g} d₂(b) b^{-1/2}`. -/
noncomputable def fixedPrimeWeight (g : HolomorphicNewform) (b : ℕ) : ℝ :=
  if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
    (divisorFunction 2 b : ℝ) * (b : ℝ) ^ (-(1 / 2 : ℝ)) else 0

/-- The norm of the dual `n`-sum. -/
noncomputable def dualSumNorm (g h : HolomorphicNewform) (N t : ℝ) (a b : ℕ) (δ e : ℤ) : ℝ :=
  ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff (primitiveTwist h δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        liDualKernel (weight (primitiveTwist h δ)) t
          (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
            ((a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2)) 2
    else 0‖

lemma fixedPrimeWeight_nonneg (g : HolomorphicNewform) (b : ℕ) : 0 ≤ fixedPrimeWeight g b := by
  unfold fixedPrimeWeight; split_ifs <;> positivity

lemma summable_fixedPrimeWeight (g : HolomorphicNewform) : Summable (fixedPrimeWeight g) := by
  classical
  have hsub := summable_divisorFunction_smooth (badPrimes g) (A := 0) le_rfl
  have h2 : Summable ({b : ℕ | 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g}.indicator
      (fun b : ℕ => (divisorFunction 2 b : ℝ) * (1 + Real.log (b : ℝ)) ^ (0 : ℝ) *
        (b : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    (summable_subtype_iff_indicator
      (s := {b : ℕ | 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g})).mp hsub
  refine h2.congr fun b => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.rpow_zero, mul_one, fixedPrimeWeight]

open Classical in
/-- The `b`-sum is at most `∑_b c_b ‖G_b‖`. -/
private lemma norm_fixedPrimeSum_le_tsum (hRP : RamanujanPetersson) (g k : HolomorphicNewform)
    (e : ℤ) (t : ℝ)
    (G : ℕ → ℂ) {BG : ℝ}
    (hG : ∀ b : ℕ, 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) → ‖G b‖ ≤ BG) :
    ‖∑' b : ℕ, (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
        ((normalizedHeckeCoeff k b : ℝ) : ℂ) * quadraticCharacter e (b : ℤ) /
          (b : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * G b
      else 0)‖ ≤ ∑' b, fixedPrimeWeight g b * ‖G b‖ := by
  have hbound : ∀ b : ℕ, ‖(if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
      ((normalizedHeckeCoeff k b : ℝ) : ℂ) * quadraticCharacter e (b : ℤ) /
        (b : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * G b else 0)‖ ≤ fixedPrimeWeight g b *
            ‖G b‖ := by
    intro b
    unfold fixedPrimeWeight
    split_ifs with hb
    · have hb1 : 1 ≤ b := hb.1
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hb.1]
      have hre : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [hre]
      have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP k b hb1
      have h2 := norm_quadraticCharacter_le_one e b
      have hr : 0 < (b : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hbpos _
      have hrr : (b : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (b : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hbpos.le, one_div]
        norm_num
      rw [hrr]
      calc |normalizedHeckeCoeff k b| * ‖quadraticCharacter e (b : ℤ)‖ / (b : ℝ) ^ (1 / 2 : ℝ) *
            ‖G b‖ ≤ (divisorFunction 2 b : ℝ) * 1 / (b : ℝ) ^ (1 / 2 : ℝ) * ‖G b‖ := by gcongr
        _ = (divisorFunction 2 b : ℝ) * (1 / (b : ℝ) ^ (1 / 2 : ℝ)) * ‖G b‖ := by ring
    · simp
  have hsum : Summable (fun b => fixedPrimeWeight g b * ‖G b‖) := by
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (fixedPrimeWeight_nonneg g b)
        (norm_nonneg _))
      (fun b => ?_) ((summable_fixedPrimeWeight g).mul_right (max BG 0))
    by_cases hb : 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
    · exact mul_le_mul_of_nonneg_left ((hG b hb.1 hb.2).trans (le_max_left _ _))
        (fixedPrimeWeight_nonneg g b)
    · have : fixedPrimeWeight g b = 0 := by unfold fixedPrimeWeight; rw [ite_eq_right hb]
      simp [this]
  exact tsum_of_norm_bounded hsum.hasSum hbound

/-- Uniform-in-`b` bound for the dual `n`-sum (for summability). -/
lemma dualSumNorm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ fixedTwistOrbit g, ∀ δ ∈ fixedDiscriminants g, ∀ e : ℤ,
      IsFundamental e → Odd e → Int.gcd e (badProduct g) = 1 → IsFundamental (δ * e) →
      ∀ N t : ℝ, 0 < N → ∀ a : ℕ, 1 ≤ a → a ∣ badProduct g ^ 2 →
      ∀ b : ℕ, 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) →
        dualSumNorm g h N t a b δ e ≤ C * dualNumeratorScale a 1
            (primitiveTwist h δ) |(e : ℝ)| N t := by
  obtain ⟨CN, hCN0, hCN⟩ := norm_dualSum_le hRP g
  refine ⟨CN, hCN0, ?_⟩
  intro h hh δ hδ e he heo hgcd hδe N t hN a ha had b hb hbS
  refine (hCN h hh δ hδ e he heo hgcd hδe N t hN a ha had b hb hbS).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCN0
  unfold dualNumeratorScale
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  have : 0 ≤ 4 * Real.pi ^ 2 * N := by positivity
  nlinarith

/-- Weighted Cauchy–Schwarz for nonnegative series. -/
lemma tsum_mul_sq_le_tsum_mul_tsum {c Y : ℕ → ℝ} (hc : ∀ b, 0 ≤ c b) (hY : ∀ b, 0 ≤ Y b)
    (hs1 : Summable c) (hs2 : Summable (fun b => c b * Y b))
    (hs3 : Summable (fun b => c b * Y b ^ 2)) :
    (∑' b, c b * Y b) ^ 2 ≤ (∑' b, c b) * ∑' b, c b * Y b ^ 2 := by
  have h0 : 0 ≤ ∑' b, c b := tsum_nonneg hc
  have h1 : 0 ≤ ∑' b, c b * Y b ^ 2 := tsum_nonneg fun b => mul_nonneg (hc b) (sq_nonneg _)
  have h := sq_le_four_mul_of_forall_le_mul_add_div (Y := ∑' b, c b * Y b) (P := (∑' b, c b) / 2)
    (Q := (∑' b, c b * Y b ^ 2) / 2) (tsum_nonneg fun b => mul_nonneg (hc b) (hY b))
    (by positivity) (by positivity) ?_
  · linarith
  intro l hl
  have hterm : ∀ b, c b * Y b ≤ l * (c b / 2) + (1 / l) * (c b * Y b ^ 2 / 2) := by
    intro b
    have key : Y b ≤ l / 2 + Y b ^ 2 / (2 * l) := by
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Y b - l)]
    calc c b * Y b ≤ c b * (l / 2 + Y b ^ 2 / (2 * l)) := mul_le_mul_of_nonneg_left key (hc b)
      _ = _ := by field_simp
  have hS : Summable (fun b => l * (c b / 2) + (1 / l) * (c b * Y b ^ 2 / 2)) :=
    ((hs1.div_const 2).mul_left l).add ((hs3.div_const 2).mul_left _)
  calc ∑' b, c b * Y b ≤ ∑' b, (l * (c b / 2) + (1 / l) * (c b * Y b ^ 2 / 2)) :=
        Summable.tsum_le_tsum hterm hs2 hS
    _ = l * ((∑' b, c b) / 2) + (∑' b, c b * Y b ^ 2) / 2 / l := by
        rw [Summable.tsum_add ((hs1.div_const 2).mul_left l) ((hs3.div_const 2).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const]
        ring

/-- The per-discriminant bound from the deleted functional equation, keeping the dual sums. -/
lemma norm_liPolynomialG_le_dualSumNorm (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∀ h ∈ fixedTwistOrbit g, ∀ m : ℤ, IsFundamental m → ∀ δ e : ℤ, δ ∈ fixedDiscriminants g →
      IsFundamental e → Odd e → Nat.Coprime e.natAbs (2 * level g) → m = δ * e →
      ∀ N : ℝ, 0 < N → ∀ t : ℝ,
        ‖liPolynomialG g h m N t‖ ≤ ∑ a ∈ (badProduct g ^ 2).divisors,
          (4 : ℝ) ^ (badPrimes g).card * ∑' b, fixedPrimeWeight g b *
              dualSumNorm g h N t a b δ e := by
  classical
  obtain ⟨CY, hCY0, hCY⟩ := dualSumNorm_le hRP g
  intro h hh m hm δ e hδ he heo hcop hsplit N hN t
  have he0 : e ≠ 0 := IsFundamental.ne_zero he
  have hdvdS : badProduct g ∣ 2 * level g := Nat.prod_primeFactors_dvd _
  have hgcdN : Nat.Coprime e.natAbs (badProduct g) := Nat.Coprime.coprime_dvd_right hdvdS hcop
  have hgcd : Int.gcd e (badProduct g : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hgcdN
  have hecop : IsCoprime e (badProduct g : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [liPolynomialG_eq_dual_sum hRP g h hh hN t hm hδ he hecop hsplit (c := 2) (by norm_num)]
  have hseed : primitiveSeed h δ = primitiveTwist h δ := rfl
  rw [hseed]
  have hq1 : 1 ≤ level (primitiveTwist h δ) := (primitiveTwist h δ).one_le_q
  have hε : ‖primitiveRootNumber (primitiveTwist h δ) e‖ ≤ 1 := by
    rcases primitiveRootNumber_eq_one_or_eq_neg_one (primitiveTwist h δ) e with h1 | h1 <;> simp
        [h1]
  have hX : ‖(((Real.sqrt (level (primitiveTwist h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) : ℝ)) : ℂ) ^
      (-(2 * (t : ℂ) * Complex.I))‖ ≤ 1 := by
    have hpos : 0 < Real.sqrt (level (primitiveTwist h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) := by
      have : 0 < Real.sqrt (level (primitiveTwist h δ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hq1)
      have : 0 < |(e : ℝ)| := abs_pos.mpr (by exact_mod_cast he0)
      positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  refine (norm_mul_mul_sum_div_cpow_mul_le _ _ hε hX ((badProduct g ^ 2).divisors)
    (deletedEulerNumerator g h δ e) (by positivity)
    (fun a => norm_deletedEulerNumerator_le hRP g h δ e a)
    (fun a ha => Nat.pos_of_mem_divisors ha)
    _ (fun a => ∑' b, fixedPrimeWeight g b * dualSumNorm g h N t a b δ e) ?hF t)
  case hF =>
    intro a ha
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have had : a ∣ badProduct g ^ 2 := Nat.dvd_of_mem_divisors ha
    refine (norm_fixedPrimeSum_le_tsum hRP g _ e t _
        (BG := CY * dualNumeratorScale a 1 (primitiveTwist h δ)
      |(e : ℝ)| N t) ?_).trans (le_of_eq ?_)
    · intro b hb hbS
      rw [dualSum_eq g _ e he0 a b ha1 N t 2]
      exact hCY h hh δ hδ e he heo hgcd (hsplit ▸ hm) N t hN a ha1 had b hb hbS
    · refine tsum_congr fun b => ?_
      rw [dualSum_eq g _ e he0 a b ha1 N t 2]
      rfl

/-- The elementary length comparison of the long-length case. -/
lemma max_add_mul_log_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {M E K t : ℝ} (hM : 1 ≤ M) (hE0 : 0 < E)
    (hEM : E ≤ M) (hK0 : 0 ≤ K) (hK : K ≤ c₁ * E * (1 + |t|)) :
    max E 1 + K * Real.log (2 + K / max E 1) ≤
      (1 / Real.log 2 + c₁ * (Real.log (2 + c₁) / Real.log 2 + 1)) * M * (1 + |t|) *
        Real.log (2 + |t|) := by
  set E' := max E 1
  set T := 1 + |t|
  have hT1 : 1 ≤ T := by simp [T]
  have hE'1 : 1 ≤ E' := le_max_right _ _
  have hEE' : E ≤ E' := le_max_left _ _
  have hE'M : E' ≤ M := max_le hEM hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hltpos : 0 < Real.log (2 + |t|) := lt_of_lt_of_le hl2 hlt
  have hKE : K / E' ≤ c₁ * T := by
    rw [div_le_iff₀ (by linarith)]
    calc K ≤ c₁ * E * T := hK
      _ ≤ c₁ * E' * T := by gcongr
      _ = c₁ * T * E' := by ring
  have hlog1 : Real.log (2 + K / E') ≤ Real.log (2 + c₁) + Real.log (2 + |t|) := by
    rw [← Real.log_mul (by linarith) (by linarith [abs_nonneg t])]
    apply Real.log_le_log (by have : 0 ≤ K / E' := div_nonneg hK0 (by linarith); linarith)
    have : c₁ * T ≤ (2 + c₁) * (2 + |t|) - 2 := by
      simp only [T]; nlinarith [abs_nonneg t]
    linarith
  have hlog2 : Real.log (2 + c₁) ≤ Real.log (2 + c₁) / Real.log 2 * Real.log (2 + |t|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlt (Real.log_nonneg (by linarith))
  set L₁ := Real.log (2 + c₁) / Real.log 2
  have hL₁ : 0 ≤ L₁ := div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  have hlog3 : Real.log (2 + K / E') ≤ (L₁ + 1) * Real.log (2 + |t|) := by linarith
  have hlogK0 : 0 ≤ Real.log (2 + K / E') :=
    Real.log_nonneg (by have : 0 ≤ K / E' := div_nonneg hK0 (by linarith); linarith)
  have h1 : K * Real.log (2 + K / E') ≤ c₁ * M * T * ((L₁ + 1) * Real.log (2 + |t|)) := by
    calc K * Real.log (2 + K / E') ≤ (c₁ * E * T) * ((L₁ + 1) * Real.log (2 + |t|)) :=
          mul_le_mul hK hlog3 hlogK0 (by positivity)
      _ ≤ c₁ * M * T * ((L₁ + 1) * Real.log (2 + |t|)) := by gcongr
  have h2 : E' ≤ 1 / Real.log 2 * M * T * Real.log (2 + |t|) := by
    have : M * T * Real.log 2 ≤ M * T * Real.log (2 + |t|) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    calc E' * Real.log 2 ≤ M * Real.log 2 := mul_le_mul_of_nonneg_right hE'M hl2.le
      _ ≤ M * T * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ hl2.le
          nlinarith
      _ ≤ M * T * Real.log (2 + |t|) := this
  calc E' + K * Real.log (2 + K / E') ≤ 1 / Real.log 2 * M * T * Real.log (2 + |t|) +
        c₁ * M * T * ((L₁ + 1) * Real.log (2 + |t|)) := add_le_add h2 h1
    _ = _ := by ring

end AnalyticRankExpDecay

end
