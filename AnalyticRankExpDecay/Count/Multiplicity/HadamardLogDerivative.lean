module

public import AnalyticRankExpDecay.Twists.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons

import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order

import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Existence
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.Primitive.OrderOne
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma

/-!
# Logarithmic derivatives for the multiplicity bound

This file proves the analytic ingredients of the pointwise bound for the analytic rank. The
completion `Λ*_{f,Δ}` of a primitive twist is entire of order one and satisfies a functional
equation, so its Hadamard product gives `Re Λ*'(z)/Λ*(z) = ∑_ζ Re 1/(z - ζ)` for real
`z > 1/2`, the sum running over the zeros with multiplicity. Two explicit estimates complete the
argument: the prime-power sum `2 ∑_p ∑_{m ≥ 1} log p · p^{-2m} < log 2π` and `Γ'(x)/Γ(x) < log x`.

## Main results

* `hasSum_re_logDeriv_primitiveCentralCompletion`: the zero-sum formula for `Re Λ*'/Λ*` on the real
  axis.
* `two_mul_tsum_log_prime_div_pow_lt_log_two_pi`: `2 ∑_p ∑_{m ≥ 1} log p · p^{-2m} < log 2π`.
* `deriv_Gamma_div_Gamma_lt_log`: `Γ'(x)/Γ(x) < log x` for `x > 0`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, proof of Lemma 12.1.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The Hadamard product on the real axis -/

section HadamardProduct

open Complex.Hadamard

/-- `EntireOrderAtMostOne` gives the order bound `EntireOfOrderAtMost 1` used by the Hadamard
factorization. -/
private lemma EntireOrderAtMostOne.entireOfOrderAtMost {F : ℂ → ℂ}
    (hF : EntireOrderAtMostOne F) : EntireOfOrderAtMost 1 F := by
  refine ⟨hF.1, ?_⟩
  intro eps heps
  rcases hF.2 eps heps with ⟨K, hK⟩
  let A : ℝ := max K 1
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hK1 : K ≤ A := le_max_left K 1
  refine ⟨|Real.log A| + A + 1, by positivity, ?_⟩
  intro z
  have hMain : ‖F z‖ ≤ A * Real.exp (A * ‖z‖ ^ (1 + eps)) := by
    calc
      ‖F z‖ ≤ K * Real.exp (K * ‖z‖ ^ (1 + eps)) := hK z
      _ ≤ A * Real.exp (A * ‖z‖ ^ (1 + eps)) := by
        gcongr
  have hfin : A * Real.exp (A * ‖z‖ ^ (1 + eps)) ≤
      Real.exp ((|Real.log A| + A + 1) * (1 + ‖z‖) ^ (1 + eps)) := by
    rw [← Real.exp_log hA0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_exp, Real.exp_log hA0]
    have hbase : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hpow1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (1 + eps) := by
      have h : (1 : ℝ) ^ (1 + eps) ≤ (1 + ‖z‖) ^ (1 + eps) :=
        Real.rpow_le_rpow (by norm_num) hbase (by positivity)
      simpa using h
    have hzpow : ‖z‖ ^ (1 + eps) ≤ (1 + ‖z‖) ^ (1 + eps) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg z]) (by positivity)
    calc
      Real.log A + A * ‖z‖ ^ (1 + eps)
          ≤ |Real.log A| * (1 + ‖z‖) ^ (1 + eps) + A * (1 + ‖z‖) ^ (1 + eps) := by
            exact add_le_add (le_trans (le_abs_self (Real.log A))
              (by simpa using mul_le_mul_of_nonneg_left hpow1 (abs_nonneg (Real.log A))))
              (mul_le_mul_of_nonneg_left hzpow (by positivity))
      _ = (|Real.log A| + A) * (1 + ‖z‖) ^ (1 + eps) := by ring
      _ ≤ (|Real.log A| + A + 1) * (1 + ‖z‖) ^ (1 + eps) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hMain.trans hfin

/-- A point of nonzero analytic order of an entire function is a zero. -/
private lemma eq_zero_of_analyticOrderNatAt_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ζ : ℂ}
    (h : analyticOrderNatAt F ζ ≠ 0) : F ζ = 0 := by
  by_contra hne
  apply h
  have h0 := ((hF.analyticAt ζ).analyticOrderAt_eq_zero).2 hne
  simp [analyticOrderNatAt, h0]

/-- The functional equation `F w = ε F (-w)` makes the multiplicities symmetric. -/
private lemma analyticOrderNatAt_neg_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ε : ℂ} (hε : ε ≠ 0)
    (hFE : ∀ w, F w = ε * F (-w)) (ζ : ℂ) :
    analyticOrderNatAt F (-ζ) = analyticOrderNatAt F ζ := by
  have hfun : F = fun w => ε * F (-w) := funext hFE
  have h1 : analyticOrderNatAt F ζ = analyticOrderNatAt (fun w => F (-w)) ζ := by
    conv_lhs => rw [hfun]
    exact analyticOrderNatAt_fun_const_mul ((hF.comp differentiable_neg).analyticAt ζ) hε
  have h2 : analyticOrderAt (F ∘ fun w : ℂ => -w) ζ = analyticOrderAt F (-ζ) :=
    analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_id.neg) (by simp)
  rw [h1]
  simp only [analyticOrderNatAt]
  rw [← h2]
  rfl

/-- Summing a function of the zeros over the divisor index groups it by the fibres. -/
private lemma hasSum_card_fiberFinset_mul {F : ℂ → ℂ} (g : ℂ → ℝ) {S : ℝ}
    (hS : HasSum (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
      g (divisorZeroIndex₀_val p)) S) :
    HasSum (fun ζ : ℂ => ((divisorZeroIndex₀_fiberFinset F ζ).card : ℝ) * g ζ) S := by
  classical
  let v := fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) => divisorZeroIndex₀_val p
  have h1 : HasSum (fun x : Σ ζ : ℂ, {p // v p = ζ} => g (v x.2.1)) S :=
    (Equiv.sigmaFiberEquiv v).hasSum_iff.mpr hS
  refine h1.sigma (fun ζ => ?_)
  have hfin := divisorZeroIndex₀_fiber_finite F ζ
  have : Fintype {p // v p = ζ} := hfin.fintype
  have hc : ∀ c : {p // v p = ζ}, g (v c.1) = g ζ := fun c => by rw [c.2]
  have this : (divisorZeroIndex₀_fiberFinset F ζ).card = Fintype.card {p // v p = ζ} := by
    unfold divisorZeroIndex₀_fiberFinset
    rw [Set.Finite.card_toFinset]
    rfl
  have h2 : HasSum (fun c : {p // v p = ζ} => g (v c.1)) (∑ c : {p // v p = ζ}, g (v c.1)) :=
    hasSum_fintype _
  have h3 : (∑ c : {p // v p = ζ}, g (v c.1)) = (Fintype.card {p // v p = ζ} : ℝ) * g ζ := by
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h3, ← this] at h2
  exact h2

/-- The fibre over a point has the analytic multiplicity as its size (and is empty over `0`). -/
private lemma card_divisorZeroIndex₀_fiberFinset {F : ℂ → ℂ} (hF : Differentiable ℂ F) (ζ : ℂ) :
    ((divisorZeroIndex₀_fiberFinset F ζ).card : ℝ) =
      if ζ = 0 then 0 else (analyticOrderNatAt F ζ : ℝ) := by
  split_ifs with h0
  · subst h0
    have : divisorZeroIndex₀_fiberFinset F 0 = ∅ := by
      ext p
      simp only [mem_divisorZeroIndex₀_fiberFinset, Finset.notMem_empty, iff_false]
      exact divisorZeroIndex₀_val_ne_zero p
    simp [this]
  · exact_mod_cast divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hF h0

/-- Real logarithmic derivative of an even-up-to-sign entire function of order at most one
whose zeros lie in the strip `|Re| ≤ 1/2`. -/
private theorem hasSum_re_logDeriv_of_functionalEquation {F : ℂ → ℂ}
    (hF : EntireOrderAtMostOne F) {ε : ℂ}
    (hε : ε ≠ 0) (hFE : ∀ w, F w = ε * F (-w)) (hzero : ∀ w, F w = 0 → |w.re| ≤ 1 / 2)
    (z : ℝ) (hz : 1 / 2 < z) :
    HasSum (fun ζ : ℂ => (analyticOrderNatAt F ζ : ℝ) * ((1 : ℂ) / ((z : ℂ) - ζ)).re)
      ((deriv F (z : ℂ) / F (z : ℂ)).re) := by
  classical
  by_cases hF0 : ∀ w, F w = 0
  · have hfun : F = fun _ => 0 := funext hF0
    have hord : ∀ ζ, analyticOrderNatAt F ζ = 0 := by
      intro ζ
      rw [hfun]
      simp [analyticOrderNatAt]
    simp only [hord, Nat.cast_zero, zero_mul, hF0, div_zero, Complex.zero_re]
    exact hasSum_zero
  push Not at hF0
  have hdiff : Differentiable ℂ F := hF.1
  have horder : EntireOfOrderAtMost 1 F := EntireOrderAtMostOne.entireOfOrderAtMost hF
  have hsum : Summable (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
    simpa using horder.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hF0
  have hsum' : Summable (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (1 + 1)) := by simpa using hsum
  obtain ⟨P, hPdeg, hfac⟩ := hadamard_factorization_of_order (by norm_num) hF0 horder
  simp only [Nat.floor_one] at hPdeg hfac
  set m := analyticOrderNatAt F 0 with hm
  set D := divisorCanonicalProduct 1 F (Set.univ : Set ℂ) with hD
  have hfun : F = fun w => (Complex.exp (P.eval w) * w ^ m) * D w := funext hfac
  -- the zeros of the divisor index are zeros of `F`
  have hval_zero : ∀ p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
      F (divisorZeroIndex₀_val p) = 0 := by
    intro p
    apply eq_zero_of_analyticOrderNatAt_ne_zero hdiff
    have hc := card_divisorZeroIndex₀_fiberFinset hdiff (divisorZeroIndex₀_val p)
    rw [ite_eq_right (divisorZeroIndex₀_val_ne_zero p)] at hc
    have hmem : p ∈ divisorZeroIndex₀_fiberFinset F (divisorZeroIndex₀_val p) := by simp
    have hpos : 0 < (divisorZeroIndex₀_fiberFinset F (divisorZeroIndex₀_val p)).card :=
      Finset.card_pos.mpr ⟨p, hmem⟩
    intro h0
    rw [h0, Nat.cast_zero] at hc
    have : ((divisorZeroIndex₀_fiberFinset F (divisorZeroIndex₀_val p)).card : ℝ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    exact this hc
  have hval_re : ∀ p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
      |(divisorZeroIndex₀_val p).re| ≤ 1 / 2 := fun p => hzero _ (hval_zero p)
  -- the logarithmic derivative formula away from the strip
  have hLD : ∀ w : ℂ, 1 / 2 < |w.re| →
      logDeriv F w = P.derivative.eval w + (m : ℂ) / w +
        ∑' p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
          (1 / (w - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
      linarith
    have hne : ∀ p : divisorZeroIndex₀ F (Set.univ : Set ℂ), w ≠ divisorZeroIndex₀_val p := by
      intro p hp
      have := hval_re p
      rw [← hp] at this
      linarith
    have hDne : D w ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 F hsum' hne
    have hDdiff : DifferentiableAt ℂ D w :=
      (differentiableOn_divisorCanonicalProduct_univ 1 F hsum' w (Set.mem_univ _)).differentiableAt
        Filter.univ_mem
    have hE : logDeriv (fun w => Complex.exp (P.eval w)) w = P.derivative.eval w := by
      rw [logDeriv_apply, ((P.hasDerivAt w).cexp).deriv]
      field_simp
    have hPow : logDeriv (fun w : ℂ => w ^ m) w = (m : ℂ) / w := by
      rw [logDeriv_apply, (hasDerivAt_pow m w).deriv]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0]
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk]
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
    have hF' : logDeriv F w = logDeriv (fun x => (Complex.exp (P.eval x) * x ^ m) * D x) w :=
      congrArg (fun G => logDeriv G w) hfun
    have h1 : logDeriv (fun x => (Complex.exp (P.eval x) * x ^ m) * D x) w =
        logDeriv (fun x => Complex.exp (P.eval x) * x ^ m) w + logDeriv D w :=
      logDeriv_mul w (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hw0)) hDne
        (by fun_prop) hDdiff
    have h2 : logDeriv (fun x => Complex.exp (P.eval x) * x ^ m) w =
        logDeriv (fun x => Complex.exp (P.eval x)) w + logDeriv (fun x : ℂ => x ^ m) w :=
      logDeriv_mul w (Complex.exp_ne_zero _) (pow_ne_zero _ hw0) (by fun_prop) (by fun_prop)
    rw [hF', h1, h2]
    rw [hE, hPow, hD, logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hsum hne]
  -- the derivative of the exponent polynomial is constant
  have hPconst : ∀ w : ℂ, P.derivative.eval w = P.derivative.eval 0 := by
    have hnat : P.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hPdeg
    have hd : P.derivative.natDegree ≤ 0 := by
      have := Polynomial.natDegree_derivative_le P
      omega
    intro w
    rw [Polynomial.eq_C_of_natDegree_le_zero hd]
    simp
  have hFz : ∀ w : ℂ, 1 / 2 < |w.re| → F w ≠ 0 := fun w hw h => by linarith [hzero w h]
  -- the functional equation for the logarithmic derivative
  have hLDneg : ∀ w : ℂ, 1 / 2 < |w.re| → logDeriv F (-w) = -logDeriv F w := by
    intro w hw
    have hdF : HasDerivAt F (ε * (deriv F (-w) * -1)) w := by
      have h1 : HasDerivAt (fun x => F (-x)) (deriv F (-w) * -1) w :=
        (hdiff (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
      have h2 := h1.const_mul ε
      convert h2 using 1
      exact funext hFE
    have hne : F (-w) ≠ 0 := hFz (-w) (by simpa using hw)
    rw [logDeriv_apply, logDeriv_apply, hdF.deriv, hFE w]
    field_simp
  have hnotval : ∀ w : ℂ, 1 / 2 < |w.re| →
      ∀ p : divisorZeroIndex₀ F (Set.univ : Set ℂ), w ≠ divisorZeroIndex₀_val p := by
    intro w hw p hp
    have := hval_re p
    rw [← hp] at this
    linarith
  -- summability of the real parts `Re (1/ζ)`
  have hQ : Summable (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
      (1 / divisorZeroIndex₀_val p).re) := by
    refine Summable.of_norm_bounded hsum (fun p => ?_)
    have hv0 := divisorZeroIndex₀_val_ne_zero p
    have hn : 0 < ‖divisorZeroIndex₀_val p‖ := norm_pos_iff.mpr hv0
    rw [Real.norm_eq_abs, one_div, Complex.inv_re, abs_div, Complex.normSq_eq_norm_sq,
      abs_of_pos (show (0 : ℝ) < ‖divisorZeroIndex₀_val p‖ ^ 2 by positivity), inv_pow,
      div_eq_mul_inv]
    have := hval_re p
    calc |(divisorZeroIndex₀_val p).re| * (‖divisorZeroIndex₀_val p‖ ^ 2)⁻¹
        ≤ 1 * (‖divisorZeroIndex₀_val p‖ ^ 2)⁻¹ := by gcongr; linarith
      _ = (‖divisorZeroIndex₀_val p‖ ^ 2)⁻¹ := one_mul _
  set TQ := ∑' p : divisorZeroIndex₀ F (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re
    with hTQ
  have hR : ∀ w : ℂ, 1 / 2 < |w.re| →
      HasSum (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
        (1 / (w - divisorZeroIndex₀_val p)).re)
      ((∑' p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
        (1 / (w - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)).re - TQ) := by
    intro w hw
    have hT := (summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum
      (hnotval w hw)).hasSum
    have hTre := Complex.reCLM.hasSum hT
    have := hTre.sub hQ.hasSum
    convert this using 1
    · funext p
      simp [Complex.add_re]
    · simp [hTQ]
  have hzw : 1 / 2 < |((z : ℂ)).re| := by
    rw [Complex.ofReal_re, abs_of_pos (by linarith)]
    exact hz
  have hzw' : 1 / 2 < |(-(z : ℂ)).re| := by
    rw [Complex.neg_re, abs_neg]
    exact hzw
  set A := (∑' p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
        (1 / ((z : ℂ) - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)).re - TQ with hA
  set B := (∑' p : divisorZeroIndex₀ F (Set.univ : Set ℂ),
        (1 / (-(z : ℂ) - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p)).re - TQ
    with hB
  have hRA := hR (z : ℂ) hzw
  have hRB := hR (-(z : ℂ)) hzw'
  have hRB' : HasSum (fun p : divisorZeroIndex₀ F (Set.univ : Set ℂ) =>
      (1 / ((z : ℂ) + divisorZeroIndex₀_val p)).re) (-B) := by
    convert hRB.neg using 1
    funext p
    rw [show -(z : ℂ) - divisorZeroIndex₀_val p = -((z : ℂ) + divisorZeroIndex₀_val p) by ring,
      div_neg, Complex.neg_re, neg_neg]
  -- regroup by zeros, and use the symmetry of the multiplicities
  have hWA := hasSum_card_fiberFinset_mul (F := F) (fun ζ => (1 / ((z : ℂ) - ζ)).re) hRA
  have hWB := hasSum_card_fiberFinset_mul (F := F) (fun ζ => (1 / ((z : ℂ) + ζ)).re) hRB'
  have hWsymm : ∀ ζ : ℂ, ((divisorZeroIndex₀_fiberFinset F (-ζ)).card : ℝ) =
      ((divisorZeroIndex₀_fiberFinset F ζ).card : ℝ) := by
    intro ζ
    rw [card_divisorZeroIndex₀_fiberFinset hdiff, card_divisorZeroIndex₀_fiberFinset hdiff,
        analyticOrderNatAt_neg_eq hdiff hε hFE ζ]
    simp only [neg_eq_zero]
  have hWB' : HasSum (fun ζ : ℂ => ((divisorZeroIndex₀_fiberFinset F ζ).card : ℝ) *
      (1 / ((z : ℂ) - ζ)).re) (-B) := by
    have := (Equiv.neg ℂ).hasSum_iff.mpr hWB
    convert this using 1
    funext ζ
    simp only [Function.comp, Equiv.neg_apply]
    rw [hWsymm ζ, sub_eq_add_neg]
  have hAB : A = -B := hWA.unique hWB'
  -- real parts of the logarithmic derivative at `z` and `-z`
  have hLz := congrArg Complex.re (hLD (z : ℂ) hzw)
  have hLnz := congrArg Complex.re (hLD (-(z : ℂ)) hzw')
  rw [hLDneg (z : ℂ) hzw, Complex.neg_re] at hLnz
  simp only [Complex.add_re] at hLz hLnz
  rw [hPconst] at hLz hLnz
  have hmnz : ((m : ℂ) / -(z : ℂ)).re = -((m : ℂ) / (z : ℂ)).re := by
    rw [div_neg, Complex.neg_re]
  have hmz : ((m : ℂ) / (z : ℂ)).re = (m : ℝ) * ((1 : ℂ) / ((z : ℂ) - 0)).re := by
    rw [sub_zero, show ((m : ℂ) / (z : ℂ)) = (((m : ℝ) / z : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / (z : ℂ) = ((1 / z : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.ofReal_re]
    ring
  have hval : (deriv F (z : ℂ) / F (z : ℂ)).re =
      A + (m : ℝ) * ((1 : ℂ) / ((z : ℂ) - 0)).re := by
    rw [← logDeriv_apply]
    linarith
  rw [hval]
  have hfinal := hWA.add (hasSum_ite_eq (0 : ℂ) ((m : ℝ) * ((1 : ℂ) / ((z : ℂ) - 0)).re))
  convert hfinal using 1
  funext ζ
  rw [card_divisorZeroIndex₀_fiberFinset hdiff ζ]
  by_cases h0 : ζ = 0
  · subst h0
    simp [hm]
  · simp [h0]

/-- `χ_1(p) = 1` at odd primes. -/
private lemma quadraticCharacter_one_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    quadraticCharacter 1 (p : ℤ) = 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hndvd : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have h1 : p = 1 := by exact_mod_cast this
    exact hp.ne_one h1
  unfold quadraticCharacter
  rw [ite_eq_right hp0, ite_eq_right (by omega), one_mul, Int.natAbs_natCast, hp.factorization,
    Finsupp.prod_single_index (by simp)]
  simp [kroneckerLocal, hp2, hndvd]

private lemma isFundamental_one : IsFundamental 1 :=
  Or.inl ⟨one_ne_zero, squarefree_one, by decide⟩

/-- The primitive twist by the trivial discriminant `1` is the form itself. -/
private lemma primitiveTwist_one (h : HolomorphicNewform) :
    primitiveTwist h 1 = h := by
  have htw : IsQuadraticTwist h h 1 := by
    refine ⟨rfl, fun p hp hnd => ?_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnd (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 2) _) _) _)
    rw [quadraticCharacter_one_prime hp hp2, mul_one]
  obtain ⟨h', -, huniq⟩ := existsUnique_isQuadraticTwist h 1 isFundamental_one
  have hex : ∃ g, IsQuadraticTwist h g 1 := ⟨h, htw⟩
  unfold primitiveTwist
  rw [dite_eq_left hex, huniq _ hex.choose_spec, huniq _ htw]

/-- The completion of the twist `g ⊗ χ_Δ` is the completion of that newform at `Δ = 1`. -/
private lemma primitiveCentralCompletion_eq_primitiveTwist_one
    (g : HolomorphicNewform) (Δ : ℤ) :
    primitiveCentralCompletion g Δ = primitiveCentralCompletion (primitiveTwist g Δ) 1 := by
  funext w
  unfold primitiveCentralCompletion
  simp only [primitiveTwist_one, weight_primitiveTwist]
  rw [primitiveTwist_one (primitiveTwist g Δ)]

end HadamardProduct

/-- **Real logarithmic derivative of the completion.** For every newform `f`, every integer `Δ`
(the actual primitive twist `(f ⊗ χ_Δ)^new`), and every real `z > 1/2`, the series
`∑_ζ Re (1 / (z - ζ))` over the zeros `ζ` of `Λ*_{f,Δ}`, each counted with its multiplicity
(`analyticOrderNatAt`), converges (to the sum, as a family indexed by `ℂ`) and its sum is
`Re (Λ*_{f,Δ}'(z) / Λ*_{f,Δ}(z))`. -/
theorem hasSum_re_logDeriv_primitiveCentralCompletion (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (Δ : ℤ) (z : ℝ)
    (hz : 1 / 2 < z) :
    HasSum
      (fun ζ : ℂ => (analyticOrderNatAt (primitiveCentralCompletion f Δ) ζ : ℝ) *
        ((1 : ℂ) / ((z : ℂ) - ζ)).re)
      ((deriv (primitiveCentralCompletion f Δ) (z : ℂ) /
        primitiveCentralCompletion f Δ (z : ℂ)).re) := by
  rw [primitiveCentralCompletion_eq_primitiveTwist_one f Δ]
  have hε : primitiveRootNumber (primitiveTwist f Δ) 1 ≠ 0 := by
    rcases primitiveRootNumber_eq_one_or_eq_neg_one (primitiveTwist f Δ) 1 with e | e <;> rw [e] <;>
      norm_num
  exact hasSum_re_logDeriv_of_functionalEquation
    (entireOrderAtMostOne_primitiveCentralCompletion (primitiveTwist f Δ) 1) hε
    (primitiveCentralCompletion_eq_primitiveRootNumber_mul (primitiveTwist f Δ) 1)
    (fun w hw => primitiveCentralCompletion_zero_re_le hRP (primitiveTwist f Δ) hw) z hz

/-! ### The prime-power sum -/

section PrimeLogSum

open Set MeasureTheory

/-- The logarithm of three exceeds one. -/
private theorem one_lt_log_three : (1:ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three

/-- The logarithmic square-denominator function decreases beyond three. -/
private theorem antitoneOn_log_div_sq : AntitoneOn (fun t : ℝ => Real.log t/t^2) (Set.Ici 3) := by
  have hd (t : ℝ) (ht : 3 ≤ t) :
      HasDerivAt (fun u : ℝ => Real.log u/u^2) ((1-2*Real.log t)/t^3) t := by
    have ht0 : t ≠ 0 := by linarith
    convert (Real.hasDerivAt_log ht0).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht0) using 1
        <;> try rfl
    dsimp only [id_eq, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
  · apply (Real.continuousOn_log.mono
      (fun t ht => by change t ≠ 0; have := ht; simp only [Set.mem_Ici] at this; linarith)).div
      (continuousOn_id.pow 2)
    intro t ht
    change t^2 ≠ 0
    exact pow_ne_zero 2 (by have := ht; simp only [Set.mem_Ici] at this; linarith)
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht3 : 3 ≤ t := interior_subset ht
    rw [(hd t ht3).deriv]
    have hl : 1 ≤ Real.log t := one_lt_log_three.le.trans (Real.log_le_log (by norm_num) ht3)
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Integral of the logarithmic reciprocal square along the odd-number progression. -/
private theorem odd_log_integral_le {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, Real.log (2*t+3)/(2*t+3)^2) ≤ (Real.log 3+1)/6 := by
  let H : ℝ → ℝ := fun t => -(Real.log (2*t+3)+1)/(2*(2*t+3))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt H (Real.log (2*t+3)/(2*t+3)^2) t := by
    have ht0 : 0 < 2*t+3 := by linarith [ht.1]
    have hg := ((hasDerivAt_id t).const_mul 2).add_const 3
    have hh := (((hg.log ht0.ne').add_const 1).neg).div (hg.const_mul 2)
        (by positivity : 2*(2*t+3) ≠ 0)
    convert hh using 1 <;> try rfl
    dsimp only [id_eq, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ => Real.log (2*t+3)/(2*t+3)^2) (Set.Icc 0 T) := by
    apply ContinuousOn.div
    · apply Real.continuousOn_log.comp (by fun_prop)
      intro t ht
      change 2*t+3 ≠ 0
      linarith [ht.1]
    · fun_prop
    · intro t ht
      change (2*t+3)^2 ≠ 0
      apply pow_ne_zero
      linarith [ht.1]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [Set.uIcc_of_le hT] using ht))
        (hc.intervalIntegrable_of_Icc hT (μ := MeasureTheory.volume))
  rw [he]
  have hH : H T ≤ 0 := by
    dsimp [H]
    apply div_nonpos_of_nonpos_of_nonneg
    · have := Real.log_nonneg (show 1 ≤ 2*T+3 by linarith)
      linarith
    · positivity
  have hH0 : H 0 = -(Real.log 3+1)/6 := by simp [H]; ring
  rw [hH0]
  linarith

/-- Uniform finite bound for logarithmic reciprocal squares on odd integers at least three. -/
private theorem odd_log_sum_le (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log (2*(n:ℝ)+3)/(2*(n:ℝ)+3)^2) ≤
      Real.log 3/9 + (Real.log 3+1)/6 := by
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := one_lt_log_three
    positivity
  | succ N =>
    have ha : AntitoneOn (fun t : ℝ => Real.log (2*t+3)/(2*t+3)^2) (Set.Icc 0 (0+(N:ℝ))) := by
      intro t ht u hu htu
      apply antitoneOn_log_div_sq
      · change 3 ≤ 2*t+3; linarith [ht.1]
      · change 3 ≤ 2*u+3; linarith [hu.1]
      · linarith
    have hh := ha.sum_le_integral
    simp only [zero_add] at hh
    have hb := hh.trans (odd_log_integral_le (Nat.cast_nonneg N))
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_add, show (3:ℝ)^2=9 by norm_num]
    linarith

/-- Local reciprocal quadratic denominators are bounded by reciprocal squares. -/
private theorem log_div_sq_sub_one_le {t : ℝ} (ht : 3 ≤ t) :
    Real.log t/(t^2-1) ≤ (9/8:ℝ)*(Real.log t/t^2) := by
  have ht0 : 0 < t := by linarith
  have hsq : 9 ≤ t^2 := by nlinarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < t^2-1)).mpr
  have ht2 : 0 < t^2 := by positivity
  apply (mul_le_mul_iff_left₀ ht2).mp
  field_simp
  nlinarith [mul_nonneg hlog (show 0 ≤ t^2-9 by linarith)]

/-- Explicit bound for every finite prime logarithmic sum. -/
private theorem prime_log_finite_nat (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, Real.log (p:ℝ)/((p:ℝ)^2-1)) ≤
      Real.log 2/3 + (5/16:ℝ)*Real.log 3 + 3/16 := by
  classical
  let N := S.sup id + 1
  let U := (Finset.range N).image (fun n : ℕ => 2*n+3)
  have hsub : S ⊆ insert 2 U := by
    intro p hp
    rcases (hS p hp).eq_two_or_odd with h2 | ho
    · simp [h2]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨(p-3)/2, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
        dsimp [N]
        omega
      · have h2 := (hS p hp).two_le
        omega
  have h2U : 2 ∉ U := by
    intro h
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp h
    omega
  have hpU (p : ℕ) (hp : p ∈ insert 2 U) : 2 ≤ p := by
    rcases Finset.mem_insert.mp hp with h | h
    · omega
    · obtain ⟨n,hn,he⟩ := Finset.mem_image.mp h
      omega
  have hsum : (∑ p ∈ S, Real.log (p:ℝ)/((p:ℝ)^2-1)) ≤
      ∑ p ∈ insert 2 U, Real.log (p:ℝ)/((p:ℝ)^2-1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hnp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpU p hp
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  rw [Finset.sum_insert h2U] at hsum
  have heq : (∑ p ∈ U, Real.log (p:ℝ)/((p:ℝ)^2-1)) =
      ∑ n ∈ Finset.range N, Real.log (2*(n:ℝ)+3)/((2*(n:ℝ)+3)^2-1) := by
    dsimp [U]
    rw [Finset.sum_image (by intros a ha b hb hab; dsimp only at hab; omega)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [heq] at hsum
  have hh := Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => log_div_sq_sub_one_le
        (show (3:ℝ) ≤ 2*(n:ℝ)+3 by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  rw [← Finset.mul_sum] at hh
  have hb := mul_le_mul_of_nonneg_left (odd_log_sum_le N) (by norm_num : (0:ℝ) ≤ 9/8)
  norm_num only [Nat.cast_ofNat, show (2:ℝ)^2-1=3 by norm_num] at hsum
  linarith

/-- The logarithmic prime sum converges absolutely in its positive real form. -/
private theorem prime_log_summable :
    Summable (fun p : Nat.Primes => Real.log (p:ℕ)/(((p:ℕ):ℝ)^2-1)) := by
  apply summable_of_sum_le (c := Real.log 2/3 + (5/16:ℝ)*Real.log 3 + 3/16)
  · intro p
    have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · intro S
    have hh := prime_log_finite_nat (S.image (fun p : Nat.Primes => (p:ℕ))) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact q.property)
    rw [Finset.sum_image (by intros a ha b hb hab; exact Subtype.ext hab)] at hh
    exact hh

/-- Uniform bound for the full logarithmic prime sum. -/
private theorem prime_log_tsum_le :
    (∑' p : Nat.Primes, Real.log (p:ℕ)/(((p:ℕ):ℝ)^2-1)) ≤
      Real.log 2/3 + (5/16:ℝ)*Real.log 3 + 3/16 := by
  apply prime_log_summable.tsum_le_of_sum_le
  intro S
  have hh := prime_log_finite_nat (S.image (fun p : Nat.Primes => (p:ℕ))) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact q.property)
  rw [Finset.sum_image (by intros a ha b hb hab; exact Subtype.ext hab)] at hh
  exact hh

/-- Summation of the positive prime-power geometric progression. -/
private theorem prime_power_log_sum (p : Nat.Primes) :
    (∑' m : ℕ, Real.log (p:ℕ)*(((p:ℕ):ℝ)^2)⁻¹^(m+1)) =
      Real.log (p:ℕ)/(((p:ℕ):ℝ)^2-1) := by
  have hp : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.property.two_le
  have hp0 : (0:ℝ) < (p:ℕ) := by linarith
  have hr0 : (0:ℝ) ≤ (((p:ℕ):ℝ)^2)⁻¹ := by positivity
  have hr1 : (((p:ℕ):ℝ)^2)⁻¹ < (1:ℝ) := (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
  rw [tsum_mul_left]
  simp_rw [pow_succ ((((p:ℕ):ℝ)^2)⁻¹), tsum_mul_right]
  rw [tsum_geometric_of_lt_one hr0 hr1]
  field_simp

end PrimeLogSum

/-- `∑_{m ≥ 1} log p · p^{-2m} = log p / (p² - 1)`. -/
theorem tsum_log_div_pow_two_mul_eq (p : Nat.Primes) :
    (∑' m : ℕ, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ (2 * (m + 1))) =
      Real.log (p:ℕ)/(((p:ℕ):ℝ)^2-1) := by
  rw [← prime_power_log_sum p]
  congr 1
  funext m
  rw [div_eq_mul_inv, pow_mul, inv_pow]

/-- **Explicit logarithmic Euler-product bound.**
`2 ∑_p ∑_{m ≥ 1} (log p) p^{-2m} < log (2π)`; the double series is nonnegative and convergent. -/
theorem two_mul_tsum_log_prime_div_pow_lt_log_two_pi :
    Summable (fun p : Nat.Primes => ∑' m : ℕ, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ (2 * (m + 1))) ∧
      2 * ∑' p : Nat.Primes, ∑' m : ℕ, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ (2 * (m + 1)) <
        Real.log (2 * Real.pi) := by
  simp_rw [tsum_log_div_pow_two_mul_eq]
  refine ⟨prime_log_summable, ?_⟩
  have hb := prime_log_tsum_le
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 := one_lt_log_three
  have hpi : Real.log 3 < Real.log Real.pi := Real.log_lt_log (by norm_num) Real.pi_gt_three
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_pos.ne']
  linarith

/-- **Logarithmic derivative of gamma.** For every real `x > 0`, `Γ'(x) / Γ(x) < log x`. -/
theorem deriv_Gamma_div_Gamma_lt_log (x : ℝ) (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x < Real.log x := by
  set L : ℝ → ℝ := Real.log ∘ Real.Gamma with hLdef
  have hconv := Real.convexOn_log_Gamma
  have hG : ∀ y : ℝ, 0 < y → L (y + 1) = Real.log y + L y := by
    intro y hy
    simp only [hLdef, Function.comp_apply, Real.Gamma_add_one hy.ne']
    rw [Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  have hmid : L (x + 3 / 2) ≤ (1 / 2 : ℝ) * L (x + 1) + (1 / 2 : ℝ) * L (x + 2) := by
    have h := hconv.2 (show x + 1 ∈ Set.Ioi (0 : ℝ) from by simp; linarith)
      (show x + 2 ∈ Set.Ioi (0 : ℝ) from by simp; linarith)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (1 / 2 : ℝ) * (x + 1) + 1 / 2 * (x + 2) = x + 3 / 2 := by ring
    rwa [e] at h
  have h32 : L (x + 3 / 2) = Real.log (x + 1 / 2) + L (x + 1 / 2) := by
    have := hG (x + 1 / 2) (by linarith)
    rw [show x + 1 / 2 + 1 = x + 3 / 2 by ring] at this
    exact this
  have h2 : L (x + 2) = Real.log (x + 1) + L (x + 1) := by
    have := hG (x + 1) (by linarith)
    rw [show x + 1 + 1 = x + 2 by ring] at this
    exact this
  have h1 := hG x hx
  have hstrict : Real.log x + Real.log (x + 1) < 2 * Real.log (x + 1 / 2) := by
    rw [← Real.log_mul hx.ne' (by linarith), two_mul,
      ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_lt_log (by positivity) (by nlinarith)
  have hslope : 2 * (L (x + 1 / 2) - L x) < Real.log x := by linarith
  have hGpos := Real.Gamma_pos_of_pos hx
  have hdiff : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro m h
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hder : HasDerivAt L (deriv Real.Gamma x / Real.Gamma x) x :=
    hdiff.hasDerivAt.log hGpos.ne'
  have hle := hconv.le_slope_of_hasDerivAt (show x ∈ Set.Ioi (0 : ℝ) from hx)
    (show x + 1 / 2 ∈ Set.Ioi (0 : ℝ) from by simp; linarith) (by linarith) hder
  rw [slope_def_field, show x + 1 / 2 - x = 1 / 2 by ring] at hle
  have : (L (x + 1 / 2) - L x) / (1 / 2) = 2 * (L (x + 1 / 2) - L x) := by ring
  linarith

end AnalyticRankExpDecay

end
