module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.SecondMoment.LiInflation
import AnalyticRankExpDecay.SecondMoment.SquarefreeFrequencies
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The induction contraction for the Li moments

This file proves the contraction step of Li's induction on the length of the moments
`B_h(M, N, t)` (the induction step of Li's proof of Proposition 3.2, with the bounds of Li's
Lemma 5.4). The inflation inequality `liMoment_le_inflation` bounds
`B_h(M, N, t)` by the moment at an inflated length plus two corrections over prime intervals;
the inflated moment is bounded by `integerLiMoment_inflated_le`, and the corrections by the
weak-range hypotheses `WeakLiRange` and `WeakLiLengthRange` at smaller lengths, the prime
weights being controlled by an explicit Chebyshev constant. A scalar comparison then gives the
contracted bound with the factor `A^{-1/15} + A^{-1/3}`, first at `A' = max A A_g` and then for
every `A ≥ 100`, the inflation threshold `A_g` being absorbed into the constant.

## Main results

* `exists_liMoment_le_of_weakLiRange`: under `WeakLiRange g A₀ j` and `WeakLiLengthRange g A₀ M l`,
  `B_h(M, N, t) ≤ C_g (A^{-1/15} + A^{-1/3}) A₀ (1 + |t|)² {M + N log(2 + N/M)}`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  proof of Proposition 3.2 (§5), with the bounds of Lemma 5.4.
-/

@[expose] public section

namespace AnalyticRankExpDecay

private lemma le_inflationParameter {A M N : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    A ≤ inflationParameter A M N t := by
  have hT : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hv : 1 ≤ (max 1 (N / M)) ^ 2 := one_le_pow₀ (le_max_left _ _)
  unfold inflationParameter
  have hAT : A ≤ A * (1 + |t|) ^ 3 := le_mul_of_one_le_right hA hT
  exact hAT.trans (le_mul_of_one_le_right (by positivity) hv)

private lemma inflationParameter_pos {A M N : ℝ} (hA : 0 < A) (t : ℝ) :
    0 < inflationParameter A M N t := by
  unfold inflationParameter
  have hT : 0 < (1 + |t|) ^ 3 := pow_pos (by linarith [abs_nonneg t]) _
  have hv0 : 0 < max 1 (N / M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv : 0 < (max 1 (N / M)) ^ 2 := pow_pos hv0 _
  exact mul_pos (mul_pos hA hT) hv

private lemma sqrt_inflation_product {A T v : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hv : 0 ≤ v) :
    Real.sqrt (A * T ^ 3 * v ^ 2) = A ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * v := by
  rw [Real.sqrt_eq_rpow]
  rw [Real.mul_rpow (mul_nonneg hA (pow_nonneg hT 3)) (sq_nonneg v)]
  rw [Real.mul_rpow hA (pow_nonneg hT 3)]
  rw [← Real.rpow_natCast T 3, ← Real.rpow_natCast v 2]
  rw [← Real.rpow_mul hT, ← Real.rpow_mul hv]
  norm_num

private lemma li_inflation_inverse_sqrt {A M N : ℝ} (hA : 1 ≤ A) (t : ℝ) :
    (Real.sqrt (inflationParameter A M N t))⁻¹ ≤ A ^ (-(1 / 3) : ℝ) := by
  have hA0 : 0 < A := by linarith
  calc
    _ ≤ (Real.sqrt A)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hA0)
      (Real.sqrt_le_sqrt (le_inflationParameter hA0.le t))
    _ = A ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA0.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

private lemma weakLiRange_mono (g : HolomorphicNewform) {C D Mstar : ℝ}
    (hCD : C ≤ D) (h : WeakLiRange g C Mstar) : WeakLiRange g D Mstar := by
  intro f hf M hM hMstar N hN t
  have hM0 : 0 < M := by linarith
  have hlog : 0 ≤ Real.log (2 + N / M) := Real.log_nonneg (by linarith [div_pos hN hM0])
  apply (h f hf M hM hMstar N hN t).trans
  have hp : 0 ≤ (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCD hp

private lemma weakLiLengthRange_mono (g : HolomorphicNewform) {C D M Nstar : ℝ}
    (hM : 0 < M) (hCD : C ≤ D)
    (h : WeakLiLengthRange g C M Nstar) : WeakLiLengthRange g D M Nstar := by
  intro f hf N hN hNstar t
  have hlog : 0 ≤ Real.log (2 + N / M) :=
    Real.log_nonneg (by linarith [div_pos hN hM])
  apply (h f hf N hN hNstar t).trans
  have hp : 0 ≤ (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCD hp

private lemma li_length_log_envelope {r : ℝ} (hr : 0 ≤ r) :
    max 1 r * (1 + Real.log (max 1 r)) ≤
      (1 + (Real.log 2)⁻¹) * (1 + r * Real.log (2 + r)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
  by_cases hr1 : r ≤ 1
  · rw [max_eq_left hr1, Real.log_one]
    nlinarith [mul_nonneg hr hlog, mul_nonneg hc (mul_nonneg hr hlog)]
  · have h1r : 1 ≤ r := le_of_not_ge hr1
    rw [max_eq_right h1r]
    have hlr : Real.log r ≤ Real.log (2 + r) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl2 : Real.log 2 ≤ Real.log (2 + r) := Real.log_le_log (by norm_num) (by linarith)
    have hi : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 + r) := by
      calc
        1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hl2 hc
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hlr),
      mul_nonneg hr (sub_nonneg.mpr hi)]

private lemma li_log_inflation_split {A T v : ℝ} (hA : 0 < A) (hT : 0 < T) (hv : 0 < v) :
    Real.log (A * T ^ 3 * v ^ 2) = Real.log A + 3 * Real.log T + 2 * Real.log v := by
  rw [Real.log_mul (mul_pos hA (pow_pos hT 3)).ne' (pow_pos hv 2).ne',
    Real.log_mul hA.ne' (pow_pos hT 3).ne', Real.log_pow, Real.log_pow]
  norm_num

private lemma li_log_inflation_bound {A T v a b : ℝ} (hA : 1 ≤ A) (hT : 1 ≤ T)
    (hv : 1 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    Real.log (A * T ^ 3 * v ^ 2) ≤ (1 / a + 3 / b + 2) * A ^ a * T ^ b * (1 + Real.log v) := by
  have hA0 : 0 < A := by linarith
  have hT0 : 0 < T := by linarith
  have hv0 : 0 < v := by linarith
  have hAp : 1 ≤ A ^ a := Real.one_le_rpow hA ha.le
  have hTp : 1 ≤ T ^ b := Real.one_le_rpow hT hb.le
  have hlv : 0 ≤ Real.log v := Real.log_nonneg hv
  have hla := Real.log_le_rpow_div hA0.le ha
  have hlt := Real.log_le_rpow_div hT0.le hb
  have hprod : 1 ≤ A ^ a * T ^ b := by nlinarith
  have hfac : 1 ≤ 1 + Real.log v := by linarith
  have h1a : 0 ≤ 1 / a := by positivity
  have h3b : 0 ≤ 3 / b := by positivity
  rw [li_log_inflation_split hA0 hT0 hv0]
  have hAl : Real.log A ≤ (1 / a) * A ^ a * T ^ b * (1 + Real.log v) := by
    calc
      _ ≤ (1 / a) * A ^ a := by simpa [div_eq_mul_inv, mul_comm] using hla
      _ ≤ (1 / a) * A ^ a * T ^ b := le_mul_of_one_le_right (by positivity) hTp
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac
  have hTl : 3 * Real.log T ≤ (3 / b) * A ^ a * T ^ b * (1 + Real.log v) := by
    calc
      _ ≤ (3 / b) * T ^ b := by
        simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hlt (by norm_num : (0 : ℝ) ≤ 3)
      _ ≤ (3 / b) * A ^ a * T ^ b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hAp) (by positivity : 0 ≤ (3 / b) * T ^ b)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hfac
  have hvl : 2 * Real.log v ≤ 2 * A ^ a * T ^ b * (1 + Real.log v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (by positivity : 0 ≤ 1 + Real.log v)]
  nlinarith

private lemma li_zero_scalar_bound {A T r : ℝ} (hA : 1 ≤ A) (hT : 1 ≤ T) (hr : 0 ≤ r) :
    A ^ (1 / 2 : ℝ) * T ^ (7 / 4 : ℝ) * max 1 r * Real.log (A * T ^ 3 * (max 1 r) ^ 2) ≤
      (24 * (1 + (Real.log 2)⁻¹)) * A ^ (3 / 5 : ℝ) * T ^ 2 * (1 + r * Real.log (2 + r)) := by
  have hA0 : 0 < A := by linarith
  have hT0 : 0 < T := by linarith
  have hv : 1 ≤ max 1 r := le_max_left _ _
  have hlog := li_log_inflation_bound hA hT hv (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 4)
  norm_num at hlog
  have hAp : A ^ (1 / 2 : ℝ) * A ^ (1 / 10 : ℝ) = A ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hA0]
    norm_num
  have hTp : T ^ (7 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ 2 := by
    rw [← Real.rpow_add hT0]
    norm_num
  calc
    _ ≤ A ^ (1 / 2 : ℝ) * T ^ (7 / 4 : ℝ) * max 1 r *
        (24 * A ^ (1 / 10 : ℝ) * T ^ (1 / 4 : ℝ) * (1 + Real.log (max 1 r))) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 24 * A ^ (3 / 5 : ℝ) * T ^ 2 * (max 1 r * (1 + Real.log (max 1 r))) := by
      calc
        _ = 24 * (A ^ (1 / 2 : ℝ) * A ^ (1 / 10 : ℝ)) * (T ^ (7 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) *
          (max 1 r * (1 + Real.log (max 1 r))) := by ring
        _ = _ := by rw [hAp, hTp]
    _ ≤ 24 * A ^ (3 / 5 : ℝ) * T ^ 2 * ((1 + (Real.log 2)⁻¹) * (1 + r * Real.log (2 + r))) :=
      mul_le_mul_of_nonneg_left (li_length_log_envelope hr) (by positivity)
    _ = _ := by ring

private lemma li_nonzero_scalar_bound {A T r : ℝ} (hA : 1 ≤ A) (hT : 1 ≤ T) (hr : 0 ≤ r) :
    A ^ (-(1 / 2) : ℝ) * T ^ (19 / 10 : ℝ) * (r / max 1 r) * Real.log (A * T ^ 3 * (max 1 r) ^ 2) ≤
      (38 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 3) : ℝ) * T ^ 2 * (1 + r * Real.log (2 + r)) := by
  have hA0 : 0 < A := by linarith
  have hT0 : 0 < T := by linarith
  have hv : 1 ≤ max 1 r := le_max_left _ _
  have hv0 : 0 < max 1 r := by linarith
  have hQ : 1 ≤ A * T ^ 3 * (max 1 r) ^ 2 := by
    have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
    have hv2 : 1 ≤ (max 1 r) ^ 2 := one_le_pow₀ hv
    have hAT : 1 ≤ A * T ^ 3 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hAT) (sub_nonneg.mpr hv2)]
  have hlQ : 0 ≤ Real.log (A * T ^ 3 * (max 1 r) ^ 2) := Real.log_nonneg hQ
  have hratio : r / max 1 r ≤ 1 := (div_le_one hv0).mpr (le_max_right _ _)
  have hlog := li_log_inflation_bound hA hT hv (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (0 : ℝ) < 1 / 10)
  norm_num at hlog
  have hAp : A ^ (-(1 / 2) : ℝ) * A ^ (1 / 6 : ℝ) = A ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hA0]
    norm_num
  have hTp : T ^ (19 / 10 : ℝ) * T ^ (1 / 10 : ℝ) = T ^ 2 := by
    rw [← Real.rpow_add hT0]
    norm_num
  have henv : 1 + Real.log (max 1 r) ≤ (1 + (Real.log 2)⁻¹) * (1 + r * Real.log (2 + r)) := by
    apply le_trans _ (li_length_log_envelope hr)
    exact le_mul_of_one_le_left (by linarith [Real.log_nonneg hv]) hv
  calc
    _ ≤ A ^ (-(1 / 2) : ℝ) * T ^ (19 / 10 : ℝ) * Real.log (A * T ^ 3 * (max 1 r) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hlQ
      exact mul_le_of_le_one_right (by positivity) hratio
    _ ≤ A ^ (-(1 / 2) : ℝ) * T ^ (19 / 10 : ℝ) *
        (38 * A ^ (1 / 6 : ℝ) * T ^ (1 / 10 : ℝ) * (1 + Real.log (max 1 r))) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 38 * A ^ (-(1 / 3) : ℝ) * T ^ 2 * (1 + Real.log (max 1 r)) := by
      calc
        _ = 38 * (A ^ (-(1 / 2) : ℝ) * A ^ (1 / 6 : ℝ)) * (T ^ (19 / 10 : ℝ) * T ^ (1 / 10 : ℝ)) *
          (1 + Real.log (max 1 r)) := by ring
        _ = _ := by rw [hAp, hTp]
    _ ≤ 38 * A ^ (-(1 / 3) : ℝ) * T ^ 2 * ((1 + (Real.log 2)⁻¹) * (1 + r * Real.log (2 + r))) :=
      mul_le_mul_of_nonneg_left henv (by positivity)
    _ = _ := by ring

/-- The zero-term scalar: the inflated `√(A T³ v²)·M·T^{1/4}·(log …)` factor against the target
`A^{-1/15} A^{2/3} T² {M + N log(2 + N/M)}`. -/
private lemma li_inflated_zero_scalar {A M N : ℝ} (hA : 1 ≤ A) (hM : 0 < M)
    (hN : 0 ≤ N) (t : ℝ) :
    Real.log (inflationParameter A M N t) / Real.sqrt (inflationParameter A M N t) *
        (inflationParameter A M N t * M * (1 + |t|) ^ (1 / 4 : ℝ)) ≤
      (24 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 15) : ℝ) * A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 *
        (M + N * Real.log (2 + N / M)) := by
  let T := 1 + |t|
  let v := max 1 (N / M)
  let Q := inflationParameter A M N t
  have hA0 : 0 < A := by linarith
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT0 : 0 < T := by linarith
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ : 0 < Q := inflationParameter_pos hA0 t
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hs : Real.sqrt Q = A ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * v :=
    sqrt_inflation_product hA0.le hT0.le hv.le
  have hTp : T ^ (3 / 2 : ℝ) * T ^ (1 / 4 : ℝ) = T ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hAp : A ^ (-(1 / 15) : ℝ) * A ^ (2 / 3 : ℝ) = A ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hA0]
    norm_num
  have hMrel : M * (1 + (N / M) * Real.log (2 + N / M)) = M + N * Real.log (2 + N / M) := by
    field_simp
  change Real.log Q / Real.sqrt Q * (Q * M * T ^ (1 / 4 : ℝ)) ≤ _
  calc
    _ = M * (A ^ (1 / 2 : ℝ) * T ^ (7 / 4 : ℝ) * v * Real.log Q) := by
      have hc : Q / Real.sqrt Q = Real.sqrt Q :=
        (div_eq_iff hsQ.ne').mpr (by nlinarith [Real.sq_sqrt hQ.le])
      calc
        _ = M * (Q / Real.sqrt Q) * T ^ (1 / 4 : ℝ) * Real.log Q := by ring
        _ = _ := by rw [hc, hs]; linear_combination M * A ^ (1 / 2 : ℝ) * v * Real.log Q * hTp
    _ ≤ M * ((24 * (1 + (Real.log 2)⁻¹)) * A ^ (3 / 5 : ℝ) * T ^ 2 *
        (1 + (N / M) * Real.log (2 + N / M))) :=
      mul_le_mul_of_nonneg_left (li_zero_scalar_bound hA hT (div_nonneg hN hM.le)) hM.le
    _ = _ := by
      change _ = (24 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 15) : ℝ) * A ^ (2 / 3 : ℝ) * T ^ 2 * _
      rw [show (24 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 15) : ℝ) * A ^ (2 / 3 : ℝ) =
          (24 * (1 + (Real.log 2)⁻¹)) * A ^ (3 / 5 : ℝ) by rw [mul_assoc, hAp]]
      linear_combination (24 * (1 + (Real.log 2)⁻¹)) * A ^ (3 / 5 : ℝ) * T ^ 2 * hMrel

/-- The nonzero scalar: the inflated `A^{-1/2} T^{19/10} (N/M)/v · (log …)` factor against the
target `A^{-1/3} A^{2/3} T² {M + N log(2 + N/M)}`. -/
private lemma li_inflated_nonzero_scalar {A A₀ M N : ℝ} (hA : 1 ≤ A) (hA₀ : 0 ≤ A₀)
    (hM : 0 < M) (hN : 0 ≤ N) (t : ℝ) :
    Real.log (inflationParameter A M N t) / Real.sqrt (inflationParameter A M N t) *
        (A₀ * N * (1 + |t|) ^ (17 / 5 : ℝ)) ≤
      (38 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 3) : ℝ) * A₀ * (1 + |t|) ^ 2 *
        (M + N * Real.log (2 + N / M)) := by
  let T := 1 + |t|
  let v := max 1 (N / M)
  let Q := inflationParameter A M N t
  have hA0 : 0 < A := by linarith
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT0 : 0 < T := by linarith
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs : Real.sqrt Q = A ^ (1 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * v :=
    sqrt_inflation_product hA0.le hT0.le hv.le
  have hTp : T ^ (19 / 10 : ℝ) * T ^ (3 / 2 : ℝ) = T ^ (17 / 5 : ℝ) := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hMrel : M * (1 + (N / M) * Real.log (2 + N / M)) = M + N * Real.log (2 + N / M) := by
    field_simp
  change Real.log Q / Real.sqrt Q * (A₀ * N * T ^ (17 / 5 : ℝ)) ≤ _
  calc
    _ = A₀ * M * (A ^ (-(1 / 2) : ℝ) * T ^ (19 / 10 : ℝ) * ((N / M) / v) * Real.log Q) := by
      rw [hs, Real.rpow_neg hA0.le, ← hTp]
      have hAne : A ^ (1 / 2 : ℝ) ≠ 0 :=
        (Real.rpow_ne_zero hA0.le (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr hA0.ne'
      field_simp [hAne, hT0.ne', hv.ne', hM.ne']
    _ ≤ A₀ * M * ((38 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 3) : ℝ) * T ^ 2 *
        (1 + (N / M) * Real.log (2 + N / M))) :=
      mul_le_mul_of_nonneg_left (li_nonzero_scalar_bound hA hT (div_nonneg hN hM.le))
        (mul_nonneg hA₀ hM.le)
    _ = _ := by
      change _ = (38 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 3) : ℝ) * A₀ * T ^ 2 * _
      linear_combination A₀ * (38 * (1 + (Real.log 2)⁻¹)) * A ^ (-(1 / 3) : ℝ) * T ^ 2 * hMrel

/-- The whole inflated main term against the contracted target. -/
private lemma li_inflated_main_scalar {A M N : ℝ} (hA : 1 ≤ A) (hM : 0 < M)
    (hN : 0 ≤ N) (t : ℝ) :
    Real.log (inflationParameter A M N t) / Real.sqrt (inflationParameter A M N t) *
        (inflationParameter A M N t * M * (1 + |t|) ^ (1 / 4 : ℝ) +
          A ^ (2 / 3 : ℝ) * N * (1 + |t|) ^ (17 / 5 : ℝ)) ≤
      (38 * (1 + (Real.log 2)⁻¹)) * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) *
        A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
  have h1 := li_inflated_zero_scalar hA hM hN t
  have h2 := li_inflated_nonzero_scalar hA (by positivity : 0 ≤ A ^ (2 / 3 : ℝ)) hM hN t
  have hA0 : 0 < A := by linarith
  have hk' : 0 ≤ 1 + (Real.log 2)⁻¹ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [inv_nonneg.mpr hlog2.le]
  have hb : 0 ≤ A ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have ha : 0 ≤ A ^ (-(1 / 15) : ℝ) := Real.rpow_nonneg (by linarith) _
  let Q := inflationParameter A M N t
  let T := 1 + |t|
  let X := A ^ (2 / 3 : ℝ) * T ^ 2 * (M + N * Real.log (2 + N / M))
  let k' := 1 + (Real.log 2)⁻¹
  have hMlog : 0 ≤ M + N * Real.log (2 + N / M) := by
    have hNlog : 0 ≤ N * Real.log (2 + N / M) :=
      mul_nonneg hN (Real.log_nonneg (by linarith [div_nonneg hN hM.le]))
    linarith
  have hX : 0 ≤ X := by
    dsimp [X, T]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hMlog
  calc
    Real.log Q / Real.sqrt Q * (Q * M * T ^ (1 / 4 : ℝ) + A ^ (2 / 3 : ℝ) * N * T ^ (17 / 5 : ℝ))
        = Real.log Q / Real.sqrt Q * (Q * M * T ^ (1 / 4 : ℝ)) +
          Real.log Q / Real.sqrt Q * (A ^ (2 / 3 : ℝ) * N * T ^ (17 / 5 : ℝ)) := by
      rw [mul_add]
    _ ≤ 24 * k' * A ^ (-(1 / 15) : ℝ) * X + 38 * k' * A ^ (-(1 / 3) : ℝ) * X :=
      add_le_add (by simpa [Q, T, X, k', mul_assoc, mul_left_comm, mul_comm] using h1)
        (by simpa [Q, T, X, k', mul_assoc, mul_left_comm, mul_comm] using h2)
    _ ≤ 38 * k' * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * X := by
      have h1m : 24 * k' * A ^ (-(1 / 15) : ℝ) * X ≤ 38 * k' * A ^ (-(1 / 15) : ℝ) * X := by
        have hpre : 0 ≤ k' * (A ^ (-(1 / 15) : ℝ) * X) := mul_nonneg hk' (mul_nonneg ha hX)
        calc
          24 * k' * A ^ (-(1 / 15) : ℝ) * X = 24 * (k' * (A ^ (-(1 / 15) : ℝ) * X)) := by ring
          _ ≤ 38 * (k' * (A ^ (-(1 / 15) : ℝ) * X)) :=
            mul_le_mul_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 38) hpre
          _ = 38 * k' * A ^ (-(1 / 15) : ℝ) * X := by ring
      have h2m : 38 * k' * A ^ (-(1 / 3) : ℝ) * X ≤ 38 * k' *
          (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * X := by
        have hpre2 : 0 ≤ 38 * k' * A ^ (-(1 / 15) : ℝ) * X :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 38) hk') ha) hX
        calc
          38 * k' * A ^ (-(1 / 3) : ℝ) * X ≤ 38 * k' * A ^ (-(1 / 3) : ℝ) * X +
              38 * k' * A ^ (-(1 / 15) : ℝ) * X := by
            nlinarith
          _ = 38 * k' * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * X := by ring
      calc
        24 * k' * A ^ (-(1 / 15) : ℝ) * X + 38 * k' * A ^ (-(1 / 3) : ℝ) * X ≤
            38 * k' * A ^ (-(1 / 15) : ℝ) * X + 38 * k' * A ^ (-(1 / 3) : ℝ) * X :=
          add_le_add h1m le_rfl
        _ = 38 * k' * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * X := by ring
    _ = (38 * (1 + (Real.log 2)⁻¹)) * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) *
          A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
      dsimp [Q, T, X, k']
      ring

/-- Prime-interval reciprocal weights. Chebyshev's bound enters through the explicit constant
`CC` and the hypothesis `hCC`. -/
private lemma prime_interval_reciprocal_bound (S : Finset ℕ) {u : ℝ} (hu : 1 < u)
    (hp : ∀ p ∈ S, p.Prime) (hlo : ∀ p ∈ S, u ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * u) (CC : ℝ)
    (hCC : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ CC * x) :
    Real.log u * (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 2 * CC := by
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := (Real.log_pos hu).le
  have hsub : S ⊆ (Finset.Iic (⌊2 * u⌋₊)).filter Nat.Prime := by
    intro p hps
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr
      ((Nat.le_floor_iff (by positivity : 0 ≤ 2 * u)).mpr (hhi p hps)), hp p hps⟩
  have h2u : 2 ≤ 2 * u := by linarith
  have hlogsum : (∑ p ∈ S, Real.log p) ≤ CC * (2 * u) := by
    apply le_trans _ (hCC (2 * u) h2u)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hpT _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hpT).2.one_lt.le))
  have hcard : (S.card : ℝ) * Real.log u ≤ ∑ p ∈ S, Real.log p := by
    calc
      _ = ∑ p ∈ S, Real.log u := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hps => Real.log_le_log hu0 (hlo p hps))
  have hinv : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (S.card : ℝ) / u := by
    calc
      _ ≤ ∑ p ∈ S, u⁻¹ := Finset.sum_le_sum (fun p hps => inv_anti₀ hu0 (hlo p hps))
      _ = _ := by simp [div_eq_mul_inv]
  have hbound := mul_le_mul_of_nonneg_left hinv hlu
  have hid : (Real.log u * ((S.card : ℝ) / u)) * u = (S.card : ℝ) * Real.log u := by field_simp
  have hb := mul_le_mul_of_nonneg_right hbound hu0.le
  rw [hid] at hb
  have h₁ : (S.card : ℝ) * Real.log u ≤ CC * (2 * u) := hcard.trans hlogsum
  have hgoal' : (Real.log u * (∑ p ∈ S, (p : ℝ)⁻¹)) * u ≤ (2 * CC) * u := by
    calc
      (Real.log u * (∑ p ∈ S, (p : ℝ)⁻¹)) * u ≤ (S.card : ℝ) * Real.log u := by
        simpa [mul_assoc] using hb
      _ ≤ CC * (2 * u) := h₁
      _ = (2 * CC) * u := by ring
  calc
    Real.log u * (∑ p ∈ S, (p : ℝ)⁻¹)
        = (Real.log u * (∑ p ∈ S, (p : ℝ)⁻¹)) * u * u⁻¹ := by field_simp [hu0.ne']
    _ ≤ (2 * CC) * u * u⁻¹ := by
      exact mul_le_mul_of_nonneg_right hgoal' (inv_nonneg.mpr hu0.le)
    _ = 2 * CC := by field_simp [hu0.ne']

/-- The prime-interval weight of `ln Q`, both reciprocal powers together. -/
private lemma li_inflation_prime_weight (S : Finset ℕ) {Q : ℝ} (hQ : 4 ≤ Q)
    (hp : ∀ p ∈ S, p.Prime) (hlo : ∀ p ∈ S, Real.sqrt Q ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ Real.sqrt (2 * Q)) (CC : ℝ)
    (hCC : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ CC * x) :
    Real.log Q * (∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹)) ≤ 8 * CC := by
  have hQ0 : 0 ≤ Q := by linarith
  have hs2 : 2 ≤ Real.sqrt Q := (Real.le_sqrt (by norm_num) hQ0).mpr (by nlinarith)
  have hs : 1 < Real.sqrt Q := by linarith
  have hupper : Real.sqrt (2 * Q) ≤ 2 * Real.sqrt Q := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hQ0]
  have hb := prime_interval_reciprocal_bound S hs hp hlo
      (fun p hps => (hhi p hps).trans hupper) CC hCC
  rw [Real.log_sqrt hQ0] at hb
  have hsum : (∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹)) ≤ 2 * ∑ p ∈ S, (p : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ S, (2 : ℝ) * (p : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hps
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hps).one_lt.le
        have hp0 : (0 : ℝ) < p := by linarith
        have hi : ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ hp0 (by nlinarith)
        linarith
      _ = _ := by rw [Finset.mul_sum]
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hb' : (Real.log Q / 2) * (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 2 * CC := by
    simpa only [Real.log_sqrt hQ0, div_eq_mul_inv, mul_assoc] using hb
  have h₁ : Real.log Q * (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 4 * CC := by
    have hm := mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 2)
    have hcancel : 2 * ((Real.log Q / 2) * (∑ p ∈ S, (p : ℝ)⁻¹)) =
        Real.log Q * (∑ p ∈ S, (p : ℝ)⁻¹) := by field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsum hlQ]

/-- Monotonicity of the positive-length weak envelope, with its actual real length. -/
private lemma li_weak_length_mono {M x y : ℝ} (hM : 0 < M) (hx : 0 ≤ x) (hxy : x ≤ y) :
    M + x * Real.log (2 + x / M) ≤ M + y * Real.log (2 + y / M) := by
  have hlx : 0 ≤ Real.log (2 + x / M) := Real.log_nonneg (by linarith [div_nonneg hx hM.le])
  have hly : Real.log (2 + x / M) ≤ Real.log (2 + y / M) := by
    apply Real.log_le_log (by linarith [div_nonneg hx hM.le])
    simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right hxy hM.le) 2
  have hmul : x * Real.log (2 + x / M) ≤ y * Real.log (2 + y / M) :=
    mul_le_mul hxy hly hlx (hx.trans hxy)
  nlinarith

/-- A real numerator divided by any factor at least two lies in the previous integer range. -/
private lemma li_length_div_le_previous {l : ℕ} {N p : ℝ} (hl : 1 ≤ l)
    (hN : N ≤ (l : ℝ) + 1) (hp : 2 ≤ p) : N / p ≤ l := by
  apply (div_le_iff₀ (by linarith : 0 < p)).mpr
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  nlinarith [mul_nonneg (by linarith : 0 ≤ (l : ℝ)) (by linarith : 0 ≤ p - 2)]

/-- The two smaller-length correction sums, bounded by the weak-range hypotheses alone. -/
private lemma li_prime_correction_bound (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g)
    (S : Finset ℕ) {A₀ M N Q : ℝ} {l : ℕ} (hA₀ : 0 ≤ A₀)
    (hM : 1 ≤ M) (hN : 0 < N) (hNl : N ≤ (l : ℝ) + 1) (hl : 1 ≤ l) (hQ : 4 ≤ Q)
    (hp : ∀ p ∈ S, p.Prime) (hlo : ∀ p ∈ S, Real.sqrt Q ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ Real.sqrt (2 * Q))
    (hprev : WeakLiLengthRange g A₀ M l) (t : ℝ) (CC : ℝ)
    (hCC : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ CC * x) :
    Real.log Q / Real.sqrt Q * (∑ p ∈ S,
      ((liMoment g h M (N / p) t) / (p : ℝ) + (liMoment g h M (N / (p : ℝ) ^ 2) t) / (p : ℝ) ^ 2)) ≤
      8 * CC * A₀ * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) / Real.sqrt Q := by
  let E := A₀ * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))
  have hM0 : 0 < M := by linarith
  have hlog : 0 ≤ Real.log (2 + N / M) := Real.log_nonneg (by linarith [div_pos hN hM0])
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbound : ∀ q : ℝ, 2 ≤ q → liMoment g h M (N / q) t ≤ E := by
    intro q hq
    have hq0 : 0 < q := by linarith
    apply (hprev h hh (N / q) (div_pos hN hq0) (li_length_div_le_previous hl hNl hq) t).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA₀ (sq_nonneg _))
    exact li_weak_length_mono hM0 (div_nonneg hN.le hq0.le)
      (div_le_self hN.le (by linarith : 1 ≤ q))
  have hsum : (∑ p ∈ S, ((liMoment g h M (N / p) t) / (p : ℝ) +
      (liMoment g h M (N / (p : ℝ) ^ 2) t) / (p : ℝ) ^ 2)) ≤
      E * (∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hps
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hps).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 := div_le_div_of_nonneg_right (hbound p hp2) hp0.le
    have h2 := div_le_div_of_nonneg_right (hbound ((p : ℝ) ^ 2) (by nlinarith)) (sq_nonneg (p : ℝ))
    simpa only [div_eq_mul_inv, mul_add] using add_le_add h1 h2
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
  calc
    _ ≤ Real.log Q / Real.sqrt Q *
        (E * (∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹))) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hlQ hsQ.le)
    _ = E / Real.sqrt Q * (Real.log Q *
        (∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹))) := by ring
    _ ≤ E / Real.sqrt Q * (8 * CC) :=
      mul_le_mul_of_nonneg_left (li_inflation_prime_weight S hQ hp hlo hhi CC hCC)
        (div_nonneg hE hsQ.le)
    _ = _ := by dsimp [E]; ring

/-- All scalar and smaller-length bookkeeping, assuming the two analytic estimates `hinflate`
(the inflation step) and `hnorm` (the bound at the inflated length). -/
private lemma li_bookkeeping_of_inflation (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g)
    (S : Finset ℕ) {A M N Ci Cn CC : ℝ} {l : ℕ} (hA : 4 ≤ A)
    (hM : 1 ≤ M) (hN : 0 < N) (hNl : N ≤ (l : ℝ) + 1) (hl : 1 ≤ l)
    (hCi : 0 ≤ Ci) (hCn : 0 ≤ Cn) (hCC0 : 0 ≤ CC) (t : ℝ)
    (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, Real.sqrt (inflationParameter A M N t) ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ Real.sqrt (2 * inflationParameter A M N t))
    (hprev : WeakLiLengthRange g (A ^ (2 / 3 : ℝ)) M l)
    (hCC : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p ≤ CC * x)
    (hinflate : liMoment g h M N t ≤
      Ci * (Real.log (inflationParameter A M N t) / Real.sqrt (inflationParameter A M N t)) *
        (integerLiMoment g h (inflationParameter A M N t * M) N t +
          integerLiMoment g h (2 * (inflationParameter A M N t * M)) N t +
          ∑ p ∈ S, ((liMoment g h M (N / p) t) / (p : ℝ) +
            (liMoment g h M (N / (p : ℝ) ^ 2) t) / (p : ℝ) ^ 2)))
    (hnorm : integerLiMoment g h (inflationParameter A M N t * M) N t +
        integerLiMoment g h (2 * (inflationParameter A M N t * M)) N t ≤
      Cn * (inflationParameter A M N t * M * (1 + |t|) ^ (1 / 4 : ℝ) +
        A ^ (2 / 3 : ℝ) * N * (1 + |t|) ^ (17 / 5 : ℝ))) :
    liMoment g h M N t ≤
      (Ci * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) *
        (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 *
          (M + N * Real.log (2 + N / M)) := by
  let Q := inflationParameter A M N t
  let w := Real.log Q / Real.sqrt Q
  let E := A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))
  let a := A ^ (-(1 / 15) : ℝ)
  let b := A ^ (-(1 / 3) : ℝ)
  let c := 38 * (1 + (Real.log 2)⁻¹)
  let L := integerLiMoment g h (Q * M) N t + integerLiMoment g h (2 * (Q * M)) N t
  let Z := Q * M * (1 + |t|) ^ (1 / 4 : ℝ) + A ^ (2 / 3 : ℝ) * N * (1 + |t|) ^ (17 / 5 : ℝ)
  let R := ∑ p ∈ S, ((liMoment g h M (N / p) t) / (p : ℝ) +
    (liMoment g h M (N / (p : ℝ) ^ 2) t) / (p : ℝ) ^ 2)
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hM0 : 0 < M := by linarith
  have hQ : 4 ≤ Q := hA.trans (le_inflationParameter hA0 t)
  have hw : 0 ≤ w := div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  have hlog : 0 ≤ Real.log (2 + N / M) := Real.log_nonneg (by linarith [div_pos hN hM0])
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmain : w * Z ≤ c * (a + b) * E := by
    have h := li_inflated_main_scalar hA1 hM0 hN.le t
    simpa only [w, Q, Z, c, a, b, E, mul_assoc, mul_left_comm, mul_comm] using h
  have hcorr : w * R ≤ (8 * CC) * b * E := by
    have h := li_prime_correction_bound g h hh S (by positivity : 0 ≤ A ^ (2 / 3 : ℝ))
      hM hN hNl hl hQ hp hlo hhi hprev t CC hCC
    change w * R ≤ _ at h
    apply h.trans
    have hi := mul_le_mul_of_nonneg_left (li_inflation_inverse_sqrt hA1 (M := M) (N := N) t)
      (show 0 ≤ 8 * CC * E by positivity)
    simpa only [E, b, Q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hi
  have hnorm' : L ≤ Cn * Z := hnorm
  have htotal : w * (L + R) ≤ (Cn * c + 8 * CC) * (a + b) * E := by
    have hL : w * L ≤ Cn * (w * Z) := by nlinarith [mul_le_mul_of_nonneg_left hnorm' hw]
    have hm : Cn * (w * Z) ≤ Cn * (c * (a + b) * E) := mul_le_mul_of_nonneg_left hmain hCn
    have hextra : 0 ≤ 8 * CC * a * E := by positivity
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_left htotal hCi
  change liMoment g h M N t ≤ _
  apply hinflate.trans
  simpa only [w, L, R, Q, c, a, b, E, mul_assoc] using hfinal

/-- **Fixed-parameter induction contraction** (Li, proof of Proposition 3.2, with the bounds of
Lemma 5.4). For a newform `g` there is a
constant `C_g > 0`, independent of `A, j, l, M, N, t`, such that: for integers `j, l ≥ 2`, reals
`j < M ≤ j + 1`, `l < N ≤ l + 1`, `t`, `A ≥ 100` and `A₀ = A^{2/3}`, if `𝖶_g(A₀; j)` and
`𝖵_g(A₀; M, l)` hold, then for every `h ∈ ℋ_g`,
`B_h(M,N,t) ≤ C_g (A^{-1/15} + A^{-1/3}) A₀ (1+|t|)² {M + N log(2 + N/M)}`. -/
theorem exists_liMoment_le_of_weakLiRange (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j l : ℕ), 2 ≤ j → 2 ≤ l → ∀ (M N t A : ℝ),
        (j : ℝ) < M → M ≤ (j : ℝ) + 1 → (l : ℝ) < N → N ≤ (l : ℝ) + 1 → 100 ≤ A →
        WeakLiRange g (A ^ (2 / 3 : ℝ)) (j : ℝ) →
        WeakLiLengthRange g (A ^ (2 / 3 : ℝ)) M (l : ℝ) →
        ∀ h ∈ fixedTwistOrbit g,
          liMoment g h M N t ≤
            C * (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * A ^ (2 / 3 : ℝ) * (1 + |t|) ^ 2 *
              (M + N * Real.log (2 + N / M)) := by
  obtain ⟨Ag, hAg1, Cg, hCg, hinfl⟩ := liMoment_le_inflation hRP (badPrimes g)
  obtain ⟨Cn, hCn, hcn⟩ := integerLiMoment_inflated_le hRP g
  obtain ⟨CC, hCC⟩ := chebyshev_prime_log_sum_le
  have hCC0 : 0 ≤ CC := by
    have hpos : 0 ≤ ∑ p ∈ (Finset.Iic (⌊(2 : ℝ)⌋₊)).filter Nat.Prime, Real.log p :=
      Finset.sum_nonneg (fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
    have hle : ∑ p ∈ (Finset.Iic (⌊(2 : ℝ)⌋₊)).filter Nat.Prime, Real.log p ≤ CC * 2 :=
      hCC 2 (by norm_num)
    exact nonneg_of_mul_nonneg_left (hpos.trans hle) (by norm_num : (0 : ℝ) < 2)
  let E := fun A : ℝ => (A ^ (-(1 / 15) : ℝ) + A ^ (-(1 / 3) : ℝ)) * A ^ (2 / 3 : ℝ)
  have hE100pos : 0 < E 100 := by dsimp [E]; positivity
  have hid : ∀ A : ℝ, 0 < A → E A = A ^ (3 / 5 : ℝ) + A ^ (1 / 3 : ℝ) := by
    intro A hA0
    dsimp [E]
    rw [add_mul]
    rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
    norm_num
  have hEpos : ∀ A : ℝ, 0 < A → 0 < E A := by
    intro A hA0
    rw [hid A hA0]
    exact add_pos (Real.rpow_pos_of_pos hA0 _) (Real.rpow_pos_of_pos hA0 _)
  have hE_ge_100 : ∀ A : ℝ, 100 ≤ A → E 100 ≤ E A := by
    intro A hA
    rw [hid 100 (by norm_num : (0 : ℝ) < 100), hid A (by linarith : 0 < A)]
    exact add_le_add (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100) hA
      (by norm_num : (0 : ℝ) ≤ 3 / 5))
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100) hA (by norm_num : (0 : ℝ) ≤ 1 / 3))
  let edges : ℝ := max 1 (E Ag / E 100)
  have hedges : 1 ≤ edges := le_max_left _ _
  refine ⟨(Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * edges, ?_, ?_⟩
  · have hc4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk0 : 0 < 38 * (1 + (Real.log 2)⁻¹) := by
      nlinarith [inv_pos.mpr hc4]
    have hinner : 0 < Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC := by
      have h1 : 0 < Cn * (38 * (1 + (Real.log 2)⁻¹)) := mul_pos hCn hk0
      have h2 : 0 ≤ 8 * CC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCC0
      nlinarith
    have hbind : 0 < Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC) := mul_pos hCg hinner
    have hedges0 : 0 < edges := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact mul_pos hbind hedges0
  · intro j l hj hl M N t A hMj hMj1 hNl hNl1 hA100 hW hV h hh
    let A' := max A Ag
    have hAgA' : Ag ≤ A' := le_max_right _ _
    have hA'100 : 100 ≤ A' := by
      dsimp [A']
      exact le_max_of_le_left hA100
    have hA'pos : 0 < A' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) hA'100
    have hA'0 : 0 ≤ A' := hA'pos.le
    have hA'le : A ^ (2 / 3 : ℝ) ≤ A' ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity : 0 ≤ A) (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hM : 1 ≤ M := by
      have hj1 : (1 : ℝ) ≤ j := by
        have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
        exact le_trans (by norm_num : (1 : ℝ) ≤ 2) hj2
      exact le_trans hj1 (le_of_lt hMj)
    have hM0 : 0 < M := by linarith
    have hW' : WeakLiRange g (A' ^ (2 / 3 : ℝ)) (j : ℝ) := weakLiRange_mono g hA'le hW
    have hV' : WeakLiLengthRange g (A' ^ (2 / 3 : ℝ)) M (l : ℝ) :=
      weakLiLengthRange_mono g hM0 hA'le hV
    have hN0 : 0 < N := by have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
    have hN2 : 2 < N := by
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hA₀ : 1 ≤ A' ^ (2 / 3 : ℝ) := by
      have h100 : 1 ≤ (100 : ℝ) ^ (2 / 3 : ℝ) := by
        have hc13 : 1 ≤ (100 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hc13sqn : 1 ≤ ((100 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := one_le_pow₀ hc13
        have hcq : ((100 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℝ) = (100 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
          norm_num
        have hc13sq : 1 ≤ ((100 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 : ℝ) := by
          simpa [Real.rpow_natCast] using hc13sqn
        exact hc13sq.trans (le_of_eq hcq)
      exact h100.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 100) hA'100
        (by norm_num : (0 : ℝ) ≤ 2 / 3))
    have hnorm := hcn j M N t A' (A' ^ (2 / 3 : ℝ)) hj hMj hMj1 hN2 hA'100 hA₀ hW' h hh
    let Q := inflationParameter A' M N t
    let S := (Finset.range (⌊Real.sqrt (2 * Q)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.sqrt Q ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (2 * Q) ∧
        p ∉ badPrimes g)
    have hQ : 4 ≤ Q := by
      dsimp [Q]
      exact (le_trans (by norm_num : (4 : ℝ) ≤ 100) hA'100).trans (le_inflationParameter hA'0 t)
    have hA'4 : 4 ≤ A' := le_trans (by norm_num : (4 : ℝ) ≤ 100) hA'100
    have hp : ∀ p ∈ S, p.Prime := by intro p hp; exact (Finset.mem_filter.mp hp).2.1
    have hlo : ∀ p ∈ S, Real.sqrt Q ≤ (p : ℝ) := by
      intro p hp; exact (Finset.mem_filter.mp hp).2.2.1
    have hhi : ∀ p ∈ S, (p : ℝ) ≤ Real.sqrt (2 * Q) := by
      intro p hp; exact (Finset.mem_filter.mp hp).2.2.2.1
    have hinf := hinfl g rfl M N t hM0 hN0 h hh A' hAgA' _ rfl _ rfl
    have hT175 : (1 + |t|) ^ ((3 : ℝ) + 2 / 5) = (1 + |t|) ^ (17 / 5 : ℝ) :=
      congr_arg (fun e : ℝ => (1 + |t|) ^ e) (by norm_num : (3 : ℝ) + 2 / 5 = 17 / 5)
    have hnormQ : integerLiMoment g h (Q * M) N t + integerLiMoment g h (2 * (Q * M)) N t ≤
        Cn * (Q * M * (1 + |t|) ^ (1 / 4 : ℝ) + A' ^ (2 / 3 : ℝ) * N * (1 + |t|) ^
            (17 / 5 : ℝ)) := by
      simpa [Q, hT175, mul_assoc, mul_left_comm, mul_comm] using hnorm
    have hbk := li_bookkeeping_of_inflation g h hh S hA'4 hM hN0 hNl1
        (le_trans (by norm_num : 1 ≤ 2) hl)
      hCg.le hCn.le hCC0 t hp hlo hhi hV' hCC hinf hnormQ
    have hest : liMoment g h M N t ≤
        (Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * E A' * (1 + |t|) ^ 2 *
          (M + N * Real.log (2 + N / M)) := by
      simpa [E, mul_assoc, mul_left_comm, mul_comm] using hbk
    have hEA0 : 0 ≤ E A := by
      exact (hEpos A (by linarith : 0 < A)).le
    have hErel : E A' ≤ E A * edges := by
      by_cases hAag : A ≤ Ag
      · have hA'eq : A' = Ag := max_eq_right hAag
        rw [hA'eq]
        have hq : 0 ≤ E Ag / E 100 := div_nonneg
          (hEpos Ag (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hAg1)).le hE100pos.le
        have hA100E : E 100 ≤ E A := hE_ge_100 A hA100
        have hdiv : (E Ag / E 100) * E 100 = E Ag := by field_simp [hE100pos.ne']
        have hstep : E Ag ≤ E A * (E Ag / E 100) := by
          calc
            E Ag = (E Ag / E 100) * E 100 := hdiv.symm
            _ ≤ (E Ag / E 100) * E A := mul_le_mul_of_nonneg_left hA100E hq
            _ = E A * (E Ag / E 100) := by ring
        exact hstep.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hEA0)
      · have hA'eq : A' = A := max_eq_left (le_of_not_ge hAag)
        rw [hA'eq]
        exact le_mul_of_one_le_right hEA0 hedges
    have hMlog' : 0 ≤ M + N * Real.log (2 + N / M) := by
      have hdivp : 0 < N / M := div_pos hN0 hM0
      have hle2 : 1 ≤ 2 + N / M :=
        le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_add_of_nonneg_right hdivp.le)
      have hNlog : 0 ≤ N * Real.log (2 + N / M) := mul_nonneg hN0.le (Real.log_nonneg hle2)
      exact add_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hM) hNlog
    have hT2M' : 0 ≤ (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
      exact mul_nonneg (sq_nonneg _) hMlog'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk0 : 0 ≤ 38 * (1 + (Real.log 2)⁻¹) := by
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 38)
        (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) (inv_nonneg.mpr hlog2.le))
    have hinner' : 0 ≤ Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC := by
      exact add_nonneg (mul_nonneg hCn.le hk0) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCC0)
    have hC0 : 0 ≤ Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC) := mul_nonneg hCg.le hinner'
    have hmain' : liMoment g h M N t ≤
        ((Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * edges) * E A * (1 + |t|) ^ 2 *
          (M + N * Real.log (2 + N / M)) := by
      calc
        liMoment g h M N t ≤
            (Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * E A' * (1 + |t|) ^ 2 *
              (M + N * Real.log (2 + N / M)) := hest
        _ = ((Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * E A') *
              ((1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))) := by ring
        _ ≤ ((Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * (E A * edges)) *
              ((1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))) := by
          have hprod : (Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * E A' ≤
              (Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * (E A * edges) := by
            exact mul_le_mul_of_nonneg_left hErel hC0
          exact mul_le_mul_of_nonneg_right hprod hT2M'
        _ = ((Cg * (Cn * (38 * (1 + (Real.log 2)⁻¹)) + 8 * CC)) * edges) * E A * (1 + |t|) ^ 2 *
              (M + N * Real.log (2 + N / M)) := by ring
    simpa [E, edges, mul_assoc, mul_left_comm, mul_comm] using hmain'


end AnalyticRankExpDecay

end
