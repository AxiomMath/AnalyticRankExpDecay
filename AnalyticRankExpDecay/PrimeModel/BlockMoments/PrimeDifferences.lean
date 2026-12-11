module


import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block moments: the positive prime difference sum

An elementary bound over all primes, used for the differences of Euler ratios at two nearby
points: `∑_p p^{-1-a} min(1, h log p) ≤ 2 log(3/2) + 2 log(1 + 2h/a)` for `0 < a ≤ 1/2`, `h ≥ 0`.
It compares `min(1, v)` with `2(1 - e^{-v})` and each local term with the logarithm of a ratio of
reciprocal power series `∏_p (1 - p^{-1-a})^{-1} = ∑_n n^{-1-a}`.

## Main results

* `primeDifference_sum_le`: the positive prime difference sum.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Comparison with reciprocal power series -/

/-- Elementary comparison between a cutoff and exponential decay. -/
private lemma min_one_le_two_exp_difference {v : ℝ} (hv : 0 ≤ v) :
    min 1 v ≤ 2 * (1 - Real.exp (-v)) := by
  have he := exp_neg_le_one_div_one_add hv
  have hp : 0 < 1 + v := by linarith
  by_cases h : v ≤ 1
  · rw [min_eq_right h]
    have hb : 1 / (1 + v) ≤ 1 - v / 2 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]
    linarith
  · rw [min_eq_left (le_of_not_ge h)]
    have hb : 1 / (1 + v) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ hp).mpr
      linarith
    linarith

/-- Positive local Euler logarithms dominate differences of their parameters. -/
private lemma sub_le_log_euler_ratio {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    x - y ≤ Real.log ((1 - y) / (1 - x)) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
  rw [Real.log_div hx1.ne' hy1.ne'] at hh
  rw [Real.log_div hy1.ne' hx1.ne']
  have hq : (1 - x) / (1 - y) - 1 ≤ y - x := by
    have hr : (1 - x) / (1 - y) ≤ 1 + y - x := by
      apply (div_le_iff₀ hy1).mpr
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hyx)]
    linarith
  linarith

/-- The prime-difference summand is controlled by a local Euler logarithm. -/
private lemma prime_difference_local {t : ℝ} (ht : 1 < t) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    t ^ (-1 - a) * min 1 (h * Real.log t) ≤
      2 * Real.log ((1 - 1 / t ^ (1 + a + h)) / (1 - 1 / t ^ (1 + a))) := by
  have ht0 : 0 < t := by linarith
  have hpow1 : 1 < t ^ (1 + a) := Real.one_lt_rpow ht (by linarith)
  have hx : 1 / t ^ (1 + a) < (1 : ℝ) := (div_lt_one (by positivity)).mpr hpow1
  have hyx : 1 / t ^ (1 + a + h) ≤ 1 / t ^ (1 + a) :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
  have hlog := sub_le_log_euler_ratio (by positivity : (0 : ℝ) ≤ 1 / t ^ (1 + a + h)) hyx hx
  have he := mul_le_mul_of_nonneg_left
    (min_one_le_two_exp_difference (mul_nonneg hh (Real.log_pos ht).le))
    (by positivity : (0 : ℝ) ≤ 1 / t ^ (1 + a))
  have hrpow : t ^ (-1 - a) = 1 / t ^ (1 + a) := by
    have hadd : t ^ (-1 - a) * t ^ (1 + a) = 1 := by
      calc
        t ^ (-1 - a) * t ^ (1 + a) = t ^ ((-1 - a) + (1 + a)) := by
          rw [← Real.rpow_add ht0]
        _ = t ^ (0 : ℝ) := by congr 1; ring
        _ = 1 := by rw [Real.rpow_zero]
    have hne : t ^ (1 + a) ≠ 0 := by positivity
    have hx : t ^ (1 + a) * t ^ (-1 - a) = 1 := by rw [mul_comm]; exact hadd
    calc
      t ^ (-1 - a) = (t ^ (1 + a))⁻¹ := by
        exact mul_left_cancel₀ hne (by rw [hx, mul_inv_cancel₀ hne])
      _ = 1 / t ^ (1 + a) := by simp [one_div]
  have heq : 1 / t ^ (1 + a + h) = (1 / t ^ (1 + a)) * Real.exp (-(h * Real.log t)) := by
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht0,
      show Real.log t * (1 + a + h) = Real.log t * (1 + a) + h * Real.log t by ring,
      Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [heq] at hlog
  rw [heq, hrpow]
  nlinarith

/-- The convergent real zeta series includes its unit term. -/
private lemma reciprocal_power_series_one_le {s : ℝ} (hs : 1 < s) :
    1 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have h := (Real.summable_one_div_nat_rpow.mpr hs).sum_le_tsum {1}
    (fun n _ => by positivity : ∀ n ∉ ({1} : Finset ℕ), 0 ≤ 1 / (n : ℝ) ^ s)
  simpa using h

/-- Lower integral comparison for the convergent real zeta series. -/
private lemma reciprocal_power_series_lower {s : ℝ} (hs : 1 < s) :
    1 / (s - 1) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hsum := Real.summable_one_div_nat_rpow.mpr hs
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by have h : 1 ≤ x := hx; linarith) hxy (by linarith)
  have hsum' : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), one_div] using hsum
  have hh := AntitoneOn.integral_le_tsum_comp_add (f := fun t : ℝ => t ^ (-s)) 1
    (by simpa only [Nat.cast_one] using hanti) hsum'
    (fun t ht => Real.rpow_nonneg (by
      have h : (1 : ℝ) < t := by simpa only [Nat.cast_one, Set.mem_Ioi] using ht
      linarith) _)
  simp only [Nat.cast_one] at hh
  rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 1)] at hh
  simp only [Real.one_rpow] at hh
  have he := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0),
    div_zero, zero_add] at he
  simp_rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] at hh
  rw [he] at hh
  have heq : -1 / (-s + 1) = 1 / (s - 1) := by
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  simpa only [heq] using hh

/-- Euler product for the positive real reciprocal-power series. -/
private lemma reciprocal_power_series_hasProd {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : {p : ℕ // p.Prime} => (1 - 1 / ((p : ℕ) : ℝ) ^ s)⁻¹)
      (∑' n : ℕ, 1 / (n : ℝ) ^ s) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n : ℝ) ^ s
      map_zero' := by simp [Real.zero_rpow (by linarith : s ≠ 0)]
      map_one' := by simp
      map_mul' := by
        intro n m
        simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div,
          mul_inv_rev]
        ring }
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (show Summable (fun n => ‖f n‖) by
      change Summable (fun n : ℕ => ‖1 / (n : ℝ) ^ s‖)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ((_:ℕ) : ℝ) ^ s)]
        using (Real.summable_one_div_nat_rpow.mpr hs))

/-- A finite product of factors at least one is bounded by their convergent product. -/
private lemma finite_real_prod_le_hasProd {ι : Type*} {f : ι → ℝ} {v : ℝ}
    (hf : ∀ i, 1 ≤ f i) (hprod : HasProd f v) (S : Finset ι) :
    (∏ i ∈ S, f i) ≤ v := by
  apply ge_of_tendsto hprod
  apply Filter.eventually_atTop.mpr
  refine ⟨S, fun T hST => ?_⟩
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hST (fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans
      (hf i))
    (fun i _ _ => hf i)

/-- Uniform finite Euler-ratio bound by the quotient of the real zeta series. -/
private lemma finite_prime_euler_ratio_le {s t : ℝ} (hs : 1 < s) (hst : s ≤ t)
    (S : Finset {p : ℕ // p.Prime}) :
    (∏ p ∈ S, (1 - 1 / ((p : ℕ) : ℝ) ^ t) / (1 - 1 / ((p : ℕ) : ℝ) ^ s)) ≤
      (∑' n : ℕ, 1 / (n : ℝ) ^ s) / (∑' n : ℕ, 1 / (n : ℝ) ^ t) := by
  have ht : 1 < t := hs.trans_le hst
  have hratio := (reciprocal_power_series_hasProd hs).div₀
    (reciprocal_power_series_hasProd ht)
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (reciprocal_power_series_one_le ht)))
  have heq (p : {p : ℕ // p.Prime}) : (1 - 1 / ((p : ℕ) : ℝ) ^ s)⁻¹ /
      (1 - 1 / ((p : ℕ) : ℝ) ^ t)⁻¹ = (1 - 1 / ((p : ℕ) : ℝ) ^ t) / (1 - 1 / ((p : ℕ) : ℝ) ^ s) :=
          by
    simp [div_eq_mul_inv, mul_comm]
  simp_rw [heq] at hratio
  apply finite_real_prod_le_hasProd _ hratio S
  intro p
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  have hsp : 1 < ((p : ℕ) : ℝ) ^ s := Real.one_lt_rpow hp (by linarith)
  have hstp : ((p : ℕ) : ℝ) ^ s ≤ ((p : ℕ) : ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le hp.le hst
  have hxs : 1 / ((p : ℕ) : ℝ) ^ s < (1 : ℝ) := (div_lt_one (by positivity)).mpr hsp
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < 1 - 1 / ((p : ℕ) : ℝ) ^ s)).mpr
  have hh := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((p : ℕ) : ℝ) ^ s) hstp
  linarith

/-- An explicit quotient bound for two nearby real zeta series. -/
private lemma reciprocal_power_series_ratio_le {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    (hh : 0 ≤ h) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + a)) / (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + a + h)) ≤
      (3 / 2 : ℝ) * (1 + 2 * h / a) := by
  have hs : 1 < 1 + a := by linarith
  have ht : 1 < 1 + a + h := by linarith
  have hlow := reciprocal_power_series_lower ht
  have hu := tsum_one_div_rpow_le hs
  have hdenpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + a + h) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (reciprocal_power_series_one_le ht)
  rw [show 1 + a + h - 1 = a + h by ring] at hlow
  rw [show 1 + a - 1 = a by ring] at hu
  have hq : (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + a)) / (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + a + h)) ≤
      (1 + 1 / a) / (1 / (a + h)) :=
    div_le_div₀ (by positivity) hu (by positivity) hlow
  apply hq.trans
  have hah : 0 < a + h := by linarith
  field_simp
  nlinarith

/-- The positive prime-difference bound for every finite set of primes. -/
private lemma prime_difference_finite {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hh : 0 ≤ h)
    (S : Finset {p : ℕ // p.Prime}) :
    (∑ p ∈ S, (p : ℝ) ^ (-1 - a) * min 1 (h * Real.log p)) ≤
      2 * Real.log (3 / 2) + 2 * Real.log (1 + 2 * h / a) := by
  have hp (p : {p : ℕ // p.Prime}) : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  have hpos (p : {p : ℕ // p.Prime}) :
      0 < (1 - 1 / ((p : ℕ) : ℝ) ^ (1 + a + h)) / (1 - 1 / ((p : ℕ) : ℝ) ^ (1 + a)) := by
    have hp0 : (0 : ℝ) < (p : ℕ) := lt_trans (by norm_num) (hp p)
    apply div_pos <;> apply sub_pos.mpr <;> apply (div_lt_one (by positivity)).mpr
    · exact Real.one_lt_rpow (hp p) (by linarith)
    · exact Real.one_lt_rpow (hp p) (by linarith)
  have hlocal := Finset.sum_le_sum (s := S) (fun p _ => prime_difference_local (hp p) ha hh)
  rw [← Finset.mul_sum, ← Real.log_prod (fun p _ => (hpos p).ne')] at hlocal
  have hprod := (finite_prime_euler_ratio_le (by linarith : 1 < 1 + a)
    (show 1 + a ≤ 1 + a + h by linarith) S).trans (reciprocal_power_series_ratio_le ha ha1 hh)
  have hlog := Real.log_le_log (Finset.prod_pos (fun p _ => hpos p)) hprod
  rw [Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0)
    (by positivity : (1 : ℝ) + 2 * h / a ≠ 0)] at hlog
  linarith

/-- The positive prime-difference series is summable. -/
private lemma prime_difference_summable {a h : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hh : 0 ≤ h) :
    Summable (fun p : {p : ℕ // p.Prime} => (p : ℝ) ^ (-1 - a) * min 1 (h * Real.log p)) := by
  apply summable_of_sum_le _ (prime_difference_finite ha ha1 hh)
  intro p
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  exact mul_nonneg (by positivity) (le_min (by norm_num) (mul_nonneg hh (Real.log_pos hp).le))

/-- Positive prime difference sum: for `0 < a ≤ 1/2` and `h ≥ 0`,
`∑_p p^{-1-a} min(1, h log p) ≤ 2 log(3/2) + 2 log(1 + 2h/a)`, the sum running over all primes. -/
theorem primeDifference_sum_le {a h : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hh : 0 ≤ h) :
    ∑' p : {p : ℕ // p.Prime},
        (p : ℝ) ^ (-1 - a) * min 1 (h * Real.log p) ≤
      2 * Real.log (3 / 2) + 2 * Real.log (1 + 2 * h / a) :=
  (prime_difference_summable ha0 ha hh).tsum_le_of_sum_le (prime_difference_finite ha0 ha hh)

end AnalyticRankExpDecay
