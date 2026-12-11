module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Lemma

/-!
# Elementary real inequalities

Elementary inequalities for real numbers: products of `1 + |·|`, interpolation of real powers,
geometric sums, floors of doubled naturals, and the bound `ζ(s) ≤ 1 + 1/(s - 1)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-- `1 + |t + v| ≤ (1 + |t|)(1 + |v|)`. -/
lemma one_add_abs_add_le (t v : ℝ) : 1 + |t + v| ≤ (1 + |t|) * (1 + |v|) := by
  have := abs_add_le t v
  nlinarith [abs_nonneg t, abs_nonneg v]

/-- For `u > 0` and `α ≤ γ ≤ β`, `u ^ γ ≤ u ^ α + u ^ β`. -/
theorem rpow_le_rpow_add_rpow_of_mem_Icc {u α β γ : ℝ} (hu : 0 < u) (h1 : α ≤ γ) (h2 : γ ≤ β) :
    u ^ γ ≤ u ^ α + u ^ β := by
  rcases le_total u 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hu h h1
    have := Real.rpow_nonneg hu.le β
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    have := Real.rpow_nonneg hu.le α
    linarith

/-- A geometric sum with ratio at least two is at most twice its last term. -/
theorem geom_sum_le_two_mul_pow {x : ℝ} (hx : 2 ≤ x) (H : ℕ) :
    ∑ h ∈ Finset.range (H + 1), x ^ h ≤ 2 * x ^ H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ]
    have hx0 : 0 ≤ x ^ H := pow_nonneg (by linarith) H
    have : 2 * x ^ H ≤ x ^ (H + 1) := by
      rw [pow_succ]
      nlinarith
    linarith

/-- `⌊2 Y⌋₊ = 2 Y` for a natural number `Y`. -/
theorem natFloor_two_mul_natCast (Y : ℕ) : ⌊2 * (Y : ℝ)⌋₊ = 2 * Y := by
  rw [show (2 : ℝ) * (Y : ℝ) = ((2 * Y : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]

/-- Integral comparison for the reciprocal-power series. -/
theorem tsum_one_div_rpow_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ s) ≤ 1 + 1 / (s - 1) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by have := hx; simp only [Set.mem_Ici] at this; linarith)
      hxy (by linarith)
  have hint := integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 1)
  have hb := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-s)) 1
    (by simpa using hanti) (by simpa using hint) (fun t ht => by
      have : 0 < t := by have := ht; simp only [Set.mem_Ioi] at this; push_cast at this; linarith
      positivity)
  norm_num only [Nat.cast_one] at hb
  rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 1)] at hb
  simp only [Real.one_rpow] at hb
  simp_rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (((_ : ℕ) + 1 + 1 : ℕ) : ℝ)),
    inv_eq_one_div] at hb
  have hsum := Real.summable_one_div_nat_rpow.mpr hs
  have he := hsum.sum_add_tsum_nat_add 2
  have hs0 : s ≠ 0 := by linarith
  norm_num [Finset.sum_range_succ, Real.zero_rpow hs0] at he
  have htail : (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ s) ≤ 1 / (s - 1) := by
    have heq : -1 / (-s + 1) = 1 / (s - 1) := by
      rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
    simpa only [show (1 : ℕ) + 1 = 2 from rfl, Nat.add_assoc, heq] using hb
  simp only [Nat.cast_add, Nat.cast_ofNat, one_div] at htail ⊢
  linarith

end AnalyticRankExpDecay
