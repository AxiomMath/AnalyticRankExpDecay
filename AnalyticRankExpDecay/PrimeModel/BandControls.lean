module

public import AnalyticRankExpDecay.PrimeModel.Defs

import AnalyticRankExpDecay.PrimeModel.BandData
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Band controls, the reciprocal degree budget and the endpoint lower bound

For admissible band data the working edge `w_i` lies between `max (v_*, u_i / 2)` and `u_i`, and
`u_i ≤ 1/16`: both follow from comparing `i` with `M = ⌈log (b / v_*) / log 2⌉`. Since each
retained degree is at least twice the next, `∑_{s < R_i} 1 / k_s ≤ 2 / K_i`. Finally the last
retained degree satisfies `k_{R_i - 1}² ≤ e^{(𝔨 + 2)/𝔞} (2 + 𝒩_i)^{1/10}`, which bounds the final
endpoint exponent `θ_i = ε₀ w_i / k_{R_i - 1}²` from below.

## Main results

* `bandUpper_le`: `u_i ≤ 1/16`.
* `band_lower_control`: `max (v_*, u_i / 2) ≤ w_i`.
* `band_upper_control`: `w_i < u_i`.
* `degree_budget`: `∑_{s < R_i} 1 / k_s ≤ 2 / K_i` when `R_i ≥ 1`.
* `stopDegree_lt_affine`: `K_i < 𝔨 + 𝔟 log (2 + 𝒩_i) + 2`.
* `endpoint_lower`: `c₀* w_i (2 + 𝒩_i)^{-1/10} ≤ θ_i` when `R_i ≥ 1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- **Upper edge bound.** For every `i ≥ 0`, `u_i ≤ 1/16`. -/
theorem bandUpper_le (i : ℕ) : bandUpper i ≤ 1 / 16 := by
  have hh : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  unfold bandUpper bandTop
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem bandUpper_gt_bottom_iff {D : ℝ} {J i : ℕ} (hD : 0 < logScale D) :
    bandBottom D J < bandUpper i ↔
      (i : ℝ) < Real.log (bandTop / bandBottom D J) / Real.log 2 := by
  have hv := bandBottom_pos (J := J) hD
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < bandTop := by norm_num [bandTop]
  rw [lt_div_iff₀ h2, ← Real.log_pow]
  rw [Real.log_lt_log_iff (by positivity) (div_pos ht hv)]
  unfold bandUpper
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ hv]
  constructor <;> intro h <;> nlinarith

private theorem bandUpper_le_bottom_iff {D : ℝ} {J i : ℕ} (hD : 0 < logScale D) :
    bandUpper i ≤ bandBottom D J ↔
      Real.log (bandTop / bandBottom D J) / Real.log 2 ≤ (i : ℝ) := by
  simpa only [not_lt] using not_congr (bandUpper_gt_bottom_iff (i := i) hD)

private theorem bandBottom_lt_upper {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    bandBottom D J < bandUpper i := by
  apply (bandUpper_gt_bottom_iff h.logScale_pos).mpr
  have hh := h.2.2.2.2.2
  change i < ⌈Real.log (bandTop / bandBottom D J) / Real.log 2⌉₊ at hh
  exact (Nat.lt_ceil).mp hh

/-- **Lower band control.** For admissible band data, `w_i ≥ max (v_*, u_i / 2)`. -/
theorem band_lower_control (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) :
    max (bandBottom D J) (bandUpper i / 2) ≤ bandLower D J i := by
  have he : bandUpper i / 2 = bandUpper (i + 1) := by
    unfold bandUpper
    rw [pow_succ]
    ring
  unfold bandLower
  split_ifs with hi
  · apply max_le
    · rw [he]
      exact ((bandUpper_gt_bottom_iff h.logScale_pos).mpr (Nat.lt_ceil.mp hi)).le
    · exact le_rfl
  · apply max_le le_rfl
    rw [he]
    apply (bandUpper_le_bottom_iff h.logScale_pos).mpr
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_not_gt hi))

/-- **Upper band control.** For admissible band data, `w_i < u_i`. -/
theorem band_upper_control (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) :
    bandLower D J i < bandUpper i := by
  unfold bandLower
  split
  · have := bandUpper_pos i
    linarith
  · exact bandBottom_lt_upper h

private theorem reciprocal_blockDegree_prefix {D : ℝ} {j i n : ℕ}
    (hn : n < retainedCount D j i) :
    (∑ s ∈ Finset.range (n + 1), 1 / (blockDegree D s : ℝ)) ≤ 2 / (blockDegree D n : ℝ) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  | succ n ih =>
    have hn' : n < retainedCount D j i := by omega
    have hn0 : (0 : ℝ) < blockDegree D n := by exact_mod_cast blockDegree_pos_of_retained hn'
    have hn10 : (0 : ℝ) < blockDegree D (n + 1) := by exact_mod_cast blockDegree_pos_of_retained hn
    have hc := blockDegree_succ_double_le D n
      ((minDegree_le_stopDegree j i).trans (stopDegree_lt_blockDegree hn').le)
    have hcR : 2 * (blockDegree D (n + 1) : ℝ) ≤ (blockDegree D n : ℝ) := by exact_mod_cast hc
    have hd : 2 / (blockDegree D n : ℝ) ≤ 1 / (blockDegree D (n + 1) : ℝ) := by
      apply (div_le_div_iff₀ hn0 hn10).mpr
      simpa using hcR
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 / (blockDegree D n : ℝ) + 1 / (blockDegree D (n + 1) : ℝ) := add_le_add (ih hn') le_rfl
      _ ≤ 1 / (blockDegree D (n + 1) : ℝ) + 1 / (blockDegree D (n + 1) : ℝ) := add_le_add hd le_rfl
      _ = _ := by ring

/-- **Reciprocal degree budget.** If the retained list is nonempty (`R_i ≥ 1`), then
`∑_{0 ≤ s < R_i} 1 / k_s ≤ 2 / K_i`. -/
theorem degree_budget (D : ℝ) (j i : ℕ) (hR : 1 ≤ retainedCount D j i) :
    ∑ s ∈ Finset.range (retainedCount D j i), 1 / (blockDegree D s : ℝ) ≤
      2 / (stopDegree j i : ℝ) := by
  have hK : (0 : ℝ) < stopDegree j i := by
    have := minDegree_le_stopDegree j i
    have : 0 < stopDegree j i := lt_of_lt_of_le (by norm_num [minDegree]) this
    exact_mod_cast this
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
  have hn : n < retainedCount D j i := by omega
  have h := reciprocal_blockDegree_prefix hn
  have hcR : (stopDegree j i : ℝ) ≤ blockDegree D n := by
    exact_mod_cast (stopDegree_lt_blockDegree hn).le
  rw [he]
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) hK hcR)

theorem stopDegree_lt_affine (j i : ℕ) :
    (stopDegree j i : ℝ) <
      (minDegree : ℝ) + stopGrowth * Real.log (2 + (bandWork j i : ℝ)) + 2 := by
  have hlog : 0 ≤ Real.log (2 + (bandWork j i : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (bandWork j i); linarith)
  have hx : 0 ≤ ((minDegree : ℝ) + stopGrowth * Real.log (2 + (bandWork j i : ℝ))) / 2 := by
    have : 0 ≤ stopGrowth := by norm_num [stopGrowth]
    positivity
  have hc := Nat.ceil_lt_add_one hx
  unfold stopDegree
  push_cast
  linarith

private theorem lastDegree_log_le {D : ℝ} {j i : ℕ} (hR : 0 < retainedCount D j i) :
    2 * degreeGrowth * Real.log (blockDegree D (retainedCount D j i - 1)) ≤
      (stopDegree j i : ℝ) := by
  have he : retainedCount D j i - 1 + 1 = retainedCount D j i := by omega
  have hs := blockDegree_retainedCount_le D j i
  have hr : (blockDegree D (retainedCount D j i) : ℝ) ≤ (stopDegree j i : ℝ) := by exact_mod_cast hs
  have hc := Nat.le_ceil (degreeGrowth * Real.log (blockDegree D (retainedCount D j i - 1)))
  have hd : (blockDegree D (retainedCount D j i) : ℝ) =
      2 * (⌈degreeGrowth * Real.log (blockDegree D (retainedCount D j i - 1))⌉₊ : ℝ) := by
    conv_lhs => rw [← he]
    rw [blockDegree]
    push_cast
    rfl
  rw [hd] at hr
  linarith

private theorem lastDegree_sq_le {D : ℝ} {j i : ℕ} (hR : 0 < retainedCount D j i) :
    (blockDegree D (retainedCount D j i - 1) : ℝ) ^ 2 ≤
      Real.exp (((minDegree : ℝ) + 2) / degreeGrowth) *
        Real.rpow (2 + (bandWork j i : ℝ)) (1 / 10 : ℝ) := by
  have hk : (0 : ℝ) < blockDegree D (retainedCount D j i - 1) := by
    exact_mod_cast blockDegree_pos_of_retained (Nat.sub_lt hR one_pos)
  have hb : (0 : ℝ) < 2 + (bandWork j i : ℝ) := by positivity
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.log_le_iff_le_exp (sq_pos_of_pos hk),
    Real.log_pow]
  have hl := lastDegree_log_le hR
  have hs := stopDegree_lt_affine j i
  norm_num [degreeGrowth, stopGrowth] at hl hs ⊢
  linarith

private theorem endpointExponent_lower {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) (hR : 0 < retainedCount D j i) :
    endpointConstant * bandLower D J i * Real.rpow (2 + (bandWork j i : ℝ)) (-1 / 10 : ℝ) ≤
      endpointExponent D J j i := by
  have hk : (0 : ℝ) < blockDegree D (retainedCount D j i - 1) := by
    exact_mod_cast blockDegree_pos_of_retained (Nat.sub_lt hR one_pos)
  have hb : (0 : ℝ) < 2 + (bandWork j i : ℝ) := by positivity
  have hh := div_le_div_of_nonneg_left (le_of_lt (mul_pos primeBudget_pos h.bandLower_pos))
    (sq_pos_of_pos hk) (lastDegree_sq_le hR)
  change _ ≤ endpointExponent D J j i at hh
  convert hh using 1
  unfold endpointConstant
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hb]
  rw [show -((minDegree : ℝ) + 2) / degreeGrowth = -(((minDegree : ℝ) + 2) / degreeGrowth) by ring,
    Real.exp_neg]
  rw [show Real.log (2 + (bandWork j i : ℝ)) * (-1 / 10) =
      -(Real.log (2 + (bandWork j i : ℝ)) * (1 / 10)) by ring, Real.exp_neg]
  ring

/-- **Endpoint lower bound.** For admissible band data with a nonempty retained list,
`θ_i ≥ c₀* w_i (2 + 𝒩_i)^{-1/10}`. -/
theorem endpoint_lower (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) :
    endpointConstant * bandLower D J i * (2 + (bandWork j i : ℝ)) ^ (-(1 / 10 : ℝ)) ≤
      endpointExponent D J j i := by
  have hneg : (-(1 / 10 : ℝ)) = (-1 / 10 : ℝ) := by norm_num
  rw [hneg]
  exact endpointExponent_lower h hR

end AnalyticRankExpDecay
