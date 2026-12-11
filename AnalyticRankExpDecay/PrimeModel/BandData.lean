module

public import AnalyticRankExpDecay.PrimeModel.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Elementary facts about admissible band data and block degrees

For admissible band data `ModelBandData D J j i` (`D > e^e`, `J ≥ max(256, 2𝔨)`, `J ≤ j ≤ L/64`,
`v_* < b`, `i < M`, with `L = log D`) this file records the elementary consequences used by the
degree budgets and the prime-block partition: `L > e`, the band edges `v_*`, `u_i` and `w_i` are
positive, and `ε₀ > 0`. It also proves the basic properties of the block degrees
`k_0 = 2 ⌈𝔞 log L⌉`, `k_{s+1} = 2 ⌈𝔞 log k_s⌉`: above `𝔨` each step at least halves the
degree, so the stopping rule `k_s ≤ K_i` is reached, and the retained degrees `k_s`, `s < R_i`,
are positive, exceed `K_i` and strictly decrease.

## Main results

* `ModelBandData.exp_one_lt_logScale`: `e < log D`.
* `ModelBandData.bandLower_pos`: `0 < w_i`.
* `two_mul_ceil_degreeGrowth_log_le`: `2 ⌈𝔞 log k⌉ ≤ k / 2` for `k ≥ 𝔨`.
* `blockDegree_retainedCount_le`: the stopping rule holds at `R_i`.
* `stopDegree_lt_blockDegree`: every retained degree exceeds `K_i`.
* `blockDegree_strictAnti_retained`: the retained degrees strictly decrease.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The scale -/

section Scale

variable {D : ℝ} {J j i : ℕ}

theorem ModelBandData.exp_one_lt_logScale (h : ModelBandData D J j i) :
    Real.exp 1 < logScale D := by
  have hh := Real.log_lt_log (Real.exp_pos (Real.exp 1)) h.1
  rwa [Real.log_exp] at hh

theorem ModelBandData.one_lt (h : ModelBandData D J j i) : 1 < D :=
  (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans h.1

theorem ModelBandData.two_le_logScale (h : ModelBandData D J j i) : 2 ≤ logScale D := by
  linarith [h.exp_one_lt_logScale, Real.add_one_le_exp (1 : ℝ)]

theorem ModelBandData.one_lt_logScale (h : ModelBandData D J j i) : 1 < logScale D := by
  linarith [h.two_le_logScale]

theorem ModelBandData.logScale_pos (h : ModelBandData D J j i) : 0 < logScale D := by
  linarith [h.two_le_logScale]

theorem ModelBandData.one_lt_logLogScale (h : ModelBandData D J j i) : 1 < logLogScale D := by
  have h2 := Real.log_lt_log (Real.exp_pos 1) h.exp_one_lt_logScale
  rwa [Real.log_exp] at h2

end Scale

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  linarith

/-! ### Band edges and the prime budget -/

theorem bandBottom_pos {D : ℝ} {J : ℕ} (hD : 0 < logScale D) : 0 < bandBottom D J :=
  Real.rpow_pos_of_pos hD _

theorem bandUpper_pos (i : ℕ) : 0 < bandUpper i := by
  unfold bandUpper bandTop
  positivity

theorem ModelBandData.bandLower_pos {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    0 < bandLower D J i := by
  unfold bandLower
  split
  · exact div_pos (bandUpper_pos i) (by norm_num)
  · exact bandBottom_pos h.logScale_pos

theorem primeBudget_pos : 0 < primeBudget := by
  unfold primeBudget
  positivity

theorem primeBudget_lt : primeBudget < 1 / 1024 := by
  unfold primeBudget
  have : Real.exp (-(minDegree : ℝ) / degreeGrowth) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num [minDegree, degreeGrowth])
  linarith

theorem ModelBandData.one_le_blockEndpoint {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i)
    (s : ℕ) : 1 ≤ blockEndpoint D J i s :=
  Real.one_le_rpow h.one_lt.le
    (div_nonneg (mul_nonneg primeBudget_pos.le h.bandLower_pos.le) (sq_nonneg _))

theorem ModelBandData.one_le_finalEndpoint {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    1 ≤ finalEndpoint D J j i :=
  h.one_le_blockEndpoint _

/-! ### Degree contraction -/

theorem log_minDegree_le : Real.log (minDegree : ℝ) ≤ 31 := by
  have h := Real.log_le_log (show (0 : ℝ) < minDegree by norm_num [minDegree])
    (show (minDegree : ℝ) ≤ (2 : ℝ) ^ 31 by norm_num [minDegree])
  rw [Real.log_pow] at h
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

/-- A global affine bound for the logarithm, based at the fixed degree threshold. -/
theorem log_le_degree_affine {k : ℝ} (hk : (minDegree : ℝ) ≤ k) :
    Real.log k ≤ 30 + k / (minDegree : ℝ) := by
  have hk0 : 0 < k := lt_of_lt_of_le (by norm_num [minDegree]) hk
  have hm0 : (0 : ℝ) < minDegree := by norm_num [minDegree]
  have h := Real.log_le_sub_one_of_pos (div_pos hk0 hm0)
  rw [Real.log_div hk0.ne' hm0.ne'] at h
  linarith [log_minDegree_le]

/-- For real `k ≥ 𝔨`, `2 ⌈𝔞 log k⌉ ≤ k / 2`. -/
theorem two_mul_ceil_degreeGrowth_log_le {k : ℝ} (hk : (minDegree : ℝ) ≤ k) :
    2 * (⌈degreeGrowth * Real.log k⌉₊ : ℝ) ≤ k / 2 := by
  have hk1 : 1 ≤ k := le_trans (by norm_num [minDegree]) hk
  have ha0 : 0 ≤ degreeGrowth * Real.log k :=
    mul_nonneg (by norm_num [degreeGrowth]) (Real.log_nonneg hk1)
  have hc := Nat.ceil_lt_add_one ha0
  have hl := log_le_degree_affine hk
  norm_num [degreeGrowth, minDegree] at hc hl hk ⊢
  linarith

/-! ### Block degrees and the stopping rule -/

/-- Every stopping threshold is at least the fixed minimum degree. -/
theorem minDegree_le_stopDegree (j i : ℕ) : minDegree ≤ stopDegree j i := by
  have hlog : 0 ≤ Real.log (2 + (bandWork j i : ℝ)) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (bandWork j i); linarith)
  have hh := Nat.le_ceil (((minDegree : ℝ) + stopGrowth * Real.log (2 + (bandWork j i : ℝ))) / 2)
  have hreal : (minDegree : ℝ) ≤ (stopDegree j i : ℝ) := by
    unfold stopDegree
    push_cast
    dsimp [stopGrowth] at hh ⊢
    linarith
  exact_mod_cast hreal

/-- Above `𝔨`, one step of the degree recursion at least halves the degree. -/
theorem blockDegree_succ_double_le (D : ℝ) (s : ℕ) (hs : minDegree ≤ blockDegree D s) :
    2 * blockDegree D (s + 1) ≤ blockDegree D s := by
  have hh := two_mul_ceil_degreeGrowth_log_le (k := (blockDegree D s : ℝ)) (by exact_mod_cast hs)
  have he : (blockDegree D (s + 1) : ℝ) =
      2 * (⌈degreeGrowth * Real.log (blockDegree D s)⌉₊ : ℝ) := by
    simp only [blockDegree, Nat.cast_mul, Nat.cast_ofNat]
  rw [← he] at hh
  have : 2 * (blockDegree D (s + 1) : ℝ) ≤ (blockDegree D s : ℝ) := by linarith
  exact_mod_cast this

/-- A sequence of naturals that strictly decreases while above `K` eventually reaches `K`. -/
theorem exists_le_of_strict_decrease_above (f : ℕ → ℕ) (K : ℕ)
    (h : ∀ n, K < f n → f (n + 1) < f n) : ∃ n, f n ≤ K := by
  by_contra hn
  have habove : ∀ n, K < f n := by simpa using hn
  have hbound (n : ℕ) : f n + n ≤ f 0 := by
    induction n with
    | zero => simp
    | succ n ih => have := h n (habove n); omega
  have := hbound (f 0 + 1)
  omega

/-- The stopping rule is reached for every scale and every pair of band indices. -/
theorem exists_blockDegree_le_stopDegree (D : ℝ) (j i : ℕ) :
    ∃ s, blockDegree D s ≤ stopDegree j i := by
  apply exists_le_of_strict_decrease_above
  intro s hs
  have hh := blockDegree_succ_double_le D s ((minDegree_le_stopDegree j i).trans hs.le)
  have hm : 0 < blockDegree D s := lt_of_lt_of_le (by norm_num [minDegree])
    ((minDegree_le_stopDegree j i).trans hs.le)
  omega

/-- The first stopped degree satisfies the threshold inequality. -/
theorem blockDegree_retainedCount_le (D : ℝ) (j i : ℕ) :
    blockDegree D (retainedCount D j i) ≤ stopDegree j i := by
  obtain ⟨s, hs⟩ := exists_blockDegree_le_stopDegree D j i
  exact Nat.sInf_mem (s := {s : ℕ | blockDegree D s ≤ stopDegree j i}) ⟨s, hs⟩

/-- Every retained degree exceeds the stopping threshold. -/
theorem stopDegree_lt_blockDegree {D : ℝ} {j i s : ℕ} (hs : s < retainedCount D j i) :
    stopDegree j i < blockDegree D s := by
  by_contra h
  have hm : s ∈ {s : ℕ | blockDegree D s ≤ stopDegree j i} := le_of_not_gt h
  have hh : retainedCount D j i ≤ s := Nat.sInf_le hm
  omega

/-- A retained block has positive degree. -/
theorem blockDegree_pos_of_retained {D : ℝ} {j i s : ℕ} (hs : s < retainedCount D j i) :
    0 < blockDegree D s :=
  lt_of_le_of_lt (Nat.zero_le _) (stopDegree_lt_blockDegree hs)

/-- The retained degrees strictly decrease. -/
theorem blockDegree_strictAnti_retained {D : ℝ} {j i s t : ℕ} (hst : s < t)
    (ht : t < retainedCount D j i) : blockDegree D t < blockDegree D s := by
  induction t with
  | zero => omega
  | succ t ih =>
    have htR : t < retainedCount D j i := by omega
    have hc := blockDegree_succ_double_le D t
      ((minDegree_le_stopDegree j i).trans (stopDegree_lt_blockDegree htR).le)
    have hp := blockDegree_pos_of_retained htR
    have hh : blockDegree D (t + 1) < blockDegree D t := by omega
    by_cases he : s = t
    · simpa [he] using hh
    · exact hh.trans (ih (by omega) htR)

theorem blockDegree_even (D : ℝ) (s : ℕ) : Even (blockDegree D s) := by
  cases s <;> simp only [blockDegree] <;> exact even_two_mul _

end AnalyticRankExpDecay
