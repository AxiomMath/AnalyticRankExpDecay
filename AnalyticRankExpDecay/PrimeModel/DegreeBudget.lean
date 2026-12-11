module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.PrimeModel.BandControls
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.PrimeModel.SignedPrimeSum
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The location of the small-prime cutoff and the endpoints, and the drift upper bound

For admissible band data the band count satisfies `M ≤ 1 + 16 log L` and the work parameter
`𝒩_i = j (i + 1)` satisfies `log (2 + 𝒩_i) ≤ 17 log L + 2`. Comparing with the first degree
`k_0 = 2 ⌈𝔞 log L⌉` shows that, for each `J` and all `D` beyond one threshold chosen before `j`
and `i`, the retained list is nonempty, the small-prime cutoff `y = (η L / (512 log (2 + L)))²`
is at least `5`, and `y < z_0`. The endpoint exponent satisfies `0 < θ_i < 1/256`.

The last part proves the drift upper bound `A₂(σ; y, z) ≤ (1/2) log log (3z) + C_f`, from
`b_{2,p} = (1 - λ_f(p²) + 1_{p ∣ q_f}) / 2`, Mertens' theorem and the bounded signed prime sum of
`λ_f(p²)`.

## Main results

* `retainedCount_pos_of_large`: `R_i ≥ 1` for large `D`.
* `endpointExponent_pos`, `endpointExponent_lt`: `0 < θ_i < 1/256`.
* `smallPrimeCutoff_ge_five_of_large`: `y ≥ 5` for large `D`.
* `smallPrimeCutoff_lt_blockEndpoint_zero_of_large`: `y < z_0` for large `D`.
* `quadraticDrift_le`: the drift upper bound.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The band count and the work parameter -/

/-- The band count is at most an explicit affine function of the second logarithm. -/
private lemma bandCount_le_affine {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    (bandCount D J : ℝ) ≤ 1 + 16 * logLogScale D := by
  have hv := bandBottom_pos (J := J) h.logScale_pos
  have ht : 0 < bandTop := by norm_num [bandTop]
  have hq : 0 ≤ Real.log (bandTop / bandBottom D J) / Real.log 2 := by
    apply div_nonneg
    · apply Real.log_nonneg
      exact (one_le_div hv).mpr h.2.2.2.2.1.le
    · exact (Real.log_pos (by norm_num)).le
  have hc := Nat.ceil_lt_add_one hq
  have he : Real.log (bandTop / bandBottom D J) =
      Real.log bandTop + (8 / (J : ℝ)) * logLogScale D := by
    rw [Real.log_div ht.ne' hv.ne']
    unfold bandBottom
    have hR : (logScale D).rpow (-8 / (J : ℝ)) =
        Real.exp (Real.log (logScale D) * (-8 / (J : ℝ))) :=
      Real.rpow_def_of_pos h.logScale_pos (-8 / (J : ℝ))
    rw [hR]
    rw [Real.log_exp]
    dsimp [logLogScale]
    ring
  have hj : (1 : ℝ) ≤ J := by
    have := h.2.1
    have : 1 ≤ J := by omega
    exact_mod_cast this
  have hcoeff : 8 / (J : ℝ) ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have htop : Real.log bandTop ≤ 0 := Real.log_nonpos ht.le (by norm_num [bandTop])
  have hl := h.one_lt_logLogScale
  have hnum : Real.log (bandTop / bandBottom D J) ≤ 8 * logLogScale D := by
    rw [he]
    nlinarith
  have hquot : Real.log (bandTop / bandBottom D J) / Real.log 2 ≤ 16 * logLogScale D := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    nlinarith [half_le_log_two]
  change (bandCount D J : ℝ) < _ at hc
  linarith

/-- The literal work parameter grows no faster than an explicit logarithmic envelope. -/
private lemma bandWork_le_envelope {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    (bandWork j i : ℝ) ≤ logScale D * (1 + 16 * logLogScale D) := by
  have hj : (j : ℝ) ≤ logScale D := by
    have := h.2.2.2.1
    have := h.logScale_pos
    linarith
  have hi : (i + 1 : ℝ) ≤ (bandCount D J : ℝ) := by exact_mod_cast h.2.2.2.2.2
  unfold bandWork
  push_cast
  exact mul_le_mul hj (hi.trans (bandCount_le_affine h)) (by positivity)
    h.logScale_pos.le

/-- The logarithm of the shifted work parameter is linearly controlled by the second logarithm. -/
private lemma log_bandWork_le {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    Real.log (2 + (bandWork j i : ℝ)) ≤ 17 * logLogScale D + 2 := by
  have hL : 1 ≤ logScale D := by
    have hh := Real.log_lt_log (Real.exp_pos (Real.exp 1)) h.1
    rw [Real.log_exp] at hh
    have he := Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 1 by norm_num)
    exact (he.trans hh).le
  have hell := h.one_lt_logLogScale
  have he : 2 + (bandWork j i : ℝ) ≤ logScale D * (3 + 16 * logLogScale D) := by
    have := bandWork_le_envelope h
    nlinarith
  have hh := Real.log_le_log (show (0 : ℝ) < 2 + (bandWork j i : ℝ) by positivity) he
  have hpos : 0 < 3 + 16 * logLogScale D := by linarith
  have hLpos : 0 < logScale D := h.logScale_pos
  rw [Real.log_mul hLpos.ne' hpos.ne'] at hh
  have hb := Real.log_le_sub_one_of_pos hpos
  dsimp [logLogScale] at hb hh ⊢
  linarith

/-! ### Nonempty retained lists -/

/-- A single explicit second-logarithm threshold ensures retention, uniformly in both indices. -/
private lemma retainedCount_pos_of_logLog {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) (hell : (minDegree : ℝ) ≤ logLogScale D) :
    0 < retainedCount D j i := by
  have hs := stopDegree_lt_affine j i
  have hw := log_bandWork_le h
  have hk := Nat.le_ceil (degreeGrowth * logLogScale D)
  have he : (blockDegree D 0 : ℝ) = 2 * (⌈degreeGrowth * logLogScale D⌉₊ : ℝ) := by
    simp [blockDegree]
  have hlt : (stopDegree j i : ℝ) < (blockDegree D 0 : ℝ) := by
    rw [he]
    norm_num [degreeGrowth, stopGrowth, minDegree] at hs hk hell ⊢
    linarith
  have hn : stopDegree j i < blockDegree D 0 := by exact_mod_cast hlt
  have hh := blockDegree_retainedCount_le D j i
  by_contra hhR
  have hz : retainedCount D j i = 0 := by omega
  rw [hz] at hh
  omega

/-- A threshold chosen before the band indices makes every admissible retained list nonempty. -/
private lemma exists_retainedCount_pos (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i → 0 < retainedCount D j i := by
  refine ⟨Real.exp (Real.exp (minDegree : ℝ)), ?_⟩
  intro D hD j i h
  apply retainedCount_pos_of_logLog h
  have hh := Real.log_le_log (Real.exp_pos (Real.exp (minDegree : ℝ))) hD
  rw [Real.log_exp] at hh
  have hh' := Real.log_le_log (Real.exp_pos (minDegree : ℝ)) hh
  simpa [Real.log_exp, logLogScale, logScale] using hh'

/-! ### The small-prime cutoff -/

theorem ModelBandData.smallPrimeBudget_pos {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    0 < smallPrimeBudget D J i := div_pos h.bandLower_pos (by norm_num)

theorem ModelBandData.smallPrimeBudget_lt_one {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    smallPrimeBudget D J i < 1 := by
  have hw := (band_upper_control D J j i h).trans_le (bandUpper_le i)
  unfold smallPrimeBudget
  linarith

theorem ModelBandData.smallPrimeCutoff_pos {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    0 < smallPrimeCutoff D J i := by
  have hh := h.smallPrimeBudget_pos
  have hL := h.logScale_pos
  have hl : 0 < Real.log (2 + logScale D) := Real.log_pos (by linarith)
  unfold smallPrimeCutoff
  positivity

private theorem ModelBandData.log_two_add_logScale_le {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) : Real.log (2 + logScale D) ≤ 2 * logLogScale D := by
  have hL := h.two_le_logScale
  have hh := Real.log_le_log (show 0 < 2 + logScale D by linarith)
    (show 2 + logScale D ≤ (logScale D) ^ 2 by nlinarith)
  simpa [Real.log_pow, logLogScale] using hh

/-- All admissible bands retain at least the square-root exponential amount of logarithmic work. -/
private theorem ModelBandData.exp_half_logLogScale_le {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) : Real.exp (logLogScale D / 2) ≤ bandLower D J i * logScale D := by
  have hw : bandBottom D J ≤ bandLower D J i := (le_max_left _ _).trans (band_lower_control D J j i
    h)
  have hJ : (16 : ℝ) ≤ J := by
    have hh := h.2.1
    have : 16 ≤ J := by omega
    exact_mod_cast this
  have he : bandBottom D J * logScale D = Real.exp ((1 - 8 / (J : ℝ)) * logLogScale D) := by
    unfold bandBottom
    have hR : (logScale D).rpow (-8 / (J : ℝ)) =
        Real.exp (Real.log (logScale D) * (-8 / (J : ℝ))) :=
      Real.rpow_def_of_pos h.logScale_pos (-8 / (J : ℝ))
    rw [hR]
    conv_lhs => arg 2; rw [← Real.exp_log h.logScale_pos]
    rw [← Real.exp_add]
    congr 1
    dsimp [logLogScale, logScale]
    ring
  have hexp : Real.exp (logLogScale D / 2) ≤ Real.exp ((1 - 8 / (J : ℝ)) * logLogScale D) := by
    apply Real.exp_le_exp.mpr
    have hc : 8 / (J : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have := h.one_lt_logLogScale
    nlinarith
  rw [← he] at hexp
  exact hexp.trans (mul_le_mul_of_nonneg_right hw h.logScale_pos.le)

theorem ModelBandData.sqrt_smallPrimeCutoff {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    Real.sqrt (smallPrimeCutoff D J i) =
      smallPrimeBudget D J i * logScale D / (512 * Real.log (2 + logScale D)) := by
  apply Real.sqrt_sq
  have hw := h.bandLower_pos
  have hL := h.logScale_pos
  have hl : 0 < Real.log (2 + logScale D) := Real.log_pos (by linarith)
  unfold smallPrimeBudget
  positivity

private theorem ModelBandData.sqrt_smallPrimeCutoff_lower {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) :
    Real.exp (logLogScale D / 2) / logLogScale D / 1048576 ≤ Real.sqrt (smallPrimeCutoff D J i) :=
      by
  rw [h.sqrt_smallPrimeCutoff]
  have hell := h.one_lt_logLogScale
  have hl : 0 < Real.log (2 + logScale D) := Real.log_pos (by have := h.logScale_pos; linarith)
  have hw := h.exp_half_logLogScale_le
  have hb := h.log_two_add_logScale_le
  have hp := Real.exp_pos (logLogScale D / 2)
  unfold smallPrimeBudget
  apply (le_div_iff₀ (by positivity)).mpr
  have hh := (div_le_div_of_nonneg_left hp.le hl hb)
  field_simp at hh ⊢
  nlinarith

/-- The lower cutoff tends to infinity uniformly over all band parameters. -/
private lemma exists_le_smallPrimeCutoff (A : ℝ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ J j i : ℕ,
      ModelBandData D J j i → A ≤ smallPrimeCutoff D J i := by
  have ht := tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hev := Filter.tendsto_atTop.mp ht (1048576 * (|A| + 1))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Real.exp (Real.exp T), ?_⟩
  intro D hD J j i h
  have hl := Real.log_le_log (Real.exp_pos (Real.exp T)) hD
  rw [Real.log_exp] at hl
  have hll := Real.log_le_log (Real.exp_pos T) hl
  rw [Real.log_exp] at hll
  change T ≤ logLogScale D at hll
  have hh0 := hT (logLogScale D) hll
  have he : (1 / 2 : ℝ) * logLogScale D = logLogScale D / 2 := by ring
  rw [he] at hh0
  have hdiv : (logLogScale D) ^ (1 : ℝ) = logLogScale D := Real.rpow_one (logLogScale D)
  rw [hdiv] at hh0
  have hh1 : (|A| + 1) * 1048576 ≤ Real.exp (logLogScale D / 2) / logLogScale D := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hh0
  have hle : |A| + 1 ≤ Real.exp (logLogScale D / 2) / logLogScale D / 1048576 := by
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1048576)).mpr hh1
  have hlo := h.sqrt_smallPrimeCutoff_lower
  have hcombo : |A| + 1 ≤ Real.sqrt (smallPrimeCutoff D J i) := hle.trans hlo
  have hab : 0 ≤ |A| := abs_nonneg A
  have hsq := Real.sq_sqrt (show 0 ≤ smallPrimeCutoff D J i by unfold smallPrimeCutoff; positivity)
  have h1 : 1 ≤ Real.sqrt (smallPrimeCutoff D J i) := by linarith
  have ha := le_abs_self A
  nlinarith

/-! ### The first block endpoint -/

private theorem ModelBandData.blockDegree_zero_pos {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    0 < blockDegree D 0 := by
  have hh := Nat.le_ceil (degreeGrowth * logLogScale D)
  have he := h.one_lt_logLogScale
  have hr : (0 : ℝ) < (blockDegree D 0 : ℝ) := by
    simp only [blockDegree, Nat.cast_mul, Nat.cast_ofNat]
    norm_num [degreeGrowth] at hh ⊢
    linarith
  exact_mod_cast hr

private theorem ModelBandData.blockDegree_zero_le {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    (blockDegree D 0 : ℝ) ≤ 40002 * logLogScale D := by
  have he := h.one_lt_logLogScale
  have hh := Nat.ceil_lt_add_one
    (show 0 ≤ degreeGrowth * logLogScale D by unfold degreeGrowth; positivity)
  simp only [blockDegree, Nat.cast_mul, Nat.cast_ofNat]
  norm_num [degreeGrowth] at hh ⊢
  linarith

private theorem ModelBandData.log_blockEndpoint_zero_lower {D : ℝ} {J j i : ℕ}
    (h : ModelBandData D J j i) :
    primeBudget * Real.exp (logLogScale D / 2) / (40002 ^ 2 * (logLogScale D) ^ 2) ≤
      Real.log (blockEndpoint D J i 0) := by
  have hkp : (0 : ℝ) < blockDegree D 0 := by exact_mod_cast h.blockDegree_zero_pos
  have hell := h.one_lt_logLogScale
  have hk := h.blockDegree_zero_le
  have hw := h.exp_half_logLogScale_le
  have hn : primeBudget * Real.exp (logLogScale D / 2) ≤
      primeBudget * bandLower D J i * logScale D := by
    have hh := mul_le_mul_of_nonneg_left hw primeBudget_pos.le
    nlinarith
  have hd : (blockDegree D 0 : ℝ) ^ 2 ≤ 40002 ^ 2 * (logLogScale D) ^ 2 := by nlinarith
  unfold blockEndpoint
  have hLR : Real.log ((D).rpow (primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2)) =
      (primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2) * Real.log D :=
    Real.log_rpow (by have := h.one_lt; linarith) _
  rw [hLR]
  have he : primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2 * Real.log D =
      (primeBudget * bandLower D J i * logScale D) / (blockDegree D 0 : ℝ) ^ 2 := by
    unfold logScale
    ring
  rw [he]
  exact (div_le_div_of_nonneg_left (mul_pos primeBudget_pos (Real.exp_pos _)).le
    (sq_pos_of_pos hkp) hd).trans (div_le_div_of_nonneg_right hn (sq_nonneg _))

theorem ModelBandData.log_smallPrimeCutoff_le {D : ℝ} {J j i : ℕ} (h : ModelBandData D J j i) :
    Real.log (smallPrimeCutoff D J i) ≤ 2 * logLogScale D := by
  have hL := h.two_le_logScale
  have hl : Real.log 2 ≤ Real.log (2 + logScale D) := Real.log_le_log (by norm_num) (by linarith)
  have hb := h.smallPrimeBudget_lt_one
  have hhalf := half_le_log_two
  have hs : Real.sqrt (smallPrimeCutoff D J i) ≤ logScale D := by
    rw [h.sqrt_smallPrimeCutoff]
    apply (div_le_iff₀ (by nlinarith : 0 < 512 * Real.log (2 + logScale D))).mpr
    nlinarith
  have hsp := Real.sqrt_pos.mpr h.smallPrimeCutoff_pos
  have hsq := Real.sq_sqrt h.smallPrimeCutoff_pos.le
  have hy : smallPrimeCutoff D J i ≤ (logScale D) ^ 2 := by nlinarith
  have hh := Real.log_le_log h.smallPrimeCutoff_pos hy
  simpa [Real.log_pow, logLogScale] using hh

/-- Uniformly over all band parameters, sufficiently large `D` forces `y < z₀`. -/
private lemma exists_smallPrimeCutoff_lt_blockEndpoint (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      smallPrimeCutoff D J i < blockEndpoint D J i 0 := by
  have ht := tendsto_exp_mul_div_rpow_atTop (3 : ℝ) (1 / 2 : ℝ) (by norm_num)
  have hev := Filter.tendsto_atTop.mp ht (3 * 40002 ^ 2 / primeBudget)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Real.exp (Real.exp T), ?_⟩
  intro D hD j i h
  have hl := Real.log_le_log (Real.exp_pos (Real.exp T)) hD
  rw [Real.log_exp] at hl
  have hll := Real.log_le_log (Real.exp_pos T) hl
  rw [Real.log_exp] at hll
  change T ≤ logLogScale D at hll
  have hh := hT (logLogScale D) hll
  have hell := h.one_lt_logLogScale
  have he : (1 / 2 : ℝ) * logLogScale D = logLogScale D / 2 := by ring
  rw [he] at hh
  have hpow3 : (logLogScale D) ^ (3 : ℝ) = (logLogScale D) ^ 3 := Real.rpow_natCast (logLogScale D)
    3
  rw [hpow3] at hh
  have hh' : (3 * 40002 ^ 2 / primeBudget) * (logLogScale D) ^ 3 ≤
      Real.exp (logLogScale D / 2) := by
    exact (le_div_iff₀ (by positivity : 0 < (logLogScale D) ^ 3)).mp hh
  have hmul := mul_le_mul_of_nonneg_left hh' primeBudget_pos.le
  have hcancel : primeBudget * (3 * 40002 ^ 2 / primeBudget * (logLogScale D) ^ 3) =
      3 * 40002 ^ 2 * (logLogScale D) ^ 3 := by field_simp [primeBudget_pos.ne']
  rw [hcancel] at hmul
  have hstrict : 2 * logLogScale D <
      primeBudget * Real.exp (logLogScale D / 2) / (40002 ^ 2 * (logLogScale D) ^ 2) := by
    have hnn : (0 : ℝ) < 40002 ^ 2 * (logLogScale D) ^ 2 := by positivity
    rw [lt_div_iff₀ hnn]
    nlinarith [hell]
  have hy := h.log_smallPrimeCutoff_le.trans_lt (hstrict.trans_le h.log_blockEndpoint_zero_lower)
  have hz : 0 < blockEndpoint D J i 0 := Real.rpow_pos_of_pos (by have := h.one_lt; linarith) _
  exact (Real.log_lt_log_iff h.smallPrimeCutoff_pos hz).mp hy

/-! ### Uniform location of the cutoff and the endpoints -/

/-- Nonempty retained list: for fixed `J` and all sufficiently large `D`, admissible band data
(`Band(D, J, j, i)`) satisfy `R_i ≥ 1`, uniformly in `j` and `i`. -/
theorem retainedCount_pos_of_large (J : ℕ) :
    ∃ D₀ : ℝ, ∀ (D : ℝ) (j i : ℕ), D₀ ≤ D → ModelBandData D J j i → 1 ≤ retainedCount D j i := by
  obtain ⟨D₀, hD₀⟩ := exists_retainedCount_pos J
  exact ⟨D₀, fun D j i hD h => Nat.succ_le_of_lt (hD₀ D hD j i h)⟩

/-- Positive endpoint exponent: for admissible band data with a nonempty retained list
(`R_i ≥ 1`), `θ_i > 0`. -/
theorem endpointExponent_pos (D : ℝ) (J j i : ℕ) (hband : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) : 0 < endpointExponent D J j i := by
  have hR0 : 0 < retainedCount D j i := lt_of_lt_of_le (by norm_num) hR
  have hp : (0 : ℝ) < blockDegree D (retainedCount D j i - 1) := by
    exact_mod_cast blockDegree_pos_of_retained (Nat.sub_lt hR0 one_pos)
  exact div_pos (mul_pos primeBudget_pos hband.bandLower_pos) (sq_pos_of_pos hp)

/-- Endpoint upper bound: for admissible band data with a nonempty retained list
(`R_i ≥ 1`), `θ_i < 1/256`. -/
theorem endpointExponent_lt (D : ℝ) (J j i : ℕ) (hband : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) : endpointExponent D J j i < 1 / 256 := by
  have hR0 : 0 < retainedCount D j i := lt_of_lt_of_le (by norm_num) hR
  have hk : 1 ≤ blockDegree D (retainedCount D j i - 1) :=
    blockDegree_pos_of_retained (j := j) (i := i) (by omega)
  have hk' : (1 : ℝ) ≤ blockDegree D (retainedCount D j i - 1) := by exact_mod_cast hk
  have hw : bandLower D J i < 1 / 16 := (band_upper_control D J j i hband).trans_le
    (bandUpper_le i)
  have hp := primeBudget_pos
  have hb := primeBudget_lt
  have hw0 := hband.bandLower_pos
  unfold endpointExponent
  apply (div_lt_iff₀ (by positivity)).mpr
  have hmul := mul_lt_mul_of_pos_left hw hp
  nlinarith [sq_nonneg ((blockDegree D (retainedCount D j i - 1) : ℝ) - 1)]

/-- The small cutoff tends uniformly to infinity: for fixed `J` and all sufficiently large `D`,
admissible band data satisfy `y ≥ 5`, uniformly in `j` and `i`. -/
theorem smallPrimeCutoff_ge_five_of_large (J : ℕ) :
    ∃ D₀ : ℝ, ∀ (D : ℝ) (j i : ℕ), D₀ ≤ D → ModelBandData D J j i →
      5 ≤ smallPrimeCutoff D J i := by
  obtain ⟨D₀, hD₀⟩ := exists_le_smallPrimeCutoff 5
  exact ⟨D₀, fun D j i hD h => hD₀ D hD J j i h⟩

/-- The small cutoff lies before the first block: for fixed `J` and all sufficiently large `D`,
admissible band data satisfy `y < z₀`, uniformly in `j` and `i`. -/
theorem smallPrimeCutoff_lt_blockEndpoint_zero_of_large (J : ℕ) :
    ∃ D₀ : ℝ, ∀ (D : ℝ) (j i : ℕ), D₀ ≤ D → ModelBandData D J j i →
      smallPrimeCutoff D J i < blockEndpoint D J i 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_smallPrimeCutoff_lt_blockEndpoint J
  exact ⟨D₀, fun D j i hD h => hD₀ D hD j i h⟩

/-! ### The drift upper bound -/

private lemma quadraticLogCoeff_eq_of_prime (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) :
    quadraticLogCoeff f p = 1 / 2 - (normalizedHeckeCoeff f (p ^ 2) : ℝ) / 2 +
      (1 / 2) * (if p ∣ level f then 1 else 0) := by
  classical
  have hsq : (normalizedHeckeCoeff f p) ^ 2 =
      (normalizedHeckeCoeff f (p ^ 2) : ℝ) + (if p ∣ level f then 0 else 1) := by
    linarith [normalizedHeckeCoeff_prime_sq f hp]
  unfold quadraticLogCoeff
  rw [hsq]
  by_cases hdiv : p ∣ level f <;> simp [hdiv] <;> ring

/-- Drift upper bound: for the fixed newform `f` and prime set `S` there is a constant `C_f`
such that for `z ≥ y ≥ 5` and `σ ≥ 1/2`,
`A₂(σ; y, z) ≤ (1/2) log log (3 z) + C_f`. -/
theorem quadraticDrift_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ) :
    ∃ C : ℝ, ∀ (sigma y z : ℝ), 5 ≤ y → y ≤ z → 1 / 2 ≤ sigma →
      quadraticDrift f S sigma y z ≤ (1 / 2) * Real.log (Real.log (3 * z)) + C := by
  classical
  obtain ⟨Cm, hCmpos, hCm⟩ := mertens_prime_harmonic
  obtain ⟨Csp0, hCsp⟩ := signed_prime_sum_bounded hRP f
  let Csp : ℝ := max Csp0 0
  let Cdel : ℝ := (∑ p ∈ (badPrimes f), |normalizedHeckeCoeff f (p ^ 2)|) +
      (∑ q ∈ S, |normalizedHeckeCoeff f (q ^ 2)|)
  let C₀ : ℝ := (Cm + Csp + Cdel + (level f : ℝ)) / 2
  have hCsp0 : 0 ≤ Csp := by
    dsimp [Csp]
    exact le_max_right Csp0 0
  have hCdel0 : 0 ≤ Cdel := by
    dsimp [Cdel]
    exact add_nonneg (Finset.sum_nonneg (fun p hp => abs_nonneg _))
      (Finset.sum_nonneg (fun p hp => abs_nonneg _))
  have hC0 : 0 ≤ C₀ := by
    dsimp [C₀]
    have hL : (0 : ℝ) ≤ (level f : ℝ) := by exact_mod_cast (Nat.zero_le (level f))
    nlinarith [hCmpos, hCsp0, hCdel0, hL]
  refine ⟨C₀, ?_⟩
  intro sigma y z hy hyz hsigma
  by_cases hyz' : y < z
  · let G : Finset ℕ := (Finset.range (Nat.floor z + 1)).filter
        (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
    let T : Finset ℕ := (Finset.range (Nat.floor z + 1)).filter
        (fun p => p.Prime ∧ p ∉ (badPrimes f) ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
    let a : ℕ → ℝ := fun p => (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * sigma))
    have hexp : ∀ p : ℕ, (p : ℝ) ^ (-1 - (2 * sigma - 1)) = (p : ℝ) ^ (-(2 * sigma)) := by
      intro p
      congr 1
      ring
    have hb2 : ∀ p ∈ G, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma)) =
        (1 / 2) * (p : ℝ) ^ (-(2 * sigma)) - (1 / 2) * a p +
          (1 / 2) * (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma)) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
      have h := quadraticLogCoeff_eq_of_prime f hpp
      dsimp [a]
      rw [h]
      ring
    have hA2 : quadraticDrift f S sigma y z =
        (1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) - (1 / 2) * (∑ p ∈ G, a p) +
          (1 / 2) * (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma))) := by
      change (∑ p ∈ G, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma))) = _
      rw [Finset.sum_congr rfl hb2]
      -- linearity of the sums
      have hlin : (∑ p ∈ G, ((1 / 2) * (p : ℝ) ^ (-(2 * sigma)) -
          (1 / 2) * a p + (1 / 2) * (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma)))) =
          ((1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) -
            (1 / 2) * (∑ p ∈ G, a p)) +
            (1 / 2) * (∑ p ∈ G, (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) := by
        calc
          (∑ p ∈ G, ((1 / 2) * (p : ℝ) ^ (-(2 * sigma)) - (1 / 2) * a p +
              (1 / 2) * (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))))
              = (∑ p ∈ G, ((1 / 2) * (p : ℝ) ^ (-(2 * sigma)) - (1 / 2) * a p)) +
                  (∑ p ∈ G, (1 / 2) * (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) :=
                    by
                rw [Finset.sum_add_distrib]
          _ = ((∑ p ∈ G, (1 / 2) * (p : ℝ) ^ (-(2 * sigma))) - (∑ p ∈ G, (1 / 2) * a p)) +
                  (∑ p ∈ G, (1 / 2) * (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) :=
                    by
                rw [Finset.sum_sub_distrib]
          _ = ((1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) - (1 / 2) * (∑ p ∈ G, a p)) +
                  (1 / 2) * (∑ p ∈ G,
                    (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
                simp_rw [mul_assoc]
                rw [← Finset.mul_sum]
      have hε : (∑ p ∈ G, (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) =
          ∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma)) := by
        calc
          (∑ p ∈ G, (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma)))
              = ∑ p ∈ G, (if p ∣ level f then (p : ℝ) ^ (-(2 * sigma)) else 0) := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  by_cases h : p ∣ level f <;> simp [h]
          _ = ∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma)) := by
                  rw [← Finset.sum_filter]
      calc
        _ = ((1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) - (1 / 2) * (∑ p ∈ G, a p)) +
              (1 / 2) * (∑ p ∈ G, (if p ∣ level f then 1 else 0) * (p : ℝ) ^ (-(2 * sigma))) := hlin
        _ = (1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) - (1 / 2) * (∑ p ∈ G, a p) +
              (1 / 2) * (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma))) := by
              rw [hε]
    -- pointwise `p^{-2σ} ≤ 1/p` and `≤ 1`
    have hrpow_inv : ∀ p : ℕ, (p : ℝ) ^ (-(2 * sigma)) ≤ (1 : ℝ) / p := by
      intro p
      by_cases hp0 : p = 0
      · subst p
        simp [Real.zero_rpow (by linarith : -(2 * sigma) ≠ 0)]
      · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0))
        have hle : -(2 * sigma) ≤ -1 := by linarith
        have h' := Real.rpow_le_rpow_of_exponent_le hp1 hle
        have hrc : (p : ℝ) ^ (-1 : ℝ) = (1 : ℝ) / p := by
          have hh := Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ)) (1 : ℝ)
          simpa using hh
        exact h'.trans_eq hrc
    have hrpow_one : ∀ p : ℕ, (p : ℝ) ^ (-(2 * sigma)) ≤ 1 := by
      intro p
      by_cases hp0 : p = 0
      · subst p
        simp [Real.zero_rpow (by linarith : -(2 * sigma) ≠ 0)]
      · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0))
        have hle : -(2 * sigma) ≤ (0 : ℝ) := by linarith
        have h' := Real.rpow_le_rpow_of_exponent_le hp1 hle
        simpa using h'
    -- the positive prime sum
    have hS1 : (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) ≤ Real.log (Real.log (3 * z)) + Cm := by
      have hle1 : (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) ≤ ∑ p ∈ G, (1 : ℝ) / p :=
        Finset.sum_le_sum (fun p hp => hrpow_inv p)
      have hGsub : G ⊆ (Finset.Iic (Nat.floor (3 * z))).filter (fun p : ℕ => p.Prime) := by
        intro p hp
        have hpG := Finset.mem_filter.mp hp
        have hrange : p < Nat.floor z + 1 := Finset.mem_range.mp hpG.1
        rcases hpG.2 with ⟨hpp, hS, hyp, hple⟩
        rw [Finset.mem_filter]
        have hpz : (p : ℝ) ≤ 3 * z := by nlinarith [hy, hyz]
        have hpfloor : p ≤ Nat.floor (3 * z) := Nat.le_floor hpz
        exact ⟨Finset.mem_Iic.mpr hpfloor, hpp⟩
      have hle2 : (∑ p ∈ G, (1 : ℝ) / p) ≤
          ∑ p ∈ (Finset.Iic (Nat.floor (3 * z))).filter (fun p : ℕ => p.Prime), (1 : ℝ) / p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hGsub ?_
        intro p hp hps
        exact one_div_nonneg.mpr (by exact_mod_cast (Nat.zero_le p))
      have hM := hCm (3 * z) (by linarith : 2 ≤ 3 * z)
      have hMle : (∑ p ∈ (Finset.Iic (Nat.floor (3 * z))).filter Nat.Prime, (1 : ℝ) / p) ≤
          Real.log (Real.log (3 * z)) + Cm := by
        have hx := abs_le.mp hM
        linarith
      exact hle1.trans (hle2.trans hMle)
    -- the signed prime-square sum
    have hsame : (∑ p ∈ T, a p) =
        ∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
          (fun p => p.Prime ∧ p ∉ (badPrimes f) ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
          normalizedHeckeCoeff f (p ^ 2) * (p : ℝ) ^ (-1 - (2 * sigma - 1)) := by
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [T, a]
      rw [hexp p]
    have hτ : |∑ p ∈ T, a p| ≤ Csp0 := by
      have hT0 := hCsp y z (2 * sigma - 1)
        (by linarith : 2 ≤ y) hyz' (by linarith : 0 ≤ 2 * sigma - 1)
      calc
        |∑ p ∈ T, a p| = |∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
            (fun p => p.Prime ∧ p ∉ (badPrimes f) ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
            normalizedHeckeCoeff f (p ^ 2) * (p : ℝ) ^ (-1 - (2 * sigma - 1))| := by
              rw [hsame]
        _ ≤ Csp0 := by
              simpa [T] using hT0
    -- the symmetric-difference correction
    have hsplit : (∑ p ∈ G, a p) - (∑ p ∈ T, a p) =
        (∑ p ∈ G \ T, a p) - (∑ p ∈ T \ G, a p) := by
      have h1 : (∑ p ∈ G \ T, a p) = (∑ p ∈ G, a p) - (∑ p ∈ G ∩ T, a p) := by
        have hsub : G ∩ T ⊆ G := by
          intro x hx
          exact (Finset.mem_inter.mp hx).1
        have hh := Finset.sum_sdiff (s₁ := G ∩ T) (s₂ := G) (f := a) hsub
        have hh' : ((∑ p ∈ G \ T, a p) + ∑ p ∈ G ∩ T, a p = ∑ p ∈ G, a p) := by
          simpa using hh
        linarith
      have h2 : (∑ p ∈ T \ G, a p) = (∑ p ∈ T, a p) - (∑ p ∈ G ∩ T, a p) := by
        have hsub : G ∩ T ⊆ T := by
          intro x hx
          exact (Finset.mem_inter.mp hx).2
        have hh := Finset.sum_sdiff (s₁ := G ∩ T) (s₂ := T) (f := a) hsub
        have hh' : ((∑ p ∈ T \ G, a p) + ∑ p ∈ G ∩ T, a p = ∑ p ∈ T, a p) := by
          simpa using hh
        linarith
      rw [h1, h2]
      ring
    have hGmT : G \ T ⊆ badPrimes f := by
      intro p hp
      have hpG : p ∈ G := (Finset.mem_sdiff.mp hp).1
      have hpT : p ∉ T := (Finset.mem_sdiff.mp hp).2
      rcases (Finset.mem_filter.mp hpG).2 with ⟨hpp, hS, hyp, hple⟩
      have hpR : p ∈ Finset.range (Nat.floor z + 1) := (Finset.mem_filter.mp hpG).1
      have hnpT : ¬ (p.Prime ∧ p ∉ badPrimes f ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
        intro hc
        exact hpT ((Finset.mem_filter).mpr ⟨hpR, hc⟩)
      by_contra hnb
      exact hnpT ⟨hpp, hnb, hyp, hple⟩
    have hTmG : T \ G ⊆ S := by
      intro p hp
      have hpT : p ∈ T := (Finset.mem_sdiff.mp hp).1
      have hpG : p ∉ G := (Finset.mem_sdiff.mp hp).2
      rcases (Finset.mem_filter.mp hpT).2 with ⟨hpp, hnb, hyp, hple⟩
      have hpR : p ∈ Finset.range (Nat.floor z + 1) := (Finset.mem_filter.mp hpT).1
      have hnpG : ¬ (p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
        intro hc
        exact hpG ((Finset.mem_filter).mpr ⟨hpR, hc⟩)
      by_contra hS
      exact hnpG ⟨hpp, hS, hyp, hple⟩
    have habs : ∀ p : ℕ, |a p| ≤ |normalizedHeckeCoeff f (p ^ 2)| := by
      intro p
      dsimp [a]
      have habs1 : |normalizedHeckeCoeff f (p ^ 2) * (p : ℝ) ^ (-(2 * sigma))| =
          |normalizedHeckeCoeff f (p ^ 2)| * (p : ℝ) ^ (-(2 * sigma)) := by
        rw [abs_mul]
        congr 1
        exact abs_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le p)) _)
      rw [habs1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hrpow_one p)
    have hdiff : |(∑ p ∈ G, a p) - (∑ p ∈ T, a p)| ≤ Cdel := by
      have htri2 : |(∑ p ∈ G \ T, a p) - (∑ p ∈ T \ G, a p)| ≤
          |∑ p ∈ G \ T, a p| + |∑ p ∈ T \ G, a p| := by
        exact abs_sub _ _
      calc
        |(∑ p ∈ G, a p) - (∑ p ∈ T, a p)| ≤ |(∑ p ∈ G \ T, a p) - (∑ p ∈ T \ G, a p)| := by
              rw [hsplit]
        _ ≤ |∑ p ∈ G \ T, a p| + |∑ p ∈ T \ G, a p| := htri2
        _ ≤ (∑ p ∈ G \ T, |a p|) + (∑ p ∈ T \ G, |a p|) := by
              exact add_le_add (Finset.abs_sum_le_sum_abs a (G \ T))
                (Finset.abs_sum_le_sum_abs a (T \ G))
        _ ≤ (∑ p ∈ badPrimes f, |a p|) + (∑ p ∈ S, |a p|) := by
              exact add_le_add
                (Finset.sum_le_sum_of_subset_of_nonneg hGmT (fun p hp hps => abs_nonneg _))
                (Finset.sum_le_sum_of_subset_of_nonneg hTmG (fun p hp hps => abs_nonneg _))
        _ ≤ (∑ p ∈ badPrimes f, |normalizedHeckeCoeff f (p ^ 2)|) +
              (∑ p ∈ S, |normalizedHeckeCoeff f (p ^ 2)|) := by
              exact add_le_add (Finset.sum_le_sum (fun p hp => habs p))
                (Finset.sum_le_sum (fun p hp => habs p))
        _ = Cdel := by
              dsimp [Cdel]
    have hS2 : |∑ p ∈ G, a p| ≤ Csp + Cdel := by
      have htri : |∑ p ∈ G, a p| ≤ |∑ p ∈ T, a p| + |(∑ p ∈ G, a p) - (∑ p ∈ T, a p)| := by
        have heq : (∑ p ∈ T, a p) + ((∑ p ∈ G, a p) - (∑ p ∈ T, a p)) = ∑ p ∈ G, a p := by ring
        have h := abs_add_le (∑ p ∈ T, a p) ((∑ p ∈ G, a p) - (∑ p ∈ T, a p))
        rw [heq] at h
        simpa using h
      have hb : Csp0 ≤ Csp := by
        dsimp [Csp]
        exact le_max_left Csp0 0
      nlinarith [htri, hτ, hdiff, hb, hCsp0]
    -- the ramified tail
    have hDsub : G.filter (fun p => p ∣ level f) ⊆ (level f).primeFactors := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpG : p ∈ G := hmem.1
      have hdiv : p ∣ level f := hmem.2
      have hpp : p.Prime := (Finset.mem_filter.mp hpG).2.1
      rw [Nat.mem_primeFactors]
      exact ⟨hpp, hdiv, ne_of_gt f.one_le_q⟩
    have hS3 : (∑ p ∈ G.filter (fun p => p ∣ level f),
      (p : ℝ) ^ (-(2 * sigma))) ≤ (level f : ℝ) := by
      have hterm : ∀ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma)) ≤ 1 := by
        intro p hp
        exact hrpow_one p
      calc
        (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma)))
            ≤ (∑ p ∈ G.filter (fun p => p ∣ level f), (1 : ℝ)) := Finset.sum_le_sum hterm
        _ = (G.filter (fun p => p ∣ level f)).card := by simp
        _ ≤ ((level f).primeFactors).card := by
              exact_mod_cast (Finset.card_le_card hDsub)
        _ ≤ (level f : ℝ) := by
              have hcard2 : ((level f).primeFactors.card : ℝ) ≤ (level f : ℝ) := by
                have hsub2 : (level f).primeFactors ⊆ Finset.Icc 1 (level f) := by
                  intro p hp
                  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
                  have hdiv : p ∣ level f := (Nat.mem_primeFactors.mp hp).2.1
                  have hple : p ≤ level f := Nat.le_of_dvd f.one_le_q hdiv
                  exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hpp.pos, hple⟩
                have hc := Finset.card_le_card hsub2
                -- (Icc 1 (level f)).card = level f
                have hcc : (Finset.Icc 1 (level f) : Finset ℕ).card = level f := by
                  simp
                nth_rewrite 1 [hcc] at hc
                exact_mod_cast hc
              exact hcard2
    -- assemble
    calc
      quadraticDrift f S sigma y z
          = (1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) - (1 / 2) * (∑ p ∈ G, a p) +
              (1 / 2) * (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma))) := hA2
      _ ≤ (1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) + (1 / 2) * |∑ p ∈ G, a p| +
              (1 / 2) * (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma))) := by
            have hneg : -(1 / 2) * (∑ p ∈ G, a p) ≤ (1 / 2) * |∑ p ∈ G, a p| := by
              have h : -(∑ p ∈ G, a p) ≤ |∑ p ∈ G, a p| := neg_le_abs _
              nlinarith
            linarith
      _ ≤ (1 / 2) * (Real.log (Real.log (3 * z)) + Cm) + (1 / 2) * (Csp + Cdel) +
              (1 / 2) * ((level f : ℝ)) := by
            have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
            have h1t : (1 / 2) * (∑ p ∈ G, (p : ℝ) ^ (-(2 * sigma))) ≤
                (1 / 2) * (Real.log (Real.log (3 * z)) + Cm) :=
              mul_le_mul_of_nonneg_left hS1 hhalf
            have h2t : (1 / 2) * |∑ p ∈ G, a p| ≤ (1 / 2) * (Csp + Cdel) :=
              mul_le_mul_of_nonneg_left hS2 hhalf
            have h3t : (1 / 2) * (∑ p ∈ G.filter (fun p => p ∣ level f), (p : ℝ) ^ (-(2 * sigma))) ≤
                (1 / 2) * (level f : ℝ) := mul_le_mul_of_nonneg_left hS3 hhalf
            linarith
      _ ≤ (1 / 2) * Real.log (Real.log (3 * z)) + C₀ := by
            dsimp [C₀, Csp, Cdel]
            nlinarith
  · have hyz0 : y = z := le_antisymm hyz (le_of_not_gt hyz')
    have hd0 : quadraticDrift f S sigma y z = 0 := by
      unfold quadraticDrift
      rw [hyz0]
      have he : (Finset.range (Nat.floor z + 1)).filter
          (fun p => p.Prime ∧ p ∉ S ∧ z < (p : ℝ) ∧ (p : ℝ) ≤ z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        rcases hc with ⟨hpp, hS, hyp, hple⟩
        linarith
      simp [he]
    have hz3 : (0 : ℝ) < 3 * z := by linarith
    have hb1 : 1 ≤ Real.log (3 * z) := by
      exact (Real.le_log_iff_exp_le hz3).mpr (by
        have h1e : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
        nlinarith)
    have hzposlog : 0 ≤ Real.log (Real.log (3 * z)) := Real.log_nonneg hb1
    have hrhs : 0 ≤ (1 / 2) * Real.log (Real.log (3 * z)) + C₀ := by
      nlinarith [hzposlog, hC0]
    linarith

end AnalyticRankExpDecay
