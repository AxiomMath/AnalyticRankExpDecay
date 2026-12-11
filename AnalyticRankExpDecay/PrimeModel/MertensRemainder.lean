module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation

import AnalyticRankExpDecay.PrimeModel.PrimeSums

/-!
# Mertens' second theorem with a `1/log x` remainder, and the prime tail

Partial summation against `A(x) = ∑_{p ≤ x} log p / p = log x + O(1)` (Mertens' first theorem,
`log_prime_harmonic_sub_log_le`) with the kernel `1/(t log² t)` gives Mertens' second theorem
with an explicit remainder: `∑_{p ≤ x} 1/p = log log x + B + O(1/log x)`. The weighted prime sum
`prime_sum_weighted_sub_integral_le` applied to `g(u) = e^{-a u}` bounds the prime tail
`∑_{p > D^ϑ} p^{-1-a/log D}` by `log(1 + (aϑ)⁻¹) + O(1)`.

## Main results

* `prime_harmonic_remainder`: `|∑_{p ≤ x} 1/p - log log x - B| ≤ C / log x` for `x ≥ 2`.
* `exists_tsum_prime_rpow_le`: `∑_{p > D^ϑ} p^{-1-a/log D} ≤ log(1 + (aϑ)⁻¹) + C`.

## References

* F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. 78 (1874),
  46–62.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Mertens' second theorem with a `1/log x` remainder -/

/-- The kernel `1/(t log² t)`. -/
private noncomputable def mertensKernel (x : ℝ) : ℝ := 1 / (x * (Real.log x) ^ 2)

private theorem hasDerivAt_inv_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => 1 / Real.log t) (-mertensKernel x) x := by
  have h := (Real.hasDerivAt_log (by linarith : x ≠ 0)).inv (Real.log_pos hx).ne'
  convert h using 1
  · funext t; simp [one_div]
  · dsimp [mertensKernel]
    field_simp

private theorem tendsto_inv_log_atTop :
    Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

private theorem mertensKernel_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ mertensKernel x := by
  dsimp [mertensKernel]; positivity

private theorem integrableOn_mertensKernel {a : ℝ} (ha : 1 < a) :
    IntegrableOn mertensKernel (Set.Ioi a) := by
  have hi := integrableOn_Ioi_deriv_of_nonpos'
    (fun x (hx : x ∈ Set.Ici a) => hasDerivAt_inv_log (ha.trans_le hx))
    (fun x (hx : x ∈ Set.Ioi a) => show -mertensKernel x ≤ 0 from
      neg_nonpos.mpr (mertensKernel_nonneg (by linarith [hx.out])))
    tendsto_inv_log_atTop
  simpa using hi.neg

private theorem integral_mertensKernel_Ioi {a : ℝ} (ha : 1 < a) :
    (∫ x in Set.Ioi a, mertensKernel x) = 1 / Real.log a := by
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos'
    (fun x (hx : x ∈ Set.Ici a) => hasDerivAt_inv_log (ha.trans_le hx))
    (fun x (hx : x ∈ Set.Ioi a) => show -mertensKernel x ≤ 0 from
      neg_nonpos.mpr (mertensKernel_nonneg (by linarith [hx.out])))
    tendsto_inv_log_atTop
  rw [integral_neg] at hi
  linarith

private theorem continuousAt_mertensKernel {x : ℝ} (hx : 1 < x) :
    ContinuousAt mertensKernel x := by
  have hlog := Real.continuousAt_log (show x ≠ 0 by linarith)
  exact continuousAt_const.div (continuousAt_id.mul (hlog.pow 2))
    (mul_ne_zero (by linarith) (pow_ne_zero _ (Real.log_pos hx).ne'))

private theorem hasDerivAt_log_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (mertensKernel x * Real.log x) x := by
  have h := (Real.hasDerivAt_log (Real.log_pos hx).ne').comp x
    (Real.hasDerivAt_log (by linarith : x ≠ 0))
  have h' : mertensKernel x * Real.log x = (Real.log x)⁻¹ * x⁻¹ := by
    unfold mertensKernel
    field_simp [(Real.log_pos hx).ne']
  rw [h']
  exact h

private theorem integral_mertensKernel_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, mertensKernel t * Real.log t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hx' : a ≤ x := (Set.uIcc_of_le hab ▸ hx).1
    exact hasDerivAt_log_log (ha.trans_le hx')
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx' : 1 < x := ha.trans_le ((Set.uIcc_of_le hab ▸ hx).1)
    exact ((continuousAt_mertensKernel hx').mul
      (Real.continuousAt_log (by linarith))).continuousWithinAt

/-- `A(x) = ∑_{p ≤ x} log p / p`. -/
private noncomputable def primeLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p

/-- `E(x) = A(x) - log x`. -/
private noncomputable def primeLogError (x : ℝ) : ℝ := primeLogSum x - Real.log x

private theorem measurable_primeLogSum : Measurable primeLogSum := by
  exact (measurable_from_nat (f := fun n : ℕ =>
    ∑ p ∈ (Finset.Iic n).filter Nat.Prime, Real.log p / p)).comp Nat.measurable_floor

private theorem measurable_primeLogError : Measurable primeLogError :=
  measurable_primeLogSum.sub Real.measurable_log

private theorem measurable_mertensKernel : Measurable mertensKernel := by
  unfold mertensKernel
  fun_prop

private theorem primeLogSum_eq_sum_Icc (x : ℝ) :
    primeLogSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if k.Prime then Real.log k / (k : ℝ) else 0 := by
  rw [primeLogSum, Finset.sum_filter]
  rfl

private theorem sum_prime_reciprocal_Ioc_two {x : ℝ} (hx : 2 ≤ x) :
    (∑ k ∈ Finset.Ioc 2 ⌊x⌋₊,
      (1 / Real.log k) * (if k.Prime then Real.log k / (k : ℝ) else 0)) =
      (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - 1 / 2 := by
  have hn : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
  have he : (∑ k ∈ Finset.Ioc 2 ⌊x⌋₊,
      (1 / Real.log k) * (if k.Prime then Real.log k / (k : ℝ) else 0)) =
      ∑ k ∈ Finset.Ioc 2 ⌊x⌋₊, if k.Prime then 1 / (k : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs with hp
    · have hl : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp
    · simp
  rw [he, Finset.sum_filter]
  have hsplit : Finset.Iic ⌊x⌋₊ = Finset.Iic 2 ∪ Finset.Ioc 2 ⌊x⌋₊ := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Iic 2) (Finset.Ioc 2 ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Iic] at hk
    simp only [Finset.mem_Ioc] at hk'
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h2 : (∑ k ∈ Finset.Iic (2 : ℕ), if Nat.Prime k then 1 / ((k : ℕ) : ℝ) else 0) =
      1 / 2 := by
    rw [show Finset.Iic (2 : ℕ) = {0, 1, 2} by decide]
    simp [Nat.prime_two, Nat.not_prime_one]
  rw [h2]
  ring

/-- The exact Abel formula `∑_{p ≤ x} 1/p = A(x)/log x + ∫_2^x A(t)/(t log² t) dt`. -/
private theorem prime_harmonic_abel {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeLogSum x / Real.log x + ∫ t in Set.Ioc 2 x, mertensKernel t * primeLogSum t := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hd (t : ℝ) (ht : t ∈ Set.Icc 2 x) : HasDerivAt f (-mertensKernel t) t :=
    hasDerivAt_inv_log (by linarith [ht.1])
  have hi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have hc : ContinuousOn (fun t => -mertensKernel t) (Set.Icc 2 x) := by
      intro t ht
      exact (continuousAt_mertensKernel (by linarith [ht.1])).neg.continuousWithinAt
    apply (hc.integrableOn_Icc).congr_fun _ measurableSet_Icc
    intro t ht
    exact (hd t ht).deriv.symm
  have hh := sum_mul_eq_sub_sub_integral_mul c (a := 2) (b := x)
    (by norm_num) hx (fun t ht => (hd t ht).differentiableAt) hi
  have he : (∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in Set.Ioc 2 x, mertensKernel t * primeLogSum t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = _
    rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, ← primeLogSum_eq_sum_Icc]
    ring
  rw [he] at hh
  have htwo : f 2 * (∑ k ∈ Finset.Icc 0 ⌊(2 : ℝ)⌋₊, c k) = 1 / 2 := by
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl]
    have hs : (∑ k ∈ Finset.Icc 0 2, c k) = Real.log 2 / 2 := by
      simp [c, Finset.sum_Icc_succ_top, Nat.prime_two]
    rw [hs]
    dsimp [f]
    field_simp [Real.log_pos (show (1 : ℝ) < 2 by norm_num) |>.ne']
  rw [htwo, ← primeLogSum_eq_sum_Icc] at hh
  have hsum := sum_prime_reciprocal_Ioc_two hx
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl2] at hh
  change (∑ k ∈ Finset.Ioc 2 ⌊x⌋₊, (1 / Real.log k) *
    (if k.Prime then Real.log k / (k : ℝ) else 0)) = _ at hh
  rw [hsum] at hh
  dsimp [f] at hh
  have : primeLogSum x / Real.log x = 1 / Real.log x * primeLogSum x := by ring
  rw [this]
  linarith

private theorem integrableOn_mertensKernel_mul_of_bounded
    {E : ℝ → ℝ} (hE : Measurable E) {a C : ℝ} (ha : 1 < a)
    (hC : ∀ t, a ≤ t → |E t| ≤ C) :
    IntegrableOn (fun t => mertensKernel t * E t) (Set.Ioi a) := by
  apply ((integrableOn_mertensKernel ha).mul_const C).mono'
    ((measurable_mertensKernel.mul hE).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hK : 0 ≤ mertensKernel t := mertensKernel_nonneg (by linarith [ht.out])
  change ‖mertensKernel t * E t‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (hC t ht.out.le) hK

private theorem abs_integral_mertensKernel_mul_le {E : ℝ → ℝ} {a C : ℝ}
    (ha : 1 < a) (hC : ∀ t, a ≤ t → |E t| ≤ C) :
    |∫ t in Set.Ioi a, mertensKernel t * E t| ≤ C / Real.log a := by
  have h := norm_integral_le_of_norm_le ((integrableOn_mertensKernel ha).mul_const C)
    (f := fun t => mertensKernel t * E t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hK : 0 ≤ mertensKernel t := mertensKernel_nonneg (by linarith [ht.out])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (hC t ht.out.le) hK)
  rw [Real.norm_eq_abs, integral_mul_const, integral_mertensKernel_Ioi ha] at h
  convert h using 1
  ring

private theorem integrableOn_primeLogError :
    IntegrableOn (fun t => mertensKernel t * primeLogError t) (Set.Ioi 2) := by
  obtain ⟨C, _, h⟩ := log_prime_harmonic_sub_log_le
  exact integrableOn_mertensKernel_mul_of_bounded measurable_primeLogError (by norm_num) h

private theorem integrableOn_mertensKernel_mul_log {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t => mertensKernel t * Real.log t) (Set.Ioc a b) := by
  have hc : ContinuousOn (fun t => mertensKernel t * Real.log t) (Set.Icc a b) := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    exact ((continuousAt_mertensKernel ht1).mul
      (Real.continuousAt_log (by linarith))).continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem prime_harmonic_error_identity {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) =
      1 - Real.log (Real.log 2) + primeLogError x / Real.log x +
        ∫ t in Set.Ioc 2 x, mertensKernel t * primeLogError t := by
  have hE := integrableOn_primeLogError.mono_set
    (show Set.Ioc 2 x ⊆ Set.Ioi (2 : ℝ) from fun _ ht => ht.1)
  have hL := integrableOn_mertensKernel_mul_log (b := x) (by norm_num : (1 : ℝ) < 2)
  have he : (∫ t in Set.Ioc 2 x, mertensKernel t * primeLogSum t) =
      (∫ t in Set.Ioc 2 x, mertensKernel t * Real.log t) +
        ∫ t in Set.Ioc 2 x, mertensKernel t * primeLogError t := by
    rw [← integral_add hL hE]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [primeLogError]
    ring
  rw [prime_harmonic_abel hx, he, integral_mertensKernel_mul_log (by norm_num) hx]
  dsimp [primeLogError]
  field_simp [(Real.log_pos (by linarith : 1 < x)).ne']
  ring

private theorem primeLogError_integral_split {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in Set.Ioi 2, mertensKernel t * primeLogError t) =
      (∫ t in Set.Ioc 2 x, mertensKernel t * primeLogError t) +
        ∫ t in Set.Ioi x, mertensKernel t * primeLogError t := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hx]
  apply setIntegral_union
  · exact Set.disjoint_left.mpr (fun t ht htx => (not_lt_of_ge ht.2) htx)
  · exact measurableSet_Ioi
  · exact integrableOn_primeLogError.mono_set (fun _ ht => ht.1)
  · exact integrableOn_primeLogError.mono_set (fun _ ht => hx.trans_lt ht)

/-- There exist absolute constants `B ∈ ℝ` and `C > 0` such that for every real `x ≥ 2`,
`|∑_{p ≤ x} p⁻¹ - log log x - B| ≤ C / log x`. -/
theorem prime_harmonic_remainder :
    ∃ B C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - B| ≤
        C / Real.log x := by
  obtain ⟨C, hC, h⟩ := log_prime_harmonic_sub_log_le
  refine ⟨1 - Real.log (Real.log 2) +
    (∫ t in Set.Ioi 2, mertensKernel t * primeLogError t), 2 * C, by positivity, ?_⟩
  intro x hx
  rw [prime_harmonic_error_identity hx, primeLogError_integral_split hx]
  have he : 1 - Real.log (Real.log 2) + primeLogError x / Real.log x +
      (∫ t in Set.Ioc 2 x, mertensKernel t * primeLogError t) -
      (1 - Real.log (Real.log 2) + ((∫ t in Set.Ioc 2 x, mertensKernel t * primeLogError t) +
        ∫ t in Set.Ioi x, mertensKernel t * primeLogError t)) =
      primeLogError x / Real.log x -
        ∫ t in Set.Ioi x, mertensKernel t * primeLogError t := by ring
  rw [he]
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : |primeLogError x / Real.log x| ≤ C / Real.log x := by
    rw [abs_div, abs_of_pos hlog]
    exact div_le_div_of_nonneg_right (h x hx) hlog.le
  have hi : |∫ t in Set.Ioi x, mertensKernel t * primeLogError t| ≤ C / Real.log x :=
    abs_integral_mertensKernel_mul_le (by linarith) (fun t ht => h t (hx.trans ht))
  calc
    _ ≤ |primeLogError x / Real.log x| +
        |∫ t in Set.Ioi x, mertensKernel t * primeLogError t| := abs_sub _ _
    _ ≤ C / Real.log x + C / Real.log x := add_le_add hp hi
    _ = _ := by ring

/-! ### The prime tail -/

theorem exp_neg_le_one_div_one_add {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 / (1 + v) := by
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < 1 + v) (by linarith [Real.add_one_le_exp v] : 1 + v ≤ Real.exp v)

private theorem integral_exp_neg_div_le_log {a θ T : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hT : θ ≤ T) :
    (∫ u in θ..T, Real.exp (-a * u) / u) ≤ Real.log (1 + 1 / (a * θ)) := by
  let Q : ℝ → ℝ := fun u => -Real.log (1 + 1 / (a * u))
  have hd (u : ℝ) (hu : u ∈ Set.Icc θ T) : HasDerivAt Q (1 / (u * (1 + a * u))) u := by
    have hup : 0 < u := hθ.trans_le hu.1
    have hau : a * u ≠ 0 := (mul_pos ha hup).ne'
    have hh := (((hasDerivAt_const u (1 : ℝ)).add
      (((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id u).const_mul a) hau))).log
        (by positivity : (1 : ℝ) + 1 / (a * u) ≠ 0)).neg
    convert hh using 1
    · funext y
      simp only [Q, Pi.neg_apply, Pi.add_apply, Pi.div_apply, id_eq]
    · simp only [Pi.add_apply, Pi.div_apply, id_eq]
      field_simp
      ring
  have hc : ContinuousOn (fun u : ℝ => 1 / (u * (1 + a * u))) (Set.Icc θ T) := by
    apply continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
    intro u hu
    have hup : 0 < u := hθ.trans_le hu.1
    change u * (1 + a * u) ≠ 0
    positivity
  have hce : ContinuousOn (fun u : ℝ => Real.exp (-a * u) / u) (Set.Icc θ T) := by
    apply (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id
    intro u hu
    change u ≠ 0
    linarith [hu.1]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (by simpa [Set.uIcc_of_le hT] using hu))
    (hc.intervalIntegrable_of_Icc hT (μ := volume))
  have hbound : (∫ u in θ..T, Real.exp (-a * u) / u) ≤ ∫ u in θ..T, 1 / (u * (1 + a * u)) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    apply setIntegral_mono_on (hce.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro u hu
    have hup : 0 < u := hθ.trans hu.1
    have he := div_le_div_of_nonneg_right
      (exp_neg_le_one_div_one_add (mul_nonneg ha.le hup.le)) hup.le
    simpa only [neg_mul, div_div, mul_comm u] using he
  rw [hh] at hbound
  have hQ : Q T ≤ 0 := by
    dsimp [Q]
    have hTp : 0 < T := hθ.trans_le hT
    have hh : 0 ≤ 1 / (a * T) := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 / (a * T) by linarith)
    linarith
  dsimp [Q] at hbound hQ
  linarith

private theorem hasDerivAt_exp_neg_mul (a u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (-a * v)) (-a * Real.exp (-a * u)) u := by
  convert ((hasDerivAt_id' u).const_mul (-a)).exp using 1
  ring

/-- The total variation of `u ↦ e^{-a u}` on `[θ, T]` is at most `1`. -/
private theorem integral_abs_deriv_exp_neg_mul_le_one {a θ T : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ) :
    (∫ u in θ..T, |deriv (fun v : ℝ => Real.exp (-a * v)) u|) ≤ 1 := by
  have hc : Continuous (fun u : ℝ => -a * Real.exp (-a * u)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_exp_neg_mul a u) (hc.intervalIntegrable θ T)
  have heq : (∫ u in θ..T, |deriv (fun v : ℝ => Real.exp (-a * v)) u|) =
      -(∫ u in θ..T, -a * Real.exp (-a * u)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [(hasDerivAt_exp_neg_mul a u).deriv, abs_of_nonpos]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.exp_pos _).le
  rw [heq, hh]
  have h1 : Real.exp (-a * θ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h0 := Real.exp_pos (-a * T)
  linarith

/-- The finite prime tail `∑_{x < p ≤ z} p^{-1-b} ≤ log(1 + 1/(b log x)) + 2 C_w`. -/
private theorem sum_prime_rpow_neg_le (Cw : ℝ) (hCw : ∀ (A x z : ℝ) (g : ℝ → ℝ) (B V : ℝ),
      0 < A → 2 ≤ x → x < z →
      ContDiffOn ℝ 1 g (Set.Icc (Real.log x / A) (Real.log z / A)) →
      (∀ u ∈ Set.Icc (Real.log x / A) (Real.log z / A), |g u| ≤ B) →
      (∫ u in (Real.log x / A)..(Real.log z / A), |deriv g u|) ≤ V →
      |(∑ p ∈ (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)),
          g (Real.log p / A) / p) -
        ∫ u in (Real.log x / A)..(Real.log z / A), g u / u| ≤ Cw * (B + V))
    {b x z : ℝ} (hb : 0 < b) (hx : 2 ≤ x) (hxz : x < z) :
    (∑ p ∈ (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)),
        (p : ℝ) ^ (-1 - b)) ≤ Real.log (1 + 1 / (b * Real.log x)) + 2 * Cw := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogxz : Real.log x ≤ Real.log z := Real.log_le_log hx0 hxz.le
  have hB : ∀ u ∈ Set.Icc (Real.log x / 1) (Real.log z / 1), |Real.exp (-b * u)| ≤ 1 := by
    intro u hu
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have hu0 : 0 ≤ u := by
      have := hu.1
      rw [div_one] at this
      linarith
    nlinarith
  have hsmooth : ContDiffOn ℝ 1 (fun u : ℝ => Real.exp (-b * u))
      (Set.Icc (Real.log x / 1) (Real.log z / 1)) := by
    apply ContDiff.contDiffOn
    fun_prop
  have hV : (∫ u in (Real.log x / 1)..(Real.log z / 1),
      |deriv (fun v : ℝ => Real.exp (-b * v)) u|) ≤ 1 := by
    simp only [div_one]
    exact integral_abs_deriv_exp_neg_mul_le_one hb hlog.le
  have hh := hCw 1 x z (fun u => Real.exp (-b * u)) 1 1 one_pos hx hxz hsmooth hB hV
  simp only [div_one] at hh
  have hi := integral_exp_neg_div_le_log hb hlog hlogxz
  have hsum : (∑ p ∈ (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)),
        (p : ℝ) ^ (-1 - b)) =
      ∑ p ∈ (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)),
        Real.exp (-b * Real.log p) / p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.1.pos
      exact_mod_cast this
    rw [Real.rpow_def_of_pos hp0,
      show Real.log p * (-1 - b) = (-b * Real.log p) - Real.log p by ring,
      Real.exp_sub, Real.exp_log hp0]
  rw [hsum]
  have := (abs_le.mp hh).2
  linarith

/-- For `D > 1`, `a ≥ 1`, `ϑ > 0` and `D^ϑ ≥ 3`, with `L = log D`,
`∑_{p > D^ϑ} p^{-1-a/L} ≤ log(1 + (aϑ)⁻¹) + C` with an absolute `C` (the series over the primes
`p > D^ϑ` converges). -/
theorem exists_tsum_prime_rpow_le :
    ∃ C : ℝ, ∀ D a θ : ℝ, 1 < D → 1 ≤ a → 0 < θ → 3 ≤ D ^ θ →
      Summable (fun p : {p : ℕ // p.Prime ∧ D ^ θ < (p : ℝ)} =>
        ((p : ℕ) : ℝ) ^ (-1 - a / logScale D)) ∧
      ∑' p : {p : ℕ // p.Prime ∧ D ^ θ < (p : ℝ)}, ((p : ℕ) : ℝ) ^ (-1 - a / logScale D) ≤
        Real.log (1 + (a * θ)⁻¹) + C := by
  obtain ⟨Cw, _, hCw⟩ := prime_sum_weighted_sub_integral_le
  refine ⟨2 * Cw, ?_⟩
  intro D a θ hD ha hθ hcut
  set x : ℝ := D ^ θ with hxdef
  set b : ℝ := a / logScale D with hbdef
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hb : 0 < b := div_pos (by linarith) hlogD
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hbx : b * Real.log x = a * θ := by
    rw [hxdef, hbdef, logScale, Real.log_rpow (by linarith : 0 < D)]
    field_simp
  have hbound : Real.log (1 + 1 / (b * Real.log x)) + 2 * Cw =
      Real.log (1 + (a * θ)⁻¹) + 2 * Cw := by
    rw [hbx, one_div]
  let T := {p : ℕ // p.Prime ∧ x < (p : ℝ)}
  let F : T → ℝ := fun p => ((p : ℕ) : ℝ) ^ (-1 - b)
  have hF0 : ∀ p : T, 0 ≤ F p := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfin : ∀ s : Finset T, (∑ p ∈ s, F p) ≤ Real.log (1 + (a * θ)⁻¹) + 2 * Cw := by
    intro s
    let z : ℝ := max (x + 1) ((s.sup fun p => (p : ℕ) : ℕ) : ℝ)
    have hxz : x < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hmap : (∑ p ∈ s, F p) =
        ∑ n ∈ s.map (Function.Embedding.subtype _), (n : ℝ) ^ (-1 - b) := by
      rw [Finset.sum_map]
      rfl
    rw [hmap, ← hbound]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (sum_prime_rpow_neg_le Cw hCw hb hx2 hxz)
    · intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Iic.mpr ?_, p.2.1, p.2.2⟩
      apply (Nat.le_floor_iff (by linarith)).mpr
      have hh : (p : ℕ) ≤ s.sup fun p => (p : ℕ) := Finset.le_sup (f := fun q : T => (q : ℕ)) hp
      exact (show ((p : ℕ) : ℝ) ≤ ((s.sup fun p => (p : ℕ) : ℕ) : ℝ) by exact_mod_cast hh).trans
        (le_max_right _ _)
    · intro n _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum : Summable F := summable_of_sum_le hF0 hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end AnalyticRankExpDecay
