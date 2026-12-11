module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Smoothness of the monomial profile

The monomial profile `W_{v,m}(c, n)` (`monomialProfile κ c cmin v m n`) is a scaled gamma
convolution `(c^m)⁻¹ ∫ K(c - log n + log x) dγ_κ(x)` of the fixed logarithmic kernel
`K(s) = ρ_cut(2s/(v c_-) - 1) s^m` (`monomialProfile_eq_kernel_integral`). Every derivative of
`K` has polynomial growth of degree `m` and `(1 + |log x|)^m` is integrable against the gamma
measure, so the convolution may be differentiated under the integral sign to all orders. Hence the
profile is jointly smooth in `(c, n)` on `c, n > 0`.

## Main results

* `monomialLogKernel_growth`: every derivative of the logarithmic kernel has polynomial growth.
* `monomialProfile_contDiffOn`: the monomial profile is jointly smooth on `{c > 0, n > 0}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the coefficient weight `W_{v,j}`).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Finset Set MeasureTheory

open scoped ContDiff Topology

/-! ### The logarithmic kernel of the monomial profile -/

/-- The fixed logarithmic kernel `s ↦ ρ_cut(2s/A - 1) s^m`. -/
noncomputable def monomialLogKernel (A : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  detectorCutoff (2 * s / A - 1) * s ^ m

/-- The fixed logarithmic kernel is smooth. -/
private theorem monomialLogKernel_contDiff (A : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (monomialLogKernel A m) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => detectorCutoff (2 * s / A - 1) * s ^ m)
  exact (detectorCutoff_contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const A).sub contDiff_const)).mul
      (contDiff_id.pow m)

/-- Derivatives of the monomial have polynomial growth of degree `m`. -/
private lemma iteratedDeriv_pow_growth (m : ℕ) (k : ℕ) :
    ∃ C > 0, ∀ s : ℝ, ‖iteratedDeriv k (fun t : ℝ => t ^ m) s‖ ≤ C * (1 + |s|) ^ m := by
  by_cases hk : k ≤ m
  · refine ⟨(m.descFactorial k : ℝ) + 1, by positivity, ?_⟩
    intro s
    have hd : iteratedDeriv k (fun t : ℝ => t ^ m) s = (m.descFactorial k : ℝ) * s ^ (m - k) :=
      iteratedDeriv_pow m k
    have hfact : 0 ≤ (m.descFactorial k : ℝ) := by exact_mod_cast Nat.zero_le _
    have hpow : |s| ^ (m - k) ≤ (1 + |s|) ^ (m - k) := by
      exact pow_le_pow_left₀ (abs_nonneg s) (by linarith [abs_nonneg s]) (m - k)
    have hpow' : (1 + |s|) ^ (m - k) ≤ (1 + |s|) ^ m := by
      exact pow_le_pow_right₀ (by linarith [abs_nonneg s] : 1 ≤ 1 + |s|) (Nat.sub_le m k)
    calc
      ‖iteratedDeriv k (fun t : ℝ => t ^ m) s‖ = (m.descFactorial k : ℝ) * |s| ^ (m - k) := by
        rw [hd]
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hfact, Real.norm_eq_abs]
        rw [abs_pow]
      _ ≤ (m.descFactorial k : ℝ) * (1 + |s|) ^ (m - k) :=
        mul_le_mul_of_nonneg_left hpow hfact
      _ ≤ (m.descFactorial k : ℝ) * (1 + |s|) ^ m := by
        exact mul_le_mul_of_nonneg_left hpow' hfact
      _ ≤ ((m.descFactorial k : ℝ) + 1) * (1 + |s|) ^ m := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- k > m: the derivative vanishes
    refine ⟨1, by norm_num, ?_⟩
    intro s
    have hd : iteratedDeriv k (fun t : ℝ => t ^ m) s = (m.descFactorial k : ℝ) * s ^ (m - k) :=
      iteratedDeriv_pow m k
    have hz : (m.descFactorial k : ℝ) = 0 := by
      have : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      exact_mod_cast this
    rw [hd, hz, zero_mul, norm_zero]
    positivity

/-- All derivatives of the logarithmic kernel have polynomial growth of degree `m`. -/
private theorem monomialLogKernel_deriv_bounds {A : ℝ} (hA : 0 < A) (m k : ℕ) :
    ∃ C > 0, ∀ s, ‖iteratedDeriv k (monomialLogKernel A m) s‖ ≤ C * (1 + |s|) ^ m := by
  choose B hBpos hB using detectorCutoff_iteratedDeriv_bounded
  choose P hP using iteratedDeriv_pow_growth m
  let C : ℝ := (∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i)) + 1
  have hC : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i) := by
      exact Finset.sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (abs_nonneg _) i)) (hBpos i).le) (hP (k - i)).1.le)
    linarith
  refine ⟨C, hC, ?_⟩
  intro s
  have hf : ContDiffAt ℝ k (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s :=
    ((detectorCutoff_contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
  have hg : ContDiffAt ℝ k (fun t : ℝ => t ^ m) s := (contDiff_id.pow m).contDiffAt
  have hleib := iteratedDeriv_fun_mul (f := fun t => detectorCutoff ((2 / A) * t - 1))
    (g := fun t : ℝ => t ^ m) hf hg
  have hmon : (fun t : ℝ => monomialLogKernel A m t) =
      fun t : ℝ => detectorCutoff ((2 / A) * t - 1) * t ^ m := by
    funext t
    dsimp [monomialLogKernel]
    congr 1
    ring_nf
  have hA1 (i : ℕ) : ‖iteratedDeriv i (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s‖ ≤
      (|2 / A| ^ i) * B i := by
    calc
      ‖iteratedDeriv i (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s‖
          = |(2 / A) ^ i * iteratedDeriv i detectorCutoff ((2 / A) * s - 1)| := by
            rw [detectorCutoff_scaled_iteratedDeriv i A (ne_of_gt hA), Real.norm_eq_abs]
      _ ≤ |2 / A| ^ i * B i := by
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (hB i ((2 / A) * s - 1)) (pow_nonneg (abs_nonneg _) i)
  have hA2 (i : ℕ) : ‖iteratedDeriv (k - i) (fun t : ℝ => t ^ m) s‖ ≤
      P (k - i) * (1 + |s|) ^ m := (hP (k - i)).2 s
  have hnorm (i : ℕ) (hi : i ∈ range (k + 1)) :
      ‖(k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s *
          iteratedDeriv (k - i) (fun t : ℝ => t ^ m) s‖ ≤
        (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i) * (1 + |s|) ^ m := by
    calc
      ‖(k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s *
          iteratedDeriv (k - i) (fun t : ℝ => t ^ m) s‖
          = (k.choose i : ℝ) * ‖iteratedDeriv i (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s‖ *
              ‖iteratedDeriv (k - i) (fun t : ℝ => t ^ m) s‖ := by
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (k.choose i : ℝ) * ((|2 / A| ^ i) * B i) * (P (k - i) * (1 + |s|) ^ m) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (hA1 i) (Nat.cast_nonneg _)
            · exact hA2 i
            · exact norm_nonneg _
            · exact mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (pow_nonneg (abs_nonneg _) i) (hBpos i).le)
      _ = (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i) * (1 + |s|) ^ m := by ring
  calc
    ‖iteratedDeriv k (monomialLogKernel A m) s‖
        = ‖iteratedDeriv k (fun t : ℝ => detectorCutoff ((2 / A) * t - 1) * t ^ m) s‖ := by
          rw [← hmon]
    _ = ‖∑ i ∈ range (k+1), (k.choose i : ℝ) *
          iteratedDeriv i (fun t => detectorCutoff ((2 / A) * t - 1)) s *
          iteratedDeriv (k-i) (fun t : ℝ => t ^ m) s‖ := by rw [hleib]
    _ ≤ ∑ i ∈ range (k+1), ‖(k.choose i : ℝ) *
          iteratedDeriv i (fun t => detectorCutoff ((2 / A) * t - 1)) s *
          iteratedDeriv (k-i) (fun t : ℝ => t ^ m) s‖ := by exact norm_sum_le _ _
    _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i) *
          (1 + |s|) ^ m := by
          exact Finset.sum_le_sum (fun i hi => hnorm i hi)
    _ ≤ C * (1 + |s|) ^ m := by
          dsimp [C]
          calc
            ∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i) * (1 + |s|) ^ m
                ≤ (∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i)) *
                    (1 + |s|) ^ m := by
                  rw [Finset.sum_mul]
            _ ≤ ((∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i)) + 1) *
                (1 + |s|) ^ m := by
                  have ha : 0 ≤ (1 + |s|) ^ m := by positivity
                  have hle : (∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P
                      (k - i)) * (1 + |s|) ^ m ≤
                      (∑ i ∈ range (k+1), (k.choose i : ℝ) * (|2 / A| ^ i) * B i * P (k - i)) *
                          (1 + |s|) ^ m +
                        (1 + |s|) ^ m := by
                    exact le_add_of_nonneg_right ha
                  simpa [add_mul] using hle

/-- A smooth function whose every derivative has polynomial growth of degree `m`. -/
def KernelGrowth (m : ℕ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ k : ℕ, ∃ C > 0, ∀ s : ℝ, ‖iteratedDeriv k g s‖ ≤ C * (1 + |s|) ^ m

/-- The logarithmic kernel has `KernelGrowth m`. -/
theorem monomialLogKernel_growth {A : ℝ} (hA : 0 < A) (m : ℕ) :
    KernelGrowth m (monomialLogKernel A m) :=
  ⟨monomialLogKernel_contDiff A m, fun k => monomialLogKernel_deriv_bounds hA m k⟩

/-! ### Smoothness of the monomial profile -/

/-- `(1 + |log x|)^m` is bounded by a constant multiple of `1 + x^{κ/4} + x^{-κ/4}`. -/
lemma one_add_abs_log_pow_le_rpow {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 < x →
      (1 + |Real.log x|) ^ m ≤ C * (1 + x ^ (κ / 4) + x ^ (-(κ / 4))) := by
  let δ : ℝ := κ / (4 * (m + 1 : ℕ))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hmδ : m * δ ≤ κ / 4 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < 4 * (m + 1 : ℕ) := by positivity
    have hmm : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
    have hmul : (m : ℝ) * κ ≤ ((m + 1 : ℕ) : ℝ) * κ := mul_le_mul_of_nonneg_right hmm hκ.le
    have hmain : m * κ ≤ (κ / 4) * (4 * (m + 1 : ℕ)) := by
      nlinarith [hmul]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hpos).mpr hmain
  have h1 (a : ℝ) (ha : 0 ≤ a) : (1 + a) ^ m ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
    by_cases h : a ≤ 1
    · calc
        (1 + a) ^ m ≤ (2 : ℝ) ^ m := by
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
        _ ≤ (2 : ℝ) ^ m * (1 + a ^ m) := by
          have h2m : 0 ≤ (2 : ℝ) ^ m := pow_nonneg (by norm_num) m
          have h1am : 1 ≤ 1 + a ^ m := by linarith [pow_nonneg ha m]
          exact le_mul_of_one_le_right h2m h1am
    · have ha' : 1 ≤ a := by linarith
      calc
        (1 + a) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) (by nlinarith) m
        _ = (2 : ℝ) ^ m * a ^ m := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ m * (1 + a ^ m) := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hsplit (x : ℝ) (hx : 0 < x) : x ^ (m * δ) + x ^ (-(m * δ)) ≤
      2 * (x ^ (κ / 4) + x ^ (-(κ / 4))) := by
    by_cases hx1 : 1 ≤ x
    · have hle1 : x ^ (m * δ) ≤ x ^ (κ / 4) :=
        Real.rpow_le_rpow_of_exponent_le hx1 hmδ
      have hle2 : x ^ (-(m * δ)) ≤ x ^ (κ / 4) := by
        calc
          x ^ (-(m * δ)) ≤ x ^ 0 := Real.rpow_le_rpow_of_exponent_le hx1 (by
            have hmd : 0 ≤ m * δ := mul_nonneg (by exact_mod_cast Nat.zero_le m) hδ.le
            linarith)
          _ = 1 := by rw [Real.rpow_zero]
          _ ≤ x ^ (κ / 4) := Real.one_le_rpow hx1 (by exact div_nonneg hκ.le (by norm_num))
      have hd : 0 ≤ x ^ (-(κ / 4)) := Real.rpow_nonneg hx.le _
      nlinarith [hle1, hle2, hd]
    · have hx1' : x ≤ 1 := by linarith
      have hanti {a b : ℝ} (hab : b ≤ a) : x ^ a ≤ x ^ b := by
        have hxinv : 1 ≤ x⁻¹ := by
          rw [one_le_inv₀ hx]
          exact hx1'
        calc
          x ^ a = (x⁻¹) ^ (-a) := by
            rw [Real.rpow_neg (inv_pos.mpr hx).le a]
            rw [Real.inv_rpow hx.le a]
            rw [inv_inv]
          _ ≤ (x⁻¹) ^ (-b) := Real.rpow_le_rpow_of_exponent_le hxinv (by linarith)
          _ = x ^ b := by
            rw [Real.rpow_neg (inv_pos.mpr hx).le b]
            rw [Real.inv_rpow hx.le b]
            rw [inv_inv]
      have hmd_nonneg : 0 ≤ m * δ := mul_nonneg (by exact_mod_cast Nat.zero_le m) hδ.le
      have hle1 : x ^ (-(m * δ)) ≤ x ^ (-(κ / 4)) :=
        hanti (a := -(m * δ)) (b := -(κ / 4)) (neg_le_neg hmδ)
      have hle2 : x ^ (m * δ) ≤ x ^ (-(κ / 4)) :=
        hanti (a := m * δ) (b := -(κ / 4)) ((neg_nonpos.mpr (div_nonneg hκ.le (by norm_num))).trans
            hmd_nonneg)
      have hd : 0 ≤ x ^ (κ / 4) := Real.rpow_nonneg hx.le _
      nlinarith [hle1, hle2, hd]
  let K : ℝ := (2 : ℝ) ^ m * (1 + (1 / δ) ^ m * 2 ^ (m + 1))
  refine ⟨K, ?_, ?_⟩
  · dsimp [K]
    positivity
  · intro x hx
    have hb := abs_log_le_rpow hx hδ
    have hstep : |Real.log x| ^ m ≤ (1 / δ) ^ m * (2 : ℝ) ^ m * (x ^ (m * δ) + x ^ (-(m * δ))) := by
      calc
        |Real.log x| ^ m ≤ ((1 / δ) * (x ^ δ + x ^ (-δ))) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) hb m
        _ = (1 / δ) ^ m * (x ^ δ + x ^ (-δ)) ^ m := by rw [mul_pow]
        _ ≤ (1 / δ) ^ m * ((2 : ℝ) ^ m * (x ^ (m * δ) + x ^ (-(m * δ)))) := by
          have hadd := add_pow_le_two_pow (Real.rpow_nonneg hx.le δ) (Real.rpow_nonneg hx.le (-δ)) m
          have hpow1 : (x ^ δ) ^ m = x ^ (m * δ) := by
            rw [← Real.rpow_natCast (x ^ δ) m]
            rw [show (m : ℝ) * δ = δ * (m : ℝ) by ring]
            rw [Real.rpow_mul hx.le δ (m : ℝ)]
          have hpow2 : (x ^ (-δ)) ^ m = x ^ (-(m * δ)) := by
            rw [← Real.rpow_natCast (x ^ (-δ)) m]
            rw [show -((m : ℝ) * δ) = (-δ) * (m : ℝ) by ring]
            rw [Real.rpow_mul hx.le (-δ) (m : ℝ)]
          have hadd' : (x ^ δ + x ^ (-δ)) ^ m ≤ (2 : ℝ) ^ m * (x ^ (m * δ) + x ^ (-(m * δ))) := by
            simpa [hpow1, hpow2] using hadd
          exact mul_le_mul_of_nonneg_left hadd' (by positivity)
        _ = (1 / δ) ^ m * (2 : ℝ) ^ m * (x ^ (m * δ) + x ^ (-(m * δ))) := by ring
    calc
      (1 + |Real.log x|) ^ m ≤ (2 : ℝ) ^ m * (1 + |Real.log x| ^ m) := h1 (|Real.log x|)
          (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ m * (1 + (1 / δ) ^ m * (2 : ℝ) ^ m * (x ^ (m * δ) + x ^ (-(m * δ)))) := by
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ (2 : ℝ) ^ m * (1 + (1 / δ) ^ m * 2 ^ (m + 1) * (x ^ (κ / 4) + x ^ (-(κ / 4)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsp := hsplit x hx
        have hmul : (1 / δ) ^ m * (2 : ℝ) ^ m * 2 = (1 / δ) ^ m * 2 ^ (m + 1) := by
          rw [pow_succ]
          ring
        have hA : 0 ≤ (1 / δ) ^ m * (2 : ℝ) ^ m := by positivity
        have hC : 0 ≤ x ^ (κ / 4) + x ^ (-(κ / 4)) := by positivity
        have hB : 0 ≤ x ^ (m * δ) + x ^ (-(m * δ)) := by positivity
        nlinarith [hsp, hmul, hA, hC, hB]
      _ ≤ K * (1 + x ^ (κ / 4) + x ^ (-(κ / 4))) := by
        dsimp [K]
        have hA : 0 ≤ (1 / δ) ^ m * 2 ^ (m + 1) := by positivity
        have hB : 0 ≤ x ^ (κ / 4) + x ^ (-(κ / 4)) := by positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]

/-- The log polynomial is integrable against the gamma measure. -/
theorem gammaMeasure_integrable_log_poly {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    Integrable (fun x : ℝ => (1 + |Real.log x|) ^ m) (gammaMeasure κ) := by
  obtain ⟨C, hCpos, hC⟩ := one_add_abs_log_pow_le_rpow hκ m
  have h1 : Integrable (fun x : ℝ => x ^ (κ / 4)) (gammaMeasure κ) :=
    gammaMeasure_integrable_rpow hκ (by linarith)
  have h2 : Integrable (fun x : ℝ => x ^ (-(κ / 4))) (gammaMeasure κ) :=
    gammaMeasure_integrable_rpow hκ (by linarith)
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure κ) :=
      gammaMeasure_integrable_const hκ
  have hM : Integrable (fun x : ℝ => C * (1 + x ^ (κ / 4) + x ^ (-(κ / 4)))) (gammaMeasure κ) := by
    simpa [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using
        ((hconst.add h1).add h2).const_mul C
  apply Integrable.mono hM
  · exact ((measurable_const.add Real.measurable_log.norm).pow_const m).aestronglyMeasurable
  · filter_upwards [gammaMeasure_ae_pos κ] with x hx
    have hnonneg1 : 0 ≤ (1 + |Real.log x|) ^ m := by positivity
    have hnonneg3 : 0 ≤ 1 + |Real.log x| := by positivity
    have hnonneg4 : 0 ≤ 1 + x ^ (κ / 4) + x ^ (-(κ / 4)) := by
      exact add_nonneg (add_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
          (Real.rpow_nonneg hx.le _)
    have hCnonneg : 0 ≤ C := hCpos.le
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg3, abs_of_nonneg hnonneg4,
      abs_of_nonneg hCnonneg] using hC x hx

/-- `1 + |a + b| ≤ (1 + |a|)(1 + |b|)`. -/
private lemma one_add_abs_add_le {a b : ℝ} :
    1 + |a + b| ≤ (1 + |a|) * (1 + |b|) := by
  have hab : |a + b| ≤ |a| + |b| := abs_add_le a b
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- `(1 + |a+b|)^m ≤ (1+|a|)^m (1+|b|)^m`. -/
private lemma one_add_abs_add_pow_le {a b : ℝ} (m : ℕ) :
    (1 + |a + b|) ^ m ≤ (1 + |a|) ^ m * (1 + |b|) ^ m := by
  have h := one_add_abs_add_le (a := a) (b := b)
  have h0 : 0 ≤ 1 + |a + b| := by positivity
  have hb0 : 0 ≤ (1 + |a|) * (1 + |b|) := by positivity
  exact (pow_le_pow_left₀ h0 h m).trans_eq (by rw [mul_pow])

/-- Differentiating a gamma convolution with a polynomial-growth kernel under the integral. -/
private theorem kernelIntegral_hasDerivAt {κ : ℝ} (hκ : 0 < κ) (m : ℕ) {g : ℝ → ℝ}
    (hg : KernelGrowth m g) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, g (s + Real.log x) ∂(gammaMeasure κ))
      (∫ x, deriv g (s₀ + Real.log x) ∂(gammaMeasure κ)) s₀ := by
  let F : ℝ → ℝ → ℝ := fun s x => g (s + Real.log x)
  let F' : ℝ → ℝ → ℝ := fun s x => deriv g (s + Real.log x)
  let s : Set ℝ := Ioo (s₀ - 1) (s₀ + 1)
  have hs : s ∈ 𝓝 s₀ := by
    dsimp [s]
    apply isOpen_Ioo.mem_nhds
    constructor <;> linarith
  have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (F x) (gammaMeasure κ) := by
    filter_upwards [hs] with x hx
    simpa [F, Function.comp_def] using (hg.1.continuous.measurable.comp
        ((measurable_const : Measurable (fun _ : ℝ => (x : ℝ))).add
        Real.measurable_log)).aestronglyMeasurable
  have hlogmom : Integrable (fun x : ℝ => (1 + |Real.log x|) ^ m) (gammaMeasure κ) :=
    gammaMeasure_integrable_log_poly hκ m
  have hF_int : Integrable (F s₀) (gammaMeasure κ) := by
    obtain ⟨C, hCpos, hC⟩ := hg.2 0
    let M : ℝ := C * (1 + |s₀|) ^ m
    apply Integrable.mono (hlogmom.const_mul M)
    · simpa [F, Function.comp_def] using (hg.1.continuous.measurable.comp
        ((measurable_const : Measurable (fun _ : ℝ => (s₀ : ℝ))).add
        Real.measurable_log)).aestronglyMeasurable
    · filter_upwards [] with x
      have hMZ : 0 ≤ M * (1 + |Real.log x|) ^ m := by
        dsimp [M]
        exact mul_nonneg (mul_nonneg hCpos.le (pow_nonneg (by positivity) m))
            (pow_nonneg (by positivity) m)
      calc
        ‖g (s₀ + Real.log x)‖ ≤ C * (1 + |s₀ + Real.log x|) ^ m := hC (s₀ + Real.log x)
        _ ≤ M * (1 + |Real.log x|) ^ m := by
          dsimp [M]
          have hle := one_add_abs_add_pow_le (a := s₀) (b := Real.log x) m
          calc
            C * (1 + |s₀ + Real.log x|) ^ m ≤ C * ((1 + |s₀|) ^ m * (1 + |Real.log x|) ^ m) := by
              exact mul_le_mul_of_nonneg_left hle hCpos.le
            _ = (C * (1 + |s₀|) ^ m) * (1 + |Real.log x|) ^ m := by ring
        _ ≤ ‖M * (1 + |Real.log x|) ^ m‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg hMZ]
  have hF'_meas : AEStronglyMeasurable (F' s₀) (gammaMeasure κ) := by
    have hder' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg.1).2
    simpa [F', Function.comp_def] using (hder'.continuous.measurable.comp
      ((measurable_const : Measurable (fun _ : ℝ => (s₀ : ℝ))).add
          Real.measurable_log)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(gammaMeasure κ), ∀ t ∈ s, ‖F' t x‖ ≤
      ((hg.2 1).choose * (2 + |s₀|) ^ m) * (1 + |Real.log x|) ^ m := by
    let C : ℝ := (hg.2 1).choose
    have hCpos : 0 < C := (hg.2 1).choose_spec.1
    have hC : ∀ s : ℝ, ‖iteratedDeriv 1 g s‖ ≤ C * (1 + |s|) ^ m := (hg.2 1).choose_spec.2
    filter_upwards [] with x
    intro t ht
    have ht' : |t| ≤ 1 + |s₀| := by
      have htlo : s₀ - 1 < t := ht.1
      have hthi : t < s₀ + 1 := ht.2
      have h1 : t ≤ 1 + |s₀| := by nlinarith [le_abs_self s₀]
      have h2 : -(1 + |s₀|) ≤ t := by nlinarith [neg_le_abs s₀]
      exact abs_le.mpr ⟨h2, h1⟩
    calc
      ‖deriv g (t + Real.log x)‖ ≤ C * (1 + |t + Real.log x|) ^ m := by
        simpa [iteratedDeriv_one] using hC (t + Real.log x)
      _ ≤ C * ((1 + |t|) ^ m * (1 + |Real.log x|) ^ m) := by
        exact mul_le_mul_of_nonneg_left (one_add_abs_add_pow_le (a := t) (b := Real.log x)
            m) hCpos.le
      _ = (C * (1 + |t|) ^ m) * (1 + |Real.log x|) ^ m := by ring
      _ ≤ (C * (2 + |s₀|) ^ m) * (1 + |Real.log x|) ^ m := by
        exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) m) hCpos.le)
            (by positivity)
  have hbound_int : Integrable (fun x : ℝ => ((hg.2 1).choose * (2 + |s₀|) ^ m) *
      (1 + |Real.log x|) ^ m) (gammaMeasure κ) := hlogmom.const_mul _
  have h_diff : ∀ᵐ x ∂(gammaMeasure κ), ∀ t ∈ s,
      HasDerivAt (fun y : ℝ => F y x) (F' t x) t := by
    filter_upwards [] with x
    intro t ht
    have hder : Differentiable ℝ g := hg.1.differentiable (by simp)
    simpa [F, F', Function.comp_def] using (hder.differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id t).add_const (Real.log x)))
  obtain ⟨_, hres⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gammaMeasure κ)
    (F := F) (F' := F') (x₀ := s₀) (s := s) (bound := fun x => ((hg.2 1).choose * (2 + |s₀|) ^ m) *
      (1 + |Real.log x|) ^ m)
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  simpa [F, F'] using hres

/-- A gamma convolution with a polynomial-growth kernel is smooth. -/
private theorem kernelIntegral_contDiff {κ : ℝ} (hκ : 0 < κ) (m : ℕ) {g : ℝ → ℝ}
    (hg : KernelGrowth m g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ∫ x, g (s + Real.log x) ∂(gammaMeasure κ)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g with
  | zero =>
      apply contDiff_zero.mpr
      apply (Differentiable.continuous (𝕜 := ℝ))
      intro s₀
      exact (kernelIntegral_hasDerivAt hκ m hg s₀).differentiableAt
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_deriv.mpr
      constructor
      · intro s₀
        exact (kernelIntegral_hasDerivAt hκ m hg s₀).differentiableAt
      · constructor
        · simp
        · have hg' : KernelGrowth m (deriv g) := by
            refine ⟨(contDiff_infty_iff_deriv.mp hg.1).2, fun k => ?_⟩
            obtain ⟨C, hCpos, hC⟩ := hg.2 (k + 1)
            refine ⟨C, hCpos, ?_⟩
            intro s
            simpa [iteratedDeriv_succ'] using hC s
          have hder : deriv (fun s : ℝ => ∫ x, g (s + Real.log x) ∂(gammaMeasure κ)) =
              fun s : ℝ => ∫ x, deriv g (s + Real.log x) ∂(gammaMeasure κ) := by
            funext s₀
            exact (kernelIntegral_hasDerivAt hκ m hg s₀).deriv
          rw [hder]
          exact ih hg'

/-- The monomial profile equals the scaled gamma convolution of the logarithmic kernel on the
positive domain. -/
private theorem monomialProfile_eq_kernel_integral {κ c cmin v n : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n) (m : ℕ) :
    monomialProfile κ c cmin v m n =
      (c ^ m)⁻¹ * ∫ x, monomialLogKernel (v * cmin) m (c - Real.log n + Real.log x) ∂(gammaMeasure
          κ) := by
  rw [monomialProfile]
  rw [ite_eq_left ⟨hκ, hc, hcmin, hv, hn⟩]
  have hrestrict : (gammaMeasure κ).restrict (Set.Ioi (0 : ℝ)) = gammaMeasure κ := by
    unfold gammaMeasure
    rw [MeasureTheory.restrict_withDensity measurableSet_Ioi]
    rw [← MeasureTheory.withDensity_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : 0 < x
    · simp [hx, Set.indicator]
    · simp [hx, Set.indicator]
  calc
    (∫ x in Set.Ioi (0 : ℝ),
        detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
          (Real.log (Real.exp c * x / n) / c) ^ m ∂(gammaMeasure κ))
        = ∫ x, (detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
            (Real.log (Real.exp c * x / n) / c) ^ m) ∂(gammaMeasure κ) := by
          rw [hrestrict]
    _ = ∫ x, (c ^ m)⁻¹ * monomialLogKernel (v * cmin) m (c - Real.log n + Real.log x) ∂(gammaMeasure
        κ) := by
          apply integral_congr_ae
          filter_upwards [gammaMeasure_ae_pos κ] with x hx
          have hlog : Real.log (Real.exp c * x / n) = c + Real.log x - Real.log n := by
            rw [Real.log_div (mul_ne_zero (Real.exp_pos c).ne' hx.ne') hn.ne']
            rw [Real.log_mul (Real.exp_pos c).ne' hx.ne']
            rw [Real.log_exp]
          have hmain : detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
              (Real.log (Real.exp c * x / n) / c) ^ m =
              (c ^ m)⁻¹ * monomialLogKernel (v * cmin) m (c - Real.log n + Real.log x) := by
            rw [hlog]
            dsimp [monomialLogKernel]
            have harg : 2 * (c + Real.log x - Real.log n) / (v * cmin) - 1 =
                2 * (c - Real.log n + Real.log x) / (v * cmin) - 1 := by ring
            have hdiv : (c + Real.log x - Real.log n) ^ m / c ^ m =
                (c ^ m)⁻¹ * (c - Real.log n + Real.log x) ^ m := by
              have hbase : c + Real.log x - Real.log n = c - Real.log n + Real.log x := by ring
              rw [hbase, div_eq_mul_inv]
              ring
            rw [harg, div_pow, hdiv]
            ring
          simp [hmain]
    _ = (c ^ m)⁻¹ * ∫ x, monomialLogKernel (v * cmin) m (c - Real.log n + Real.log x) ∂(gammaMeasure
        κ) := by
          rw [integral_const_mul]

/-- The monomial profile `(c, n) ↦ W_{v,m}(c, n)` is smooth on `{c > 0, n > 0}`. -/
theorem monomialProfile_contDiffOn {κ cmin v : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin) (hv : 0 < v)
    (m : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => monomialProfile κ p.1 cmin v m p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  let J : ℝ → ℝ := fun s => ∫ x, monomialLogKernel (v * cmin) m (s + Real.log x) ∂(gammaMeasure κ)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J := by
    dsimp [J]
    exact kernelIntegral_contDiff hκ m (monomialLogKernel_growth (mul_pos hv hcmin) m)
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 - Real.log p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    have hlogp2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.2)
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
      exact (Real.contDiffOn_log.comp contDiffOn_snd (fun p hp => by
        simpa using (ne_of_gt hp.2)))
    exact contDiffOn_fst.sub hlogp2
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 ^ m)⁻¹)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    exact (contDiffOn_fst.pow m).inv (fun p hp => pow_ne_zero m hp.1.ne')
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (p.1 ^ m)⁻¹ * J (p.1 - Real.log p.2))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    hinv.mul (hJ.comp_contDiffOn hlog)
  apply hsmooth.congr
  intro p hp
  dsimp [J]
  exact monomialProfile_eq_kernel_integral hκ hp.1 hcmin hv hp.2 m

end AnalyticRankExpDecay
