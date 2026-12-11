module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Discriminants
import Mathlib.Tactic.Lemma

/-!
# Mellin inversion of the heat sum

For a native coprime primitive twist `g = (f ⊗ χ_Δ)^new` and `v > 0`, the heat sum
`B_Δ(v) = ∑_{n ≥ 1} λ_f(n) χ_Δ(n) n^{-1/2} (n v / C_Δ)^{κ_f} e^{-n v / C_Δ} / Γ(κ_f)` is recovered
from the completed function: `B_Δ(v) = 𝒱_{3/4}(z ↦ Λ*_{f,Δ}(z) v^{-z})`. The proof writes `Λ*_{f,Δ}`
on the line `Re z = 3/4` as the Hecke integral of the rotated kernel (`StripDecay`), recognizes the
vertical integral as a Fourier integral of `u ↦ g(i eᵘ) e^{(k/2+3/4)u}`, and applies Fourier
inversion; the `q`-expansion of `g` on the imaginary axis then gives the heat sum.

## Main results

* `hasSum_qExpansion_impExp`: the `q`-expansion of a newform on the imaginary axis.
* `qExpansion_coeff_eq_normalizedHeckeCoeff`: its coefficients are `λ(m) m^{(k-1)/2}`.
* `heatSum_eq_verticalIntegral`: Mellin inversion of the heat sum.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the Mellin inversion formula for
  `B_Δ`).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Finset Set MeasureTheory UpperHalfPlane

open scoped ContDiff Topology Interval

/-! ### The Hecke integral as a Fourier transform -/

/-- The weighted profile `G(u) = h(i e^u) e^{(k/2+3/4)u}`. -/
private noncomputable def heckeFourierIntegrand (h : HolomorphicNewform) (u : ℝ) : ℂ :=
  rotatedHeckeKernel h (u : ℂ) * Complex.exp ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) * u)

private lemma heckeFourierIntegrand_continuous (h : HolomorphicNewform) : Continuous
    (heckeFourierIntegrand h) := by
  unfold heckeFourierIntegrand
  refine Continuous.mul ?_ (by fun_prop)
  apply continuous_iff_continuousAt.2
  intro u
  have : DifferentiableAt ℂ (rotatedHeckeKernel h) (u : ℂ) := rotatedHeckeKernel_differentiableAt h
      (by simp [Real.pi_pos])
  exact this.continuousAt.comp Complex.continuous_ofReal.continuousAt

private lemma heckeFourierIntegrand_integrable (h : HolomorphicNewform) : Integrable
    (heckeFourierIntegrand h) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_rotatedHeckeKernel_mul_exp_le h le_rfl (by positivity)
  refine (Fourier.integrable_inv_one_add_abs_pow_three.const_mul (64 * M)).mono'
    (heckeFourierIntegrand_continuous h).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  unfold heckeFourierIntegrand
  rw [norm_mul, Complex.norm_exp]
  have hre : ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) * (u : ℂ)).re = ((h.k : ℝ) / 2 + 3 / 4) * u := by
    simp [Complex.mul_re]
  rw [hre]
  have := hM u 0 (by simp)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
  have hc := exp_neg_abs_le_inv_one_add_abs_pow_three u
  calc ‖rotatedHeckeKernel h (u : ℂ)‖ * Real.exp (((h.k : ℝ) / 2 + 3 / 4) * u)
      ≤ M * Real.exp (-(3 / 4) * |u|) := this
    _ ≤ M * (64 * ((1 + |u|) ^ 3)⁻¹) := by gcongr
    _ = 64 * M * ((1 + |u|) ^ 3)⁻¹ := by ring

/-- `Ĝ(τ)` is the Hecke integral at `s = k/2 + 3/4 - iτ`. -/
private lemma fourier_heckeFourierIntegrand (h : HolomorphicNewform) (τ : ℝ) :
    fourierTransform (heckeFourierIntegrand h) τ =
      ∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) *
        Complex.exp (((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) - (τ : ℂ) * Complex.I) * u) := by
  unfold fourierTransform heckeFourierIntegrand
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fourierTransform f) := by
  unfold fourierTransform
  refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro v
    exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · intro v
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    have : ‖Complex.exp (-(Complex.I * (v : ℂ) * (x : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, mul_one]
  · exact Eventually.of_forall fun x => by fun_prop

private lemma integrable_fourier_heckeFourierIntegrand (h : HolomorphicNewform) :
    Integrable (fourierTransform (heckeFourierIntegrand h)) := by
  obtain ⟨C, hC⟩ := norm_heckeIntegral_le_exp h (θ := 3 / 4) (by norm_num)
      (by linarith [Real.pi_gt_three])
  refine (Fourier.integrable_inv_one_add_abs_pow_three.const_mul (64 * |C|)).mono'
    (continuous_fourier_of_integrable (heckeFourierIntegrand_integrable h)).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [fourier_heckeFourierIntegrand]
  have h1 := hC ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) - (τ : ℂ) * Complex.I) (by simp)
  have him : ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) - (τ : ℂ) * Complex.I).im = -τ := by simp
  rw [him, abs_neg] at h1
  have hc := exp_neg_abs_le_inv_one_add_abs_pow_three τ
  calc _ ≤ C * Real.exp (-(3 / 4) * |τ|) := h1
    _ ≤ |C| * Real.exp (-(3 / 4) * |τ|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * (64 * ((1 + |τ|) ^ 3)⁻¹) := by gcongr
    _ = 64 * |C| * ((1 + |τ|) ^ 3)⁻¹ := by ring

/-- `q^{z/2} v^{-z} = e^{zx}` with `x = ½ log q − log v`. -/
private lemma natCast_cpow_mul_ofReal_cpow {q : ℕ} (hq : 0 < q) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    ((q : ℂ) ^ (z / 2)) * (v : ℂ) ^ (-z) =
      Complex.exp (z * ((Real.log q / 2 - Real.log v : ℝ) : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hv0, ← Complex.exp_add]
  congr 1
  have h1 : Complex.log (q : ℂ) = ((Real.log q : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; simp
  have h2 : Complex.log (v : ℂ) = ((Real.log v : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hv.le]
  rw [h1, h2]
  push_cast
  ring

/-- The vertical integral collapses, by Fourier inversion, to one value of the cusp form. -/
private lemma verticalIntegral_primitiveCentralCompletion (g : HolomorphicNewform) (Δ : ℤ) {v : ℝ}
    (hv : 0 < v) :
    verticalIntegral (3 / 4)
        (fun z : ℂ => primitiveCentralCompletion g Δ z * (v : ℂ) ^ (-z)) =
      (((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)) *
        Complex.exp (-(((g.k : ℝ) / 2 : ℝ) : ℂ) *
          ((Real.log (level (primitiveTwist g Δ)) / 2 - Real.log v : ℝ) : ℂ)) *
        (primitiveTwist g Δ).f (impExp (-(Real.log (level (primitiveTwist g Δ)) / 2 - Real.log
            v))) := by
  set h := primitiveTwist g Δ with hh
  have hk : h.k = g.k := k_primitiveTwist g Δ
  set q : ℕ := level h
  have hq : 0 < q := by have := h.one_le_q; simp [q, level]; omega
  set x : ℝ := Real.log q / 2 - Real.log v with hx
  set c : ℂ := ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)
  have hpt : ∀ t : ℝ, primitiveCentralCompletion g Δ ((3 / 4 : ℝ) + (t : ℂ) * Complex.I) *
      (v : ℂ) ^ (-((3 / 4 : ℝ) + (t : ℂ) * Complex.I)) =
      (c * Complex.exp ((3 / 4 : ℝ) * (x : ℂ))) *
        (fourierTransform (heckeFourierIntegrand h) (-t) * Complex.exp
            (Complex.I * (t : ℂ) * (x : ℂ))) := by
    intro t
    rw [primitiveCentralCompletion_eq_heckeIntegral, fourier_heckeFourierIntegrand]
    have hint : (∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) * Complex.exp (((weight g : ℂ) / 2 +
        ((3 / 4 : ℝ) + (t : ℂ) * Complex.I)) * u)) =
        ∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) *
          Complex.exp (((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) - ((-t : ℝ) : ℂ) * Complex.I) * u) := by
      congr 1; funext u; congr 3; simp [weight, hk]; ring
    rw [hint]
    have hcomb := natCast_cpow_mul_ofReal_cpow hq hv ((3 / 4 : ℝ) + (t : ℂ) * Complex.I)
    rw [← hx] at hcomb
    calc c * ((q : ℕ) : ℂ) ^ (((3 / 4 : ℝ) + (t : ℂ) * Complex.I) / 2) * _ *
          (v : ℂ) ^ (-((3 / 4 : ℝ) + (t : ℂ) * Complex.I))
        = c * (((q : ℂ) ^ (((3 / 4 : ℝ) + (t : ℂ) * Complex.I) / 2)) *
            (v : ℂ) ^ (-((3 / 4 : ℝ) + (t : ℂ) * Complex.I))) *
            ∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) *
              Complex.exp (((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) - ((-t : ℝ) : ℂ) * Complex.I) *
                  u) := by
          ring
      _ = _ := by
          rw [hcomb, show ((3 / 4 : ℝ) + (t : ℂ) * Complex.I) * (x : ℂ) =
            (3 / 4 : ℝ) * (x : ℂ) + Complex.I * (t : ℂ) * (x : ℂ) by ring, Complex.exp_add]
          ring
  unfold verticalIntegral
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  have hneg : (∫ t : ℝ, fourierTransform (heckeFourierIntegrand h) (-t) * Complex.exp
      (Complex.I * (t : ℂ) * (x : ℂ))) =
      ∫ t : ℝ, fourierTransform (heckeFourierIntegrand h) t * Complex.exp
          (Complex.I * (t : ℂ) * ((-x : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_neg_eq_self]
    congr 1; funext t; push_cast; ring_nf
  rw [hneg]
  have hinv := fourier_inversion (heckeFourierIntegrand h) (heckeFourierIntegrand_continuous h)
      (heckeFourierIntegrand_integrable h)
    (integrable_fourier_heckeFourierIntegrand h) (-x)
  have hinv' : (∫ t : ℝ, fourierTransform (heckeFourierIntegrand h) t *
      Complex.exp (Complex.I * (t : ℂ) * ((-x : ℝ) : ℂ))) = (2 * (Real.pi : ℂ)) *
          heckeFourierIntegrand h (-x) := by
    rw [hinv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hinv']
  unfold heckeFourierIntegrand
  rw [rotatedHeckeKernel_ofReal]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hexp : Complex.exp ((3 / 4 : ℝ) * (x : ℂ)) *
      Complex.exp ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) * ((-x : ℝ) : ℂ)) =
      Complex.exp (-(((g.k : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; rw [hk]; push_cast; ring
  calc 1 / (2 * (Real.pi : ℂ)) * (c * Complex.exp ((3 / 4 : ℝ) * (x : ℂ)) *
        (2 * (Real.pi : ℂ) * (h.f (impExp (-x)) *
          Complex.exp ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) * ((-x : ℝ) : ℂ)))))
      = c * (Complex.exp ((3 / 4 : ℝ) * (x : ℂ)) *
          Complex.exp ((((h.k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) * ((-x : ℝ) : ℂ))) *
          h.f (impExp (-x)) := by
        field_simp
    _ = _ := by rw [hexp]

/-- The `q`-expansion on the imaginary axis, from `n = 1` on. -/
lemma hasSum_qExpansion_impExp (h : HolomorphicNewform) (t : ℝ) :
    HasSum (fun n : ℕ => (UpperHalfPlane.qExpansion 1 (h.f : ℍ → ℂ)).coeff (n + 1) *
        ((Real.exp (-(2 * Real.pi * Real.exp t)) ^ (n + 1) : ℝ) : ℂ))
      ((h.f : ℍ → ℂ) (impExp t)) := by
  have : NeZero h.q := ⟨by have := h.one_le_q; omega⟩
  have hs := ModularForm.hasSum_qExpansion h.f one_pos (one_mem_strictPeriods_Gamma0 h.q) (impExp t)
  have hq : Function.Periodic.qParam 1 ((impExp t : ℍ) : ℂ) =
      ((Real.exp (-(2 * Real.pi * Real.exp t)) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam impExp
    simp only [Complex.ofReal_one, div_one]
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    linear_combination (2 * (Real.pi : ℂ) * Complex.exp (t : ℂ)) * Complex.I_sq
  rw [hq] at hs
  have h0 : (UpperHalfPlane.qExpansion 1 (h.f : ℍ → ℂ)).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero h.f one_pos (one_mem_strictPeriods_Gamma0 h.q)
  have := (hasSum_nat_add_iff' 1).2 hs
  simp only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] at this
  convert this using 2 with n
  push_cast
  ring

/-- The `q`-expansion coefficients in terms of the normalized eigenvalues. -/
lemma qExpansion_coeff_eq_normalizedHeckeCoeff (h : HolomorphicNewform)
    {m : ℕ} (hm : 1 ≤ m) :
    (UpperHalfPlane.qExpansion 1 (h.f : ℍ → ℂ)).coeff m =
      ((normalizedHeckeCoeff h m * (m : ℝ) ^ (((weight h : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have him := im_qExpansion_coeff_eq_zero h m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hre : normalizedHeckeCoeff h m * (m : ℝ) ^ (((weight h : ℝ) - 1) / 2) =
      ((UpperHalfPlane.qExpansion 1 (h.f : ℍ → ℂ)).coeff m).re := by
    unfold normalizedHeckeCoeff
    rw [ite_eq_right (by omega), mul_assoc, ← Real.rpow_add hm0]
    simp
  rw [hre]
  apply Complex.ext <;> simp [him]

/-- **Mellin inversion of the heat sum.** For a native coprime primitive twist (`Δ` fundamental,
odd and coprime to `2 q_f`, i.e. `Δ` lies in one of the coprime classes `𝒞_{f,s₀,r₀}`) and
`v > 0`, `B_Δ(v) = 𝒱_{3/4}(z ↦ Λ*_{f,Δ}(z) v^{-z})`. -/
theorem heatSum_eq_verticalIntegral (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : IsFundamental Δ) (hodd : Odd Δ) (hcop : Nat.Coprime Δ.natAbs (2 * level f))
    {v : ℝ} (hv : 0 < v) :
    heatSum f Δ v =
      verticalIntegral (3 / 4)
        (fun z : ℂ => primitiveCentralCompletion f Δ z * (v : ℂ) ^ (-z)) := by
  rw [verticalIntegral_primitiveCentralCompletion f Δ hv]
  set h := primitiveTwist f Δ with hh
  have hk : h.k = f.k := k_primitiveTwist f Δ
  have hlev : level h = level f * Δ.natAbs ^ 2 := level_primitiveTwist_of_coprime f hΔ hcop
  set q : ℕ := level h with hqdef
  have hq : 0 < q := by have := h.one_le_q; simp [q, level]; omega
  have hlf : 0 < level f := by have := f.one_le_q; simp [level]; omega
  have hΔ0 : Δ ≠ 0 := by
    rcases hΔ with ⟨h0, -⟩ | ⟨m, hm0, -, -, rfl⟩
    · exact h0
    · exact mul_ne_zero (by norm_num) hm0
  set x : ℝ := Real.log q / 2 - Real.log v with hx
  set κ : ℝ := (f.k : ℝ) / 2 with hκ
  set y : ℝ := Real.exp (-x) with hy
  have hypos : 0 < y := Real.exp_pos _
  -- `y = v / √q` and `2π y = v / C_Δ`
  have hsq : Real.sqrt (q : ℝ) = Real.sqrt (level f : ℝ) * |(Δ : ℝ)| := by
    rw [hlev]; push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyv : y = v / Real.sqrt q := by
    rw [hy, hx, show -(Real.log q / 2 - Real.log v) = Real.log v - Real.log q / 2 by ring,
      Real.exp_sub, Real.exp_log hv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 2; ring
  have hC0 : 0 < nativeTwistScale f Δ := by
    unfold nativeTwistScale conductorScale
    have : 0 < |(Δ : ℝ)| := abs_pos.2 (by exact_mod_cast hΔ0)
    positivity
  have hvC : v / nativeTwistScale f Δ = 2 * Real.pi * y := by
    rw [hyv, hsq]
    unfold nativeTwistScale conductorScale
    have : 0 < |(Δ : ℝ)| := abs_pos.2 (by exact_mod_cast hΔ0)
    have : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hlf)
    field_simp
  unfold heatSum
  apply HasSum.tsum_eq
  have hs := (hasSum_qExpansion_impExp h (-x)).mul_left
    ((((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2)) / Complex.Gamma ((weight f : ℂ) / 2)) *
      Complex.exp (-(((f.k : ℝ) / 2 : ℝ) : ℂ) * ((Real.log q / 2 - Real.log v : ℝ) : ℂ)))
  convert hs using 2 with n
  -- the individual terms agree
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [qExpansion_coeff_eq_normalizedHeckeCoeff h (by omega)]
  have hlam := normalizedHeckeCoeff_primitiveTwist_of_coprime f hΔ hcop
    (n := n + 1) (by omega)
  have hc : (((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2)) / Complex.Gamma ((weight f : ℂ) / 2)) =
      (((2 * Real.pi) ^ κ / Real.Gamma κ : ℝ) : ℂ) := by
    have h1 : ((weight f : ℂ) / 2) = ((κ : ℝ) : ℂ) := by simp [hκ, weight]
    rw [h1, show (((2 * Real.pi) ^ κ / Real.Gamma κ : ℝ) : ℂ) =
      (((2 * Real.pi) ^ κ : ℝ) : ℂ) / ((Real.Gamma κ : ℝ) : ℂ) from Complex.ofReal_div _ _,
      ← Complex.Gamma_ofReal, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring
  have hE : Complex.exp (-(((f.k : ℝ) / 2 : ℝ) : ℂ) * ((Real.log q / 2 - Real.log v : ℝ) : ℂ)) =
      ((Real.exp (-(κ * x)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    simp only [hx, hκ, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [hc, hE]
  have hwh : (weight h : ℝ) = f.k := by simp [weight, hk]
  rw [hwh]
  -- reduce to a real identity
  have key : (((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ) ^ halfWeight f *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ)) / Real.Gamma (halfWeight f)) =
      (2 * Real.pi) ^ κ / Real.Gamma κ * Real.exp (-(κ * x)) *
        (((n + 1 : ℕ) : ℝ) ^ (((f.k : ℝ) - 1) / 2) *
          Real.exp (-(2 * Real.pi * Real.exp (-x))) ^ (n + 1)) := by
    have hhw : halfWeight f = κ := by simp [halfWeight, weight, hκ]
    rw [hhw, show ((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ =
      ((n + 1 : ℕ) : ℝ) * (v / nativeTwistScale f Δ) by ring, hvC, ← hy]
    set N : ℝ := ((n + 1 : ℕ) : ℝ)
    have h1 : (N * (2 * Real.pi * y)) ^ κ = N ^ κ * ((2 * Real.pi) ^ κ * Real.exp (-(κ * x))) := by
      rw [Real.mul_rpow hN.le (by positivity), Real.mul_rpow (by positivity) hypos.le, hy,
        ← Real.exp_mul]
      congr 3; ring
    have h2 : N ^ (((f.k : ℝ) - 1) / 2) = N ^ κ * N ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hN]; congr 1; rw [hκ]; ring
    have h3 : Real.exp (-(2 * Real.pi * y)) ^ (n + 1) = Real.exp (-(N * (2 * Real.pi * y))) := by
      rw [← Real.exp_nat_mul]; congr 1; simp only [N]; push_cast; ring
    rw [h1, h2, h3]
    field_simp
  rw [← hlam]
  rw [show ((((normalizedHeckeCoeff h (n + 1) : ℝ) : ℂ))) = _ from rfl]
  rw [key]
  push_cast
  ring

end AnalyticRankExpDecay
