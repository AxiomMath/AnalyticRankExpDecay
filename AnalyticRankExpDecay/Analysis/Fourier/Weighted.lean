module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

import AnalyticRankExpDecay.Analysis.Fourier.Inversion

/-!
# Weighted Fourier bounds for the transform `ĥ(u) = ∫ h(t) e^{-iut} dt`

Facts about the transform `ĥ(u) = ∫ h(t) e^{-iut} dt` of `AnalyticRankExpDecay.fourierTransform`, obtained
from Mathlib's `𝓕` through `ĥ(u) = 𝓕h(u / 2π)`: the `L¹` bound and continuity, the
integration-by-parts identity `(h^{(n)})^(u) = (iu)ⁿ ĥ(u)`, differentiation in an independent
parameter under an integrable majorant, and the conversion of one polynomial bound
`(1 + |u|)^{m+3} ‖g(u)‖ ≤ B` into integrability of `‖g(u)‖ (1 + |u|)^m` with integral `≪ B`.

## Main results

* `continuous_fourierTransform`, `Fourier.norm_fourierTransform_le`: `ĥ` is continuous, and
  `‖ĥ(u)‖ ≤ ‖h‖₁`.
* `fourierTransform_iteratedDeriv`: `(h^{(n)})^(u) = (iu)ⁿ ĥ(u)`.
* `iteratedDeriv_fourierTransform_parameter`: derivatives in a parameter pass through the transform.
* `fourierTransform_parameter_spatial_identity`: the integration-by-parts identity differentiated in
  a parameter.
* `one_add_abs_pow_mul_norm_fourierTransform_le`: low- and high-frequency bounds combine to a
  `(1 + |u|)ⁿ` bound.
* `weighted_norm_integral_le_of_polynomial_decay`: `∫ ‖g(u)‖ (1 + |u|)^m du ≤ C B`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory in
/-- The Fourier transform of any function is continuous: it is continuous by dominated
convergence when the function is integrable, and identically zero otherwise. -/
theorem continuous_fourierTransform (h : ℝ → ℂ) : Continuous (fourierTransform h) := by
  have hnorm : ∀ t x : ℝ, ‖Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ = 1 := by
    intro t x
    rw [Complex.norm_exp]
    simp
  have hcont : ∀ t : ℝ, Continuous fun x : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) :=
    fun t => by fun_prop
  by_cases hint : Integrable h
  · unfold fourierTransform
    refine continuous_of_dominated (bound := fun x => ‖h x‖) (fun t => ?_) (fun t => ?_)
      hint.norm (Filter.Eventually.of_forall fun x => by fun_prop)
    · exact hint.aestronglyMeasurable.mul (hcont t).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by rw [norm_mul, hnorm, mul_one]
  · have hzero : fourierTransform h = fun _ => 0 := by
      funext t
      unfold fourierTransform
      apply integral_undef
      intro hI
      apply hint
      have hmeas : AEStronglyMeasurable h volume := by
        have h1 : AEStronglyMeasurable (fun x : ℝ => (h x *
            Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) *
              Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) volume :=
          hI.aestronglyMeasurable.mul
            (by fun_prop : Continuous fun x : ℝ =>
              Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).aestronglyMeasurable
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      exact hI.mono hmeas (Filter.Eventually.of_forall fun x => by rw [norm_mul, hnorm, mul_one])
    rw [hzero]
    exact continuous_const

namespace Fourier

open MeasureTheory Filter Set

open scoped Topology

/-- The transform `ĥ` is bounded by the `L¹` norm. -/
theorem norm_fourierTransform_le (f : ℝ → ℂ) (u : ℝ) :
    ‖fourierTransform f u‖ ≤ ∫ t : ℝ, ‖f t‖ := by
  unfold fourierTransform
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with t
  rw [norm_mul, Complex.norm_exp]
  simp

theorem fourierTransform_eq_fourier_div (h : ℝ → ℂ) (u : ℝ) :
    fourierTransform h u = FourierTransform.fourier h (u / (2 * Real.pi)) := by
  rw [← fourierTransform_mul_two_pi]
  congr 1
  field_simp

/-- Integration by parts for the transform `ĥ`, with no boundary hypotheses. -/
theorem fourierTransform_iteratedDeriv {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (hi : ∀ k ≤ n, Integrable (iteratedDeriv k f)) (u : ℝ) :
    fourierTransform (iteratedDeriv n f) u =
      (Complex.I * (u : ℂ)) ^ n * fourierTransform f u := by
  rw [Fourier.fourierTransform_eq_fourier_div, Fourier.fourierTransform_eq_fourier_div,
    Real.fourier_iteratedDeriv (N := n) hf
    (fun k hk => hi k (by exact_mod_cast hk)) le_rfl]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-- Parameter differentiation through the oscillatory integral with an integrable majorant. -/
theorem hasDerivAt_fourierTransform_parameter {F F' : ℝ → ℝ → ℂ} {U : Set ℝ}
    {y : ℝ} {bound : ℝ → ℝ} (hU : U ∈ 𝓝 y)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (F z)) (hi : Integrable (F y))
    (hm' : AEStronglyMeasurable (F' y))
    (hb : ∀ᵐ t, ∀ z ∈ U, ‖F' z t‖ ≤ bound t) (hbound : Integrable bound)
    (hd : ∀ᵐ t, ∀ z ∈ U, HasDerivAt (fun w => F w t) (F' z t) z) (u : ℝ) :
    HasDerivAt (fun z => fourierTransform (F z) u) (fourierTransform (F' y) u) y := by
  let e : ℝ → ℂ := fun t => Complex.exp (-(Complex.I * (u : ℂ) * (t : ℂ)))
  have he : Continuous e := by fun_prop
  have hen (t : ℝ) : ‖e t‖ = 1 := by
    simp only [e, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hme : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (fun t => F z t * e t) := by
    filter_upwards [hU] with z hz
    exact (hm z hz).mul he.aestronglyMeasurable
  have hie : Integrable (fun t => F y t * e t) := by
    apply hi.norm.mono' (hi.aestronglyMeasurable.mul he.aestronglyMeasurable)
    filter_upwards [] with t
    rw [Pi.mul_apply, norm_mul, hen, mul_one]
  have hbe : ∀ᵐ t, ∀ z ∈ U, ‖F' z t * e t‖ ≤ bound t := by
    filter_upwards [hb] with t ht
    simpa only [norm_mul, hen, mul_one] using ht
  have hde : ∀ᵐ t, ∀ z ∈ U,
      HasDerivAt (fun w => F w t * e t) (F' z t * e t) z := by
    filter_upwards [hd] with t ht
    exact fun z hz => (ht z hz).mul_const (e t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hme hie
    (hm'.mul he.aestronglyMeasurable) hbe hbound hde).2

/-- Local finite smoothness supplies the derivative of an iterated scalar derivative. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffAt {F : ℝ → ℂ} {n k : ℕ} {y : ℝ}
    (hF : ContDiffAt ℝ n F y) (hk : k < n) :
    HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F y) y := by
  have hh := (hF.contDiffWithinAt (s := univ)).differentiableWithinAt_iteratedDerivWithin
    (m := k) (by exact_mod_cast hk) (by simp)
  have hd : DifferentiableAt ℝ (iteratedDeriv k F) y := by
    simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using hh
  simpa only [iteratedDeriv_succ] using hd.hasDerivAt

/-- Every parameter derivative passes through the transform under finite majorants. -/
theorem iteratedDeriv_fourierTransform_parameter {F : ℝ → ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) (n : ℕ)
    (hs : ∀ z ∈ U, ∀ t, ContDiffAt ℝ n (fun w => F w t) z)
    (hi : ∀ k ≤ n, ∀ z ∈ U, Integrable (fun t => iteratedDeriv k (fun w => F w t) z))
    (hb : ∀ k ≤ n, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ z ∈ U, ‖iteratedDeriv k (fun w => F w t) z‖ ≤ bound t)
    {y : ℝ} (hy : y ∈ U) (u : ℝ) :
    iteratedDeriv n (fun z => fourierTransform (F z) u) y =
      fourierTransform (fun t => iteratedDeriv n (fun z => F z t) y) u := by
  have h (k : ℕ) (hk : k ≤ n) : ∀ y ∈ U,
      iteratedDeriv k (fun z => fourierTransform (F z) u) y =
        fourierTransform (fun t => iteratedDeriv k (fun z => F z t) y) u := by
    induction k with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      have he : iteratedDeriv k (fun z => fourierTransform (F z) u) =ᶠ[𝓝 y]
          (fun z => fourierTransform (fun t => iteratedDeriv k (fun w => F w t) z) u) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ih (by omega) z hz
      rw [iteratedDeriv_succ, he.deriv_eq]
      obtain ⟨bound, hbound, hbnd⟩ := hb (k + 1) hk
      have hd : ∀ᵐ t, ∀ z ∈ U,
          HasDerivAt (fun w => iteratedDeriv k (fun q => F q t) w)
            (iteratedDeriv (k + 1) (fun q => F q t) z) z :=
        Filter.Eventually.of_forall
          (fun t z hz => hasDerivAt_iteratedDeriv_of_contDiffAt (hs z hz t) (by omega))
      exact (hasDerivAt_fourierTransform_parameter (hU.mem_nhds hy)
        (fun z hz => (hi k (by omega) z hz).aestronglyMeasurable)
        (hi k (by omega) y hy) (hi (k + 1) hk y hy).aestronglyMeasurable
        hbnd hbound hd u).deriv
  exact h n le_rfl y hy

/-- Differentiate the integration-by-parts identity in an independent parameter. -/
theorem fourierTransform_parameter_spatial_identity {F : ℝ → ℝ → ℂ} {b n : ℕ} {y : ℝ}
    (hs : ∀ᶠ z in 𝓝 y, ContDiff ℝ n (F z))
    (hi : ∀ᶠ z in 𝓝 y, ∀ k ≤ n, Integrable (iteratedDeriv k (F z))) (u : ℝ) :
    iteratedDeriv b (fun z => fourierTransform (iteratedDeriv n (F z)) u) y =
      (Complex.I * (u : ℂ)) ^ n * iteratedDeriv b (fun z => fourierTransform (F z) u) y := by
  have he : (fun z => fourierTransform (iteratedDeriv n (F z)) u) =ᶠ[𝓝 y]
      (fun z => (Complex.I * (u : ℂ)) ^ n * fourierTransform (F z) u) := by
    filter_upwards [hs, hi] with z hzs hzi
    exact fourierTransform_iteratedDeriv hzs hzi u
  rw [he.iteratedDeriv_eq b, iteratedDeriv_const_mul_field]

/-- Combining low and high frequency bounds removes the singularity at zero. -/
theorem one_add_abs_pow_mul_norm_fourierTransform_le {A B₀ Bn u : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (hBn : 0 ≤ Bn)
    (h0 : A ≤ B₀) (hn : |u| ^ n * A ≤ Bn) :
    (1 + |u|) ^ n * A ≤ 2 ^ n * (B₀ + Bn) := by
  by_cases hu : |u| ≤ 1
  · calc
      _ ≤ 2 ^ n * A := by gcongr; linarith [abs_nonneg u]
      _ ≤ 2 ^ n * B₀ := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have hu' : 1 ≤ |u| := le_of_lt (lt_of_not_ge hu)
    calc
      _ ≤ (2 * |u|) ^ n * A := by gcongr; linarith
      _ = 2 ^ n * (|u| ^ n * A) := by rw [mul_pow]; ring
      _ ≤ 2 ^ n * Bn := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- The frequency tail left after losing a polynomial height weight is integrable. -/
theorem integrable_inv_one_add_abs_pow_three :
    Integrable (fun u : ℝ => ((1 + |u|) ^ 3)⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by simp)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]

/-- Nonsingular polynomial decay gives genuine weighted integrability. -/
theorem integrable_weighted_of_polynomial_decay {g : ℝ → ℂ} {m : ℕ} {B : ℝ}
    (hg : Continuous g) (hb : ∀ u, (1 + |u|) ^ (m + 3) * ‖g u‖ ≤ B) :
    Integrable (fun u : ℝ => ‖g u‖ * (1 + |u|) ^ m) := by
  apply (Fourier.integrable_inv_one_add_abs_pow_three.const_mul B).mono'
  · exact (hg.norm.mul ((continuous_const.add continuous_abs).pow m)).aestronglyMeasurable
  · filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using hb u

/-- Quantitative weighted `L¹` control from a single nonsingular polynomial bound. -/
theorem weighted_norm_integral_le_of_polynomial_decay :
    ∃ C > 0, ∀ (g : ℝ → ℂ) (m : ℕ) (B : ℝ), Continuous g → 0 ≤ B →
      (∀ u, (1 + |u|) ^ (m + 3) * ‖g u‖ ≤ B) →
      (∫ u : ℝ, ‖g u‖ * (1 + |u|) ^ m) ≤ C * B := by
  let T : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 3)⁻¹
  have hT : 0 ≤ T := integral_nonneg (fun _ => by positivity)
  refine ⟨T + 1, by linarith, ?_⟩
  intro g m B hg hB hb
  have hbound (u : ℝ) : ‖g u‖ * (1 + |u|) ^ m ≤ B * ((1 + |u|) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using hb u
  have hh := integral_mono (integrable_weighted_of_polynomial_decay hg hb)
    (Fourier.integrable_inv_one_add_abs_pow_three.const_mul B) hbound
  rw [integral_const_mul] at hh
  calc
    _ ≤ B * T := hh
    _ ≤ (T + 1) * B := by nlinarith


end Fourier


end AnalyticRankExpDecay

end
