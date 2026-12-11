module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Mollifier.QuadraticFourier

/-!
# Existence of the Li majorant

Li's majorant lemma (Li, Lemma 2.7, with `c₀ = 1/16`, `c₁ = 4`) asks for an
even, nonnegative real Schwartz function `F` with `F ≥ 1` on `[-4, 4]` whose Fourier transform
vanishes outside `[-1/16, 1/16]` (`LiMajorant F`). It is proved by an explicit construction. Let
`b` be a smooth bump on `ℝ`, centred at `0` and supported in `(-1/1024, 1/1024)`, and `φ = ℱ b`
(real and even, since `b` is). Then `F = (4 / (∫ b)²) · φ²` is an even, nonnegative real Schwartz
function; the cosine bound gives `φ(x) ≥ (∫ b)/2` for `|x| ≤ 4`, so `F ≥ 1` there; and `ℱ F` is a
multiple of `(b ⋆ b)(-·)` by the convolution theorem and Fourier inversion, so it vanishes outside
`[-1/512, 1/512]`.

## Main results

* `exists_liMajorant`: Li's Lemma 2.7, a function `F` with `LiMajorant F` exists.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.7.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open MeasureTheory

open scoped FourierTransform SchwartzMap

/-- The Fourier transform of an even function is even. -/
private theorem fourier_even_of_even {f : ℝ → ℂ} (hf : Function.Even f) :
    Function.Even (𝓕 f) := by
  intro x
  have he : f ∘ (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) = f := by
    funext t
    exact hf t
  have h := (Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) f x).symm
  rw [he] at h
  simpa only [LinearIsometryEquiv.coe_neg] using h

/-- For real `f`, `conj (ℱ f x) = ℱ f (-x)`. -/
private theorem fourier_conj_of_real (f : ℝ → ℝ) (x : ℝ) :
    starRingEnd ℂ (𝓕 (fun t => (f t : ℂ)) x) = 𝓕 (fun t => (f t : ℂ)) (-x) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- The Fourier transform of a real even function is real. -/
private theorem fourier_real_of_even (f : ℝ → ℝ) (hf : Function.Even f) (x : ℝ) :
    (𝓕 (fun t => (f t : ℂ)) x).im = 0 := by
  have he : Function.Even (fun t => (f t : ℂ)) := fun t => congrArg Complex.ofReal (hf t)
  have h := fourier_conj_of_real f x
  rw [fourier_even_of_even he x] at h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith

/-- The spectral bump, supported in `(-1/1024, 1/1024)`. -/
private noncomputable def spectralBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2048, 1 / 1024, by norm_num, by norm_num⟩

/-- The spectral bump as a complex Schwartz function. -/
private noncomputable def spectralSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (spectralBump.hasCompactSupport.toSchwartzMap spectralBump.contDiff)

private theorem spectralSchwartz_apply (x : ℝ) :
    spectralSchwartz x = (spectralBump x : ℂ) := rfl

private theorem spectralSchwartz_even : Function.Even (spectralSchwartz : ℝ → ℂ) := by
  intro x
  simp only [spectralSchwartz_apply, spectralBump.neg]

private theorem spectralSchwartz_zero {x : ℝ} (hx : 1 / 1024 ≤ |x|) :
    spectralSchwartz x = 0 := by
  rw [spectralSchwartz_apply]
  exact_mod_cast spectralBump.zero_of_le_dist (by simpa [spectralBump, Real.dist_eq] using hx)

/-- The mass `∫ b` of the spectral bump. -/
private noncomputable def spectralMass : ℝ := ∫ x : ℝ, spectralBump x

private theorem spectralMass_pos : 0 < spectralMass := spectralBump.integral_pos

/-- `φ = Re ℱ b`, a real Schwartz function. -/
private noncomputable def physicalSchwartz : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕 spectralSchwartz)

private theorem physicalSchwartz_apply (x : ℝ) :
    physicalSchwartz x = (𝓕 spectralSchwartz x).re := rfl

private theorem spectralFourier_eq_real (x : ℝ) :
    𝓕 spectralSchwartz x = (physicalSchwartz x : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact fourier_real_of_even spectralBump spectralBump.neg x

private theorem physicalSchwartz_even : Function.Even (physicalSchwartz : ℝ → ℝ) := by
  intro x
  exact congrArg Complex.re (fourier_even_of_even spectralSchwartz_even x)

private theorem physicalSchwartz_cosine (x : ℝ) :
    physicalSchwartz x = ∫ t : ℝ, Real.cos (-2 * Real.pi * t * x) * spectralBump t := by
  have hi := (Real.fourierIntegral_convergent_iff (μ := volume)
    (f := (spectralSchwartz : ℝ → ℂ)) x).mpr spectralSchwartz.integrable
  have he : (fun t : ℝ => Real.fourierChar (-inner ℝ t x) • spectralSchwartz t) =
      (fun t : ℝ => Complex.exp ((-2 * Real.pi * t * x : ℝ) * Complex.I) *
        (spectralBump t : ℂ)) := by
    funext t
    simp [Circle.smul_def, Real.fourierChar_apply, mul_assoc, spectralSchwartz_apply, mul_comm]
  rw [he] at hi
  rw [physicalSchwartz_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  change (∫ t : ℝ, Complex.exp ((-2 * Real.pi * t * x : ℝ) * Complex.I) *
    (spectralBump t : ℂ)).re = _
  have hir := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at hir
  rw [← hir]
  congr 1
  funext t
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- The cosine lower bound `φ(x) ≥ (∫ b)/2` for `|x| ≤ 4`. -/
private theorem physicalSchwartz_lower {x : ℝ} (hx : |x| ≤ 4) :
    spectralMass / 2 ≤ physicalSchwartz x := by
  rw [physicalSchwartz_cosine]
  have hb : Integrable (spectralBump : ℝ → ℝ) :=
    spectralBump.continuous.integrable_of_hasCompactSupport spectralBump.hasCompactSupport
  have hc : Integrable (fun t : ℝ => Real.cos (-2 * Real.pi * t * x) * spectralBump t) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Real.continuous_cos.comp (by fun_prop)).mul spectralBump.continuous
    · exact spectralBump.hasCompactSupport.mul_left
  have hpt (t : ℝ) : (1 / 2 : ℝ) * spectralBump t ≤
      Real.cos (-2 * Real.pi * t * x) * spectralBump t := by
    by_cases ht : 1 / 1024 ≤ |t|
    · have hz : spectralBump t = 0 := by
        have hz := spectralSchwartz_zero ht
        simpa only [spectralSchwartz_apply, Complex.ofReal_eq_zero] using hz
      simp [hz]
    · have ht' : |t| ≤ 1 / 1024 := (lt_of_not_ge ht).le
      have harg : |-2 * Real.pi * t * x| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        norm_num only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp := Real.pi_lt_four.le
        have h1 := mul_le_mul hp ht' (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 4)
        have h2 := mul_le_mul h1 hx (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 4 * (1 / 1024))
        nlinarith
      have hs : (-2 * Real.pi * t * x) ^ 2 ≤ 1 := by
        have ha := mul_self_le_mul_self (abs_nonneg (-2 * Real.pi * t * x)) harg
        nlinarith [sq_abs (-2 * Real.pi * t * x)]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (-2 * Real.pi * t * x) := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := -2 * Real.pi * t * x)]
      exact mul_le_mul_of_nonneg_right hcos spectralBump.nonneg
  have hm := integral_mono (hb.const_mul (1 / 2)) hc hpt
  rw [integral_const_mul] at hm
  simpa only [spectralMass, one_div, div_eq_mul_inv, mul_comm, one_mul] using hm

/-- The majorant `F = (4 / (∫ b)²) · φ²`. -/
private noncomputable def majorantWitness : 𝓢(ℝ, ℝ) :=
  (4 / spectralMass ^ 2) •
    SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) physicalSchwartz physicalSchwartz

private theorem majorantWitness_apply (x : ℝ) :
    majorantWitness x = 4 / spectralMass ^ 2 * (physicalSchwartz x) ^ 2 := by
  simp [majorantWitness, SchwartzMap.pairing_apply_apply, pow_two]

private theorem majorantWitness_even : Function.Even (majorantWitness : ℝ → ℝ) := by
  intro x
  simp only [majorantWitness_apply, physicalSchwartz_even x]

private theorem majorantWitness_nonneg (x : ℝ) : 0 ≤ majorantWitness x := by
  rw [majorantWitness_apply]
  positivity

private theorem majorantWitness_one_le {x : ℝ} (hx : |x| ≤ 4) : 1 ≤ majorantWitness x := by
  rw [majorantWitness_apply, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos spectralMass_pos)).mpr
  have h := physicalSchwartz_lower hx
  have hp := spectralMass_pos
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ spectralMass / 2) h
  nlinarith

private theorem spectralConvolution_zero {x : ℝ} (hx : 1 / 16 < |x|) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      spectralSchwartz spectralSchwartz x = 0 := by
  rw [SchwartzMap.convolution_apply, convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  change spectralSchwartz t * spectralSchwartz (x - t) = 0
  by_cases ht : 1 / 1024 ≤ |t|
  · rw [spectralSchwartz_zero ht, zero_mul]
  · have hx' : 1 / 1024 ≤ |x - t| := by
      have ha : |x| ≤ |t| + |x - t| := by
        simpa using abs_add_le t (x - t)
      linarith
    rw [spectralSchwartz_zero hx', mul_zero]

private theorem schwartz_fourier_fourier (f : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) => g (-x))
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at h
  exact h

private theorem majorantWitness_fourier (x : ℝ) :
    arithmeticFourier (fun t => (majorantWitness t : ℂ)) x =
      (4 / spectralMass ^ 2 : ℂ) *
        SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
          spectralSchwartz spectralSchwartz (-x) := by
  let W : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM majorantWitness
  let C := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) spectralSchwartz spectralSchwartz
  have hw : W = (4 / spectralMass ^ 2 : ℂ) • 𝓕 C := by
    ext t
    change (majorantWitness t : ℂ) = _
    rw [majorantWitness_apply]
    simp only [C, SchwartzMap.fourier_convolution, smul_apply, smul_eq_mul,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply',
      spectralFourier_eq_real, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, pow_two]
  rw [arithmeticFourier_eq_fourier]
  change 𝓕 W x = _
  rw [hw, FourierTransform.fourier_smul]
  simp only [smul_apply, smul_eq_mul, schwartz_fourier_fourier, C]

private theorem majorantWitness_support {x : ℝ} (hx : 1 / 16 < |x|) :
    arithmeticFourier (fun t => (majorantWitness t : ℂ)) x = 0 := by
  rw [majorantWitness_fourier, spectralConvolution_zero (by simpa only [abs_neg] using hx),
    mul_zero]

/-- **Li, Lemma 2.7** (with `c₀ = 1/16`, `c₁ = 4`): a Li majorant exists. -/
theorem exists_liMajorant : ∃ F : ℝ → ℝ, LiMajorant F :=
  ⟨majorantWitness, majorantWitness_even, majorantWitness_nonneg, ⟨majorantWitness, rfl⟩,
    fun _ h => majorantWitness_one_le h, fun _ h => majorantWitness_support h⟩

end AnalyticRankExpDecay
