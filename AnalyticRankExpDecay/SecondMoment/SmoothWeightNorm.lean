module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.SpecialCoefficientNorm
import Aesop.Main
import Mathlib.Tactic.Lemma

/-!
# The length-independent norm with a smooth weight

Let `W : ℝ → ℂ` be smooth, supported in `[3/4, 2]`, and let `‖W‖₄ = smoothFourNorm W` bound its
first four derivatives. This file bounds the second moment of the polynomials
`∑_{n ≤ 2N} λ_g(n) χ_m(n) n^{-1/2-it} W(n/N)` over the fundamental `m` with `M ≤ |m| < 2M` by
`C ‖W‖₄ √M (1 + |t|)²` in `ℓ²`, uniformly in `N ≥ 1`.

The proof writes `W(n/N) = W(n/N) V(n/N)` with the companion cutoff `V(x) = G(2x) + G(x) + G(x/2)`,
equal to one on `[3/4, 2]`, and expands `W(e^u)` by Fourier inversion: integration by parts four
times bounds the Fourier transform of the profile `u ↦ W(e^u)` by `‖W‖₄ (1 + |v|)^{-4}`. This
turns the weighted polynomial into an integral over `v` of the three cutoff polynomials at the
lengths `N/2, N, 2N` and the shifted height `t - v`. Minkowski's integral inequality in `ℓ²` and
the special-coefficient norm `liStrong_specialCoefficientNorm` (with `log (2 + |t|) ≤ 1 + |t|`)
then bound each of them, and the factor `(1 + |t - v|)²` is absorbed by `(1 + |v|)^{-4}`.

## Main results

* `liSmoothWeight_norm_le`: the `ℓ²` bound `C ‖W‖₄ √M (1 + |t|)²` for the smoothly weighted
  special-coefficient polynomials.
-/

@[expose] public section

open Filter Finset Set

open scoped Topology

namespace AnalyticRankExpDecay

/-! ### The Fourier transform of the smooth logarithmic profile -/

/-- `W ∘ exp`: the smooth compactly supported profile whose Fourier transform drives the
reduction. -/
private noncomputable def logProfile (W : ℝ → ℂ) (u : ℝ) : ℂ :=
  W (Real.exp u)

/-- The profile is smooth. -/
private lemma logProfile_contDiff {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    ContDiff ℝ (⊤ : ℕ∞) (logProfile W) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => W (Real.exp u))
  exact hW.comp Real.contDiff_exp

/-- The profile is supported in `[log(3/4), log 2]`. -/
private lemma logProfile_support_subset {W : ℝ → ℂ}
    (hW : Function.support W ⊆ Set.Icc (3 / 4) 2) :
    Function.support (logProfile W) ⊆ Set.Icc (Real.log (3 / 4)) (Real.log 2) := by
  intro u hu
  have hmem : Real.exp u ∈ Set.Icc (3 / 4) 2 := hW hu
  constructor
  · have h1 : Real.log (3 / 4) ≤ Real.log (Real.exp u) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 4) hmem.1
    rwa [Real.log_exp] at h1
  · have h2 : Real.log (Real.exp u) ≤ Real.log 2 :=
      Real.log_le_log (Real.exp_pos u) hmem.2
    rwa [Real.log_exp] at h2

/-- Every derivative of `W` vanishes off the closure of the support of `W`. -/
private lemma iteratedDeriv_support_subset_closure {W : ℝ → ℂ} (j : ℕ) :
    Function.support (iteratedDeriv j W) ⊆ closure (Function.support W) := by
  intro x hx
  by_contra hxcl
  have hW0 : W =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (closure (Function.support W))ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds hxcl] with y hy
    by_contra hWy
    exact hy (subset_closure hWy)
  have : iteratedDeriv j W x = 0 := by
    rw [hW0.iteratedDeriv_eq j]
    simp
  exact hx this

/-- Every derivative of `W` is bounded. -/
private lemma iteratedDeriv_bounded {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) (j : ℕ) : ∃ B : ℝ, ∀ x : ℝ, ‖iteratedDeriv j W x‖ ≤ B := by
  have hcont : Continuous (iteratedDeriv j W) :=
    ContDiff.continuous_iteratedDeriv' j (hW.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
  have hsupp' : Function.support (iteratedDeriv j W) ⊆ closure (Function.support W) :=
    iteratedDeriv_support_subset_closure j
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|B|, ?_⟩
  intro x
  by_cases hx : x ∈ closure (Function.support W)
  · exact (hB x hx).trans (le_abs_self B)
  · have hz : iteratedDeriv j W x = 0 := by
      by_contra hnz
      exact hx (hsupp' hnz)
    simp [hz]

/-- The set defining `smoothFourNorm W` is bounded above. -/
private lemma smoothFourNorm_bddAbove {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) :
    BddAbove {a : ℝ | ∃ j ≤ 4, ∃ x, a = ‖iteratedDeriv j W x‖} := by
  choose B hB using (fun j : ℕ => iteratedDeriv_bounded hW hcomp j)
  let C : ℝ := (∑ j ∈ range 5, |B j|) + 1
  refine ⟨C, ?_⟩
  intro a ha
  rcases ha with ⟨j, hj, x, rfl⟩
  have hj5 : j ∈ range 5 := by
    simp
    omega
  calc
    ‖iteratedDeriv j W x‖ ≤ B j := hB j x
    _ ≤ |B j| := le_abs_self (B j)
    _ ≤ ∑ j ∈ range 5, |B j| := single_le_sum (fun k hk => abs_nonneg (B k)) hj5
    _ ≤ (∑ j ∈ range 5, |B j|) + 1 := by linarith

/-- `smoothFourNorm W` dominates the first four derivatives of `W`. -/
private lemma smoothFourNorm_le_iteratedDeriv {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
    ‖iteratedDeriv j W x‖ ≤ smoothFourNorm W := by
  unfold smoothFourNorm
  exact le_csSup (smoothFourNorm_bddAbove hW hcomp) (by
    refine ⟨j, hj, x, rfl⟩)

/-! ### The Fourier transform of the profile decays like `(1+|v|)^{-4}` -/

/-- Differentiation multiplies the Fourier transform by `iv`. -/
private lemma fourierTransform_deriv {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hd : Differentiable ℝ f) (hf' : MeasureTheory.Integrable (deriv f)) (v : ℝ) :
    fourierTransform (deriv f) v = (Complex.I * v) * fourierTransform f v := by
  rw [Fourier.fourierTransform_eq_fourier_div, Fourier.fourierTransform_eq_fourier_div,
    Real.fourier_deriv hf hd hf']
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp

/-- Every derivative of the profile is supported in `[log(3/4), log 2]`. -/
private lemma logProfile_iteratedDeriv_support {W : ℝ → ℂ}
    (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) (k : ℕ) :
    Function.support (iteratedDeriv k (logProfile W)) ⊆
      Set.Icc (Real.log (3 / 4)) (Real.log 2) := by
  refine (iteratedDeriv_support_subset_closure k).trans ?_
  exact closure_minimal (logProfile_support_subset hsupp) isClosed_Icc

/-- Every derivative of the profile is continuous. -/
private lemma logProfile_iteratedDeriv_continuous {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (k : ℕ) : Continuous (iteratedDeriv k (logProfile W)) :=
  ContDiff.continuous_iteratedDeriv' k
    ((logProfile_contDiff hW).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))

/-- Every derivative of the profile is integrable. -/
private lemma logProfile_iteratedDeriv_integrable {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) (k : ℕ) :
    MeasureTheory.Integrable (iteratedDeriv k (logProfile W)) := by
  refine (logProfile_iteratedDeriv_continuous hW k).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := Real.log (3 / 4)) (b := Real.log 2)) ?_
  intro x hx
  by_contra h
  exact hx (logProfile_iteratedDeriv_support hsupp k h)

/-- The pointwise bound `|h^{(k)}(u)| ≤ k! 2^k ‖W‖_{C⁴}` for `k ≤ 4`. -/
private lemma logProfile_iteratedDeriv_le {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2)
    {k : ℕ} (hk : k ≤ 4) (u : ℝ) :
    ‖iteratedDeriv k (logProfile W) u‖ ≤ (k.factorial : ℝ) * smoothFourNorm W * 2 ^ k := by
  by_cases hu : u ∈ Function.support (iteratedDeriv k (logProfile W))
  · have hu2 : u ≤ Real.log 2 := (logProfile_iteratedDeriv_support hsupp k hu).2
    have hexp : Real.exp u ≤ 2 := by
      calc Real.exp u ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hu2
        _ = 2 := Real.exp_log (by norm_num)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hcomp' : logProfile W = W ∘ Real.exp := rfl
    rw [hcomp']
    refine norm_iteratedFDeriv_comp_le (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hW Real.contDiff_exp
      (by exact_mod_cast le_top) u ?_ ?_
    · intro i hi
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact smoothFourNorm_le_iteratedDeriv hW hcomp i (hi.trans hk) _
    · intro i hi1 _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
      calc Real.exp u ≤ 2 := hexp
        _ = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi1
  · rw [Function.notMem_support.1 hu, norm_zero]
    have h0 : 0 ≤ smoothFourNorm W :=
      (norm_nonneg _).trans (smoothFourNorm_le_iteratedDeriv hW hcomp 0 (by norm_num) 0)
    positivity

/-- The `L¹` norm of `h^{(k)}` is at most `k! 2^k ‖W‖_{C⁴} (log 2 - log(3/4))`. -/
private lemma logProfile_iteratedDeriv_l1 {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2)
    {k : ℕ} (hk : k ≤ 4) :
    ∫ u, ‖iteratedDeriv k (logProfile W) u‖ ≤
      (k.factorial : ℝ) * smoothFourNorm W * 2 ^ k * (Real.log 2 - Real.log (3 / 4)) := by
  set B : ℝ := (k.factorial : ℝ) * smoothFourNorm W * 2 ^ k
  have hmaj : ∀ u, ‖iteratedDeriv k (logProfile W) u‖ ≤
      (Set.Icc (Real.log (3 / 4)) (Real.log 2)).indicator (fun _ => B) u := by
    intro u
    by_cases hu : u ∈ Set.Icc (Real.log (3 / 4)) (Real.log 2)
    · rw [Set.indicator_of_mem hu]
      exact logProfile_iteratedDeriv_le hW hcomp hsupp hk u
    · rw [Set.indicator_of_notMem hu]
      have : iteratedDeriv k (logProfile W) u = 0 := by
        by_contra h
        exact hu (logProfile_iteratedDeriv_support hsupp k h)
      simp [this]
  have hle : Real.log (3 / 4) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num) (by norm_num)
  calc ∫ u, ‖iteratedDeriv k (logProfile W) u‖
      ≤ ∫ u, (Set.Icc (Real.log (3 / 4)) (Real.log 2)).indicator (fun _ => B) u := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
          (Filter.Eventually.of_forall hmaj)
        exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
          (MeasureTheory.integrableOn_const (by simp))
    _ = B * (Real.log 2 - Real.log (3 / 4)) := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp [hle, mul_comm]

/-- The Fourier transform of `h^{(k)}` is `(iv)^k ĥ(v)`. -/
private lemma logProfile_fourier_iteratedDeriv {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) (k : ℕ) (v : ℝ) :
    fourierTransform (iteratedDeriv k (logProfile W)) v =
      (Complex.I * v) ^ k * fourierTransform (logProfile W) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, fourierTransform_deriv
      (logProfile_iteratedDeriv_integrable hW hsupp k)
      (ContDiff.differentiable_iteratedDeriv' k ((logProfile_contDiff hW).of_le
        (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))))
      (by rw [← iteratedDeriv_succ]; exact logProfile_iteratedDeriv_integrable hW hsupp (k + 1)),
      ih]
    ring

/-- The Fourier transform of a compactly supported smooth profile is bounded by a universal
constant times `‖W‖_{C⁴} (1+|v|)^{-4}`. -/
private lemma logProfile_fourier_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ W : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) W → HasCompactSupport W →
      Function.support W ⊆ Set.Icc (3 / 4) 2 → ∀ v : ℝ,
      ‖fourierTransform (logProfile W) v‖ * (1 + |v|) ^ 4 ≤ K * smoothFourNorm W := by
  set L : ℝ := Real.log 2 - Real.log (3 / 4)
  have hL : 0 ≤ L := sub_nonneg.2 (Real.log_le_log (by norm_num) (by norm_num))
  refine ⟨16 * (1 + 384) * L, by positivity, ?_⟩
  intro W hW hcomp hsupp v
  have h0 : 0 ≤ smoothFourNorm W :=
    (norm_nonneg _).trans (smoothFourNorm_le_iteratedDeriv hW hcomp 0 (by norm_num) 0)
  have hb0 : ‖fourierTransform (logProfile W) v‖ ≤ smoothFourNorm W * L := by
    have := logProfile_iteratedDeriv_l1 hW hcomp hsupp (k := 0) (by norm_num)
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero,
      mul_one] at this
    exact (Fourier.norm_fourierTransform_le _ v).trans this
  have hb4 : ‖fourierTransform (logProfile W) v‖ * |v| ^ 4 ≤ 384 * smoothFourNorm W * L := by
    have h1 := logProfile_iteratedDeriv_l1 hW hcomp hsupp (k := 4) (by norm_num)
    have h2 := Fourier.norm_fourierTransform_le (iteratedDeriv 4 (logProfile W)) v
    rw [logProfile_fourier_iteratedDeriv hW hsupp 4 v, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have : (Nat.factorial 4 : ℝ) * smoothFourNorm W * 2 ^ 4 * L = 384 * smoothFourNorm W * L := by
      rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]
      ring
    nlinarith
  have hpow : (1 + |v|) ^ 4 ≤ 16 * (1 + |v| ^ 4) := by
    have ha := abs_nonneg v
    rcases le_total |v| 1 with h | h
    · have : (1 + |v|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      nlinarith [pow_nonneg ha 4]
    · have : (1 + |v|) ^ 4 ≤ (2 * |v|) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      nlinarith [pow_nonneg ha 4]
  have hn := norm_nonneg (fourierTransform (logProfile W) v)
  calc ‖fourierTransform (logProfile W) v‖ * (1 + |v|) ^ 4
      ≤ ‖fourierTransform (logProfile W) v‖ * (16 * (1 + |v| ^ 4)) :=
        mul_le_mul_of_nonneg_left hpow hn
    _ = 16 * (‖fourierTransform (logProfile W) v‖ +
          ‖fourierTransform (logProfile W) v‖ * |v| ^ 4) := by ring
    _ ≤ 16 * (smoothFourNorm W * L + 384 * smoothFourNorm W * L) := by gcongr
    _ = 16 * (1 + 384) * L * smoothFourNorm W := by ring

/-- The profile is integrable. -/
private lemma logProfile_integrable {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) :
    MeasureTheory.Integrable (logProfile W) := by
  simpa using logProfile_iteratedDeriv_integrable hW hsupp 0

/-- `v ↦ (1+|v|)^{-2}` is integrable on the line. -/
private lemma integrable_inv_one_add_abs_sq :
    MeasureTheory.Integrable (fun v : ℝ => ((1 + |v|) ^ 2)⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := MeasureTheory.volume) (r := 2)
    (by simp)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity)]
  norm_cast

/-- The Fourier transform of the profile is integrable. -/
private lemma logProfile_fourier_integrable {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W) (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) :
    MeasureTheory.Integrable (fourierTransform (logProfile W)) := by
  obtain ⟨K, hK, hb⟩ := logProfile_fourier_bound
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_abs_sq.const_mul
      (K * smoothFourNorm W))
    (continuous_fourierTransform _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have hpos : 0 < (1 + |v|) ^ 4 := by positivity
  have h1 : (1 : ℝ) ≤ (1 + |v|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg v])
  have := hb W hW hcomp hsupp v
  have h2 : ‖fourierTransform (logProfile W) v‖ ≤ K * smoothFourNorm W / (1 + |v|) ^ 4 := by
    rw [le_div_iff₀ hpos]; exact this
  refine h2.trans ?_
  rw [div_eq_mul_inv]
  have hK0 : 0 ≤ K * smoothFourNorm W := le_trans (by positivity) this
  apply mul_le_mul_of_nonneg_left _ hK0
  apply inv_anti₀ (by positivity)
  nlinarith

/-! ### The main reduction: Minkowski, the strong norm and the weight integral -/

/-- The twisted coefficient `λ_g(n) χ_m(n) n^{-1/2-iτ}`. -/
private noncomputable def twistedCoeff (g : HolomorphicNewform) (m : ℤ) (n : ℕ) (τ : ℝ) : ℂ :=
  ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
    (n : ℂ) ^ (-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I)

/-- The cutoff polynomial `P(m; N', τ) = ∑_{n ≤ 2N'} a_m(n, τ) G(n/N')`. -/
private noncomputable def cutoffPolynomial (g : HolomorphicNewform) (m : ℤ) (N' τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * N'⌋₊, twistedCoeff g m n τ * ((liCutoff ((n : ℝ) / N') : ℝ) : ℂ)

/-- `‖a_m(n, τ)‖ ≤ |λ_g(n)|` for `n ≥ 1`. -/
private lemma norm_twistedCoeff_le (g : HolomorphicNewform) (m : ℤ) {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    ‖twistedCoeff g m n τ‖ ≤ |normalizedHeckeCoeff g n| := by
  unfold twistedCoeff
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 : (n : ℝ) ^ ((-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I).re) ≤ 1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    norm_num
  have h2 := norm_quadraticCharacter_le_one m n
  have h3 : 0 ≤ (n : ℝ) ^ ((-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I).re) := by positivity
  calc |normalizedHeckeCoeff g n| * ‖quadraticCharacter m (n : ℤ)‖ *
        (n : ℝ) ^ ((-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I).re)
      ≤ |normalizedHeckeCoeff g n| * 1 * 1 := by gcongr
    _ = |normalizedHeckeCoeff g n| := by ring

/-- The short piece: for `N' < 1` the polynomial has at most the term `n = 1`. -/
private lemma norm_cutoffPolynomial_le_of_lt_one (g : HolomorphicNewform) (m : ℤ) {N' : ℝ}
    (hN' : N' < 1)
    (τ : ℝ) : ‖cutoffPolynomial g m N' τ‖ ≤ |normalizedHeckeCoeff g 1| := by
  unfold cutoffPolynomial
  have hK : ⌊2 * N'⌋₊ ≤ 1 := by
    have : ⌊2 * N'⌋₊ < 2 := by
      rw [Nat.floor_lt' (by norm_num)]
      push_cast
      linarith
    omega
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊2 * N'⌋₊,
      ‖twistedCoeff g m n τ * ((liCutoff ((n : ℝ) / N') : ℝ) : ℂ)‖ ≤ |normalizedHeckeCoeff g
          n| := by
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (liCutoff_nonneg _)]
    have := norm_twistedCoeff_le g m (Finset.mem_Icc.1 hn).1 τ
    have h1 := liCutoff_le_one ((n : ℝ) / N')
    have h0 := liCutoff_nonneg ((n : ℝ) / N')
    nlinarith [norm_nonneg (twistedCoeff g m n τ)]
  refine (Finset.sum_le_sum hterm).trans ?_
  calc ∑ n ∈ Finset.Icc 1 ⌊2 * N'⌋₊, |normalizedHeckeCoeff g n|
      ≤ ∑ n ∈ Finset.Icc 1 1, |normalizedHeckeCoeff g n| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc le_rfl hK
        · intro i _ _; exact abs_nonneg _
    _ = |normalizedHeckeCoeff g 1| := by simp

/-- The number of `m` with `M ≤ |m| < 2M` is at most `7M`. -/
private lemma card_filter_liDyadicRange_le {M : ℝ} (hM : 1 ≤ M) (p : ℤ → Prop) [DecidablePred p] :
    (((liDyadicRange M).filter p).card : ℝ) ≤ 7 * M := by
  have h1 : ((liDyadicRange M).filter p).card ≤ (Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).card := by
    refine (Finset.card_filter_le _ _).trans ?_
    unfold liDyadicRange
    exact Finset.card_filter_le _ _
  rw [Int.card_Icc] at h1
  have hc0 : 0 ≤ ⌈2 * M⌉ := Int.ceil_nonneg (by linarith)
  have hc : (⌈2 * M⌉ : ℝ) < 2 * M + 1 := Int.ceil_lt_add_one _
  have h2 : (((liDyadicRange M).filter p).card : ℤ) ≤ ⌈2 * M⌉ + 1 - -⌈2 * M⌉ := by
    have := Int.toNat_of_nonneg (show 0 ≤ ⌈2 * M⌉ + 1 - -⌈2 * M⌉ by omega)
    omega
  have h3 : (((liDyadicRange M).filter p).card : ℝ) ≤ (⌈2 * M⌉ : ℝ) + 1 + ⌈2 * M⌉ := by
    have : ((((liDyadicRange M).filter p).card : ℤ) : ℝ) ≤ ((⌈2 * M⌉ + 1 - -⌈2 * M⌉ : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at this
    linarith
  linarith

open Classical in
/-- The uniform `ℓ²` bound for the cutoff polynomials at every length `N' > 0`. -/
private lemma cutoffPolynomial_moment_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M N' τ : ℝ, 1 ≤ M → 0 < N' →
      ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), ‖cutoffPolynomial g m N' τ‖ ^ 2 ≤
        B * M * (1 + |τ|) ^ 4 := by
  obtain ⟨C₀, hC₀, h79⟩ := liStrong_specialCoefficientNorm hRP g
  refine ⟨C₀ + 7 * |normalizedHeckeCoeff g 1| ^ 2, by positivity, ?_⟩
  intro M N' τ hM hN'
  have ht : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have ht4 : 1 ≤ (1 + |τ|) ^ 4 := one_le_pow₀ ht
  have hM0 : 0 ≤ M := by linarith
  rcases le_or_gt 1 N' with h1 | h1
  · have h := h79 M N' τ hM h1
    have hlog : Real.log (2 + |τ|) ≤ 1 + |τ| := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 + |τ| by positivity)
      linarith
    have hlog0 : 0 ≤ Real.log (2 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
    have h3 : M * (1 + |τ|) ^ 3 * Real.log (2 + |τ|) ≤ M * (1 + |τ|) ^ 4 := by
      have : (1 + |τ|) ^ 3 * Real.log (2 + |τ|) ≤ (1 + |τ|) ^ 3 * (1 + |τ|) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      calc M * (1 + |τ|) ^ 3 * Real.log (2 + |τ|) = M * ((1 + |τ|) ^ 3 * Real.log (2 + |τ|)) := by
            ring
        _ ≤ M * ((1 + |τ|) ^ 3 * (1 + |τ|)) := mul_le_mul_of_nonneg_left this hM0
        _ = M * (1 + |τ|) ^ 4 := by ring
    calc ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), ‖cutoffPolynomial g m N' τ‖ ^ 2
        ≤ C₀ * (M * (1 + |τ|) ^ 3 * Real.log (2 + |τ|)) := h
      _ ≤ C₀ * (M * (1 + |τ|) ^ 4) := mul_le_mul_of_nonneg_left h3 hC₀
      _ ≤ (C₀ + 7 * |normalizedHeckeCoeff g 1| ^ 2) * M * (1 + |τ|) ^ 4 := by
        have : 0 ≤ 7 * |normalizedHeckeCoeff g 1| ^ 2 * M * (1 + |τ|) ^ 4 := by positivity
        nlinarith
  · set a := |normalizedHeckeCoeff g 1|
    have hterm : ∀ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
        ‖cutoffPolynomial g m N' τ‖ ^ 2 ≤ a ^ 2 := by
      intro m _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_cutoffPolynomial_le_of_lt_one g m h1 τ) 2
    have hcard := card_filter_liDyadicRange_le hM (fun m => IsFundamental m)
    calc ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), ‖cutoffPolynomial g m N' τ‖ ^ 2
        ≤ ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), a ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (((liDyadicRange M).filter (fun m => IsFundamental m)).card : ℝ) * a ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * M) * a ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (C₀ + 7 * a ^ 2) * M * (1 + |τ|) ^ 4 := by
          have h0 : 0 ≤ 7 * a ^ 2 * M := by positivity
          have : 7 * M * a ^ 2 ≤ 7 * a ^ 2 * M * (1 + |τ|) ^ 4 := by nlinarith
          nlinarith [mul_nonneg (mul_nonneg hC₀ hM0) (by positivity : (0:ℝ) ≤ (1 + |τ|) ^ 4)]

/-- Range reduction: the cutoff kills every `n > 2N'`. -/
private lemma sum_Icc_mul_liCutoff_eq (f : ℕ → ℂ) {N' : ℝ} (hN' : 0 < N') {K : ℕ}
    (hK : ⌊2 * N'⌋₊ ≤ K) :
    ∑ n ∈ Finset.Icc 1 K, f n * ((liCutoff ((n : ℝ) / N') : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * N'⌋₊, f n * ((liCutoff ((n : ℝ) / N') : ℝ) : ℂ) := by
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hK)
  intro n hn hn'
  have hlt : ⌊2 * N'⌋₊ < n := by
    simp only [Finset.mem_Icc, not_and, not_le] at hn'
    exact hn' (Finset.mem_Icc.1 hn).1
  have h2 : 2 * N' < n := by
    have := Nat.lt_floor_add_one (2 * N')
    have : ((⌊2 * N'⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    linarith
  rw [liCutoff_eq_zero_of_ge (by rw [le_div_iff₀ hN']; linarith)]
  simp

/-- Minkowski's integral inequality for a finite family in `ℓ²`. -/
private lemma sqrt_sum_norm_integral_sq_le (s : Finset ℤ) (F : ℤ → ℝ → ℂ)
    (hF : ∀ m ∈ s, MeasureTheory.Integrable (F m)) :
    Real.sqrt (∑ m ∈ s, ‖∫ v, F m v‖ ^ 2) ≤ ∫ v, Real.sqrt (∑ m ∈ s, ‖F m v‖ ^ 2) := by
  let G : ℝ → EuclideanSpace ℂ s := fun v => WithLp.toLp 2 (fun i : s => F i v)
  have hG : ∀ i : s, MeasureTheory.Integrable (fun v => (G v).ofLp i) := by
    intro i
    exact hF i i.2
  have hint : ∀ i : s, (∫ v, G v).ofLp i = ∫ v, F i v := by
    intro i
    rw [MeasureTheory.eval_integral_piLp hG i]
  have h1 : ‖∫ v, G v‖ = Real.sqrt (∑ m ∈ s, ‖∫ v, F m v‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp_rw [hint]
    exact Finset.sum_coe_sort s (fun m => ‖∫ v, F m v‖ ^ 2)
  have h2 : ∀ v, ‖G v‖ = Real.sqrt (∑ m ∈ s, ‖F m v‖ ^ 2) := by
    intro v
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_coe_sort s (fun m => ‖F m v‖ ^ 2)
  rw [← h1]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [h2]

/-- The Fourier weight `Φ(v) = (2π)⁻¹ ĥ(v) N^{-iv}`. -/
private noncomputable def weightPhase (H : ℝ → ℂ) (N v : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * H v * Complex.exp (-(Complex.I * (v : ℂ) * (Real.log N : ℂ)))

private lemma norm_weightPhase (H : ℝ → ℂ) (N v : ℝ) :
    ‖weightPhase H N v‖ = (2 * Real.pi)⁻¹ * ‖H v‖ := by
  unfold weightPhase
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have : (-(Complex.I * (v : ℂ) * (Real.log N : ℂ))).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one, norm_inv, norm_mul]
  simp [abs_of_pos Real.pi_pos]

private lemma weightPhase_continuous {H : ℝ → ℂ} (hH : Continuous H) (N : ℝ) :
    Continuous (weightPhase H N) := by
  unfold weightPhase
  fun_prop

/-- `τ ↦ a_m(n, τ)` is continuous. -/
private lemma twistedCoeff_continuous (g : HolomorphicNewform) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    Continuous (fun v : ℝ => twistedCoeff g m n (t - v)) := by
  unfold twistedCoeff
  refine continuous_const.mul ?_
  refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
  exact_mod_cast (show n ≠ 0 by omega)

/-- Each term `Φ(v) a_m(n, t - v) c` is integrable. -/
private lemma integrable_weightPhase_mul {H : ℝ → ℂ} (hH : Continuous H)
    (hHi : MeasureTheory.Integrable H) (g : HolomorphicNewform) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (N t : ℝ) (c : ℂ) :
    MeasureTheory.Integrable (fun v => weightPhase H N v * twistedCoeff g m n (t - v) * c) := by
  refine MeasureTheory.Integrable.mono'
    (hHi.norm.const_mul ((2 * Real.pi)⁻¹ * |normalizedHeckeCoeff g n| * ‖c‖))
    (((weightPhase_continuous hH N).mul (twistedCoeff_continuous g m hn t)).mul
      continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, norm_weightPhase]
  have := norm_twistedCoeff_le g m hn (t - v)
  have h0 : 0 ≤ (2 * Real.pi)⁻¹ * ‖H v‖ := by positivity
  calc (2 * Real.pi)⁻¹ * ‖H v‖ * ‖twistedCoeff g m n (t - v)‖ * ‖c‖
      ≤ (2 * Real.pi)⁻¹ * ‖H v‖ * |normalizedHeckeCoeff g n| * ‖c‖ := by gcongr
    _ = (2 * Real.pi)⁻¹ * |normalizedHeckeCoeff g n| * ‖c‖ * ‖H v‖ := by ring

/-- The phase identity `e^{iv log(n/N)} n^{-1/2-it} = N^{-iv} n^{-1/2-i(t-v)}`. -/
private lemma twistedCoeff_mul_phase {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) (t v : ℝ) :
    Complex.exp (Complex.I * (v : ℂ) * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ)) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      Complex.exp (-(Complex.I * (v : ℂ) * (Real.log N : ℂ))) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - ((t - v : ℝ) : ℂ) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  rw [Real.log_div hnr.ne' hN.ne']
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hnr.le]
    simp
  rw [hlog]
  push_cast
  ring

/-- Fourier representation of a single weighted term. -/
private lemma twistedCoeff_mul_weight_eq_integral {W : ℝ → ℂ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hcomp : HasCompactSupport W)
    (hsupp : Function.support W ⊆ Set.Icc (3 / 4) 2) (g : HolomorphicNewform) (m : ℤ) {n : ℕ}
    (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) (t : ℝ) (c : ℂ) :
    twistedCoeff g m n t * W ((n : ℝ) / N) * c =
      ∫ v, weightPhase (fourierTransform (logProfile W)) N v * twistedCoeff g m n (t - v) * c := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := fourier_inversion (logProfile W) (logProfile_contDiff hW).continuous
    (logProfile_integrable hW hsupp) (logProfile_fourier_integrable hW hcomp hsupp)
    (Real.log ((n : ℝ) / N))
  have hWv : logProfile W (Real.log ((n : ℝ) / N)) = W ((n : ℝ) / N) := by
    unfold logProfile
    rw [Real.exp_log (div_pos hnr hN)]
  rw [hWv] at hinv
  rw [hinv, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_mul_const]
  congr 1
  funext v
  unfold weightPhase twistedCoeff
  have hph := twistedCoeff_mul_phase hn hN t v
  linear_combination ((2 * (Real.pi : ℂ))⁻¹ * fourierTransform (logProfile W) v *
    ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) * c) * hph

open Classical in
/-- **The length-independent norm with a smooth weight.** For `W` smooth with support in
`[3/4, 2]`, the `ℓ²` norm over the fundamental `M ≤ |m| < 2M` of
`∑_{n ≤ 2N} λ_g(n) χ_m(n) n^{-1/2-it} W(n/N)` is at most `C ‖W‖₄ √M (1 + |t|)²` for `M, N ≥ 1`. -/
theorem liSmoothWeight_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) W → HasCompactSupport W →
      Function.support W ⊆ Set.Icc (3 / 4 : ℝ) 2 → ∀ M N t : ℝ, 1 ≤ M → 1 ≤ N →
      Real.sqrt (∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
            ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
              (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * W ((n : ℝ) / N)‖ ^ 2) ≤
        C * (smoothFourNorm W * Real.sqrt M * (1 + |t|) ^ 2) := by
  obtain ⟨K, hK, hFb⟩ := logProfile_fourier_bound
  obtain ⟨B, hB, hmom⟩ := cutoffPolynomial_moment_le hRP g
  set I2 : ℝ := ∫ v : ℝ, ((1 + |v|) ^ 2)⁻¹ with hI2def
  have hI2 : 0 ≤ I2 := MeasureTheory.integral_nonneg (fun v => by positivity)
  refine ⟨(2 * Real.pi)⁻¹ * K * (3 * Real.sqrt B) * I2, by positivity, ?_⟩
  intro W hW hcomp hsupp M N t hM hN
  set H := fourierTransform (logProfile W) with hHdef
  have hHc : Continuous H := continuous_fourierTransform _
  have hHi : MeasureTheory.Integrable H := logProfile_fourier_integrable hW hcomp hsupp
  have hN0 : 0 < N := by linarith
  have hW0 : 0 ≤ smoothFourNorm W :=
    (norm_nonneg _).trans (smoothFourNorm_le_iteratedDeriv hW hcomp 0 (by norm_num) 0)
  set F := (liDyadicRange M).filter (fun m => IsFundamental m) with hFdef
  set K4 : ℕ := ⌊4 * N⌋₊ with hK4
  set R : ℤ → ℝ → ℂ := fun m τ => cutoffPolynomial g m (N / 2) τ + cutoffPolynomial g m N τ +
      cutoffPolynomial g m (2 * N) τ
    with hRdef
  set V : ℕ → ℂ := fun n => ((liCompanionCutoff ((n : ℝ) / N) : ℝ) : ℂ) with hVdef
  -- `V(x) = G(2x) + G(x) + G(x/2)` splits the sum into three cutoff polynomials
  have hR : ∀ m τ, ∑ n ∈ Finset.Icc 1 K4, twistedCoeff g m n τ * V n = R m τ := by
    intro m τ
    have e : ∀ n : ℕ, V n = ((liCutoff ((n : ℝ) / (N / 2)) : ℝ) : ℂ) +
        ((liCutoff ((n : ℝ) / N) : ℝ) : ℂ) + ((liCutoff ((n : ℝ) / (2 * N)) : ℝ) : ℂ) := by
      intro n
      simp only [hVdef]
      unfold liCompanionCutoff
      rw [show 2 * ((n : ℝ) / N) = n / (N / 2) by field_simp,
        show (n : ℝ) / N / 2 = n / (2 * N) by field_simp]
      push_cast
      ring
    simp_rw [e, mul_add, Finset.sum_add_distrib]
    have h1 : ⌊2 * (N / 2)⌋₊ ≤ K4 := Nat.floor_le_floor (by linarith)
    have h2 : ⌊2 * N⌋₊ ≤ K4 := Nat.floor_le_floor (by linarith)
    have h3 : ⌊2 * (2 * N)⌋₊ ≤ K4 := Nat.floor_le_floor (by linarith)
    rw [sum_Icc_mul_liCutoff_eq _ (by positivity) h1, sum_Icc_mul_liCutoff_eq _ hN0 h2,
      sum_Icc_mul_liCutoff_eq _ (by positivity) h3]
    rfl
  -- the Fourier representation of each `S_m`
  have hS : ∀ m, ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * W ((n : ℝ) / N) =
      ∫ v, weightPhase H N v * R m (t - v) := by
    intro m
    have step0 : ∀ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
          (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * W ((n : ℝ) / N) =
        twistedCoeff g m n t * W ((n : ℝ) / N) * V n := by
      intro n _
      by_cases hWn : W ((n : ℝ) / N) = 0
      · simp [hWn]
      · have hmem : (n : ℝ) / N ∈ Set.Icc (3 / 4) 2 := hsupp hWn
        simp only [hVdef]
        rw [liCompanionCutoff_eq_one hmem]
        simp [twistedCoeff]
    rw [Finset.sum_congr rfl step0]
    have step1 : ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, twistedCoeff g m n t * W ((n : ℝ) / N) * V n =
        ∑ n ∈ Finset.Icc 1 K4, twistedCoeff g m n t * W ((n : ℝ) / N) * V n := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor (by linarith)))
      intro n hn hn'
      have hlt : ⌊2 * N⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn'
        exact hn' (Finset.mem_Icc.1 hn).1
      have h2 : 2 * N < n := by
        have := Nat.lt_floor_add_one (2 * N)
        have : ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        linarith
      have hWn : W ((n : ℝ) / N) = 0 := by
        by_contra hne
        have hmem : (n : ℝ) / N ∈ Set.Icc (3 / 4) 2 := hsupp hne
        have : (n : ℝ) / N ≤ 2 := hmem.2
        rw [div_le_iff₀ hN0] at this
        linarith
      simp [hWn]
    rw [step1]
    have step2 : ∀ n ∈ Finset.Icc 1 K4, twistedCoeff g m n t * W ((n : ℝ) / N) * V n =
        ∫ v, weightPhase H N v * twistedCoeff g m n (t - v) * V n := by
      intro n hn
      exact twistedCoeff_mul_weight_eq_integral hW hcomp hsupp g m (Finset.mem_Icc.1 hn).1
          hN0 t (V n)
    rw [Finset.sum_congr rfl step2, ← MeasureTheory.integral_finsetSum _ (fun n hn =>
      integrable_weightPhase_mul hHc hHi g m (Finset.mem_Icc.1 hn).1 N t (V n))]
    congr 1
    funext v
    rw [← hR m (t - v), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hint : ∀ m ∈ F, MeasureTheory.Integrable (fun v => weightPhase H N v * R m (t - v)) := by
    intro m _
    have : (fun v => weightPhase H N v * R m (t - v)) =
        fun v => ∑ n ∈ Finset.Icc 1 K4, weightPhase H N v * twistedCoeff g m n (t - v) * V n := by
      funext v
      rw [← hR m (t - v), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [this]
    exact MeasureTheory.integrable_finsetSum _ (fun n hn =>
      integrable_weightPhase_mul hHc hHi g m (Finset.mem_Icc.1 hn).1 N t (V n))
  rw [Finset.sum_congr rfl (fun m _ => by rw [hS m])]
  refine (sqrt_sum_norm_integral_sq_le F _ hint).trans ?_
  -- the pointwise bound
  set A : ℝ := (2 * Real.pi)⁻¹ * K * smoothFourNorm W * (3 * Real.sqrt B * Real.sqrt M *
    (1 + |t|) ^ 2) with hAdef
  have hA : 0 ≤ A := by positivity
  have hpt : ∀ v, Real.sqrt (∑ m ∈ F, ‖weightPhase H N v * R m (t - v)‖ ^ 2) ≤
      A * ((1 + |v|) ^ 2)⁻¹ := by
    intro v
    set τ := t - v
    have hR3 : ∀ m, ‖R m τ‖ ^ 2 ≤
        3 * (‖cutoffPolynomial g m (N / 2) τ‖ ^ 2 + ‖cutoffPolynomial g m N τ‖ ^ 2 +
            ‖cutoffPolynomial g m (2 * N) τ‖ ^ 2) := by
      intro m
      have h := (norm_add₃_le (a := cutoffPolynomial g m (N / 2) τ) (b := cutoffPolynomial g m N τ)
        (c := cutoffPolynomial g m (2 * N) τ))
      have hx := norm_nonneg (R m τ)
      have : ‖R m τ‖ ^ 2 ≤ (‖cutoffPolynomial g m (N / 2) τ‖ + ‖cutoffPolynomial g m N τ‖ +
          ‖cutoffPolynomial g m (2 * N) τ‖) ^ 2 := pow_le_pow_left₀ hx h 2
      nlinarith [sq_nonneg (‖cutoffPolynomial g m (N / 2) τ‖ - ‖cutoffPolynomial g m N τ‖),
        sq_nonneg (‖cutoffPolynomial g m (N / 2) τ‖ - ‖cutoffPolynomial g m (2 * N) τ‖),
        sq_nonneg (‖cutoffPolynomial g m N τ‖ - ‖cutoffPolynomial g m (2 * N) τ‖)]
    have hRsum : ∑ m ∈ F, ‖R m τ‖ ^ 2 ≤ 9 * B * M * (1 + |τ|) ^ 4 := by
      refine (Finset.sum_le_sum (fun m _ => hR3 m)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have e1 := hmom M (N / 2) τ hM (by positivity)
      have e2 := hmom M N τ hM hN0
      have e3 := hmom M (2 * N) τ hM (by positivity)
      linarith
    have hτ : 1 + |τ| ≤ (1 + |t|) * (1 + |v|) := by
      have : |τ| ≤ |t| + |v| := abs_sub _ _
      nlinarith [abs_nonneg t, abs_nonneg v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
    have hu : 0 < 1 + |v| := by positivity
    have hΦ : ‖weightPhase H N v‖ ≤ (2 * Real.pi)⁻¹ * (K * smoothFourNorm W) / (1 + |v|) ^ 4 := by
      rw [norm_weightPhase, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      exact hFb W hW hcomp hsupp v
    have hsum : ∑ m ∈ F, ‖weightPhase H N v * R m (t - v)‖ ^ 2 =
        ‖weightPhase H N v‖ ^ 2 * ∑ m ∈ F, ‖R m τ‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [norm_mul, mul_pow]
    rw [hsum]
    have hle : ‖weightPhase H N v‖ ^ 2 * ∑ m ∈ F, ‖R m τ‖ ^ 2 ≤
        ((2 * Real.pi)⁻¹ * (K * smoothFourNorm W) / (1 + |v|) ^ 4) ^ 2 *
          (9 * B * M * ((1 + |t|) * (1 + |v|)) ^ 4) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΦ 2) _
        (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      refine hRsum.trans ?_
      have : (1 + |τ|) ^ 4 ≤ ((1 + |t|) * (1 + |v|)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hτ 4
      have : 0 ≤ 9 * B * M := by
        have : 0 ≤ M := by linarith
        positivity
      nlinarith
    have heq : ((2 * Real.pi)⁻¹ * (K * smoothFourNorm W) / (1 + |v|) ^ 4) ^ 2 *
          (9 * B * M * ((1 + |t|) * (1 + |v|)) ^ 4) = (A * ((1 + |v|) ^ 2)⁻¹) ^ 2 := by
      simp only [hAdef]
      have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have hsM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by linarith)
      field_simp
      rw [hsB, hsM]
      ring
    rw [heq] at hle
    calc Real.sqrt (‖weightPhase H N v‖ ^ 2 * ∑ m ∈ F, ‖R m τ‖ ^ 2)
        ≤ Real.sqrt ((A * ((1 + |v|) ^ 2)⁻¹) ^ 2) := Real.sqrt_le_sqrt hle
      _ = A * ((1 + |v|) ^ 2)⁻¹ := Real.sqrt_sq (by positivity)
  calc ∫ v, Real.sqrt (∑ m ∈ F, ‖weightPhase H N v * R m (t - v)‖ ^ 2)
      ≤ ∫ v, A * ((1 + |v|) ^ 2)⁻¹ := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
          (integrable_inv_one_add_abs_sq.const_mul A) (Filter.Eventually.of_forall hpt)
    _ = A * I2 := MeasureTheory.integral_const_mul _ _
    _ = (2 * Real.pi)⁻¹ * K * (3 * Real.sqrt B) * I2 *
          (smoothFourNorm W * Real.sqrt M * (1 + |t|) ^ 2) := by
        simp only [hAdef]
        ring


end AnalyticRankExpDecay
