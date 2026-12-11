module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Mollifier.QuadraticFourier

/-!
# The averaging weight and Fourier separation in the averaging variable

The first part records the elementary properties of the averaging weight
`Φ₀(x) = ψ(4x - 2) ψ(6 - 2x)` (`averagingWeight`, with `ψ = Real.smoothTransition`): it is
smooth, nonnegative, equal to `1` on `[1, 2]` and supported in `[1/2, 3]`.

The second part separates the averaging variable by a Fourier transform. For a jointly smooth
`H(t, x)` vanishing for `t` outside a compact interval `[a, b]`, the iterated logarithmic
derivatives `𝒟_x^m` commute with the Fourier transform `ℱ` in `t` (differentiation under the
integral sign), so the numerator seminorm of each slice `x ↦ ℱ H(ξ, x)` is bounded by
`2^33 (b - a) 𝓜(H) (1 + |ξ|)^{-32}`, where `𝓜(H)` is the transfer seminorm; the bound comes from
`(1 + |ξ|)^n |ℱ f(ξ)| ≤ 2^n (∫ |f| + ∫ |f^{(n)}|)`. Fourier inversion recovers `H` from its
averaging Fourier transform.

## Main results

* `averagingWeight_contDiff`, `averagingWeight_nonneg`, `averagingWeight_eq_one`,
  `tsupport_averagingWeight_subset`: smoothness, sign, plateau and support of `Φ₀`.
* `Mollifier.one_add_pow_mul_norm_arithmeticFourier_le`: the decay of `ℱ f` from integrable
  derivatives.
* `Mollifier.logarithmicDerivative_iterate_averagingFourier`: `𝒟_x^m` commutes with the Fourier
  transform in `t`.
* `Mollifier.averagingFourier_decay_Icc`: the numerator-seminorm decay of the slices.
* `Mollifier.averagingFourier_inversion`: Fourier inversion in the averaging variable.
* `averagingFourier_decay`: both, for `t` in an arbitrary compact set.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

open MeasureTheory Set Filter

open scoped Real FourierTransform SchwartzMap Topology

namespace AnalyticRankExpDecay

/-- `Φ₀(x) ≥ 0` for every real `x`. -/
theorem averagingWeight_nonneg (x : ℝ) : 0 ≤ averagingWeight x := by
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- `Φ₀(x) = 1` for `1 ≤ x ≤ 2`. -/
theorem averagingWeight_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : averagingWeight x = 1 := by
  rw [averagingWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The closed support of `Φ₀` is contained in `[1/2, 3]`. -/
theorem tsupport_averagingWeight_subset : tsupport averagingWeight ⊆ Set.Icc (1 / 2 : ℝ) 3 := by
  change closure (Function.support averagingWeight) ⊆ Set.Icc (1 / 2 : ℝ) 3
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · exact hx (by rw [averagingWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · exact hx (by rw [averagingWeight, Real.smoothTransition.zero_of_nonpos (x := 6 - 2 * x)
      (by linarith), mul_zero])

/-- `Φ₀` is `C^∞`. -/
theorem averagingWeight_contDiff : ContDiff ℝ (⊤ : ℕ∞) averagingWeight := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
    Real.smoothTransition (4 * x - 2) * Real.smoothTransition (6 - 2 * x))
  exact
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))

namespace Mollifier

open LogJet

/-- Derivatives do not enlarge the closed support. -/
theorem tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k hk => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hk

/-- `∫ |f| ≤ (b - a) B` for a continuous `f` supported in `[a, b]` and bounded by `B`. -/
theorem norm_integral_le_of_tsupport_Icc {f : ℝ → ℂ} (hf : Continuous f) {a b B : ℝ}
    (hab : a ≤ b) (hs : tsupport f ⊆ Icc a b) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x : ℝ, ‖f x‖) ≤ (b - a) * B := by
  have he : (∫ x in Icc a b, ‖f x‖) = ∫ x : ℝ, ‖f x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : f x = 0 := by
      by_contra hn
      exact hx (hs (subset_closure (show x ∈ Function.support f from hn)))
    simp [hz]
  rw [← he]
  apply (setIntegral_mono_on hf.norm.integrableOn_Icc continuous_const.integrableOn_Icc
    measurableSet_Icc (fun x _ => hb x)).trans_eq
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul]

/-- `(1+|ξ|)^n |ℱf(ξ)| ≤ 2^n (∫|f| + ∫|f^{(n)}|)` for smooth compactly supported `f`. -/
theorem one_add_pow_mul_norm_arithmeticFourier_le {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (n : ℕ) (ξ : ℝ) :
    (1 + |ξ|) ^ n * ‖arithmeticFourier f ξ‖ ≤
      2 ^ n * ((∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖iteratedDeriv n f t‖) := by
  have hint : ∀ k : ℕ, Integrable (iteratedDeriv k f) := fun k =>
    (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_iteratedDeriv_subset f k))
  have hF := Real.fourier_iteratedDeriv (N := (n : ℕ∞)) (n := n)
    (hf.of_le (by exact_mod_cast le_top)) (fun k _ => hint k) le_rfl
  have h0 : ‖arithmeticFourier f ξ‖ ≤ ∫ t : ℝ, ‖f t‖ := by
    rw [arithmeticFourier_eq_fourier]; exact Real.norm_fourier_le_integral_norm f ξ
  have hn : |2 * Real.pi * ξ| ^ n * ‖arithmeticFourier f ξ‖ ≤ ∫ t : ℝ, ‖iteratedDeriv n f t‖ := by
    have h1 := Real.norm_fourier_le_integral_norm (iteratedDeriv n f) ξ
    rw [hF, norm_smul, norm_pow] at h1
    rw [arithmeticFourier_eq_fourier]
    convert h1 using 3
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_mul, abs_two, abs_of_pos Real.pi_pos]
  have hw : |ξ| ≤ |2 * Real.pi * ξ| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_gt_three, abs_nonneg ξ]
  have hI0 : 0 ≤ ∫ t : ℝ, ‖f t‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hIn : 0 ≤ ∫ t : ℝ, ‖iteratedDeriv n f t‖ := integral_nonneg (fun _ => norm_nonneg _)
  by_cases hu : |ξ| ≤ 1
  · calc
      _ ≤ 2 ^ n * ‖arithmeticFourier f ξ‖ := by gcongr; linarith [abs_nonneg ξ]
      _ ≤ 2 ^ n * (∫ t : ℝ, ‖f t‖) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have hu' : 1 ≤ |ξ| := le_of_lt (lt_of_not_ge hu)
    calc
      _ ≤ (2 * |2 * Real.pi * ξ|) ^ n * ‖arithmeticFourier f ξ‖ := by gcongr; linarith
      _ = 2 ^ n * (|2 * Real.pi * ξ| ^ n * ‖arithmeticFourier f ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ n * (∫ t : ℝ, ‖iteratedDeriv n f t‖) := by gcongr
      _ ≤ _ := by gcongr; linarith

variable {H : ℝ → ℝ → ℂ}

/-- Each `t`-slice of the iterated logarithmic derivative in `x` is smooth. -/
theorem contDiff_logPartial_iterate_slice (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H))
    (m : ℕ) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (logarithmicDerivative^[m] (fun y : ℝ => H t y)) x) :=
  (LogJet.contDiff_logPartial_iterate (F := Function.uncurry H) hH m).comp
    (contDiff_id.prodMk contDiff_const)

/-- The iterated logarithmic derivative in `x` vanishes where `H(t, ·) = 0`. -/
theorem logPartial_iterate_eq_zero {a b : ℝ} (hz : ∀ t, t ∉ Icc a b → ∀ x, H t x = 0)
    {t : ℝ} (ht : t ∉ Icc a b) (m : ℕ) (x : ℝ) :
    (logarithmicDerivative^[m] (fun y : ℝ => H t y)) x = 0 := by
  have he : (fun y : ℝ => H t y) = fun _ => (0 : ℂ) := funext (hz t ht)
  rw [he, LogJet.logarithmicDerivative_iterate_const]
  split_ifs <;> rfl

/-- The `t`-slices of the iterated logarithmic derivative are supported in `[a, b]`. -/
theorem tsupport_logPartial_iterate_slice_subset {a b : ℝ}
    (hz : ∀ t, t ∉ Icc a b → ∀ x, H t x = 0) (m : ℕ) (x : ℝ) :
    tsupport (fun t : ℝ => (logarithmicDerivative^[m] (fun y : ℝ => H t y)) x) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  exact ht (logPartial_iterate_eq_zero hz hn m x)

/-- Differentiation in `x` under the Fourier transform in `t`. -/
theorem hasDerivAt_arithmeticFourier_slice {K : ℝ → ℝ → ℂ} {a b : ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (hz : ∀ t, t ∉ Icc a b → ∀ x, K t x = 0)
    (ξ x : ℝ) :
    HasDerivAt (fun z => arithmeticFourier (fun t => K t z) ξ)
      (arithmeticFourier (fun t => deriv (fun y => K t y) x) ξ) x := by
  have hpart : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (fun y => K p.1 y) p.2) :=
    contDiff_partialSnd (F := Function.uncurry K) hK
  let e : ℝ → ℂ := fun t => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)))
  have he : Continuous e := by fun_prop
  have hen (t : ℝ) : ‖e t‖ = 1 := by
    simp only [e, Complex.norm_exp]
    have : (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))).re = 0 := by simp
    rw [this, Real.exp_zero]
  have hslice (z : ℝ) : Continuous (fun t => K t z) :=
    hK.continuous.comp (continuous_id.prodMk continuous_const)
  have hdslice (z : ℝ) : Continuous (fun t => deriv (fun y => K t y) z) :=
    hpart.continuous.comp (continuous_id.prodMk continuous_const)
  have hzero (t : ℝ) (ht : t ∉ Icc a b) : (fun y => K t y) = fun _ => 0 := funext (hz t ht)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc (x - 1) (x + 1))).exists_bound_of_continuousOn
      hpart.continuous.continuousOn
  have hbound : Integrable ((Icc a b).indicator (fun _ : ℝ => B)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hi : Integrable (fun t => K t x * e t) := by
    apply ((hslice x).mul he).integrable_of_hasCompactSupport
    apply HasCompactSupport.mul_right
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
    intro t ht
    by_contra hn
    exact ht (hz t hn x)
  have hb : ∀ᵐ t : ℝ, ∀ z ∈ Ioo (x - 1) (x + 1),
      ‖deriv (fun y => K t y) z * e t‖ ≤ (Icc a b).indicator (fun _ : ℝ => B) t := by
    filter_upwards [] with t
    intro z hz'
    rw [norm_mul, hen, mul_one]
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      exact hB (t, z) ⟨ht, ⟨hz'.1.le, hz'.2.le⟩⟩
    · rw [indicator_of_notMem ht, hzero t ht]
      simp
  have hd : ∀ᵐ t : ℝ, ∀ z ∈ Ioo (x - 1) (x + 1),
      HasDerivAt (fun w => K t w * e t) (deriv (fun y => K t y) z * e t) z := by
    filter_upwards [] with t
    intro z _
    have hdiff : Differentiable ℝ (fun y => K t y) :=
      (hK.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    exact (hdiff z).hasDerivAt.mul_const (e t)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => K t z * e t) (F' := fun z t => deriv (fun y => K t y) z * e t)
    (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
    (Filter.Eventually.of_forall (fun z => ((hslice z).mul he).aestronglyMeasurable)) hi
    ((hdslice x).mul he).aestronglyMeasurable hb hbound hd
  exact hh.2

/-- Logarithmic derivatives in `x` commute with the Fourier transform in `t`. -/
theorem logarithmicDerivative_iterate_averagingFourier {a b : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (hz : ∀ t, t ∉ Icc a b → ∀ x, H t x = 0)
    (m : ℕ) (ξ x : ℝ) :
    (logarithmicDerivative^[m] (fun z => averagingFourier H ξ z)) x =
      arithmeticFourier (fun t => (logarithmicDerivative^[m] (fun y : ℝ => H t y)) x) ξ := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    let K : ℝ → ℝ → ℂ := fun t z => (logarithmicDerivative^[m] (fun y : ℝ => H t y)) z
    have hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) :=
      LogJet.contDiff_logPartial_iterate (F := Function.uncurry H) hH m
    have hzK : ∀ t, t ∉ Icc a b → ∀ x, K t x = 0 := fun t ht z =>
      logPartial_iterate_eq_zero hz ht m z
    have he : (logarithmicDerivative^[m] (fun z => averagingFourier H ξ z)) =
        fun z => arithmeticFourier (fun t => K t z) ξ := funext ih
    rw [Function.iterate_succ_apply', he]
    change (x : ℂ) * deriv (fun z => arithmeticFourier (fun t => K t z) ξ) x = _
    rw [(hasDerivAt_arithmeticFourier_slice hK hzK ξ x).deriv]
    simp only [Function.iterate_succ_apply']
    unfold arithmeticFourier
    rw [← integral_const_mul]
    congr 1
    funext t
    simp only [K, logarithmicDerivative]
    ring

/-- The averaging Fourier transform has the exact `(1+|ξ|)^{-32}` decay of its numerator
seminorm, and Fourier inversion holds. -/
theorem averagingFourier_decay_Icc {a b : ℝ} (hab : a ≤ b)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (hz : ∀ t, t ∉ Icc a b → ∀ x, H t x = 0)
    (hbdd : BddAbove (transferSeminormValues H)) (ξ : ℝ) :
    numeratorSeminorm (fun x => averagingFourier H ξ x) ≤
      2 ^ 33 * (b - a) * transferSeminorm H * (1 + |ξ|) ^ (-(32 : ℤ)) := by
  apply csSup_le
  · exact ⟨_, 0, by omega, 1, by norm_num, rfl⟩
  rintro r ⟨m, hm, x, -, rfl⟩
  rw [logarithmicDerivative_iterate_averagingFourier hH hz m ξ x]
  set f : ℝ → ℂ := fun t => (logarithmicDerivative^[m] (fun y : ℝ => H t y)) x with hfdef
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_logPartial_iterate_slice hH m x
  have hfs : tsupport f ⊆ Icc a b := tsupport_logPartial_iterate_slice_subset hz m x
  have hfc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hfs
  have hctrl (k : ℕ) (hk : k ≤ 32) (t : ℝ) : ‖iteratedDeriv k f t‖ ≤ transferSeminorm H :=
    le_csSup hbdd ⟨k, hk, m, hm, t, x, rfl⟩
  have hb (k : ℕ) (hk : k ≤ 32) :
      (∫ t : ℝ, ‖iteratedDeriv k f t‖) ≤ (b - a) * transferSeminorm H :=
    norm_integral_le_of_tsupport_Icc
      (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)) hab
      ((tsupport_iteratedDeriv_subset f k).trans hfs) (hctrl k hk)
  have hd := one_add_pow_mul_norm_arithmeticFourier_le hf hfc 32 ξ
  have hpos : 0 < (1 + |ξ|) ^ (32 : ℕ) := by positivity
  have hz32 : (1 + |ξ|) ^ (-(32 : ℤ)) = ((1 + |ξ|) ^ (32 : ℕ))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hz32, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  have h0 := hb 0 (by omega)
  simp only [iteratedDeriv_zero] at h0
  calc
    _ ≤ 2 ^ 32 * ((∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖iteratedDeriv 32 f t‖) := hd
    _ ≤ 2 ^ 32 * ((b - a) * transferSeminorm H + (b - a) * transferSeminorm H) := by
      gcongr
      exact hb 32 le_rfl
    _ = _ := by ring

/-- Fourier inversion in the averaging variable. -/
theorem averagingFourier_inversion {a b : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (hz : ∀ t, t ∉ Icc a b → ∀ x, H t x = 0)
    (t x : ℝ) :
    H t x = ∫ ξ : ℝ, averagingFourier H ξ x * Complex.exp (2 * Real.pi * Complex.I * t * ξ) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y => H y x) := contDiff_logPartial_iterate_slice hH 0 x
  have hc : HasCompactSupport (fun y => H y x) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_logPartial_iterate_slice_subset hz 0 x)
  have hi : Integrable (𝓕 (fun y => H y x)) := by
    have hh : Integrable ((𝓕 (hc.toSchwartzMap hf) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) :=
      (𝓕 (hc.toSchwartzMap hf)).integrable
    rwa [SchwartzMap.fourier_coe] at hh
  have hh := (hf.continuous.integrable_of_hasCompactSupport hc).fourierInv_fourier_eq
    (v := t) hi hf.continuous.continuousAt
  rw [← hh, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  change _ = arithmeticFourier (fun y => H y x) ξ * _
  rw [arithmeticFourier_eq_fourier, smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

end Mollifier

/-- Fourier separation in the averaging variable. Let `I ⊂ ℝ` be compact (the fixed support
interval of the averaging variable). There is `C` (depending only on `I`) such that for every
smooth `H(t, x)` vanishing for `t ∉ I` and with finite `𝓜(H)`, the exact inversion
`H(t,x) = ∫ Ȟ(ξ,x) e^{2π i t ξ} dξ` holds and
`𝓜₁₂(Ȟ(ξ, ·)) ≤ C 𝓜(H) (1 + |ξ|)^{-32}` for every `ξ`. -/
theorem averagingFourier_decay (I : Set ℝ) (hI : IsCompact I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ → ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) → (∀ t, t ∉ I → ∀ x, H t x = 0) →
      BddAbove (transferSeminormValues H) →
        (∀ t x : ℝ, H t x =
          ∫ ξ : ℝ, averagingFourier H ξ x * Complex.exp (2 * Real.pi * Complex.I * t * ξ)) ∧
        ∀ ξ : ℝ, numeratorSeminorm (fun x => averagingFourier H ξ x) ≤
          C * transferSeminorm H * (1 + |ξ|) ^ (-(32 : ℤ)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hI.isBounded
  set R' := max R 0
  have hIR : I ⊆ Set.Icc (-R') R' := by
    intro t ht
    have := hR ht
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
    exact ⟨le_trans (neg_le_neg (le_max_left R 0)) this.1, le_trans this.2 (le_max_left R 0)⟩
  have hab : -R' ≤ R' := by have : 0 ≤ R' := le_max_right R 0; linarith
  refine ⟨2 ^ 33 * (R' - -R'), by have : 0 ≤ R' := le_max_right R 0; positivity, ?_⟩
  intro H hH hz hbdd
  have hz' : ∀ t, t ∉ Set.Icc (-R') R' → ∀ x, H t x = 0 := fun t ht => hz t (fun h => ht (hIR h))
  exact ⟨Mollifier.averagingFourier_inversion hH hz',
    Mollifier.averagingFourier_decay_Icc hab hH hz' hbdd⟩

end AnalyticRankExpDecay

end
