module

public import Mathlib.Analysis.MellinTransform

public import AnalyticRankExpDecay.Analysis.Transforms

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import Mathlib.Tactic.TypeStar

/-!
# Fourier decay of compactly supported functions and Mellin transforms

Repeated integration by parts bounds the Fourier transform
`ĥ(u) = ∫ h(x) e^{-iux} dx` of a `Cⁿ` function by `2ⁿ (‖h‖₁ + ‖h^{(n)}‖₁) (1 + |u|)^{-n}`. The
substitution `x = e^u` turns the Mellin transform on the line `Re s = c` into the Fourier transform
of the weighted logarithmic profile `u ↦ e^{cu} F(e^u)`, whose derivatives are controlled by the
logarithmic jets `𝒟^m F` of `F` (`𝒟 = x d/dx`). Together these give the Mellin decay used for the
numerator weights and the shell kernels.

## Main results

* `fourierTransform_one_add_pow_norm_le`: `(1 + |u|)ⁿ ‖ĥ(u)‖ ≤ 2ⁿ (‖h‖₁ + ‖h^{(n)}‖₁)`.
* `fourierTransform_norm_le_of_compact`: the same bound for compactly supported smooth `h`.
* `mellinTransform_eq_mellin`: `mellinTransform` is Mathlib's `mellin`.
* `mellinTransform_eq_fourierTransform`: `𝔐F(c + iy) = ĥ(-y)` for `h = weightedLogProfile F c`.
* `integral_norm_iteratedDeriv_weightedLogProfile_le`: the `L¹` norm of the derivatives of the
  weighted profile, in terms of a bound for the logarithmic jets of `F`.
-/

@[expose] public section

open MeasureTheory Set

open scoped FourierTransform

namespace AnalyticRankExpDecay

/-- `AnalyticRankExpDecay.mellinTransform` is Mathlib's `mellin`. -/
theorem mellinTransform_eq_mellin (F : ℝ → ℂ) (s : ℂ) : mellinTransform F s = mellin F s := by
  unfold mellinTransform mellin
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm]

namespace Mellin

/-! ### Compactly supported functions -/

/-- Differentiation of any finite order does not enlarge the topological support. -/
theorem iteratedDeriv_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℕ) : tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k hk => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hk

/-- Every derivative of a smooth compactly supported function is integrable. -/
theorem compact_iteratedDeriv_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (k : ℕ) :
    Integrable (iteratedDeriv k f) := by
  apply (ContDiff.continuous_iteratedDeriv' k (hf.of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))).integrable_of_hasCompactSupport
  exact hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (iteratedDeriv_tsupport_subset f k)

/-- A uniform bound on a compact interval containing the support bounds the `L¹` norm. -/
theorem integral_norm_le_of_tsupport_subset_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {a b B : ℝ} (hab : a ≤ b)
    (hs : tsupport f ⊆ Icc a b) (hb : ∀ x, ‖f x‖ ≤ B) :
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

/-! ### Fourier decay -/

/-- Polynomial decay controlled by an integrable derivative. -/
theorem fourierTransform_pow_norm_le {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (hi : ∀ k ≤ n, Integrable (iteratedDeriv k f)) (u : ℝ) :
    |u| ^ n * ‖fourierTransform f u‖ ≤ ∫ t : ℝ, ‖iteratedDeriv n f t‖ := by
  have h := Fourier.norm_fourierTransform_le (iteratedDeriv n f) u
  rwa [Fourier.fourierTransform_iteratedDeriv hf hi, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h

/-- `(1 + |u|)^n |ĥ(u)| ≤ 2^n (‖h‖₁ + ‖h^{(n)}‖₁)`. -/
theorem fourierTransform_one_add_pow_norm_le {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (hi : ∀ k ≤ n, Integrable (iteratedDeriv k f)) (u : ℝ) :
    (1 + |u|) ^ n * ‖fourierTransform f u‖ ≤
      2 ^ n * ((∫ t : ℝ, ‖f t‖) + (∫ t : ℝ, ‖iteratedDeriv n f t‖)) :=
  Fourier.one_add_abs_pow_mul_norm_fourierTransform_le (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _) (Fourier.norm_fourierTransform_le f u)
    (fourierTransform_pow_norm_le hf hi u)

/-- The same decay, for a compactly supported smooth function, stated with `(1+|u|)^{-n}`. -/
theorem fourierTransform_norm_le_of_compact {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (n : ℕ) (u : ℝ) :
    ‖fourierTransform f u‖ ≤
      2 ^ n * ((∫ t : ℝ, ‖f t‖) + (∫ t : ℝ, ‖iteratedDeriv n f t‖)) / (1 + |u|) ^ n := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact fourierTransform_one_add_pow_norm_le
    (hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    (fun k _ => compact_iteratedDeriv_integrable hf hc k) u

/-! ### Mellin transform as a Fourier transform -/

/-- `∫_0^∞ F(x) x^{s-1} dx = ∫_ℝ F(e^t) e^{st} dt` (Mathlib's `mellin`). -/
theorem mellin_eq_logarithmic_integral (F : ℝ → ℂ) (s : ℂ) :
    mellin F s = ∫ t : ℝ, F (Real.exp t) * Complex.exp (s * (t : ℂ)) := by
  rw [mellin, ← Real.range_exp, ← Set.image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _)]
  apply integral_congr_ae
  filter_upwards with t
  have hc : (Real.exp t : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero t
  have he : (Real.exp t : ℂ) * (Real.exp t : ℂ) ^ (s - 1) =
      Complex.exp (s * (t : ℂ)) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (Real.exp t : ℂ)]
    rw [← Complex.cpow_add _ _ hc, show (1 : ℂ) + (s - 1) = s by ring,
      Complex.cpow_def_of_ne_zero hc, ← Complex.ofReal_log (Real.exp_pos t).le,
      Real.log_exp]
    congr 1
    ring
  change (Real.exp t : ℂ) * ((Real.exp t : ℂ) ^ (s - 1) * F (Real.exp t)) = _
  rw [← mul_assoc, he, mul_comm]

/-- The weighted logarithmic profile `u ↦ e^{cu} F(e^u)`. -/
noncomputable def weightedLogProfile (f : ℝ → ℂ) (c u : ℝ) : ℂ :=
  Real.exp (c * u) • f (Real.exp u)

theorem weightedLogProfile_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (weightedLogProfile f c) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul (hf.comp Real.contDiff_exp)

theorem weightedLogProfile_tsupport {f : ℝ → ℂ} {a b : ℝ}
    (hs : tsupport f ⊆ Icc a b) (ha : 0 < a) (c : ℝ) :
    tsupport (weightedLogProfile f c) ⊆ Icc (Real.log a) (Real.log b) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hne : f (Real.exp u) ≠ 0 := by
    intro hz
    exact hu (by simp [weightedLogProfile, hz])
  have hh := hs (subset_closure hne)
  constructor
  · simpa using Real.log_le_log ha hh.1
  · simpa using Real.log_le_log (Real.exp_pos u) hh.2

theorem weightedLogProfile_hasCompactSupport {f : ℝ → ℂ} {a b : ℝ}
    (hs : tsupport f ⊆ Icc a b) (ha : 0 < a) (c : ℝ) :
    HasCompactSupport (weightedLogProfile f c) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (weightedLogProfile_tsupport hs ha c)

/-- `𝔐F(c + iy) = ĥ(-y)` with `h = weightedLogProfile F c`. -/
theorem mellinTransform_eq_fourierTransform (f : ℝ → ℂ) (c y : ℝ) :
    mellinTransform f ((c : ℂ) + y * Complex.I) =
      fourierTransform (weightedLogProfile f c) (-y) := by
  rw [mellinTransform_eq_mellin, mellin_eq_logarithmic_integral, fourierTransform]
  apply integral_congr_ae
  filter_upwards with u
  unfold weightedLogProfile
  rw [Complex.real_smul, Complex.ofReal_exp]
  have he : (c : ℂ) * u + -(Complex.I * ((-y : ℝ) : ℂ) * (u : ℂ)) =
      ((c : ℂ) + y * Complex.I) * u := by push_cast; ring
  rw [show (↑(c * u) : ℂ) = (c : ℂ) * u by push_cast; rfl]
  rw [← he, Complex.exp_add]
  ring

/-- Complexification of a smooth real function commutes with its iterated derivative. -/
theorem iteratedDeriv_ofReal {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun t => (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  simpa only [Complex.real_smul, mul_one] using iteratedDeriv_smul_const hf (1 : ℂ)

/-- Leibniz for a real scalar multiplying a complex-valued function. -/
theorem iteratedDeriv_real_smul {φ : ℝ → ℝ} {H : ℝ → ℂ} {n : ℕ} {t : ℝ}
    (hφ : ContDiffAt ℝ n φ t) (hH : ContDiffAt ℝ n H t) :
    iteratedDeriv n (fun s => φ s • H s) t =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        (iteratedDeriv i φ t • iteratedDeriv (n - i) H t) := by
  have hc : ContDiffAt ℝ n (fun s => (φ s : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hφ
  simp only [Complex.real_smul]
  rw [iteratedDeriv_fun_mul hc hH]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Mellin.iteratedDeriv_ofReal (hφ.of_le (by exact_mod_cast hin))]
  ring

/-- If all logarithmic jets of order `≤ 12` are bounded by `M` on `(0, ∞)`, then the derivatives
of order `n ≤ 12` of the weighted profile are bounded by `2^n M e^B` where `cu ≤ B`. -/
theorem norm_iteratedDeriv_weightedLogProfile_le {f : ℝ → ℂ} {c B M : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hM : ∀ m ≤ 12, ∀ x : ℝ, 0 < x → ‖((logarithmicDerivative^[m]) f) x‖ ≤ M)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {n : ℕ} (hn : n ≤ 12) (u : ℝ) (hu : c * u ≤ B) :
    ‖iteratedDeriv n (weightedLogProfile f c) u‖ ≤ 2 ^ n * M * Real.exp B := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 1 one_pos)
  have hec : ContDiff ℝ n (fun s : ℝ => Real.exp (c * s)) := by fun_prop
  have hfc : ContDiff ℝ n (fun s : ℝ => f (Real.exp s)) :=
    (hf.comp Real.contDiff_exp).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hjet (k : ℕ) (hk : k ≤ 12) :
      ‖iteratedDeriv k (fun s => f (Real.exp s)) u‖ ≤ M := by
    have he := LogJet.logarithmicDerivative_iterate_exp_path hf k 1 u
    simp only [one_mul] at he
    rw [← he]
    exact hM k hk _ (Real.exp_pos u)
  unfold weightedLogProfile
  rw [iteratedDeriv_real_smul hec.contDiffAt hfc.contDiffAt]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (M * Real.exp B) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkN : k ≤ n := by simpa using (Finset.mem_range.mp hk)
      rw [norm_mul, norm_smul, iteratedDeriv_exp_const_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ c ^ k * Real.exp (c * u))]
      simp only [Complex.norm_natCast]
      have hpow : c ^ k ≤ 1 := pow_le_one₀ hc0 hc1
      have hex : c ^ k * Real.exp (c * u) ≤ Real.exp B := by
        calc
          _ ≤ Real.exp (c * u) := mul_le_of_le_one_left (Real.exp_pos _).le hpow
          _ ≤ Real.exp B := Real.exp_le_exp.mpr hu
      calc
        _ ≤ (n.choose k : ℝ) * (Real.exp B * M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hex (hjet (n - k) (by omega)) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    _ = 2 ^ n * M * Real.exp B := by
      rw [← Finset.sum_mul]
      have hh : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hh]
      ring

/-- The `L¹` norm of the `n`-th derivative of the weighted profile. -/
theorem integral_norm_iteratedDeriv_weightedLogProfile_le {f : ℝ → ℂ} {a b c B M : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : tsupport f ⊆ Icc a b) (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ m ≤ 12, ∀ x : ℝ, 0 < x → ‖((logarithmicDerivative^[m]) f) x‖ ≤ M)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hB : c * Real.log b ≤ B) {n : ℕ} (hn : n ≤ 12) :
    (∫ u : ℝ, ‖iteratedDeriv n (weightedLogProfile f c) u‖) ≤
      (Real.log b - Real.log a) * (2 ^ n * M * Real.exp B) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) 1 one_pos)
  apply integral_norm_le_of_tsupport_subset_Icc
    ((weightedLogProfile_contDiff hf c).continuous_iteratedDeriv n
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    (Real.log_le_log ha hab)
    ((iteratedDeriv_tsupport_subset _ n).trans (weightedLogProfile_tsupport hs ha c))
  intro u
  by_cases hu : u ∈ Icc (Real.log a) (Real.log b)
  · exact norm_iteratedDeriv_weightedLogProfile_le hf hM hc0 hc1 hn u
      ((mul_le_mul_of_nonneg_left hu.2 hc0).trans hB)
  · have hz : iteratedDeriv n (weightedLogProfile f c) u = 0 := by
      by_contra hne
      exact hu (weightedLogProfile_tsupport hs ha c
        (iteratedDeriv_tsupport_subset _ n (subset_closure hne)))
    rw [hz, norm_zero]
    positivity

end Mellin

end AnalyticRankExpDecay

end
