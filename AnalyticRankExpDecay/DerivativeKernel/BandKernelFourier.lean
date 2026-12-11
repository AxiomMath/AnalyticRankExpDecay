module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.ShortMonomial
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Fourier decay of the band kernel

The band kernel `k_c` is a finite sum of monomials `(x/c)^m e^{-j x / (2L)}` times the band
cutoff `η_cut(x/(u c₋)) - η_cut(x/(w c₋))`; it is smooth and supported in `[w c₋ / 2, u c₋]`.
Bounding its derivatives by Leibniz' rule and integrating by parts `67` times in the Fourier
transform gives the pointwise decay of `k̂_c`.

## Main results

* `norm_fourierTransform_bandKernel_le`:
  `|k̂_c(t)| ≤ C u c₋ e^{a_ρ j} u^j min {1, (C j / (u c₋ |t|))^67}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Fourier decay of the band kernel -/

/-- Integration by parts in the Fourier transform of a compactly supported smooth function. -/
private theorem fourierTransform_iteratedDeriv_eq {k : ℝ → ℂ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hks : HasCompactSupport k) (n : ℕ) (t : ℝ) :
    fourierTransform (iteratedDeriv n k) t = (Complex.I * t) ^ n * fourierTransform k t := by
  have hint : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) → MeasureTheory.Integrable (iteratedDeriv m k) := by
    intro m _
    apply Continuous.integrable_of_hasCompactSupport
      (hk.continuous_iteratedDeriv m (by exact_mod_cast le_top))
    have h1 := hks.iteratedFDeriv (𝕜 := ℝ) m
    have h2 : iteratedDeriv m k = (fun L => L (fun _ => (1 : ℝ))) ∘ iteratedFDeriv ℝ m k := by
      funext x
      simp [iteratedDeriv_eq_iteratedFDeriv]
    rw [h2]
    exact h1.comp_left (by simp)
  have hF := Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (n := n) hk hint le_top
  rw [Fourier.fourierTransform_eq_fourier_div, Fourier.fourierTransform_eq_fourier_div, hF]
  simp only [smul_eq_mul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  congr 1
  field_simp

/-- The trivial bound for a Fourier transform supported in a compact interval. -/
private theorem norm_fourierTransform_le_of_support {g : ℝ → ℂ} {A B M : ℝ} (hAB : A ≤ B)
    (hs : ∀ x, x ∉ Icc A B → g x = 0) (hb : ∀ x, ‖g x‖ ≤ M) (t : ℝ) :
    ‖fourierTransform g t‖ ≤ M * (B - A) := by
  unfold fourierTransform
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc A B)
    (fun x hx => by rw [hs x hx, zero_mul])]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc A B)
    (f := fun x => g x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) (C := M)
    measure_Icc_lt_top (fun x _ => by
      rw [norm_mul, Complex.norm_exp]
      have : (-(Complex.I * (t : ℂ) * (x : ℂ))).re = 0 := by simp
      rw [this, Real.exp_zero, mul_one]
      exact hb x)
  rwa [Real.volume_real_Icc_of_le hAB] at h

/-- Derivatives commute with the real-to-complex coercion. -/
private theorem iteratedDeriv_ofReal_eq {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    iteratedDeriv n (fun x => ((g x : ℝ) : ℂ)) = fun x => ((iteratedDeriv n g x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd : DifferentiableAt ℝ (iteratedDeriv n g) x :=
      (hg.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt
    exact (hd.hasDerivAt.ofReal_comp).deriv

/-- A smooth function that is constant off a compact interval has bounded derivatives. -/
private theorem exists_abs_iteratedDeriv_le_of_eventually_const {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {l r a b : ℝ} (hl : ∀ x, x < l → g x = a) (hr : ∀ x, r < x → g x = b) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |iteratedDeriv n g x| ≤ K := by
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc l r)).exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)).continuousOn
  refine ⟨|B| + |a| + |b|, by positivity, fun x => ?_⟩
  by_cases hxl : x < l
  · have he : EqOn g (fun _ => a) (Iio l) := fun y hy => hl y hy
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio n hxl, iteratedDeriv_const]
    split_ifs
    · linarith [abs_nonneg B, abs_nonneg a, abs_nonneg b]
    · rw [abs_zero]; positivity
  by_cases hxr : r < x
  · have he : EqOn g (fun _ => b) (Ioi r) := fun y hy => hr y hy
    rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n hxr, iteratedDeriv_const]
    split_ifs
    · linarith [abs_nonneg B, abs_nonneg a, abs_nonneg b]
    · rw [abs_zero]; positivity
  have := hB x ⟨le_of_not_gt hxl, le_of_not_gt hxr⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self B, abs_nonneg a, abs_nonneg b]

private theorem shortCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : shortCutoff t = 1 := by
  unfold shortCutoff
  rw [detectorCutoff_eq_zero (by linarith)]
  ring

/-- Uniform bounds for all derivatives of order `≤ n` of `η_cut`. -/
private theorem shortCutoff_deriv_bound (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ n, ∀ x, |iteratedDeriv i shortCutoff x| ≤ K := by
  have h := fun i : ℕ => exists_abs_iteratedDeriv_le_of_eventually_const shortCutoff_contDiff
    (l := -1) (r := 1) (a := 0) (b := 0)
    (fun x hx => shortCutoff_eq_zero_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith))
    (fun x hx => shortCutoff_eq_zero_of_one_le_abs (by rw [abs_of_pos (by linarith)]; linarith)) i
  choose K hK0 hK using h
  refine ⟨∑ i ∈ Finset.range (n + 1), K i, Finset.sum_nonneg fun i _ => hK0 i, fun i hi x => ?_⟩
  exact (hK i x).trans (Finset.single_le_sum (f := K) (fun i _ => hK0 i)
    (Finset.mem_range.mpr (by omega)))

/-- Leibniz with geometric derivative bounds. -/
private theorem abs_iteratedDeriv_mul_le_pow {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) (n : ℕ) {lam α β : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α)
    (hf' : ∀ i ≤ n, |iteratedDeriv i f x| ≤ α * lam ^ i)
    (hg' : ∀ i ≤ n, |iteratedDeriv i g x| ≤ β * lam ^ i) :
    |iteratedDeriv n (fun y => f y * g y) x| ≤ 2 ^ n * α * β * lam ^ n := by
  have h := norm_iteratedFDeriv_mul_le (N := (⊤ : ℕ∞)) hf hg x (n := n) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDeriv i f x| *
        |iteratedDeriv (n - i) g x|
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (α * lam ^ i) * (β * lam ^ (n - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hf' i hi'
        · exact hg' (n - i) (Nat.sub_le n i)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (α * β * lam ^ n) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show lam ^ n = lam ^ i * lam ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
        ring
    _ = 2 ^ n * α * β * lam ^ n := by
        rw [← Finset.sum_mul]
        have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hc]
        ring

/-- The real band cutoff `η_cut(x/(u c₋)) - η_cut(x/(w c₋))`. -/
private noncomputable def bandCut (cmin u w x : ℝ) : ℝ :=
  shortCutoff (x / (u * cmin)) - shortCutoff (x / (w * cmin))

/-- One real monomial term of the band kernel. -/
private noncomputable def bandTerm (D c cmin u w : ℝ) (j m : ℕ) (x : ℝ) : ℝ :=
  bandCut cmin u w x * (x / c) ^ m * Real.exp (-((j : ℝ) * x / (2 * logScale D)))

/-- The smooth extension of the band kernel from `x ≥ 0`. -/
private noncomputable def bandSmooth (ρ D c cmin u w : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
    detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
      ((bandTerm D c cmin u w j (j + 2 * a) x : ℝ) : ℂ)

private theorem bandCut_contDiff (cmin u w : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bandCut cmin u w) := by
  unfold bandCut
  exact (shortCutoff_contDiff.comp (contDiff_id.div_const _)).sub
    (shortCutoff_contDiff.comp (contDiff_id.div_const _))

private theorem bandTerm_contDiff (D c cmin u w : ℝ) (j m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bandTerm D c cmin u w j m) := by
  unfold bandTerm
  exact ((bandCut_contDiff cmin u w).mul ((contDiff_id.div_const c).pow m)).mul
    (Real.contDiff_exp.comp (by fun_prop))

private theorem bandSmooth_contDiff (ρ D c cmin u w : ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bandSmooth ρ D c cmin u w j) := by
  unfold bandSmooth
  apply ContDiff.sum
  intro a _
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (bandTerm_contDiff _ _ _ _ _ _ _))

private theorem bandKernel_eq_smooth (ρ D c cmin u w : ℝ) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    bandKernel ρ D c cmin u w j x = bandSmooth ρ D c cmin u w j x := by
  unfold bandKernel bandSmooth bandTerm bandCut
  rw [ite_eq_left hx, detectorPolynomial_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

private theorem bandCut_eq_zero_left {cmin u w x : ℝ} (hcmin : 0 < cmin) (hw : 0 < w)
    (hwu : w < u) (hx0 : 0 ≤ x) (hx : x < w * cmin / 2) : bandCut cmin u w x = 0 := by
  unfold bandCut
  have hu : 0 < u := lt_trans hw hwu
  have h1 : |x / (w * cmin)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have h2 : |x / (u * cmin)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  rw [shortCutoff_eq_one h1, shortCutoff_eq_one h2, sub_self]

private theorem bandCut_eq_zero_right {cmin u w x : ℝ} (hcmin : 0 < cmin) (hw : 0 < w)
    (hwu : w < u) (hx : u * cmin < x) : bandCut cmin u w x = 0 := by
  unfold bandCut
  have hu : 0 < u := lt_trans hw hwu
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have h1 : 1 ≤ |x / (u * cmin)| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have h2 : 1 ≤ |x / (w * cmin)| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  rw [shortCutoff_eq_zero_of_one_le_abs h1, shortCutoff_eq_zero_of_one_le_abs h2, sub_self]

private theorem bandKernel_eq_zero_left {ρ D c cmin u w : ℝ} {j : ℕ} (hcmin : 0 < cmin)
    (hw : 0 < w) (hwu : w < u) {x : ℝ} (hx : x < w * cmin / 2) :
    bandKernel ρ D c cmin u w j x = 0 := by
  by_cases hx0 : 0 ≤ x
  · rw [bandKernel_eq_smooth _ _ _ _ _ _ _ hx0]
    unfold bandSmooth bandTerm
    simp [bandCut_eq_zero_left hcmin hw hwu hx0 hx]
  · unfold bandKernel
    rw [ite_eq_right hx0]

private theorem bandSmooth_eq_zero_right {ρ D c cmin u w : ℝ} {j : ℕ} (hcmin : 0 < cmin)
    (hw : 0 < w) (hwu : w < u) {x : ℝ} (hx : u * cmin < x) :
    bandSmooth ρ D c cmin u w j x = 0 := by
  unfold bandSmooth bandTerm
  simp [bandCut_eq_zero_right hcmin hw hwu hx]

private theorem contDiff_bandKernel {ρ D c cmin u w : ℝ} {j : ℕ} (hcmin : 0 < cmin)
    (hw : 0 < w) (hwu : w < u) : ContDiff ℝ (⊤ : ℕ∞) (bandKernel ρ D c cmin u w j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have he : bandKernel ρ D c cmin u w j =ᶠ[nhds x] bandSmooth ρ D c cmin u w j :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx)
        (fun y hy => bandKernel_eq_smooth _ _ _ _ _ _ _ (le_of_lt hy))
    exact (bandSmooth_contDiff _ _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq he
  · have hx' : x < w * cmin / 2 := lt_of_le_of_lt (not_lt.mp hx) (by positivity)
    have he : bandKernel ρ D c cmin u w j =ᶠ[nhds x] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx')
        (fun y hy => bandKernel_eq_zero_left hcmin hw hwu hy)
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem bandKernel_iteratedDeriv_eq_zero {ρ D c cmin u w : ℝ} {j : ℕ}
    (hcmin : 0 < cmin) (hw : 0 < w) (hwu : w < u) (n : ℕ) {x : ℝ}
    (hx : x ∉ Icc (w * cmin / 2) (u * cmin)) :
    iteratedDeriv n (bandKernel ρ D c cmin u w j) x = 0 := by
  rcases lt_or_ge x (w * cmin / 2) with hl | hl
  · have he : EqOn (bandKernel ρ D c cmin u w j) (fun _ => 0) (Iio (w * cmin / 2)) :=
      fun y hy => bandKernel_eq_zero_left hcmin hw hwu hy
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio n hl, iteratedDeriv_const]
    simp
  · have hr : u * cmin < x := by
      by_contra h
      exact hx ⟨hl, not_lt.mp h⟩
    have hu : 0 < u := lt_trans hw hwu
    have he : EqOn (bandKernel ρ D c cmin u w j) (fun _ => 0) (Ioi (u * cmin)) := by
      intro y hy
      have hy0 : 0 ≤ y := le_of_lt (lt_trans (by positivity) hy)
      rw [bandKernel_eq_smooth _ _ _ _ _ _ _ hy0, bandSmooth_eq_zero_right hcmin hw hwu hy]
    rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n hr, iteratedDeriv_const]
    simp

private theorem bandKernel_iteratedDeriv_eq_smooth {ρ D c cmin u w : ℝ} {j : ℕ} (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (bandKernel ρ D c cmin u w j) x =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
          ((iteratedDeriv n (bandTerm D c cmin u w j (j + 2 * a)) x : ℝ) : ℂ) := by
  have he : EqOn (bandKernel ρ D c cmin u w j) (bandSmooth ρ D c cmin u w j) (Ioi 0) :=
    fun y hy => bandKernel_eq_smooth _ _ _ _ _ _ _ (le_of_lt hy)
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n hx]
  have hfun : bandSmooth ρ D c cmin u w j = ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      (fun x => detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
        ((bandTerm D c cmin u w j (j + 2 * a) x : ℝ) : ℂ)) := by
    funext y
    simp [bandSmooth, Finset.sum_apply]
  have hT : ∀ a : ℕ, ContDiff ℝ (n : WithTop ℕ∞)
      (fun x => ((bandTerm D c cmin u w j (j + 2 * a) x : ℝ) : ℂ)) := fun a =>
    (Complex.ofRealCLM.contDiff.comp (bandTerm_contDiff _ _ _ _ _ _ _)).of_le
      (by exact_mod_cast le_top)
  rw [hfun, iteratedDeriv_sum (fun a _ => (contDiff_const.mul (hT a)).contDiffAt)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_ofReal_eq (bandTerm_contDiff _ _ _ _ _ _ _)]

private theorem bandCut_deriv_bound {cmin u w : ℝ} (hcmin : 0 < cmin) (hw : 0 < w)
    (hu : 0 < u) (huw : u / 2 ≤ w) {lam Ksc : ℝ} (hlam : (u * cmin)⁻¹ ≤ lam) (n : ℕ)
    (hKsc : ∀ i ≤ n, ∀ x, |iteratedDeriv i shortCutoff x| ≤ Ksc) :
    ∀ i ≤ n, ∀ x, |iteratedDeriv i (bandCut cmin u w) x| ≤ (Ksc * 2 ^ (n + 1)) * lam ^ i := by
  intro i hi x
  have hK0 : 0 ≤ Ksc := (abs_nonneg _).trans (hKsc 0 (Nat.zero_le _) 0)
  have hsc : ContDiff ℝ (i : WithTop ℕ∞) shortCutoff :=
    shortCutoff_contDiff.of_le (by exact_mod_cast le_top)
  have hfun : bandCut cmin u w =
      (fun x => shortCutoff ((u * cmin)⁻¹ * x)) - (fun x => shortCutoff ((w * cmin)⁻¹ * x)) := by
    funext y
    simp only [bandCut, Pi.sub_apply, div_eq_inv_mul]
  have h1 : ContDiffAt ℝ (i : WithTop ℕ∞) (fun x => shortCutoff ((u * cmin)⁻¹ * x)) x :=
    (hsc.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have h2 : ContDiffAt ℝ (i : WithTop ℕ∞) (fun x => shortCutoff ((w * cmin)⁻¹ * x)) x :=
    (hsc.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [hfun, iteratedDeriv_sub h1 h2,
    iteratedDeriv_comp_const_mul hsc, iteratedDeriv_comp_const_mul hsc]
  have hl0 : 0 ≤ lam := le_trans (by positivity) hlam
  have hw2 : (w * cmin)⁻¹ ≤ 2 * lam := by
    have : (w * cmin)⁻¹ ≤ 2 * (u * cmin)⁻¹ := by
      rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      nlinarith
    linarith
  calc |(u * cmin)⁻¹ ^ i * iteratedDeriv i shortCutoff ((u * cmin)⁻¹ * x) -
        (w * cmin)⁻¹ ^ i * iteratedDeriv i shortCutoff ((w * cmin)⁻¹ * x)|
      ≤ (u * cmin)⁻¹ ^ i * Ksc + (w * cmin)⁻¹ ^ i * Ksc := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hKsc i hi _) (by positivity)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hKsc i hi _) (by positivity)
    _ ≤ lam ^ i * Ksc + (2 * lam) ^ i * Ksc := by
        gcongr
    _ = Ksc * (1 + 2 ^ i) * lam ^ i := by rw [mul_pow]; ring
    _ ≤ (Ksc * 2 ^ (n + 1)) * lam ^ i := by
        gcongr
        have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
        have h3 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
        linarith

private theorem abs_iteratedDeriv_div_pow_le {c X lam x : ℝ} {m : ℕ} (hc : 0 < c) (hX : 0 < X)
    (hx0 : 0 ≤ x) (hxX : x ≤ X) (hm : (m : ℝ) ≤ lam * X) (i : ℕ) :
    |iteratedDeriv i (fun x => (x / c) ^ m) x| ≤ (X / c) ^ m * lam ^ i := by
  have hfun : (fun x : ℝ => (x / c) ^ m) = fun x => (c⁻¹ * x) ^ m := by
    funext y
    rw [div_eq_inv_mul]
  have hcm := iteratedDeriv_comp_const_mul (n := i) (f := fun y : ℝ => y ^ m)
    (contDiff_id.pow m) c⁻¹
  have hl0 : 0 ≤ lam := by
    by_contra h
    push Not at h
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [hfun, hcm]
  change |c⁻¹ ^ i * iteratedDeriv i (fun y : ℝ => y ^ m) (c⁻¹ * x)| ≤ _
  rw [iteratedDeriv_pow]
  by_cases him : i ≤ m
  · have hxc : 0 ≤ c⁻¹ * x := by positivity
    have hxc' : c⁻¹ * x ≤ X / c := by rw [div_eq_inv_mul]; gcongr
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c⁻¹ ^ i),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.descFactorial i : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c⁻¹ * x) ^ (m - i))]
    have hd : (m.descFactorial i : ℝ) ≤ (m : ℝ) ^ i :=
        by exact_mod_cast Nat.descFactorial_le_pow m i
    have hp : (c⁻¹ * x) ^ (m - i) ≤ (X / c) ^ (m - i) := pow_le_pow_left₀ hxc hxc' _
    have hsplit : (X / c) ^ m = (X / c) ^ (m - i) * (X / c) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel him]
    have hmi : (m : ℝ) ^ i ≤ (lam * X) ^ i := pow_le_pow_left₀ (by positivity) hm i
    calc c⁻¹ ^ i * ((m.descFactorial i : ℝ) * (c⁻¹ * x) ^ (m - i))
        ≤ c⁻¹ ^ i * ((lam * X) ^ i * (X / c) ^ (m - i)) := by
          gcongr
          exact hd.trans hmi
      _ = (X / c) ^ m * lam ^ i := by
          rw [hsplit, mul_pow, div_pow, div_pow, inv_pow]
          field_simp
  · push Not at him
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr him]
    simp only [Nat.cast_zero, zero_mul, mul_zero, abs_zero]
    positivity

private theorem abs_iteratedDeriv_exp_neg_mul_le {j : ℕ} {L lam x : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hlam : (j : ℝ) / (2 * L) ≤ lam) (i : ℕ) :
    |iteratedDeriv i (fun x : ℝ => Real.exp (-((j : ℝ) * x / (2 * L)))) x| ≤ lam ^ i := by
  have hfun : (fun x : ℝ => Real.exp (-((j : ℝ) * x / (2 * L)))) =
      fun x => Real.exp ((-((j : ℝ) / (2 * L))) * x) := by
    funext y
    congr 1
    ring
  rw [hfun, iteratedDeriv_exp_const_mul]
  simp only
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) / (2 * L))]
  have he : Real.exp (-((j : ℝ) / (2 * L)) * x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (j : ℝ) / (2 * L) * x := by positivity
    linarith
  calc ((j : ℝ) / (2 * L)) ^ i * Real.exp (-((j : ℝ) / (2 * L)) * x)
      ≤ ((j : ℝ) / (2 * L)) ^ i * 1 := by gcongr
    _ ≤ lam ^ i := by rw [mul_one]; gcongr

/-- Derivative bound for one monomial term of the band kernel on `[0, X]`. -/
private theorem bandTerm_deriv_bound {D c cmin u w : ℝ} {j m : ℕ} (hc : 0 < c)
    (hcmin : 0 < cmin) (hw : 0 < w) (hu : 0 < u) (huw : u / 2 ≤ w) (hL : 0 < logScale D)
    {lam Ksc : ℝ} (hlam1 : (u * cmin)⁻¹ ≤ lam) (hlam2 : (j : ℝ) / (2 * logScale D) ≤ lam)
    (hm : (m : ℝ) ≤ lam * (u * cmin)) (n : ℕ)
    (hKsc : ∀ i ≤ n, ∀ x, |iteratedDeriv i shortCutoff x| ≤ Ksc) {x : ℝ} (hx0 : 0 ≤ x)
    (hxX : x ≤ u * cmin) :
    |iteratedDeriv n (bandTerm D c cmin u w j m) x| ≤
      4 ^ n * (Ksc * 2 ^ (n + 1)) * ((u * cmin) / c) ^ m * lam ^ n := by
  have hX : 0 < u * cmin := by positivity
  have hl0 : 0 ≤ lam := le_trans (by positivity) hlam1
  have hK0 : 0 ≤ Ksc := (abs_nonneg _).trans (hKsc 0 (Nat.zero_le _) 0)
  have hcut := bandCut_deriv_bound hcmin hw hu huw hlam1 n hKsc
  have hcutC := bandCut_contDiff cmin u w
  have hpowC : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x / c) ^ m) := (contDiff_id.div_const c).pow m
  have hexpC : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.exp (-((j : ℝ) * x / (2 * logScale D)))) :=
    Real.contDiff_exp.comp (by fun_prop)
  have hinner : ∀ i ≤ n, |iteratedDeriv i (fun y => bandCut cmin u w y * (y / c) ^ m) x| ≤
      (2 ^ n * (Ksc * 2 ^ (n + 1)) * ((u * cmin) / c) ^ m) * lam ^ i := by
    intro i hi
    have h := abs_iteratedDeriv_mul_le_pow hcutC hpowC x i hl0 (by positivity)
      (fun k hk => hcut k (hk.trans hi) x)
      (fun k _ => abs_iteratedDeriv_div_pow_le hc hX hx0 hxX hm k)
    refine h.trans ?_
    have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    have hA : 0 ≤ Ksc * 2 ^ (n + 1) * ((u * cmin) / c) ^ m * lam ^ i := by positivity
    nlinarith
  have h := abs_iteratedDeriv_mul_le_pow (hcutC.mul hpowC) hexpC x n hl0 (by positivity)
    hinner (fun k _ => by rw [one_mul]; exact abs_iteratedDeriv_exp_neg_mul_le hL hx0
                                        hlam2 k)
  unfold bandTerm
  refine h.trans (le_of_eq ?_)
  rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  ring

/-- All derivatives of the band kernel, bounded through its monomial expansion. -/
private theorem bandKernel_deriv_bound {ρ D c cmin u w : ℝ} {j : ℕ} (hc : 0 < c)
    (hcmin : 0 < cmin) (hw : 0 < w) (hwu : w < u) (huw : u / 2 ≤ w) (hL : 0 < logScale D)
    {lam Ksc Rb : ℝ} (hlam1 : (u * cmin)⁻¹ ≤ lam) (hlam2 : (j : ℝ) / (2 * logScale D) ≤ lam)
    (hm : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ((j + 2 * a : ℕ) : ℝ) ≤ lam * (u * cmin))
    (hR : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ((u * cmin) / c) ^ (j + 2 * a) ≤ Rb)
    (n : ℕ) (hKsc : ∀ i ≤ n, ∀ x, |iteratedDeriv i shortCutoff x| ≤ Ksc) (x : ℝ) :
    ‖iteratedDeriv n (bandKernel ρ D c cmin u w j) x‖ ≤
      (∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
        (4 ^ n * (Ksc * 2 ^ (n + 1)) * Rb * lam ^ n) := by
  have hu : 0 < u := lt_trans hw hwu
  have hl0 : 0 ≤ lam := le_trans (by positivity) hlam1
  have hK0 : 0 ≤ Ksc := (abs_nonneg _).trans (hKsc 0 (Nat.zero_le _) 0)
  have hRb : 0 ≤ Rb := le_trans (by positivity) (hR 0 (by simp))
  have hS : 0 ≤ ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ :=
    Finset.sum_nonneg fun a _ => norm_nonneg _
  by_cases hx : x ∈ Icc (w * cmin / 2) (u * cmin)
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    rw [bandKernel_iteratedDeriv_eq_smooth n hx0, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (bandTerm_deriv_bound hc hcmin hw hu huw hL hlam1 hlam2 (hm a ha) n hKsc
      hx0.le hx.2).trans ?_
    have := hR a ha
    gcongr
  · rw [bandKernel_iteratedDeriv_eq_zero hcmin hw hwu n hx, norm_zero]
    positivity

/-- The Fourier majorant of the band kernel, in terms of its coefficient mass `S`. -/
private theorem norm_fourierTransform_bandKernel_le_of_mass {ρ D c cmin u w : ℝ} {j : ℕ} {t : ℝ}
    (ht : t ≠ 0)
    (hcpos : 0 < c) (hcmpos : 0 < cmin) (hw : 0 < w) (hwu : w < u) (huw : u / 2 ≤ w)
    (hLpos : 0 < logScale D) (hj1 : (1 : ℝ) ≤ j) (hXL : u * cmin ≤ logScale D)
    (hdeg : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ((j + 2 * a : ℕ) : ℝ) ≤ 2 * j)
    {Rb : ℝ} (hR : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ((u * cmin) / c) ^ (j + 2 * a) ≤ Rb)
    {K0 : ℝ} (hK0 : ∀ i ≤ 67, ∀ x, |iteratedDeriv i shortCutoff x| ≤ K0) :
    ‖fourierTransform (fun x => bandKernel ρ D c cmin u w j x) t‖ ≤
      (4 ^ 0 * (K0 * 2 ^ (0 + 1)) + 4 ^ 67 * (K0 * 2 ^ (67 + 1))) *
        ((∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
          ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
          Rb * (u * cmin)) * min 1 ((2 * j / (u * cmin) / |t|) ^ 67) := by
  have hu : 0 < u := lt_trans hw hwu
  have hX : 0 < u * cmin := by positivity
  have hK00 : 0 ≤ K0 := (abs_nonneg _).trans (hK0 0 (Nat.zero_le _) 0)
  have hRb0 : 0 ≤ Rb := le_trans (by positivity) (hR 0 (by simp))
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 2 * j / (u * cmin) := ⟨_, rfl⟩
  rw [← hlamdef]
  have hlamX : lam * (u * cmin) = 2 * j := by rw [hlamdef]; field_simp
  have hlam1 : (u * cmin)⁻¹ ≤ lam := by
    rw [hlamdef, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hX.le
  have hlam2 : (j : ℝ) / (2 * logScale D) ≤ lam := by
    rw [hlamdef, div_le_div_iff₀ (by positivity) hX]
    nlinarith
  have hl0 : 0 ≤ lam := le_trans (by positivity) hlam1
  have hm : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ((j + 2 * a : ℕ) : ℝ) ≤ lam * (u * cmin) := fun a ha => by
    rw [hlamX]; exact hdeg a ha
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ := ⟨_, rfl⟩
  rw [← hSdef]
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg fun a _ => norm_nonneg _
  have hb : ∀ n ≤ 67, ∀ x, ‖iteratedDeriv n (bandKernel ρ D c cmin u w j) x‖ ≤
      S * (4 ^ n * (K0 * 2 ^ (n + 1)) * Rb * lam ^ n) := fun n hn x => by
    rw [hSdef]
    exact bandKernel_deriv_bound hcpos hcmpos hw hwu huw hLpos hlam1 hlam2 hm hR n
      (fun i hi => hK0 i (hi.trans hn)) x
  have hkC := contDiff_bandKernel (ρ := ρ) (D := D) (c := c) (j := j) hcmpos hw hwu
  have hvan : ∀ n x, x ∉ Icc (w * cmin / 2) (u * cmin) →
      iteratedDeriv n (bandKernel ρ D c cmin u w j) x = 0 := fun n x hx =>
    bandKernel_iteratedDeriv_eq_zero hcmpos hw hwu n hx
  have hks : HasCompactSupport (bandKernel ρ D c cmin u w j) :=
    HasCompactSupport.intro isCompact_Icc (fun x hx => by simpa using hvan 0 x hx)
  have hle : w * cmin / 2 ≤ u * cmin := by nlinarith
  have hlen : u * cmin - w * cmin / 2 ≤ u * cmin := by nlinarith
  have hF0 := norm_fourierTransform_le_of_support hle (fun x hx => by simpa using hvan 0 x hx)
    (fun x => by simpa using hb 0 (by norm_num) x) t
  have hF67 := norm_fourierTransform_le_of_support hle (hvan 67) (hb 67 le_rfl) t
  rw [fourierTransform_iteratedDeriv_eq hkC hks 67 t, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hF67
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hFeq : ‖fourierTransform (fun x => bandKernel ρ D c cmin u w j x) t‖ =
      ‖fourierTransform (bandKernel ρ D c cmin u w j) t‖ := rfl
  rw [hFeq]
  obtain ⟨F, hFdef⟩ : ∃ F, F = ‖fourierTransform (bandKernel ρ D c cmin u w j) t‖ := ⟨_, rfl⟩
  rw [← hFdef] at hF0 hF67 ⊢
  obtain ⟨Kmax, hKmax⟩ : ∃ K : ℝ, K = 4 ^ 0 * (K0 * 2 ^ (0 + 1)) + 4 ^ 67 * (K0 * 2 ^ (67 + 1)) :=
    ⟨_, rfl⟩
  rw [← hKmax]
  have hZ0 : 0 ≤ S * Rb * (u * cmin) := by positivity
  have hKa : (4 : ℝ) ^ 0 * (K0 * 2 ^ (0 + 1)) ≤ Kmax := by
    rw [hKmax]
    have : 0 ≤ (4 : ℝ) ^ 67 * (K0 * 2 ^ (67 + 1)) := by positivity
    linarith
  have hKb : (4 : ℝ) ^ 67 * (K0 * 2 ^ (67 + 1)) ≤ Kmax := by
    rw [hKmax]
    have : 0 ≤ (4 : ℝ) ^ 0 * (K0 * 2 ^ (0 + 1)) := by positivity
    linarith
  have h1 : F ≤ Kmax * (S * Rb * (u * cmin)) * 1 := by
    refine hF0.trans ?_
    calc S * (K0 * 2 * Rb) * (u * cmin - w * cmin / 2)
        ≤ S * (K0 * 2 * Rb) * (u * cmin) := by gcongr
      _ = (4 ^ 0 * (K0 * 2 ^ (0 + 1))) * (S * Rb * (u * cmin)) := by ring
      _ ≤ Kmax * (S * Rb * (u * cmin)) * 1 := by rw [mul_one]; gcongr
  have h2 : F ≤ Kmax * (S * Rb * (u * cmin)) * (lam / |t|) ^ 67 := by
    have ht67 : 0 < |t| ^ 67 := by positivity
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ ht67, mul_comm F]
    refine hF67.trans ?_
    calc S * (4 ^ 67 * (K0 * 2 ^ (67 + 1)) * Rb * lam ^ 67) * (u * cmin - w * cmin / 2)
        ≤ S * (4 ^ 67 * (K0 * 2 ^ (67 + 1)) * Rb * lam ^ 67) * (u * cmin) := by gcongr
      _ = (4 ^ 67 * (K0 * 2 ^ (67 + 1))) * (S * Rb * (u * cmin)) * lam ^ 67 := by ring
      _ ≤ Kmax * (S * Rb * (u * cmin)) * lam ^ 67 := by gcongr
  rw [mul_min_of_nonneg _ _ (by rw [hKmax]; positivity)]
  exact le_min h1 h2

/-- Band Fourier decay.

Fix `f`, `0 < a_e < a₀ < a₁ < a_f`, `0 < ρ ≤ ϱ`. There are `D₀` and a constant `C > 0` (used both as
the implied constant and inside the minimum) such that for `D ≥ D₀`, `J₀(f) ≤ j ≤ L/32`,
`y ∈ [a_e, a_f]`, `u/2 ≤ w < u ≤ b`, `w c_- ≥ 1` and real `t ≠ 0`, the Fourier transform of the
band kernel `k_c` (with `c = c_f(D, y)`, `c_- = c_f(D, a₀)`) satisfies
`|k̂_c(t)| ≤ C u c_- e^{a_ρ j} u^j min {1, (C j / (u c_- |t|))^67}`. -/
theorem norm_fourierTransform_bandKernel_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (ρ : ℝ) (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ y : ℝ, y ∈ Set.Icc ae af →
        ∀ u w : ℝ, u / 2 ≤ w → w < u → u ≤ bandTop → 1 ≤ w * lowerLogScale f D a₀ →
          ∀ t : ℝ, t ≠ 0 →
            ‖fourierTransform
                (fun x => bandKernel ρ D (logConductor f D y) (lowerLogScale f D a₀) u w j x) t‖ ≤
              C * (u * lowerLogScale f D a₀ * Real.exp (coefficientCost ρ * j) * u ^ j *
                min 1 ((C * (j : ℝ) / (u * lowerLogScale f D a₀ * |t|)) ^ 67)) := by
  obtain ⟨D₁, C₁, hscale⟩ := logConductor_sub_logScale_le f (ae := ae) (af := af) hae
  obtain ⟨De, hcoef⟩ := sum_coefficientEnvelope_le f hae (by linarith : ae ≤ af)
  obtain ⟨C₀, hC₀, hC₀b⟩ := hcoef 0 hρ hρϱ
  obtain ⟨K0, hK00, hK0⟩ := shortCutoff_deriv_bound 67
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |C₁| + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg C₁]
  obtain ⟨Kmax, hKmax⟩ : ∃ K : ℝ, K = 4 ^ 0 * (K0 * 2 ^ (0 + 1)) + 4 ^ 67 * (K0 * 2 ^ (67 + 1)) :=
    ⟨_, rfl⟩
  have hKm0 : 0 ≤ Kmax := by rw [hKmax]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Kmax * C₀ * Real.exp A + 2 := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := by
    have : 0 ≤ Kmax * C₀ * Real.exp A := by positivity
    linarith
  refine ⟨max (max D₁ De) (Real.exp (8 * A)), C, by linarith, ?_⟩
  intro D hD j hj hjL y hy u w huw hwu hub hwc t ht
  have hD1 : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDe : De ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDA : Real.exp (8 * A) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDA
  have hDgt1 : 1 < D := by
    have := Real.add_one_lt_exp (x := 8 * A) (by linarith)
    linarith
  have hL8 : 8 * A ≤ logScale D := by
    unfold logScale
    rw [← Real.log_exp (8 * A)]
    exact Real.log_le_log (Real.exp_pos _) hDA
  have hya₀ : a₀ ∈ Icc ae af := ⟨hea₀.le, by linarith⟩
  have hcL : |logConductor f D y - logScale D| ≤ A :=
    le_trans (hscale D hD1 y hy) (by rw [hA]; linarith [le_abs_self C₁])
  have hcmL : |lowerLogScale f D a₀ - logScale D| ≤ A :=
    le_trans (hscale D hD1 a₀ hya₀) (by rw [hA]; linarith [le_abs_self C₁])
  have hdeg := cast_add_two_mul_degreeCutoff_le hDgt1 hjL hρ hρϱ
  have hcoefS := hC₀b D hDe j hj hjL
  have hcenv : ∀ a : ℕ, ‖detectorMonomialCoeff ρ j a
      (((modelShift D j : ℝ) : ℂ) * ((logConductor f D y : ℝ) : ℂ) - (j : ℂ))‖ ≤
        coefficientEnvelope f ρ D ae af j a 0 := by
    intro a
    have h := norm_iteratedDeriv_detectorMonomialCoeff_le_envelope f hDpos hae ρ j a 0 hy
    rw [iteratedDeriv_zero] at h
    convert h using 3
    unfold conductorDisplacement
    push_cast
    ring
  have hj1 : (1 : ℝ) ≤ j := by
    have : 1 ≤ initialDerivativeOrder f := by unfold initialDerivativeOrder; omega
    exact_mod_cast le_trans this hj
  generalize logConductor f D y = c at hcL hcenv ⊢
  generalize lowerLogScale f D a₀ = cmin at hcmL hwc ⊢
  have hLpos : 0 < logScale D := by linarith
  have hc_lo : 7 * logScale D / 8 ≤ c := by linarith [(abs_le.mp hcL).1]
  have hcm_lo : 7 * logScale D / 8 ≤ cmin := by linarith [(abs_le.mp hcmL).1]
  have hcm_hi : cmin ≤ 9 * logScale D / 8 := by linarith [(abs_le.mp hcmL).2]
  have hcm_c : cmin ≤ c + 2 * A := by linarith [(abs_le.mp hcmL).2, (abs_le.mp hcL).1]
  have hcpos : 0 < c := by linarith
  have hcmpos : 0 < cmin := by linarith
  have hw : 0 < w := by
    by_contra hw
    push Not at hw
    have : w * cmin ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw hcmpos.le
    linarith
  have hu : 0 < u := lt_trans hw hwu
  have hu16 : u ≤ 1 / 16 := by simpa [bandTop] using hub
  have hX : 0 < u * cmin := by positivity
  have hXL : u * cmin ≤ logScale D := by
    have := mul_le_mul hu16 hcm_hi hcmpos.le (by norm_num)
    linarith
  have hϱ : orderFraction ≤ 1 / 2 := by unfold orderFraction; norm_num
  have hdeg2 : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ((j + 2 * a : ℕ) : ℝ) ≤ 2 * j ∧ ((j + 2 * a : ℕ) : ℝ) ≤ logScale D / 16 ∧ j ≤ j + 2 * a := by
    intro a ha
    have ha' : a ≤ degreeCutoff ρ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hle : ((j + 2 * a : ℕ) : ℝ) ≤ ((j + 2 * degreeCutoff ρ j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + 2 * a ≤ j + 2 * degreeCutoff ρ j)
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have h2 : (1 + 2 * ρ) * (j : ℝ) ≤ 2 * j :=
      mul_le_mul_of_nonneg_right (by linarith) hj0
    refine ⟨le_trans hle (le_trans hdeg.1 h2), by linarith [hdeg.1, hdeg.2], by omega⟩
  have hR : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ((u * cmin) / c) ^ (j + 2 * a) ≤ u ^ j * Real.exp A := by
    intro a ha
    obtain ⟨_, hmL, hjm⟩ := hdeg2 a ha
    have hsplit : ((u * cmin) / c) ^ (j + 2 * a) = u ^ (j + 2 * a) * (cmin / c) ^ (j + 2 * a) := by
      rw [mul_div_assoc, mul_pow]
    rw [hsplit]
    have hum : u ^ (j + 2 * a) ≤ u ^ j := pow_le_pow_of_le_one hu.le (by linarith) hjm
    have hratio : cmin / c ≤ Real.exp (2 * A / c) := by
      have h1 : cmin / c ≤ 2 * A / c + 1 := by
        rw [div_add_one hcpos.ne', div_le_div_iff_of_pos_right hcpos]
        linarith
      exact h1.trans (Real.add_one_le_exp _)
    have hmc : ((j + 2 * a : ℕ) : ℝ) * (2 * A / c) ≤ logScale D / 16 * (2 * A / c) :=
      mul_le_mul_of_nonneg_right hmL (by positivity)
    have hc' : logScale D / 16 * (2 * A / c) ≤ A := by
      rw [mul_div_assoc', div_le_iff₀ hcpos]
      have := mul_le_mul_of_nonneg_left hc_lo (by linarith : (0 : ℝ) ≤ A)
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ A) hLpos.le
      linarith
    have hpow : (cmin / c) ^ (j + 2 * a) ≤ Real.exp A := by
      calc (cmin / c) ^ (j + 2 * a) ≤ Real.exp (2 * A / c) ^ (j + 2 * a) :=
            pow_le_pow_left₀ (by positivity) hratio _
        _ = Real.exp (((j + 2 * a : ℕ) : ℝ) * (2 * A / c)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp A := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hum hpow (by positivity) (by positivity)
  have hcore := norm_fourierTransform_bandKernel_le_of_mass (ρ := ρ) (D := D) ht hcpos hcmpos
      hw hwu huw
    hLpos hj1 hXL (fun a ha => (hdeg2 a ha).1) hR hK0
  rw [← hKmax] at hcore
  have hSb : (∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) ≤
        C₀ * Real.exp (coefficientCost ρ * j) :=
    le_trans (Finset.sum_le_sum fun a _ => hcenv a) hcoefS
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖ :=
    Finset.sum_nonneg fun a _ => norm_nonneg _
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hE0 : 0 ≤ Real.exp (coefficientCost ρ * j) := (Real.exp_pos _).le
  have hlamt : 2 * (j : ℝ) / (u * cmin) / |t| ≤ C * (j : ℝ) / (u * cmin * |t|) := by
    rw [div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ j := by positivity
    exact mul_le_mul_of_nonneg_right hC2 this
  have hminle : min 1 ((2 * (j : ℝ) / (u * cmin) / |t|) ^ 67) ≤
      min 1 ((C * (j : ℝ) / (u * cmin * |t|)) ^ 67) :=
    min_le_min_left _ (pow_le_pow_left₀ (by positivity) hlamt 67)
  have hZb : Kmax * ((∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
        (u ^ j * Real.exp A) * (u * cmin)) ≤
      C * (u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j) := by
    have hX0 : 0 ≤ u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j := by positivity
    calc Kmax * ((∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
          ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
            (u ^ j * Real.exp A) * (u * cmin))
        ≤ Kmax * ((C₀ * Real.exp (coefficientCost ρ * j)) * (u ^ j * Real.exp A) * (u * cmin)) := by
          gcongr
      _ = (Kmax * C₀ * Real.exp A) * (u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j) := by
          ring
      _ ≤ C * (u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j) := by
          gcongr
          rw [hCdef]
          linarith
  calc ‖fourierTransform (fun x => bandKernel ρ D c cmin u w j x) t‖
      ≤ Kmax * ((∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
          ‖detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ))‖) *
            (u ^ j * Real.exp A) * (u * cmin)) *
          min 1 ((2 * (j : ℝ) / (u * cmin) / |t|) ^ 67) := hcore
    _ ≤ C * (u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j) *
          min 1 ((C * (j : ℝ) / (u * cmin * |t|)) ^ 67) := by
        gcongr
    _ = C * (u * cmin * Real.exp (coefficientCost ρ * j) * u ^ j *
          min 1 ((C * (j : ℝ) / (u * cmin * |t|)) ^ 67)) := by ring

end AnalyticRankExpDecay

end
