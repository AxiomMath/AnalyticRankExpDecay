module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Detector.BandTail
import AnalyticRankExpDecay.Detector.CompletedNorm
import AnalyticRankExpDecay.Detector.HeatReflection
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.PositiveHalfMellin
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The short-monomial weighted norm

The shortest monomial piece is
`R_{v,m}(Δ) = ∫_1^∞ η(log w / (v c_-)) (log w / c_Δ)^m B_Δ(w) dw / w`, with the short cutoff
`η(u) = 1 - ρ(2|u| - 1)`. On the matching parity `ε_Δ = (-1)^m` the reflection of the heat sum
folds it into `½ ∫_ℝ η(x/B) (x/c_Δ)^m B_Δ(e^x) dx` (`B = v c_-`), and Fourier inversion against the
completion on the line `Re = α` writes this as `(2π)⁻¹ ∫ Λ*_{f,Δ}(α - it) J(t) dt`. Four
integrations by parts bound the kernel `J` by a rational majorant in `t`, uniformly in `Δ`; a
Minkowski inequality over the family and the mean-square bound for the completion on the line
(`Detector/CompletedNorm`) give the estimate.

## Main results

* `exists_norm_fourier_shortCutoffMonomial_le`: the Fourier transform of `u ↦ η(u) u^m` on
  `|Re s| ≤ 1` is bounded by `C` and by `C (1 + m)^4 / ‖s‖^4`.
* `shortMonomial_weightedNorm_le`:
  `‖R_{v,m}‖_{2,Φ} ≤ C √D L (1 + m) v^m (1 + (1 + m)/(v c_-))²`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 10.2 (the shortest interval).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

private lemma shortCutoff_eq_sub_sub (u : ℝ) :
    shortCutoff u = 1 - Real.smoothTransition (2 * u - 1) - Real.smoothTransition (-2 * u - 1) := by
  unfold shortCutoff detectorCutoff
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, Real.smoothTransition.zero_of_nonpos (show -2 * u - 1 ≤ 0 by linarith)]
    ring
  · rw [abs_of_neg hu, Real.smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith)]
    ring_nf

lemma shortCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) shortCutoff := by
  have : shortCutoff = fun u => 1 - Real.smoothTransition (2 * u - 1) - Real.smoothTransition
      (-2 * u - 1) :=
    funext shortCutoff_eq_sub_sub
  rw [this]
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  fun_prop

lemma shortCutoff_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : shortCutoff u = 0 := by
  unfold shortCutoff detectorCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma shortCutoff_mem_unitInterval (u : ℝ) : 0 ≤ shortCutoff u ∧ shortCutoff u ≤ 1 := by
  unfold shortCutoff detectorCutoff
  exact ⟨by linarith [Real.smoothTransition.le_one (2 * |u| - 1)],
    by linarith [Real.smoothTransition.nonneg (2 * |u| - 1)]⟩

private lemma support_shortCutoff_subset : Function.support shortCutoff ⊆ Ioo (-1) 1 := by
  intro u hu
  by_contra h
  apply hu
  apply shortCutoff_eq_zero_of_one_le_abs
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma shortCutoff_hasCompactSupport : HasCompactSupport shortCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_shortCutoff_subset.trans Ioo_subset_Icc_self)

/-- The kernel test function `φ_m(u) = η(u) u^m`, complex valued. -/
noncomputable def shortCutoffMonomial (m : ℕ) (u : ℝ) : ℂ := ((shortCutoff u * u ^ m : ℝ) : ℂ)

private lemma shortCutoffMonomial_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
    (shortCutoffMonomial m) := by
  unfold shortCutoffMonomial
  have := shortCutoff_contDiff
  exact Complex.ofRealCLM.contDiff.comp (this.mul (contDiff_id.pow m))

private lemma support_shortCutoffMonomial_subset (m : ℕ) : Function.support
    (shortCutoffMonomial m) ⊆ Ioo (-1) 1 := by
  intro u hu
  apply support_shortCutoff_subset
  intro h
  apply hu
  simp [shortCutoffMonomial, h]

private lemma tsupport_shortCutoffMonomial_subset (m : ℕ) : tsupport (shortCutoffMonomial m) ⊆ Icc
    (-1) 1 :=
  (closure_mono (support_shortCutoffMonomial_subset m)).trans (by rw [closure_Ioo (by norm_num)])

private lemma shortCutoffMonomial_hasCompactSupport (m : ℕ) : HasCompactSupport
    (shortCutoffMonomial m) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_shortCutoffMonomial_subset m).trans Ioo_subset_Icc_self)

/-- Iterated derivatives of a compactly supported function keep the support. -/
private lemma iteratedDeriv_eq_zero_of_not_mem {f : ℝ → ℂ} {K : Set ℝ} (hK : tsupport f ⊆ K) (n : ℕ)
    {x : ℝ} (hx : x ∉ K) : iteratedDeriv n f x = 0 := by
  have : x ∉ tsupport f := fun h => hx (hK h)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have h2 : x ∉ tsupport (iteratedFDeriv ℝ n f) := fun h => this
      (tsupport_iteratedFDeriv_subset n h)
  rw [image_eq_zero_of_notMem_tsupport h2]
  simp

private lemma hasCompactSupport_iteratedDeriv {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- One integration by parts against `e^{su}`. -/
private lemma integral_mul_cexp_eq_deriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) {s : ℂ} (hs : s ≠ 0) :
    ∫ u, φ u * Complex.exp (s * u) = -(1 / s) * ∫ u, deriv φ u * Complex.exp (s * u) := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (s * u) / s) (Complex.exp (s * x)) x := by
    intro x
    have h1 := ((hasDerivAt_id (x : ℂ)).const_mul s).cexp
    have h2 := (h1.comp_ofReal).div_const s
    convert h2 using 1
    · funext u; simp
    · simp only [id, mul_one]; field_simp
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hE : Continuous (fun u : ℝ => Complex.exp (s * u)) := by fun_prop
  have hi1 : Integrable (φ * fun u : ℝ => Complex.exp (s * u)) :=
    (hφ.continuous.mul hE).integrable_of_hasCompactSupport (hc.mul_right)
  have hi2 : Integrable (deriv φ * fun u : ℝ => Complex.exp (s * u) / s) :=
    (hcont.mul (hE.div_const s)).integrable_of_hasCompactSupport (hc.deriv.mul_right)
  have hi3 : Integrable (φ * fun u : ℝ => Complex.exp (s * u) / s) :=
    (hφ.continuous.mul (hE.div_const s)).integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hd x)
      (fun x _ => hv x) hi1 hi2 hi3
  rw [this]
  simp_rw [mul_div_assoc', div_eq_mul_inv]
  rw [integral_mul_const]
  ring

private lemma integral_mul_cexp_eq_iteratedDeriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) {s : ℂ}
    (hs : s ≠ 0) (k : ℕ) :
    ∫ u, φ u * Complex.exp (s * u) = (-(1 / s)) ^ k * ∫ u, iteratedDeriv k φ u * Complex.exp
        (s * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, iteratedDeriv_succ]
    have h1 : ContDiff ℝ 1 (iteratedDeriv k φ) := by
      rw [iteratedDeriv_eq_iterate]; exact (ContDiff.iterate_deriv k hφ).of_le
          (by exact_mod_cast le_top)
    have h2 : HasCompactSupport (iteratedDeriv k φ) := hasCompactSupport_iteratedDeriv hc k
    rw [integral_mul_cexp_eq_deriv h1 h2 hs]
    ring

private noncomputable def cutoffMonomial (m : ℕ) (u : ℝ) : ℝ := shortCutoff u * u ^ m

private lemma exists_norm_iteratedDeriv_shortCutoff_le (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ u, ‖iteratedDeriv i shortCutoff u‖ ≤ M := by
  have hc : Continuous (iteratedDeriv i shortCutoff) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv i shortCutoff_contDiff).continuous
  have hs : HasCompactSupport (iteratedDeriv i shortCutoff) := by
    induction i with
    | zero => simpa using shortCutoff_hasCompactSupport
    | succ k ih =>
      rw [iteratedDeriv_succ]; exact (ih (by
        rw [iteratedDeriv_eq_iterate]
        exact (ContDiff.iterate_deriv k shortCutoff_contDiff).continuous)).deriv
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩

private lemma norm_iteratedDeriv_pow_le (m j : ℕ) (hj : j ≤ 4) {u : ℝ} (hu : |u| ≤ 1) :
    ‖iteratedDeriv j (fun u : ℝ => u ^ m) u‖ ≤ (4 * (1 + (m : ℝ))) ^ 4 := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow, Finset.abs_prod]
  have h1 : |u| ^ (m - j) ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
  have h2 : ∏ i ∈ Finset.range j, |(m : ℝ) - i| ≤ (4 * (1 + (m : ℝ))) ^ j := by
    calc ∏ i ∈ Finset.range j, |(m : ℝ) - i| ≤ ∏ _i ∈ Finset.range j, (4 * (1 + (m : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => ?_)
          have hi' : (i : ℝ) ≤ 4 := by
            have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ 4)
          rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i),
            (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have h3 : (4 * (1 + (m : ℝ))) ^ j ≤ (4 * (1 + (m : ℝ))) ^ 4 :=
    pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hj
  calc (∏ i ∈ Finset.range j, |(m : ℝ) - i|) * |u| ^ (m - j)
      ≤ (4 * (1 + (m : ℝ))) ^ j * 1 :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact h3

private lemma exists_norm_iteratedDeriv_four_cutoffMonomial_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℕ) (u : ℝ),
    ‖iteratedDeriv 4 (cutoffMonomial m) u‖ ≤ M * (1 + (m : ℝ)) ^ 4 := by
  choose Mi hMi0 hMi using exists_norm_iteratedDeriv_shortCutoff_le
  refine ⟨(∑ i ∈ Finset.range 5, (Nat.choose 4 i : ℝ) * Mi i) * 256, by
    apply mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hMi0 i))
        (by norm_num),
    ?_⟩
  intro m u
  by_cases hu : |u| ≤ 1
  · have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := 4)
      shortCutoff_contDiff (contDiff_id.pow m) u (WithTop.coe_le_coe.mpr le_top)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
    have hg : cutoffMonomial m = fun y => shortCutoff y * id y ^ m := rfl
    rw [hg]
    refine hL.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi4 : 4 - i ≤ 4 := Nat.sub_le 4 i
    have hp := norm_iteratedDeriv_pow_le m (4 - i) hi4 hu
    have hpe : (fun y : ℝ => id y ^ m) = fun y : ℝ => y ^ m := rfl
    rw [hpe]
    have : (4 * (1 + (m : ℝ))) ^ 4 = 256 * (1 + (m : ℝ)) ^ 4 := by ring
    rw [this] at hp
    calc (Nat.choose 4 i : ℝ) * ‖iteratedDeriv i shortCutoff u‖ *
        ‖iteratedDeriv (4 - i) (fun y : ℝ => y ^ m) u‖
        ≤ (Nat.choose 4 i : ℝ) * Mi i * (256 * (1 + (m : ℝ)) ^ 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hMi i u) (by positivity)) hp
            (norm_nonneg _) (mul_nonneg (by positivity) (hMi0 i))
      _ = _ := by ring
  · have hz : iteratedDeriv 4 (cutoffMonomial m) u = 0 := by
      have hsupp : tsupport (cutoffMonomial m) ⊆ Icc (-1) 1 := by
        refine (closure_mono ?_).trans (by rw [closure_Ioo (show (-1:ℝ) ≠ 1 by norm_num)])
        intro y hy
        apply support_shortCutoff_subset
        intro h; apply hy; simp [cutoffMonomial, h]
      have hx : u ∉ Icc (-1:ℝ) 1 := by
        intro h; apply hu; rw [abs_le]; exact ⟨h.1, h.2⟩
      have : u ∉ tsupport (cutoffMonomial m) := fun h => hx (hsupp h)
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have h2 : u ∉ tsupport (iteratedFDeriv ℝ 4 (cutoffMonomial m)) :=
        fun h => this (tsupport_iteratedFDeriv_subset 4 h)
      rw [image_eq_zero_of_notMem_tsupport h2]
      simp
    rw [hz, norm_zero]
    apply mul_nonneg
    · apply mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
        (hMi0 i)) (by norm_num)
    · positivity

private lemma norm_integral_mul_cexp_le_of_support_Icc {F : ℝ → ℂ} {A : ℝ}
    (hF0 : ∀ u, u ∉ Icc (-1 : ℝ) 1 → F u = 0)
    (hFA : ∀ u ∈ Icc (-1 : ℝ) 1, ‖F u‖ ≤ A) {s : ℂ} (hs : |s.re| ≤ 1) :
    ‖∫ u, F u * Complex.exp (s * u)‖ ≤ 2 * Real.exp 1 * A := by
  have heq : ∫ u, F u * Complex.exp (s * u) = ∫ u in Icc (-1:ℝ) 1, F u * Complex.exp (s * u) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu; rw [hF0 u hu, zero_mul]
  rw [heq]
  have hb : ∀ u ∈ Icc (-1:ℝ) 1, ‖F u * Complex.exp (s * u)‖ ≤ A * Real.exp 1 := by
    intro u hu
    rw [norm_mul, Complex.norm_exp]
    have hre : (s * (u : ℂ)).re = s.re * u := by simp
    rw [hre]
    have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
    have : s.re * u ≤ 1 := by
      have := abs_mul s.re u
      have h2 : |s.re * u| ≤ 1 := by rw [this]; nlinarith [abs_nonneg s.re, abs_nonneg u]
      exact (le_abs_self _).trans h2
    exact mul_le_mul (hFA u hu) (Real.exp_le_exp.mpr this) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hFA u hu))
  have := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Icc_lt_top (a := (-1:ℝ)) (b := 1)) hb
  rw [Real.volume_real_Icc_of_le (by norm_num)] at this
  linarith

lemma exists_norm_fourier_shortCutoffMonomial_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (s : ℂ), |s.re| ≤ 1 →
    ‖∫ u, shortCutoffMonomial m u * Complex.exp (s * u)‖ ≤ C ∧
      ‖s‖ ^ 4 * ‖∫ u, shortCutoffMonomial m u * Complex.exp (s * u)‖ ≤ C * (1 + (m : ℝ)) ^ 4 := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_iteratedDeriv_four_cutoffMonomial_le
  refine ⟨2 * Real.exp 1 * (1 + M), by positivity, ?_⟩
  intro m s hs
  have hphi0 : ∀ u, u ∉ Icc (-1:ℝ) 1 → shortCutoffMonomial m u = 0 := by
    intro u hu
    by_contra h
    exact hu (Ioo_subset_Icc_self (support_shortCutoffMonomial_subset m h))
  constructor
  · refine (norm_integral_mul_cexp_le_of_support_Icc hphi0 (A := 1) ?_ hs).trans ?_
    · intro u hu
      simp only [shortCutoffMonomial, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
      have h1 := shortCutoff_mem_unitInterval u
      have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      rw [abs_of_nonneg h1.1]
      exact (mul_le_mul h1.2 (pow_le_one₀ (abs_nonneg u) hu') (by positivity) zero_le_one).trans
        (mul_one 1).le
    · nlinarith [Real.exp_pos 1]
  · by_cases hs0 : s = 0
    · subst hs0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        Complex.exp_zero, mul_one]
      positivity
    rw [integral_mul_cexp_eq_iteratedDeriv (shortCutoffMonomial_contDiff m)
        (shortCutoffMonomial_hasCompactSupport m) hs0 4, norm_mul, norm_pow, norm_neg,
      norm_div, norm_one]
    have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
    have hD : iteratedDeriv 4 (shortCutoffMonomial m) = fun u =>
        ((iteratedDeriv 4 (cutoffMonomial m) u : ℝ) : ℂ) := by
      have := iteratedDeriv_ofReal_comp (cutoffMonomial m) 4
      exact this
    have hb := norm_integral_mul_cexp_le_of_support_Icc
        (F := iteratedDeriv 4 (shortCutoffMonomial m)) (A := M * (1 + (m:ℝ)) ^ 4)
      (fun u hu => iteratedDeriv_eq_zero_of_not_mem (tsupport_shortCutoffMonomial_subset m) 4 hu)
      (fun u _ => by rw [hD]; simp only [Complex.norm_real]; exact hM m u) hs
    calc ‖s‖ ^ 4 * ((1 / ‖s‖) ^ 4 * ‖∫ u, iteratedDeriv 4 (shortCutoffMonomial m) u * Complex.exp
        (s * u)‖)
        = ‖∫ u, iteratedDeriv 4 (shortCutoffMonomial m) u * Complex.exp (s * u)‖ := by
          field_simp
      _ ≤ 2 * Real.exp 1 * (M * (1 + (m:ℝ)) ^ 4) := hb
      _ ≤ _ := by
        have : 0 ≤ (1 + (m:ℝ)) ^ 4 := by positivity
        nlinarith [Real.exp_pos 1]

lemma rational_weight_le {T : ℝ} (hT : 0 < T) (t : ℝ) :
    T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2 ≤ 4 * (1 + T) ^ 2 * (1 + (t / T) ^ 2)⁻¹ := by
  set a := |t| with ha
  have ha0 : 0 ≤ a := abs_nonneg t
  have ht4 : t ^ 4 = a ^ 4 := by rw [ha, ← abs_pow, abs_of_nonneg (by positivity)]
  have ht2 : (t / T) ^ 2 = a ^ 2 / T ^ 2 := by rw [ha, div_pow, sq_abs]
  rw [ht4, ht2]
  have hT2 : 0 < T ^ 2 := by positivity
  have h1 : (1 + a) ^ 2 ≤ 2 * (1 + T) ^ 2 * ((T ^ 2 + a ^ 2) / T ^ 2) := by
    have : (1 + a) * T ≤ (1 + T) * (T + a) := by nlinarith
    have h2 : ((1 + a) * T) ^ 2 ≤ ((1 + T) * (T + a)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    have h3 : (T + a) ^ 2 ≤ 2 * (T ^ 2 + a ^ 2) := by nlinarith [sq_nonneg (T - a)]
    rw [show 2 * (1 + T) ^ 2 * ((T ^ 2 + a ^ 2) / T ^ 2) =
      (2 * (1 + T) ^ 2 * (T ^ 2 + a ^ 2)) / T ^ 2 by ring, le_div_iff₀ hT2]
    nlinarith [sq_nonneg (1 + T)]
  have h4 : (T ^ 2 + a ^ 2) ^ 2 ≤ 2 * (T ^ 4 + a ^ 4) := by nlinarith [sq_nonneg (T ^ 2 - a ^ 2)]
  have hden : 0 < T ^ 4 + a ^ 4 := by positivity
  have hden2 : 0 < 1 + a ^ 2 / T ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, inv_eq_one_div]
  have hx : 1 + a ^ 2 / T ^ 2 = (T ^ 2 + a ^ 2) / T ^ 2 := by field_simp
  rw [hx]
  have hTa : 0 < T ^ 2 + a ^ 2 := by positivity
  calc T ^ 4 * (1 + a) ^ 2 ≤ T ^ 4 * (2 * (1 + T) ^ 2 * ((T ^ 2 + a ^ 2) / T ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (1 + T) ^ 2 * T ^ 2 * (T ^ 2 + a ^ 2) := by field_simp
    _ = 2 * (1 + T) ^ 2 * T ^ 2 * (T ^ 2 + a ^ 2) ^ 2 / (T ^ 2 + a ^ 2) := by field_simp
    _ ≤ 2 * (1 + T) ^ 2 * T ^ 2 * (2 * (T ^ 4 + a ^ 4)) / (T ^ 2 + a ^ 2) := by gcongr
    _ = 4 * (1 + T) ^ 2 * (1 / ((T ^ 2 + a ^ 2) / T ^ 2)) * (T ^ 4 + a ^ 4) := by
        field_simp; ring

private lemma integrable_rational_weight {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2) ∧
      ∫ t : ℝ, T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2 ≤ 4 * Real.pi * T * (1 + T) ^ 2 := by
  have hg : Integrable (fun t : ℝ => (1 + (t / T) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div hT.ne'
  have hgi : ∫ t : ℝ, (1 + (t / T) ^ 2)⁻¹ = T * Real.pi := by
    rw [Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) T, integral_univ_inv_one_add_sq,
      abs_of_pos hT, smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2) := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul _ (by fun_prop)
    exact continuous_const.div (by fun_prop) (fun t => by positivity)
  have hbd : ∀ t : ℝ, ‖T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2‖ ≤ 4 * (1 + T) ^ 2 *
      (1 + (t / T) ^ 2)⁻¹ := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rational_weight_le hT t
  have hint : Integrable (fun t : ℝ => T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2) :=
    (hg.const_mul (4 * (1 + T) ^ 2)).mono' hmeas (Filter.Eventually.of_forall hbd)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2
      ≤ ∫ t : ℝ, 4 * (1 + T) ^ 2 * (1 + (t / T) ^ 2)⁻¹ :=
        integral_mono hint (hg.const_mul _) (fun t => (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.le.trans (hbd t)))
    _ = 4 * (1 + T) ^ 2 * (T * Real.pi) := by rw [integral_const_mul, hgi]
    _ = _ := by ring

private lemma sqrt_sum_le_integral_of_le {ι : Type*} (I : Finset ι) (w r : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (a : ι → ℝ → ℝ) (ha : ∀ i ∈ I, Integrable (a i)) (hra : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ ∫ t, a i t)
    (G : ℝ → ℝ) (hG : Integrable G) (hG0 : ∀ t, 0 ≤ G t)
    (hbd : ∀ t, ∑ i ∈ I, w i * r i * a i t ≤ Real.sqrt (∑ i ∈ I, w i * r i ^ 2) * G t) :
    Real.sqrt (∑ i ∈ I, w i * r i ^ 2) ≤ ∫ t, G t := by
  set S := Real.sqrt (∑ i ∈ I, w i * r i ^ 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsum0 : 0 ≤ ∑ i ∈ I, w i * r i ^ 2 := Finset.sum_nonneg fun i _ => by
    have := hw i; positivity
  have hSS : S ^ 2 = ∑ i ∈ I, w i * r i ^ 2 := Real.sq_sqrt hsum0
  have hG0' : 0 ≤ ∫ t, G t := integral_nonneg hG0
  rcases eq_or_lt_of_le hS0 with h | h
  · rw [← h]; exact hG0'
  have key : S ^ 2 ≤ S * ∫ t, G t := by
    rw [hSS]
    calc ∑ i ∈ I, w i * r i ^ 2 ≤ ∑ i ∈ I, w i * r i * ∫ t, a i t := by
          apply Finset.sum_le_sum
          intro i hi
          have := hra i hi
          have hwi := hw i
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left this.2 (mul_nonneg hwi this.1)
      _ = ∫ t, ∑ i ∈ I, w i * r i * a i t := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro i hi; exact (ha i hi).const_mul _
      _ ≤ ∫ t, S * G t := by
          apply integral_mono (integrable_finsetSum _ (fun i hi => (ha i hi).const_mul _))
            (hG.const_mul _) hbd
      _ = S * ∫ t, G t := integral_const_mul _ _
  have : S * S ≤ S * ∫ t, G t := by rw [← sq]; exact key
  exact le_of_mul_le_mul_left this h

private lemma shortCutoff_neg (u : ℝ) : shortCutoff (-u) = shortCutoff u := by
  simp [shortCutoff, abs_neg]

/-- The integrand of `R_{v,m}` in the logarithmic variable. -/
private noncomputable def shortMonomialIntegrand (f : HolomorphicNewform) (Δ : ℤ) (B c : ℝ) (m : ℕ)
    (x : ℝ) : ℂ :=
  ((shortCutoff (x / B) * (x / c) ^ m : ℝ) : ℂ) * heatSum f Δ (Real.exp x)

private lemma shortMonomialIntegrand_continuous (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {Δ : ℤ} (hΔ : Δ ≠ 0)
    (B c : ℝ) (m : ℕ) : Continuous (shortMonomialIntegrand f Δ B c m) := by
  unfold shortMonomialIntegrand
  have h1 : Continuous shortCutoff := shortCutoff_contDiff.continuous
  have := continuous_heatSum_exp hRP f hΔ
  fun_prop

private lemma shortMonomialIntegrand_of_le_abs {f : HolomorphicNewform} {Δ : ℤ} {B c : ℝ}
    (hB : 0 < B) {m : ℕ} {x : ℝ}
    (hx : B ≤ |x|) : shortMonomialIntegrand f Δ B c m x = 0 := by
  unfold shortMonomialIntegrand
  rw [shortCutoff_eq_zero_of_one_le_abs]
  · simp
  · rw [abs_div, abs_of_pos hB, le_div_iff₀ hB, one_mul]; exact hx

private lemma shortMonomialIntegrand_integrable (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {Δ : ℤ} (hΔ : Δ ≠ 0)
    {B : ℝ} (hB : 0 < B) (c : ℝ) (m : ℕ) : Integrable (shortMonomialIntegrand f Δ B c m) := by
  apply (shortMonomialIntegrand_continuous hRP f hΔ B c m).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
  intro x hx
  by_contra h
  apply hx
  apply shortMonomialIntegrand_of_le_abs hB
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- With matching parity, `R_{v,m}(Δ) = ½ ∫_ℝ η(x/B) (x/c_Δ)^m B_Δ(e^x) dx`. -/
private lemma shortMonomial_eq_integral (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (D a₀ v : ℝ) (m : ℕ)
    (hB : 0 < v * lowerLogScale f D a₀) (hε : primitiveRootNumber f Δ = (-1 : ℂ) ^ m) :
    shortMonomial f D a₀ v m Δ =
      (1 / 2 : ℂ) * ∫ x, shortMonomialIntegrand f Δ (v * lowerLogScale f D a₀)
          (nativeTwistLog f Δ) m x := by
  have hΔ0 : Δ ≠ 0 := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1.ne_zero
  set B := v * lowerLogScale f D a₀
  set c := nativeTwistLog f Δ
  set K := shortMonomialIntegrand f Δ B c m
  have hKi := shortMonomialIntegrand_integrable hRP f hΔ0 hB c m
  -- substitution `w = e^x`
  have himg : Real.exp '' Ioi 0 = Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt Real.exp (Real.exp x) (Ioi 0) x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : InjOn Real.exp (Ioi 0) := Real.exp_injective.injOn
  have hsub : shortMonomial f D a₀ v m Δ = ∫ x in Ioi (0:ℝ), K x := by
    unfold shortMonomial
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [K, shortMonomialIntegrand, Real.log_exp]
    rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]
    have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    push_cast
    field_simp
    simp only [B, c]
    ring
  -- parity
  have hneg : ∫ x in Iic (0:ℝ), K x = ∫ x in Ioi (0:ℝ), K x := by
    have := integral_comp_neg_Ioi 0 K
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have hrefl := heatSum_inv_eq_rootNumber_mul f hs hr hsr hΔ (Real.exp_pos x)
    rw [one_div, ← Real.exp_neg] at hrefl
    simp only [K, shortMonomialIntegrand]
    rw [hrefl, hε, neg_div, shortCutoff_neg, neg_div, neg_pow]
    push_cast
    have h1 : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination (↑(shortCutoff (x / B)) * (↑x / ↑c) ^ m * heatSum f Δ (Real.exp x)) * h1
  rw [hsub, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hKi.integrableOn hKi.integrableOn,
      hneg]
  ring

/-- The compactly supported weight `η(x/B) (x/c)^m`, complex valued. -/
private noncomputable def shortMonomialWeight (B c : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  ((shortCutoff (x / B) * (x / c) ^ m : ℝ) : ℂ)

private lemma shortMonomialWeight_continuous (B c : ℝ) (m : ℕ) : Continuous
    (shortMonomialWeight B c m) := by
  unfold shortMonomialWeight
  have h1 : Continuous shortCutoff := shortCutoff_contDiff.continuous
  fun_prop

private lemma shortMonomialWeight_of_le_abs {B c : ℝ} (hB : 0 < B) {m : ℕ} {x : ℝ}
    (hx : B ≤ |x|) : shortMonomialWeight B c m x = 0 := by
  unfold shortMonomialWeight
  rw [shortCutoff_eq_zero_of_one_le_abs]
  · simp
  · rw [abs_div, abs_of_pos hB, le_div_iff₀ hB, one_mul]; exact hx

private lemma shortMonomialWeight_hasCompactSupport {B c : ℝ} (hB : 0 < B)
    (m : ℕ) : HasCompactSupport (shortMonomialWeight B c m) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
  intro x hx
  by_contra h
  apply hx
  apply shortMonomialWeight_of_le_abs hB
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The completed function on the vertical line `Re = α`, as a function of `t`, is integrable. -/
private lemma integrable_completion_vertical (f : HolomorphicNewform)
    {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) {α : ℝ} (hα : |α| ≤ 3 / 4) :
    Integrable (fun t : ℝ => primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I)) := by
  obtain ⟨hfund, hodd, hcop⟩ := localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ
  obtain ⟨C, hC'⟩ := primitiveCentralCompletion_strip_decay f
    (θ := 1) one_pos (by linarith [Real.pi_gt_three])
  have hcont : Continuous (fun t : ℝ => primitiveCentralCompletion f Δ
      ((α : ℂ) - (t : ℂ) * Complex.I)) :=
    (differentiable_primitiveCentralCompletion f Δ).continuous.comp (by fun_prop)
  refine ((integrable_exp_neg_mul_abs one_pos).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have := hC' α (-t) hα
  simp only [one_mul, abs_neg, Complex.ofReal_neg, neg_mul] at this ⊢
  simpa [sub_eq_add_neg] using this

/-- Fourier representation: `∫ η(x/B)(x/c)^m B_Δ(e^x) dx = (2π)⁻¹ ∫ Λ*(α - it) J(t) dt`. -/
private lemma integral_shortMonomialIntegrand_eq_fourier (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) {α : ℝ} (hα : |α| ≤ 3 / 4) {B : ℝ} (hB : 0 < B)
    (c : ℝ) (m : ℕ) :
    ∫ x, shortMonomialIntegrand f Δ B c m x = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I) *
        ∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x) := by
  have hΔ0 : Δ ≠ 0 := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1.ne_zero
  set Λ := fun t : ℝ => primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I) with hΛ
  set h : ℝ → ℂ := fun x => Complex.exp ((α : ℂ) * x) * heatSum f Δ (Real.exp x) with hh
  have hhc : Continuous h := by
    have := continuous_heatSum_exp hRP f hΔ0
    simp only [h]; fun_prop
  have hhi : Integrable h := integrable_cexp_mul_heatSum_exp hRP f hs hr hsr hΔ α
  have hft : fourierTransform h = Λ := by
    funext t
    simp only [fourierTransform, h, Λ]
    rw [completion_eq_integral_exp_heatSum hRP f hs hr hsr hΔ]
    congr 1; funext x
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2; ring
  have hΛi : Integrable Λ := integrable_completion_vertical f hs hr hsr hΔ hα
  have hinv := fourier_inversion h hhc hhi (by rw [hft]; exact hΛi)
  rw [hft] at hinv
  have hΛc : Continuous Λ := by
    have hfund := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1
    exact (differentiable_primitiveCentralCompletion f Δ).continuous.comp (by fun_prop)
  -- rewrite the left side through the inversion formula
  have h1 : ∀ x, shortMonomialIntegrand f Δ B c m x =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, shortMonomialWeight B c m x * Λ t * Complex.exp
          (((t : ℂ) * Complex.I - α) * x) := by
    intro x
    have hx := hinv x
    have : shortMonomialIntegrand f Δ B c m x = shortMonomialWeight B c m x * Complex.exp
        (-(α : ℂ) * x) * h x := by
      simp only [shortMonomialIntegrand, shortMonomialWeight, h]
      rw [mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      simp
    rw [this, hx, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext t
    rw [show ((t : ℂ) * Complex.I - α) * x = -(α : ℂ) * x + Complex.I * t *
        x by ring, Complex.exp_add]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · congr 1; funext t
    rw [← integral_const_mul]
    congr 1; funext x; ring
  -- integrability on the product
  have hWi : Integrable (fun x : ℝ => shortMonomialWeight B c m x * Complex.exp
      (-(α : ℂ) * x)) := by
    apply Continuous.integrable_of_hasCompactSupport
        (by have := shortMonomialWeight_continuous B c m; fun_prop)
    exact (shortMonomialWeight_hasCompactSupport hB m).mul_right
  have hprod := hWi.mul_prod hΛi
  refine hprod.mono ?_ (Eventually.of_forall fun p => ?_)
  · apply Continuous.aestronglyMeasurable
    have := shortMonomialWeight_continuous B c m
    change Continuous (fun p : ℝ × ℝ => shortMonomialWeight B c m p.1 * Λ p.2 *
      Complex.exp (((p.2 : ℂ) * Complex.I - α) * p.1))
    fun_prop
  · simp only [Function.uncurry]
    rw [show ((p.2 : ℂ) * Complex.I - α) * p.1 = -(α : ℂ) * p.1 + (p.2 * p.1 : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_mul_I]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have : ‖Complex.cos ((p.2 * p.1 : ℝ) : ℂ) + Complex.sin ((p.2 * p.1 : ℝ) : ℂ) * Complex.I‖ =
        1 := by
      rw [← Complex.exp_mul_I]; exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
    exact le_of_eq (by ring)

/-- Scaling `x = B u` in the kernel. -/
private lemma fourier_shortMonomialWeight_eq {B : ℝ} (hB : 0 < B) (c : ℝ) (m : ℕ) (t α : ℝ) :
    ∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x) =
      (B : ℂ) * ((B / c : ℝ) : ℂ) ^ m *
        ∫ u : ℝ, shortCutoffMonomial m u * Complex.exp ((((t : ℂ) * Complex.I - α) * B) * u) := by
  have := Measure.integral_comp_mul_left
    (fun x : ℝ => shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x)) B
  rw [abs_inv, abs_of_pos hB] at this
  have h2 : ∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x) =
      (B : ℂ) * ∫ x : ℝ, shortMonomialWeight B c m (B * x) * Complex.exp
          (((t : ℂ) * Complex.I - α) * ((B * x : ℝ) : ℂ)) := by
    rw [this, Complex.real_smul, ← mul_assoc]
    have : (B : ℂ) * ((B⁻¹ : ℝ) : ℂ) = 1 := by
      have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
      push_cast; field_simp
    rw [this, one_mul]
  rw [h2, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext u
  simp only [shortMonomialWeight, shortCutoffMonomial]
  have hBne : B ≠ 0 := hB.ne'
  rw [show B * u / B = u by field_simp]
  push_cast
  rw [show (B : ℂ) * u / c = (B / c) * u by ring, mul_pow]
  ring_nf

private lemma exists_norm_fourier_shortMonomialWeight_le : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ {B : ℝ}, 0 < B → ∀
    {c : ℝ}, 0 < c → ∀ (m : ℕ)
    (t α : ℝ), |α * B| ≤ 1 →
    ‖∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x)‖ ≤
      B * (B / c) ^ m * (2 * CK * ((1 + m) / B) ^ 4 / (((1 + m) / B) ^ 4 + t ^ 4)) := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_norm_fourier_shortCutoffMonomial_le
  refine ⟨CK, hCK0, ?_⟩
  intro B hB c hc m t α hαB
  rw [fourier_shortMonomialWeight_eq hB c m t α, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hB, abs_of_pos (div_pos hB hc)]
  set s : ℂ := ((t : ℂ) * Complex.I - α) * B
  have hsre : |s.re| ≤ 1 := by
    simp only [s, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_I_im]
    simp only [mul_zero, sub_zero, zero_sub, neg_mul, Complex.I_re,
      Complex.I_im, mul_one, sub_self]
    simpa [abs_neg, neg_mul] using hαB
  obtain ⟨h1, h2⟩ := hCK m s hsre
  set K := ‖∫ u : ℝ, shortCutoffMonomial m u * Complex.exp (s * u)‖
  have hK0 : 0 ≤ K := norm_nonneg _
  have hsn : B * |t| ≤ ‖s‖ := by
    simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hB.le
    have := Complex.abs_im_le_norm ((t : ℂ) * Complex.I - α)
    simpa using this
  set T := (1 + (m : ℝ)) / B
  have hT : 0 < T := by positivity
  have hkey : K * (T ^ 4 + t ^ 4) ≤ 2 * CK * T ^ 4 := by
    have ht4 : t ^ 4 * K ≤ CK * T ^ 4 := by
      have hsn4 : (B * |t|) ^ 4 ≤ ‖s‖ ^ 4 := pow_le_pow_left₀ (by positivity) hsn 4
      have : (B * |t|) ^ 4 * K ≤ CK * (1 + (m:ℝ)) ^ 4 :=
        (mul_le_mul_of_nonneg_right hsn4 hK0).trans h2
      have hB4 : 0 < B ^ 4 := by positivity
      have e1 : (B * |t|) ^ 4 = B ^ 4 * t ^
          4 := by rw [mul_pow, pow_abs, abs_of_nonneg (by positivity)]
      have e2 : CK * T ^ 4 = CK * (1 + (m:ℝ)) ^ 4 / B ^ 4 := by simp only [T, div_pow]; ring
      rw [e2, le_div_iff₀ hB4]
      nlinarith
    have : K * T ^ 4 ≤ CK * T ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have hden : 0 < T ^ 4 + t ^ 4 := by positivity
  have hKle : K ≤ 2 * CK * T ^ 4 / (T ^ 4 + t ^ 4) := by rw [le_div_iff₀ hden]; exact hkey
  have : 0 ≤ B * (B / c) ^ m := by positivity
  calc B * (B / c) ^ m * K ≤ B * (B / c) ^ m * (2 * CK * T ^ 4 / (T ^ 4 + t ^ 4)) :=
        mul_le_mul_of_nonneg_left hKle this
    _ = _ := rfl

/-- The Δ-uniform kernel majorant. -/
private noncomputable def fourierMajorant (CK B v : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  B * v ^ m * (2 * CK * ((1 + m) / B) ^ 4 / (((1 + m) / B) ^ 4 + t ^ 4))

private lemma fourierMajorant_nonneg {CK B v : ℝ} (hCK : 0 ≤ CK) (hB : 0 < B) (hv : 0 ≤ v) (m : ℕ)
    (t : ℝ) :
    0 ≤ fourierMajorant CK B v m t := by
  unfold fourierMajorant; positivity

private lemma fourierMajorant_le {CK B v : ℝ} (hCK : 0 ≤ CK) (hB : 0 < B) (hv : 0 ≤ v) (m : ℕ)
    (t : ℝ) :
    fourierMajorant CK B v m t ≤ B * v ^ m * (2 * CK) := by
  unfold fourierMajorant
  have hT : 0 < ((1 + (m:ℝ)) / B) ^ 4 := by positivity
  have : 2 * CK * ((1 + m) / B) ^ 4 / (((1 + m) / B) ^ 4 + t ^ 4) ≤ 2 * CK := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ 2 * CK * t ^ 4 := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left this (by positivity)

private lemma fourierMajorant_continuous (CK : ℝ) {B : ℝ} (hB : 0 < B) (v : ℝ) (m : ℕ) :
    Continuous (fourierMajorant CK B v m) := by
  unfold fourierMajorant
  have hT : 0 < ((1 + (m:ℝ)) / B) ^ 4 := by positivity
  exact continuous_const.mul (continuous_const.div (by fun_prop) (fun t => by positivity))

/-- One twist: `‖R_{v,m}(Δ)‖ ≤ ∫ (4π)⁻¹ k₀(t) ‖Λ*(α - it)‖ dt`. -/
private lemma norm_shortMonomial_le_integral (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ {B : ℝ}, 0 < B → ∀ {c : ℝ}, 0 < c → ∀ (m : ℕ) (t α : ℝ), |α * B| ≤ 1 →
      ‖∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x)‖ ≤
        B * (B / c) ^ m * (2 * CK * ((1 + m) / B) ^ 4 / (((1 + m) / B) ^ 4 + t ^ 4)))
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (D a₀ v : ℝ) (m : ℕ) (hv : 0 < v)
    (hB : 0 < v * lowerLogScale f D a₀) (hc : 0 < nativeTwistLog f Δ)
    (hBc : v * lowerLogScale f D a₀ / nativeTwistLog f Δ ≤ v)
    {α : ℝ} (hα : |α| ≤ 3 / 4) (hαB : |α * (v * lowerLogScale f D a₀)| ≤ 1)
    (hε : primitiveRootNumber f Δ = (-1 : ℂ) ^ m) :
    Integrable (fun t : ℝ => (4 * Real.pi)⁻¹ * fourierMajorant CK (v * lowerLogScale f D a₀) v m t *
        ‖primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I)‖) ∧
      ‖shortMonomial f D a₀ v m Δ‖ ≤ ∫ t : ℝ, (4 * Real.pi)⁻¹ *
        fourierMajorant CK (v * lowerLogScale f D a₀) v m t *
        ‖primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I)‖ := by
  set B := v * lowerLogScale f D a₀
  set c := nativeTwistLog f Δ
  set Λ := fun t : ℝ => primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I)
  have hΛi : Integrable Λ := integrable_completion_vertical f hs hr hsr hΔ hα
  have hk0c := fourierMajorant_continuous CK hB v m
  have hai : Integrable (fun t : ℝ => (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ t‖) := by
    refine (hΛi.norm.const_mul ((4 * Real.pi)⁻¹ * (B * v ^ m * (2 * CK)))).mono'
      ?_ (Eventually.of_forall fun t => ?_)
    · have hfund := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1
      have hΛc : Continuous Λ :=
        (differentiable_primitiveCentralCompletion f Δ).continuous.comp (by fun_prop)
      exact (by fun_prop : Continuous fun t =>
        (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ t‖).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by
        have := fourierMajorant_nonneg hCK0 hB hv.le m t; positivity)]
      have h1 := fourierMajorant_le hCK0 hB hv.le m t
      have : 0 ≤ ‖Λ t‖ := norm_nonneg _
      have : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
      calc (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ t‖
          ≤ (4 * Real.pi)⁻¹ * (B * v ^ m * (2 * CK)) * ‖Λ t‖ := by gcongr
        _ = _ := rfl
  refine ⟨hai, ?_⟩
  rw [shortMonomial_eq_integral hRP f hs hr hsr hΔ D a₀ v m hB hε,
      integral_shortMonomialIntegrand_eq_fourier hRP f hs hr hsr hΔ hα hB c m]
  rw [norm_mul, norm_mul]
  have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hn2 : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
  rw [hn1, hn2]
  have hbound : ∀ t, ‖Λ t * ∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp
      (((t : ℂ) * Complex.I - α) * x)‖ ≤
      fourierMajorant CK B v m t * ‖Λ t‖ := by
    intro t
    rw [norm_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (hCK hB hc m t α hαB).trans ?_
    unfold fourierMajorant
    have : (B / c) ^ m ≤ v ^ m := pow_le_pow_left₀ (div_pos hB hc).le hBc m
    gcongr
  have hI := norm_integral_le_of_norm_le (hai.const_mul (4 * Real.pi))
      (Eventually.of_forall fun t => by
    refine (hbound t).trans (le_of_eq ?_)
    field_simp)
  rw [integral_const_mul] at hI
  calc 1 / 2 * ((2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Λ t *
        ∫ x : ℝ, shortMonomialWeight B c m x * Complex.exp (((t : ℂ) * Complex.I - α) * x)‖)
      ≤ 1 / 2 * ((2 * Real.pi)⁻¹ * (4 * Real.pi * ∫ t : ℝ, (4 * Real.pi)⁻¹ * fourierMajorant CK B v
          m t * ‖Λ t‖)) := by
        gcongr
    _ = ∫ t : ℝ, (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ t‖ := by
        have hp : Real.pi ≠ 0 := Real.pi_ne_zero
        generalize (∫ t : ℝ, (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ t‖) = X
        field_simp
        ring

/-- **Shortest monomial interval.** For `D` above one fixed threshold, `268 ≤ m ≤ L/16`,
`0 < v ≤ b` (`b = 1/16`), `v c_- ≥ 1`, and root number `ε_Δ = (-1)^m` on the native averaging
family `𝒜_{f,s₀,r₀}(D)`,
`‖R_{v,m}‖_{2,Φ} ≤ C √D L (1 + m) v^m (1 + (1 + m)/(v c_-))²`,
where `Φ = Φ` and `R_{v,m}(Δ) = shortMonomial f D a₀ v m Δ`. -/
theorem shortMonomial_weightedNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ} (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hΦ : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∃ D₀ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      ∀ v : ℝ, 0 < v → v ≤ bandTop → 1 ≤ v * lowerLogScale f D a₀ →
      (∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, primitiveRootNumber f Δ = (-1 : ℂ) ^ m) →
        weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
            (fun Δ => shortMonomial f D a₀ v m Δ) ≤
          C * Real.sqrt D * logScale D * (1 + (m : ℝ)) * v ^ m *
            (1 + (1 + (m : ℝ)) / (v * lowerLogScale f D a₀)) ^ 2 := by
  obtain ⟨CK, hCK0, hCK⟩ := exists_norm_fourier_shortMonomialWeight_le
  obtain ⟨Ch, hCh0, hCh⟩ := completed_weightedNorm_le hRP f hs hr hsr ha₀ Φ hΦs hΦ0 hΦ
  set γ := Real.log (Real.sqrt (level f : ℝ) * a₀ / (2 * Real.pi)) with hγ
  refine ⟨max (Real.exp 8) (Real.exp |γ|), 2 * CK * Ch, by positivity, ?_⟩
  intro D hD m _hm268 _hmL v hv0 hvb hvc hεall
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 8) ((le_max_left _ _).trans hD)
  have hL8 : 8 ≤ logScale D := by
    unfold logScale
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) ((le_max_left _ _).trans hD)
  have hLγ : |γ| ≤ logScale D := by
    unfold logScale
    rw [← Real.log_exp |γ|]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hD)
  set L := logScale D with hLdef
  have hLpos : 0 < L := by linarith
  have hq : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.mpr (by
    have : (1:ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
    linarith)
  have hcmin : lowerLogScale f D a₀ = L + γ := by
    simp only [lowerLogScale, logConductor, conductorScale, hLdef, logScale, hγ]
    rw [← Real.log_mul hDpos.ne' (by positivity)]
    congr 1; ring
  set cm := lowerLogScale f D a₀ with hcm
  set B := v * cm with hBdef
  have hB : 0 < B := by linarith
  have hcmpos : 0 < cm := by
    by_contra h; push Not at h
    have : v * cm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0.le h
    linarith
  set α : ℝ := 1 / L with hαdef
  have hα0 : 0 < α := by positivity
  have hα : |α| ≤ 3 / 4 := by
    rw [abs_of_pos hα0, hαdef, div_le_iff₀ hLpos]; linarith
  have hαB : |α * B| ≤ 1 := by
    have hvb' : v ≤ 1 / 16 := by simpa [bandTop] using hvb
    rw [abs_of_pos (mul_pos hα0 hB), hαdef, hBdef, hcmin]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hLpos]
    have : γ ≤ L := (le_abs_self γ).trans hLγ
    nlinarith
  set I := nativeAveragingFamily f s₀ r₀ D a₀ a₁
  -- facts on members of the family
  have hmem : ∀ Δ ∈ I, Δ ∈ localClass f s₀ r₀ ∧ cm ≤ nativeTwistLog f Δ := by
    intro Δ hΔ
    simp only [I, nativeAveragingFamily, Finset.mem_filter] at hΔ
    obtain ⟨_, hloc, hlow, _⟩ := hΔ
    refine ⟨hloc, ?_⟩
    simp only [hcm, lowerLogScale, logConductor, nativeTwistLog, nativeTwistScale, conductorScale]
    apply Real.log_le_log (by positivity)
    have : D * a₀ ≤ |(Δ : ℝ)| := by linarith
    have h2 : 0 < 2 * Real.pi := by positivity
    rw [div_le_div_iff_of_pos_right h2]
    nlinarith
  set Λ := fun (Δ : ℤ) (t : ℝ) => primitiveCentralCompletion f Δ ((α : ℂ) - (t : ℂ) * Complex.I)
  set a := fun (Δ : ℤ) (t : ℝ) => (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖Λ Δ t‖
  have hsingle : ∀ Δ ∈ I, Integrable (a Δ) ∧ ‖shortMonomial f D a₀ v m Δ‖ ≤ ∫ t, a Δ t := by
    intro Δ hΔ
    obtain ⟨hloc, hle⟩ := hmem Δ hΔ
    have hc : 0 < nativeTwistLog f Δ := lt_of_lt_of_le hcmpos hle
    have hBc : B / nativeTwistLog f Δ ≤ v := by
      rw [div_le_iff₀ hc, hBdef]
      exact mul_le_mul_of_nonneg_left hle hv0.le
    exact norm_shortMonomial_le_integral hRP f hs hr hsr hCK0 hCK hloc D a₀ v m hv0 hB hc hBc hα hαB
        (hεall Δ hΔ)
  set T := (1 + (m : ℝ)) / B with hT
  have hTpos : 0 < T := by positivity
  set K₁ := (4 * Real.pi)⁻¹ * (B * v ^ m * (2 * CK)) * (Ch * Real.sqrt D * L)
  have hK₁ : 0 ≤ K₁ := by positivity
  set G := fun t : ℝ => K₁ * (T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2)
  have hGeq : ∀ t, (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t *
      (Ch * Real.sqrt D * L * (1 + |t|) ^ 2) = G t := by
    intro t
    simp only [G, K₁, fourierMajorant, T]
    ring
  obtain ⟨hRi, hRle⟩ := integrable_rational_weight hTpos
  have hGi : Integrable G := hRi.const_mul K₁
  have hG0 : ∀ t, 0 ≤ G t := fun t => by simp only [G]; positivity
  have hw : ∀ Δ : ℤ, 0 ≤ Φ (|(Δ : ℝ)| / D) := fun Δ => hΦ0 _
  have hmain := sqrt_sum_le_integral_of_le I (fun Δ => Φ (|(Δ : ℝ)| / D))
    (fun Δ => ‖shortMonomial f D a₀ v m Δ‖) hw a (fun Δ hΔ => (hsingle Δ hΔ).1)
    (fun Δ hΔ => ⟨norm_nonneg _, (hsingle Δ hΔ).2⟩) G hGi hG0 ?_
  · -- conclude
    have hWN : weightedNorm I Φ D (fun Δ => shortMonomial f D a₀ v m Δ) =
        Real.sqrt (∑ Δ ∈ I, Φ (|(Δ : ℝ)| / D) * ‖shortMonomial f D a₀ v m Δ‖ ^ 2) := rfl
    rw [hWN]
    refine hmain.trans ?_
    have hBT : B * T = 1 + (m : ℝ) := by simp only [T]; field_simp
    calc ∫ t, G t = K₁ * ∫ t : ℝ, T ^ 4 / (T ^ 4 + t ^ 4) * (1 + |t|) ^ 2 := integral_const_mul _ _
      _ ≤ K₁ * (4 * Real.pi * T * (1 + T) ^ 2) := mul_le_mul_of_nonneg_left hRle hK₁
      _ = 2 * CK * Ch * Real.sqrt D * L * (B * T) * v ^ m * (1 + T) ^ 2 := by
          simp only [K₁]; field_simp
      _ = _ := by rw [hBT]
  · -- Cauchy–Schwarz in the family
    intro t
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt I
      (fun Δ => Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖shortMonomial f D a₀ v m Δ‖)
      (fun Δ => Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖Λ Δ t‖)
    have hsq : ∀ Δ : ℤ, Real.sqrt (Φ (|(Δ : ℝ)| / D)) ^ 2 =
        Φ (|(Δ : ℝ)| / D) := fun Δ => Real.sq_sqrt (hw Δ)
    simp only [mul_pow, hsq] at hcs
    have hW : Real.sqrt (∑ Δ ∈ I, Φ (|(Δ : ℝ)| / D) * ‖Λ Δ t‖ ^ 2) ≤
        Ch * Real.sqrt D * L * (1 + |t|) ^ 2 := by
      have := hCh D hDpos hL8 (-t)
      rw [abs_neg] at this
      refine le_of_eq_of_le ?_ this
      unfold weightedNorm
      congr 1
      refine Finset.sum_congr rfl (fun Δ _ => ?_)
      have e : ((α:ℂ) - (t:ℂ) * Complex.I) =
          (((1 / logScale D : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
        rw [hαdef, hLdef]; push_cast; ring
      simp only [Λ, e]
    have hlhs : ∑ Δ ∈ I, Φ (|(Δ : ℝ)| / D) * ‖shortMonomial f D a₀ v m Δ‖ * a Δ t =
        ((4 * Real.pi)⁻¹ * fourierMajorant CK B v m t) *
          ∑ Δ ∈ I, (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖shortMonomial f D a₀ v m Δ‖) *
            (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖Λ Δ t‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Δ _ => ?_)
      have := Real.mul_self_sqrt (hw Δ)
      simp only [a]
      linear_combination (-(4 * Real.pi)⁻¹ * fourierMajorant CK B v m t * ‖shortMonomial f D a₀ v m
          Δ‖ * ‖Λ Δ t‖) * this
    rw [hlhs, ← hGeq t]
    have hk : 0 ≤ (4 * Real.pi)⁻¹ * fourierMajorant CK B v m t := by
      have := fourierMajorant_nonneg hCK0 hB hv0.le m t; positivity
    set S := Real.sqrt (∑ Δ ∈ I, Φ (|(Δ : ℝ)| / D) * ‖shortMonomial f D a₀ v m Δ‖ ^ 2)
    calc ((4 * Real.pi)⁻¹ * fourierMajorant CK B v m t) * ∑ Δ ∈ I,
          (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖shortMonomial f D a₀ v m Δ‖) *
            (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖Λ Δ t‖)
        ≤ ((4 * Real.pi)⁻¹ * fourierMajorant CK B v m t) *
            (S * Real.sqrt (∑ Δ ∈ I, Φ (|(Δ : ℝ)| / D) * ‖Λ Δ t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hk
      _ ≤ ((4 * Real.pi)⁻¹ * fourierMajorant CK B v m t) *
          (S * (Ch * Real.sqrt D * L * (1 + |t|) ^ 2)) := by
          gcongr
      _ = S * ((4 * Real.pi)⁻¹ * fourierMajorant CK B v m t *
          (Ch * Real.sqrt D * L * (1 + |t|) ^ 2)) := by ring

end AnalyticRankExpDecay
