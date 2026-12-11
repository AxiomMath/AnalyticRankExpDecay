module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.TypeStar

/-!
# Calculus of the logarithmic derivative `𝒟 = x d/dx`

The operator `𝒟H(x) = x H'(x)` of `AnalyticRankExpDecay.logarithmicDerivative` and its iterates. Along an
exponential path `𝒟` becomes an ordinary derivative, `𝒟^m f(x e^t) = (d/dt)^m f(x e^t)`, from which
the other rules follow: smoothness (also jointly, for logarithmic partial derivatives in the second
variable), the Leibniz rule, invariance under dilations `x ↦ a x`, linearity, and boundedness of
`𝒟^m f` for a smooth `f` that is constant near `0` and near `∞`.

## Main results

* `LogJet.contDiff_logPartial_iterate`: iterated logarithmic partial derivatives stay jointly
  smooth.
* `logarithmicDerivative_iterate_contDiff`: `𝒟^m f` is smooth for smooth `f`.
* `logarithmicDerivative_iterate_exp_path`: `𝒟^m f(x e^t) = (d/dt)^m f(x e^t)`.
* `logarithmicDerivative_iterate_mul`: the Leibniz formula for `𝒟^m (f g)`.
* `logarithmicDerivative_iterate_scale`: `𝒟^m` commutes with `f ↦ f(a ·)`.
* `logarithmicDerivative_iterate_bounded`: `𝒟^m f` is bounded if `f` is constant on both tails.
* `logarithmicDerivative_iterate_const_mul`, `logarithmicDerivative_iterate_finset_sum`: linearity.
-/

@[expose] public section

open Set Filter Finset

open scoped Topology ContDiff

namespace AnalyticRankExpDecay.LogJet

/-- The partial derivative in the second variable of a smooth function is smooth. -/
theorem contDiff_partialSnd {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (fun y => F (p.1, y)) p.2) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1)) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  convert hd using 1
  funext p
  have hh := (hF.differentiable (by simp) p).hasFDerivAt
  have hc : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hh.comp_hasDerivAt p.2 hc).deriv

/-- Iterated logarithmic partial derivatives in the second variable stay jointly smooth. -/
theorem contDiff_logPartial_iterate {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (logarithmicDerivative^[m] (fun y => F (p.1, y))) p.2) := by
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    have hd := contDiff_partialSnd ih
    have hh := (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hd
    convert hh using 1
    funext p
    simp only [Function.iterate_succ_apply', logarithmicDerivative, Function.comp_apply,
      Complex.ofRealCLM_apply]

/-- The logarithmic operator preserves smoothness. -/
theorem logarithmicDerivative_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (logarithmicDerivative f) :=
  Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hf).2

theorem logarithmicDerivative_iterate_contDiff {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((logarithmicDerivative^[m]) f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact logarithmicDerivative_contDiff ih

theorem logarithmicDerivative_exp_path {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (x t : ℝ) :
    logarithmicDerivative f (x * Real.exp t) = deriv (fun s => f (x * Real.exp s)) t := by
  have hh := (hf (x * Real.exp t)).hasDerivAt.scomp t ((Real.hasDerivAt_exp t).const_mul x)
  simpa only [logarithmicDerivative, Complex.real_smul, Function.comp_def] using hh.deriv.symm

theorem logarithmicDerivative_iterate_exp_path {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) (x t : ℝ) :
    ((logarithmicDerivative^[m]) f) (x * Real.exp t) =
      iteratedDeriv m (fun s => f (x * Real.exp s)) t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', logarithmicDerivative_exp_path
      ((logarithmicDerivative_iterate_contDiff hf m).differentiable (by simp))]
    simp_rw [ih]
    rw [iteratedDeriv_succ]

/-- Leibniz formula for logarithmic iterates. -/
theorem logarithmicDerivative_iterate_mul {f g : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (m : ℕ) (x : ℝ) :
    ((logarithmicDerivative^[m]) (fun y => f y * g y)) x =
      ∑ k ∈ range (m + 1), (m.choose k : ℂ) * ((logarithmicDerivative^[k]) f) x *
        ((logarithmicDerivative^[m - k]) g) x := by
  have he {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) :
      ((logarithmicDerivative^[k]) F) x = iteratedDeriv k (fun s => F (x * Real.exp s)) 0 := by
    simpa only [Real.exp_zero, mul_one] using logarithmicDerivative_iterate_exp_path hF k x 0
  rw [he (hf.mul hg) m]
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun s => x * Real.exp s) := contDiff_const.mul Real.contDiff_exp
  have hfp : ContDiffAt ℝ m (fun s => f (x * Real.exp s)) 0 :=
    ((hf.comp hp).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
  have hgp : ContDiffAt ℝ m (fun s => g (x * Real.exp s)) 0 :=
    ((hg.comp hp).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
  rw [iteratedDeriv_fun_mul hfp hgp]
  simp_rw [he hf, he hg]

/-- Rescaling commutes with every logarithmic derivative. -/
theorem logarithmicDerivative_iterate_scale {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) (a x : ℝ) :
    ((logarithmicDerivative^[m]) (fun y => f (a * y))) x =
      ((logarithmicDerivative^[m]) f) (a * x) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y => f (a * y)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have h₁ := logarithmicDerivative_iterate_exp_path hs m x 0
  have h₂ := logarithmicDerivative_iterate_exp_path hf m (a * x) 0
  simp only [Real.exp_zero, mul_one] at h₁ h₂
  rw [h₁, h₂]
  congr 2
  funext s
  rw [mul_assoc]

theorem logarithmicDerivative_iterate_eqOn {f g : ℝ → ℂ} {U : Set ℝ}
    (he : EqOn f g U) (hU : IsOpen U) (m : ℕ) :
    EqOn ((logarithmicDerivative^[m]) f) ((logarithmicDerivative^[m]) g) U := by
  induction m with
  | zero => exact he
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro x hx
    change (x : ℂ) * deriv ((logarithmicDerivative^[m]) f) x =
      (x : ℂ) * deriv ((logarithmicDerivative^[m]) g) x
    congr 1
    simpa only [iteratedDeriv_one] using Set.EqOn.iteratedDeriv_of_isOpen ih hU 1 hx

theorem logarithmicDerivative_iterate_const (c : ℂ) (m : ℕ) (x : ℝ) :
    ((logarithmicDerivative^[m]) (fun _ => c)) x = if m = 0 then c else 0 := by
  have hh := logarithmicDerivative_iterate_exp_path (contDiff_const (c := c)) m x 0
  simpa only [Real.exp_zero, mul_one, iteratedDeriv_const] using hh

/-- A smooth function constant on both tails has bounded logarithmic derivatives. -/
theorem logarithmicDerivative_iterate_bounded {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {l u : ℝ} {a b : ℂ}
    (hl : EqOn f (fun _ => a) (Iio l)) (hu : EqOn f (fun _ => b) (Ioi u)) (m : ℕ) :
    ∃ C > 0, ∀ x, ‖((logarithmicDerivative^[m]) f) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn
    (logarithmicDerivative_iterate_contDiff hf m).continuous.continuousOn
  refine ⟨|B| + ‖a‖ + ‖b‖ + 1, by positivity, ?_⟩
  intro x
  by_cases hxl : x < l
  · rw [logarithmicDerivative_iterate_eqOn hl isOpen_Iio m hxl,
      logarithmicDerivative_iterate_const]
    split_ifs
    · linarith [abs_nonneg B, norm_nonneg a, norm_nonneg b]
    · simp only [norm_zero]; positivity
  by_cases hxu : u < x
  · rw [logarithmicDerivative_iterate_eqOn hu isOpen_Ioi m hxu,
      logarithmicDerivative_iterate_const]
    split_ifs
    · linarith [abs_nonneg B, norm_nonneg a, norm_nonneg b]
    · simp only [norm_zero]; positivity
  have hh := hB x ⟨le_of_not_gt hxl, le_of_not_gt hxu⟩
  linarith [le_abs_self B, norm_nonneg a, norm_nonneg b]

/-- Constants factor out of all logarithmic iterates. -/
theorem logarithmicDerivative_iterate_const_mul {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) (c : ℂ) (x : ℝ) :
    ((logarithmicDerivative^[m]) (fun y => c * f y)) x =
      c * ((logarithmicDerivative^[m]) f) x := by
  have h₁ := logarithmicDerivative_iterate_exp_path ((contDiff_const (c := c)).mul hf) m x 0
  have h₂ := logarithmicDerivative_iterate_exp_path hf m x 0
  simp only [Real.exp_zero, mul_one] at h₁ h₂
  rw [h₁, h₂, iteratedDeriv_const_mul_field]

/-- Logarithmic iterates of a finite sum of smooth functions. -/
theorem logarithmicDerivative_iterate_finset_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ u, ContDiff ℝ (⊤ : ℕ∞) (f i)) (m : ℕ) :
    (logarithmicDerivative^[m]) (fun y => ∑ i ∈ u, f i y) =
      fun y => ∑ i ∈ u, ((logarithmicDerivative^[m]) (f i)) y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp only [Function.iterate_succ_apply', logarithmicDerivative]
    rw [deriv_fun_sum (fun i hi =>
      ((logarithmicDerivative_iterate_contDiff (hf i hi) m).differentiable
        (by simp)) x), Finset.mul_sum]

/-- Iterated derivatives of a finite linear combination of smooth functions. -/
theorem iteratedDeriv_finset_sum_const_mul {ι : Type*} (u : Finset ι) (c : ι → ℂ)
    {F : ι → ℝ → ℂ} (hF : ∀ i ∈ u, ContDiff ℝ (⊤ : ℕ∞) (F i)) (h : ℕ) :
    iteratedDeriv h (fun s => ∑ i ∈ u, c i * F i s) =
      fun s => ∑ i ∈ u, c i * iteratedDeriv h (F i) s := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [deriv_fun_sum]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [deriv_const_mul _ (((hF i hi).differentiable_iteratedDeriv h
        (by exact_mod_cast WithTop.coe_lt_top _)) s), iteratedDeriv_succ]
    · intro i hi
      exact (((hF i hi).differentiable_iteratedDeriv h
        (by exact_mod_cast WithTop.coe_lt_top _)) s).const_mul _


end AnalyticRankExpDecay.LogJet

end
