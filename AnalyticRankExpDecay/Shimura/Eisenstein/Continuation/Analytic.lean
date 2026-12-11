/- The bound of `Λ₀` on vertical strips is adapted from michael-haufschild-gib/rh-formal-atlas
(`formal/JensenLadder/CompletedZetaStripBound.lean`, commit 348e5aaa, MIT License). -/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Analytic estimates for the continuation of the Eisenstein series

Bounds for the archimedean and zeta factors of the Fourier expansion of the normalized
Eisenstein series, and the growth bookkeeping used to sum it. The reciprocal Gamma function is
bounded by Euler's limit formula and `|1 + u| ≤ exp(Re u + |u|²/2)`; `Λ₀` is bounded on vertical
strips through its Mellin integral; `(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2)` is
`π^{w - 1/2} ((w - 1)(w - 1/2) Λ₀(2w - 1) + 1/4)`, hence entire.

## Main results

* `norm_inv_Gamma_le`: `‖Γ(s)⁻¹‖ ≤ ‖s‖ exp(|Re s| + ‖s‖²)`.
* `completedRiemannZeta₀_bounded_on_strip`: `Λ₀` is bounded on vertical strips.
* `zetaPole`, `differentiable_zetaPole`, `zetaPole_eq`, `exists_norm_zetaPole_le`: the entire
  function `(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2)` and its bound on strips.
* `growth_normalize`: an entire function bounded by `K exp(‖s‖^A)` on a strip, for any real `A`,
  is bounded by `K exp(1 + (1 + ‖s‖)^{max A 0})` there (maximum modulus).
* `majorant_pointwise`: `(1 + |ℓ|)^q e^{-c|ℓ|y} ≤ K (y + 1/y)^Q (1 + |ℓ|)^{-2}` on all of `ℍ`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set HurwitzZeta

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Eisenstein

/-! ### The reciprocal Gamma function -/

theorem norm_one_add_le_exp (u : ℂ) : ‖1 + u‖ ≤ Real.exp (u.re + ‖u‖ ^ 2 / 2) := by
  have h1 : ‖1 + u‖ ^ 2 = 1 + (2 * u.re + ‖u‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    ring
  have h3 : Real.exp (2 * u.re + ‖u‖ ^ 2) = Real.exp (u.re + ‖u‖ ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : ‖1 + u‖ ^ 2 ≤ Real.exp (u.re + ‖u‖ ^ 2 / 2) ^ 2 := by
    rw [h1, ← h3]
    linarith [Real.add_one_le_exp (2 * u.re + ‖u‖ ^ 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h2

theorem sum_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  have h : ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ ^ 2 ≤
      2 * ((((j : ℕ) : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (((j : ℕ) : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹ =
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      push_cast; field_simp; ring
    rw [e, inv_pow]
    calc (((j : ℝ) + 1) ^ 2)⁻¹ = 2 * (1 / (2 * ((j : ℝ) + 1) ^ 2)) := by field_simp
      _ ≤ 2 * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by norm_num)
        nlinarith
  calc ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ^ 2
      ≤ ∑ j ∈ Finset.range n, 2 * ((((j : ℕ) : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹) :=
        Finset.sum_le_sum fun j _ => h j
    _ = 2 * ((((0 : ℕ) : ℝ) + 1)⁻¹ - (((n : ℕ) : ℝ) + 1)⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ => (((j : ℕ) : ℝ) + 1)⁻¹) n]
    _ ≤ 2 := by
        have : (0 : ℝ) ≤ (((n : ℕ) : ℝ) + 1)⁻¹ := by positivity
        norm_num at this ⊢
        linarith

theorem harmonic_real (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by
  simp [harmonic, Rat.cast_sum, Rat.cast_inv]

theorem norm_inv_GammaSeq_le (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(GammaSeq s n)⁻¹‖ ≤ ‖s‖ * Real.exp (|s.re| + ‖s‖ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℕ → ℂ := fun j => ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * s with hu
  have hprod : ∏ j ∈ Finset.range (n + 1), (s + j) =
      s * ((∏ j ∈ Finset.range n, ((j : ℂ) + 1)) * ∏ j ∈ Finset.range n, (1 + u j)) := by
    rw [Finset.prod_range_succ', mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      have : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      simp only [hu]
      push_cast
      field_simp
      ring
  have hfac : ((n.factorial : ℕ) : ℂ) = ∏ j ∈ Finset.range n, ((j : ℂ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have hF : (∏ j ∈ Finset.range n, ((j : ℂ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast Nat.succ_ne_zero j
  have hc : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast hn0.ne')
  have heq : (GammaSeq s n)⁻¹ = s * (∏ j ∈ Finset.range n, (1 + u j)) / (n : ℂ) ^ s := by
    rw [GammaSeq, inv_div, hprod, hfac]
    field_simp
  rw [heq, norm_div, norm_mul, norm_natCast_cpow_of_pos hn]
  have hnu : ∀ j : ℕ, (u j).re = ((j : ℝ) + 1)⁻¹ * s.re ∧ ‖u j‖ = ((j : ℝ) + 1)⁻¹ * ‖s‖ := by
    intro j
    simp only [hu]
    refine ⟨Complex.re_ofReal_mul _ _, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hP : ‖∏ j ∈ Finset.range n, (1 + u j)‖ ≤
      Real.exp (s.re * (harmonic n : ℝ) + ‖s‖ ^ 2) := by
    refine (Finset.norm_prod_le _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      (fun j _ => norm_one_add_le_exp (u j))).trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hsum : ∑ j ∈ Finset.range n, ((u j).re + ‖u j‖ ^ 2 / 2) =
        s.re * (harmonic n : ℝ) +
          ‖s‖ ^ 2 / 2 * ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ^ 2 := by
      rw [harmonic_real, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hnu j).1, (hnu j).2]
      ring
    rw [hsum]
    have h2 := sum_inv_sq_le_two n
    have : 0 ≤ ‖s‖ ^ 2 := by positivity
    nlinarith
  have hH1 : (harmonic n : ℝ) ≤ 1 + Real.log n := by exact_mod_cast harmonic_le_one_add_log n
  have hH2 : Real.log n ≤ (harmonic n : ℝ) := by
    have h := log_add_one_le_harmonic n
    have : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn0 (by push_cast; linarith)
    linarith
  have hrp : (n : ℝ) ^ s.re = Real.exp (s.re * Real.log n) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  rw [hrp, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hP.trans (Real.exp_le_exp.2 ?_)
  rcases le_total 0 s.re with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

/-- `‖Γ(s)⁻¹‖ ≤ ‖s‖ exp(|Re s| + ‖s‖²)`. -/
theorem norm_inv_Gamma_le (s : ℂ) : ‖(Gamma s)⁻¹‖ ≤ ‖s‖ * Real.exp (|s.re| + ‖s‖ ^ 2) := by
  by_cases h : Gamma s = 0
  · rw [h, inv_zero, norm_zero]; positivity
  · have ht := ((GammaSeq_tendsto_Gamma s).inv₀ h).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨1, fun n hn => norm_inv_GammaSeq_le s hn⟩)

/-! ### `Λ₀` on vertical strips -/

theorem norm_mellin_le (f : ℝ → ℂ) (s : ℂ) :
    ‖mellin f s‖ ≤ ∫ t in Ioi (0:ℝ), t ^ (s.re - 1) * ‖f t‖ := by
  rw [mellin]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

theorem norm_completedRiemannZeta₀_le (s : ℂ) :
    ‖completedRiemannZeta₀ s‖
      ≤ (∫ t in Ioi (0:ℝ), t ^ (s.re / 2 - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖) / 2 := by
  have heq : completedRiemannZeta₀ s
      = (mellin ((hurwitzEvenFEPair 0).f_modif) (s / 2)) / 2 := rfl
  rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 from by norm_num]
  have hb : ‖mellin ((hurwitzEvenFEPair 0).f_modif) (s / 2)‖
      ≤ ∫ t in Ioi (0:ℝ), t ^ (s.re / 2 - 1) * ‖(hurwitzEvenFEPair 0).f_modif t‖ := by
    refine (norm_mellin_le _ _).trans_eq ?_
    rw [show (s / 2).re = s.re / 2 from by simp]
  gcongr

theorem integrableOn_rpow_mul_norm {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s) :
    IntegrableOn (fun t => t ^ (s.re - 1) * ‖f t‖) (Ioi 0) := by
  have hf' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Ioi 0) := hf
  have hn : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) • f t‖) (Ioi 0) := hf'.norm
  refine hn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

/-- `Λ₀` is bounded on every vertical strip. -/
theorem completedRiemannZeta₀_bounded_on_strip (a b : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completedRiemannZeta₀ s‖ ≤ C := by
  set g : ℝ → ℝ := fun t => ‖(hurwitzEvenFEPair 0).f_modif t‖ with hgdef
  have hconv : ∀ x : ℝ, MellinConvergent ((hurwitzEvenFEPair 0).f_modif) (x : ℂ) :=
    fun x => ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (x : ℂ)).1
  have hIa : IntegrableOn (fun t => t ^ (a / 2 - 1) * g t) (Ioi 0) := by
    have := integrableOn_rpow_mul_norm (hconv (a / 2)); simpa using this
  have hIb : IntegrableOn (fun t => t ^ (b / 2 - 1) * g t) (Ioi 0) := by
    have := integrableOn_rpow_mul_norm (hconv (b / 2)); simpa using this
  have hIab : IntegrableOn (fun t => (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * g t) (Ioi 0) := by
    refine (hIa.add hIb).congr_fun ?_ measurableSet_Ioi
    intro t _; simp only [Pi.add_apply]; ring
  refine ⟨(∫ t in Ioi 0, (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * g t) / 2, ?_⟩
  intro s ha hb'
  refine (norm_completedRiemannZeta₀_le s).trans ?_
  have hIs : IntegrableOn (fun t => t ^ (s.re / 2 - 1) * g t) (Ioi 0) := by
    have := integrableOn_rpow_mul_norm (hconv (s.re / 2)); simpa using this
  have hmono : (∫ t in Ioi 0, t ^ (s.re / 2 - 1) * g t)
      ≤ ∫ t in Ioi 0, (t ^ (a / 2 - 1) + t ^ (b / 2 - 1)) * g t := by
    refine setIntegral_mono_on hIs hIab measurableSet_Ioi (fun t ht => ?_)
    have htpos : (0:ℝ) < t := ht
    have hgnn : 0 ≤ g t := norm_nonneg _
    have hpow : t ^ (s.re / 2 - 1) ≤ t ^ (a / 2 - 1) + t ^ (b / 2 - 1) := by
      rcases le_total t 1 with hle | hge
      · have h1 : t ^ (s.re / 2 - 1) ≤ t ^ (a / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge htpos hle (by linarith)
        have h2 : (0:ℝ) ≤ t ^ (b / 2 - 1) := Real.rpow_nonneg htpos.le _
        linarith
      · have h1 : t ^ (s.re / 2 - 1) ≤ t ^ (b / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_le hge (by linarith)
        have h2 : (0:ℝ) ≤ t ^ (a / 2 - 1) := Real.rpow_nonneg htpos.le _
        linarith
    simpa using mul_le_mul_of_nonneg_right hpow hgnn
  linarith

/-! ### The entire function `(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2)` -/

/-- `π^{w - 1/2} ((w - 1)(w - 1/2) Λ₀(2w - 1) + 1/4)`, the entire continuation of
`(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2)`. -/
def zetaPole (w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (w - 1 / 2) * ((w - 1) * (w - 1 / 2) * completedRiemannZeta₀ (2 * w - 1) + 1 / 4)

theorem differentiable_zetaPole : Differentiable ℂ zetaPole := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : Differentiable ℂ (fun w : ℂ => completedRiemannZeta₀ (2 * w - 1)) :=
    differentiable_completedZeta₀.comp (by fun_prop)
  have hc : Differentiable ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (w - 1 / 2)) :=
    fun w => ((differentiableAt_id (x := w)).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hπ)
  unfold zetaPole
  fun_prop

theorem zetaPole_eq {w : ℂ} (hw : 1 < w.re) :
    (w - 1) * (w - 1 / 2) * riemannZeta (2 * w - 1) * Gamma (w - 1 / 2) = zetaPole w := by
  have hu0 : 2 * w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hu1 : 1 - (2 * w - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hw1 : w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hw2 : w - 1 / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Gammaℝ (2 * w - 1) = ((Real.pi : ℂ) ^ (w - 1 / 2))⁻¹ * Gamma (w - 1 / 2) := by
    rw [Gammaℝ_def, ← cpow_neg]
    congr 2 <;> ring
  have hGne : Gammaℝ (2 * w - 1) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hΓ : Gamma (w - 1 / 2) ≠ 0 := by
    intro h; rw [hG, h, mul_zero] at hGne; exact hGne rfl
  have hP : (Real.pi : ℂ) ^ (w - 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  rw [riemannZeta_def_of_ne_zero hu0, hG, mul_assoc ((w - 1) * (w - 1 / 2)),
    div_mul_eq_mul_div, mul_div_mul_right _ _ hΓ, div_inv_eq_mul, completedRiemannZeta_eq,
    zetaPole]
  have e1 : (w - 1 / 2) * (1 / (2 * w - 1)) = 1 / 2 := by
    rw [mul_one_div, div_eq_iff hu0]; ring
  have e2 : (w - 1) * (1 / (1 - (2 * w - 1))) = -1 / 2 := by
    rw [mul_one_div, div_eq_iff hu1]; ring
  linear_combination (-((Real.pi : ℂ) ^ (w - 1 / 2) * (w - 1))) * e1 +
    (-((Real.pi : ℂ) ^ (w - 1 / 2) * (w - 1 / 2))) * e2

theorem exists_norm_zetaPole_le (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖zetaPole w‖ ≤ C * (1 + ‖w‖) ^ 2 := by
  obtain ⟨C0, hC0⟩ := completedRiemannZeta₀_bounded_on_strip (2 * a - 1) (2 * b - 1)
  refine ⟨Real.pi ^ (|b| + 1) * (max C0 0 + 1), by positivity, fun w ha hb => ?_⟩
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hπ1 : ‖(Real.pi : ℂ) ^ (w - 1 / 2)‖ ≤ Real.pi ^ (|b| + 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_pi_div_two]) ?_
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    have := le_abs_self b
    norm_num
    linarith
  have hZ : ‖completedRiemannZeta₀ (2 * w - 1)‖ ≤ max C0 0 :=
    (hC0 _ (by simp; linarith) (by simp; linarith)).trans (le_max_left _ _)
  have h1 : ‖w - 1‖ ≤ 1 + ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_; simp; linarith
  have h2 : ‖w - 1 / 2‖ ≤ 1 + ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_; norm_num; linarith
  have hin : ‖(w - 1) * (w - 1 / 2) * completedRiemannZeta₀ (2 * w - 1) + 1 / 4‖ ≤
      (max C0 0 + 1) * (1 + ‖w‖) ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h12 : ‖w - 1‖ * ‖w - 1 / 2‖ ≤ (1 + ‖w‖) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hq : ‖(1 / 4 : ℂ)‖ ≤ (1 + ‖w‖) ^ 2 := by
      norm_num; nlinarith
    calc ‖w - 1‖ * ‖w - 1 / 2‖ * ‖completedRiemannZeta₀ (2 * w - 1)‖ + ‖(1 / 4 : ℂ)‖
        ≤ (1 + ‖w‖) ^ 2 * max C0 0 + (1 + ‖w‖) ^ 2 := by
          gcongr
      _ = (max C0 0 + 1) * (1 + ‖w‖) ^ 2 := by ring
  rw [zetaPole, norm_mul]
  calc ‖(Real.pi : ℂ) ^ (w - 1 / 2)‖ *
        ‖(w - 1) * (w - 1 / 2) * completedRiemannZeta₀ (2 * w - 1) + 1 / 4‖
      ≤ Real.pi ^ (|b| + 1) * ((max C0 0 + 1) * (1 + ‖w‖) ^ 2) :=
        mul_le_mul hπ1 hin (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### Growth bookkeeping -/

/-- `c (1 + x)^a ≤ x^{a+1} + K` for `x ≥ 0`. -/
theorem exists_mul_one_add_rpow_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → c * (1 + x) ^ a ≤ x ^ (a + 1) + K := by
  set M : ℝ := max 1 (c * 2 ^ a) with hM
  refine ⟨c * (1 + M) ^ a, by positivity, fun x hx => ?_⟩
  rcases le_total x M with h | h
  · have : c * (1 + x) ^ a ≤ c * (1 + M) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) ha) hc
    have : 0 ≤ x ^ (a + 1) := Real.rpow_nonneg hx _
    linarith
  · have hx1 : 1 ≤ x := le_trans (le_max_left _ _) h
    have hx2 : c * 2 ^ a ≤ x := le_trans (le_max_right _ _) h
    have e1 : (1 + x) ^ a ≤ (2 * x) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha
    rw [Real.mul_rpow (by norm_num) hx] at e1
    have e2 : x ^ (a + 1) = x ^ a * x := Real.rpow_add_one (by linarith) a
    have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx _
    have : c * (1 + x) ^ a ≤ c * 2 ^ a * x ^ a := by
      calc c * (1 + x) ^ a ≤ c * (2 ^ a * x ^ a) := mul_le_mul_of_nonneg_left e1 hc
        _ = _ := by ring
    have : c * 2 ^ a * x ^ a ≤ x * x ^ a := mul_le_mul_of_nonneg_right hx2 hxa
    have : 0 ≤ c * (1 + M) ^ a := by positivity
    nlinarith

/-- **Normalization of a growth bound** by the maximum modulus principle: an entire `g` with
`‖g s‖ ≤ K exp(‖s‖^A)` on `|Re s| ≤ T` (`T ≥ 1`, any real `A`) satisfies
`‖g s‖ ≤ K exp(1 + (1 + ‖s‖)^{max A 0})` there. -/
theorem growth_normalize {g : ℂ → ℂ} (hg : Differentiable ℂ g) {T K A : ℝ} (hT : 1 ≤ T)
    (h : ∀ s : ℂ, |s.re| ≤ T → ‖g s‖ ≤ K * Real.exp (‖s‖ ^ A)) :
    ∀ s : ℂ, |s.re| ≤ T → ‖g s‖ ≤ K * Real.exp (1 + (1 + ‖s‖) ^ (max A 0)) := by
  have hK : 0 ≤ K := by
    have h0 := h 0 (by simp; linarith)
    have := (norm_nonneg (g 0)).trans h0
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hbig : ∀ s : ℂ, 1 ≤ ‖s‖ → ‖s‖ ^ A ≤ 1 + (1 + ‖s‖) ^ (max A 0) := by
    intro s hs
    have hpos : 0 ≤ (1 + ‖s‖) ^ (max A 0) := Real.rpow_nonneg (by positivity) _
    rcases le_total A 0 with hA | hA
    · have := Real.rpow_le_one_of_one_le_of_nonpos hs hA
      linarith
    · rw [max_eq_left hA]
      have := Real.rpow_le_rpow (norm_nonneg s) (by linarith : ‖s‖ ≤ 1 + ‖s‖) hA
      linarith
  intro s hs
  rcases le_total 1 ‖s‖ with h1 | h1
  · refine (h s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hbig s h1)) hK)
  · -- maximum modulus on the unit disc
    have hsph : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g z‖ ≤ K * Real.exp 1 := by
      intro z hz
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
      have hzre : |z.re| ≤ T := (abs_re_le_norm z).trans (by linarith)
      have := h z hzre
      rwa [hz, Real.one_rpow] at this
    have hcl : s ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using h1
    have := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg.diffContOnCl hsph hcl
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
    have : 0 ≤ (1 + ‖s‖) ^ (max A 0) := Real.rpow_nonneg (by positivity) _
    linarith

/-- `∑_ℓ (1 + |ℓ|)^p e^{-c|ℓ|}` converges. -/
theorem summable_one_add_abs_rpow_mul_exp (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun ℓ : ℤ => (1 + |(ℓ : ℝ)|) ^ p * Real.exp (-(c * |(ℓ : ℝ)|))) := by
  set m : ℕ := ⌈|p|⌉₊
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ m * Real.exp (-(c * n))) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul m hc)
    refine (h1.mul_left (Real.exp c)).congr fun n => ?_
    push_cast
    rw [show -c * ((n : ℝ) + 1) = c * (-1) + -(c * n) by ring, Real.exp_add]
    rw [show c * (-1 : ℝ) = -c by ring, Real.exp_neg]
    field_simp
    ring
  have hle : ∀ ℓ : ℤ, (1 + |(ℓ : ℝ)|) ^ p * Real.exp (-(c * |(ℓ : ℝ)|)) ≤
      (1 + (ℓ.natAbs : ℝ)) ^ m * Real.exp (-(c * (ℓ.natAbs : ℝ))) := by
    intro ℓ
    have habs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) ℓ.natAbs])
      ((le_abs_self p).trans (Nat.le_ceil _))
  have hZ : Summable (fun ℓ : ℤ =>
      (1 + (ℓ.natAbs : ℝ)) ^ m * Real.exp (-(c * (ℓ.natAbs : ℝ)))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun n => ?_, hnat.congr fun n => ?_⟩ <;> simp
  exact hZ.of_nonneg_of_le (fun ℓ => by positivity) hle

/-- `∑_ℓ (1 + |ℓ|)^{-2}` converges. -/
theorem summable_inv_one_add_abs_sq :
    Summable (fun ℓ : ℤ => ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h1.congr fun n => ?_
    push_cast; rw [one_div, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => ?_, hnat.congr fun n => ?_⟩ <;> simp

/-- **The majorant on all of `ℍ`**: `(1 + |ℓ|)^q e^{-c|ℓ|y} ≤ K (y + 1/y)^Q (1 + |ℓ|)^{-2}`. -/
theorem majorant_pointwise (q : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K Q : ℝ, 0 ≤ K ∧ 0 ≤ Q ∧ ∀ y : ℝ, 0 < y → ∀ ℓ : ℤ,
      (1 + |(ℓ : ℝ)|) ^ q * Real.exp (-(c * |(ℓ : ℝ)| * y)) ≤
        K * (y + y⁻¹) ^ Q * ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹ := by
  set m : ℕ := ⌈|q|⌉₊
  set M : ℕ := m + 2
  refine ⟨(M.factorial : ℝ) * Real.exp (c / 2) * (2 / c) ^ M, M, by positivity, by positivity,
    fun y hy ℓ => ?_⟩
  set t : ℝ := |(ℓ : ℝ)| with htdef
  have ht : 0 ≤ t := abs_nonneg _
  set b : ℝ := min y 1 with hbdef
  have hb : 0 < b := lt_min hy one_pos
  have hby : b ≤ y := min_le_left _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  set a : ℝ := c * b / 2 with hadef
  have ha : 0 < a := by positivity
  have h1 : (1 + t) ^ q ≤ (1 + t) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_abs_self q).trans (Nat.le_ceil _))
  have hacy : a ≤ c * y := by
    have : c * b ≤ c * y := mul_le_mul_of_nonneg_left hby hc.le
    have : 0 ≤ c * b := by positivity
    rw [hadef]; linarith
  have h2 : Real.exp (-(c * t * y)) ≤ Real.exp (-(a * t)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hacy ht
    nlinarith
  have h3 : (1 + t) ^ M ≤ (M.factorial : ℝ) * Real.exp (a * (1 + t)) / a ^ M := by
    have := Real.pow_div_factorial_le_exp (a * (1 + t)) (by positivity) M
    rw [mul_pow, div_le_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4 : 1 / b ≤ y + y⁻¹ := by
    rcases le_total y 1 with h | h
    · rw [hbdef, min_eq_left h, one_div]; linarith [inv_pos.2 hy]
    · rw [hbdef, min_eq_right h]; linarith [inv_pos.2 hy]
  have h5 : (1 / a) ^ M ≤ (2 / c) ^ M * (y + y⁻¹) ^ M := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ M
    have : 1 / a = 2 / c * (1 / b) := by rw [hadef]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hea : Real.exp a ≤ Real.exp (c / 2) := by
    refine Real.exp_le_exp.2 ?_
    rw [hadef]
    have : c * b ≤ c * 1 := mul_le_mul_of_nonneg_left hb1 hc.le
    linarith
  have hsq : 0 < (1 + t) ^ 2 := by positivity
  clear_value a b
  have key : (M.factorial : ℝ) * Real.exp (a * (1 + t)) / a ^ M * Real.exp (-(a * t)) =
      (M.factorial : ℝ) * Real.exp a * (1 / a) ^ M := by
    have e : Real.exp (a * (1 + t)) = Real.exp a * Real.exp (a * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, one_div, inv_pow, Real.exp_neg]
    field_simp
  have hM : (1 + t) ^ m = (1 + t) ^ M * ((1 + t) ^ 2)⁻¹ := by
    rw [show M = m + 2 from rfl, pow_add, mul_assoc, mul_inv_cancel₀ hsq.ne', mul_one]
  calc (1 + t) ^ q * Real.exp (-(c * t * y))
      ≤ (1 + t) ^ m * Real.exp (-(a * t)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + t) ^ M * Real.exp (-(a * t)) * ((1 + t) ^ 2)⁻¹ := by rw [hM]; ring
    _ ≤ (M.factorial : ℝ) * Real.exp (a * (1 + t)) / a ^ M * Real.exp (-(a * t)) *
          ((1 + t) ^ 2)⁻¹ := by gcongr
    _ = (M.factorial : ℝ) * Real.exp a * (1 / a) ^ M * ((1 + t) ^ 2)⁻¹ := by rw [key]
    _ ≤ (M.factorial : ℝ) * Real.exp (c / 2) * ((2 / c) ^ M * (y + y⁻¹) ^ M) *
          ((1 + t) ^ 2)⁻¹ := by gcongr
    _ = (M.factorial : ℝ) * Real.exp (c / 2) * (2 / c) ^ M * (y + y⁻¹) ^ ((M : ℕ) : ℝ) *
          ((1 + t) ^ 2)⁻¹ := by rw [Real.rpow_natCast]; ring


end AnalyticRankExpDecay.Shimura.Eisenstein

end

end
