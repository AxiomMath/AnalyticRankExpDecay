module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs

import AnalyticRankExpDecay.Analysis.Mellin.Decay
import AnalyticRankExpDecay.Mollifier.PoissonSeminorm
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff

/-!
# Uniform Mellin decay of the shell kernels `W^ε_{F,R,α}`

The shell kernel `W^ε_{F,R,α}(s) = 𝔐[G(x) F̃_R(εα/x)](s)` (`shellMellinKernel`) pairs the
cutoff `G = liCutoff` with the dyadic Fourier shell `F̃_R` (`arithmeticFourierShell`). On a
bounded strip `σ₁ ≤ Re s ≤ σ₂` we show
`|W^ε_{F,R,α}(s)| ≪ 𝒜(F) R^{-4} (1 + |Im s|)^{-12}` uniformly in `F ∈ C_c^∞`, `R ≥ 1`, `α > 0`
and `ε = ±1`, and that `W` vanishes once `α ≥ 4R`.

The proof writes `W(σ + it)` as the Fourier transform at `-t` of the compactly supported profile
`u ↦ e^{σu} G(e^u) N(z e^{-u})`, `z = εα/R`, where `N(v) = F̃_R(Rv)` is the normalized shell.
Sixteen powers of decay of `F̃` absorb the twelve derivatives at scale `R`, so the derivatives of
`N` of order `≤ 12` are `≪ 𝒜(F) R^{-4}`; the Faà di Bruno and Leibniz bounds carry this to the
profile, and twelve integrations by parts give the decay in `t`.

## Main results

* `Mollifier.exists_norm_shellMellinKernel_le`: the uniform decay on a strip, for `R ≥ 1`.
* `shellMellinKernel_eq_zero_of_large`: `W^ε_{F,R,α_t} = 0` for `t` beyond the frequency bound.
* `shellMellinKernel_decay`: the decay bound for dyadic `R = 2^j` and `ε ∈ {-1, 1}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

open MeasureTheory Set Filter

open scoped Topology

namespace AnalyticRankExpDecay

namespace Mollifier

/-! ### The cutoffs -/

theorem arithmeticShellCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : arithmeticShellCutoff x = 1 := by
  unfold arithmeticShellCutoff
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem arithmeticShellCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : arithmeticShellCutoff x = 0 := by
  unfold arithmeticShellCutoff
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem arithmeticShellCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) arithmeticShellCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (1 : ℝ))
    have hh : ∀ᶠ y : ℝ in 𝓝 0, |y| < 1 :=
      (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    filter_upwards [hh] with y hy
    exact arithmeticShellCutoff_eq_one hy.le
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_abs hx))

/-- The normalized shell cutoff: `ρ(v)` for `R = 1`, `ρ(v) - ρ(2v)` otherwise. -/
noncomputable def shellCut (R v : ℝ) : ℝ :=
  if R = 1 then arithmeticShellCutoff v else arithmeticShellCutoff v - arithmeticShellCutoff (2 * v)

theorem shellCut_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shellCut R) := by
  unfold shellCut
  split_ifs
  · exact arithmeticShellCutoff_contDiff
  · exact arithmeticShellCutoff_contDiff.sub
      (arithmeticShellCutoff_contDiff.comp (contDiff_const.mul contDiff_id))

theorem shellCut_tsupport (R : ℝ) : tsupport (shellCut R) ⊆ Icc (-2) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  have hab : |y| < 2 := by
    by_contra hh
    have h2 : 2 ≤ |y| := le_of_not_gt hh
    apply hy
    unfold shellCut
    rw [arithmeticShellCutoff_eq_zero h2, arithmeticShellCutoff_eq_zero
      (x := 2 * y) (by rw [abs_mul]; norm_num; linarith)]
    split_ifs <;> simp
  exact ⟨(abs_lt.mp hab).1.le, (abs_lt.mp hab).2.le⟩

theorem shellCut_tsupport_lower {R : ℝ} (hR : R ≠ 1) :
    tsupport (shellCut R) ⊆ {y : ℝ | 1 / 2 ≤ |y|} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_abs)
  intro y hy
  by_contra hh
  have hsmall : |y| ≤ 1 / 2 := (lt_of_not_ge hh).le
  apply hy
  unfold shellCut
  rw [ite_eq_right hR, arithmeticShellCutoff_eq_one (by linarith),
    arithmeticShellCutoff_eq_one (x := 2 * y) (by rw [abs_mul]; norm_num; linarith), sub_self]

theorem shellCut_derivatives_bounded :
    ∃ C > 0, ∀ R : ℝ, ∀ k ≤ 12, ∀ y : ℝ, ‖iteratedDeriv k (shellCut R) y‖ ≤ C := by
  have hb (R : ℝ) (k : ℕ) : ∃ C : ℝ, ∀ y, ‖iteratedDeriv k (shellCut R) y‖ ≤ C := by
    have hc := (shellCut_contDiff R).continuous_iteratedDeriv k
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hs : HasCompactSupport (iteratedDeriv k (shellCut R)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        ((Mellin.iteratedDeriv_tsupport_subset _ k).trans (shellCut_tsupport R))
    obtain ⟨y, hy⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport hs.norm
    exact ⟨_, hy⟩
  choose C hC using hb
  let B (k : ℕ) := |C 1 k| + |C 0 k| + 1
  refine ⟨∑ k ∈ Finset.range 13, B k, ?_, ?_⟩
  · exact Finset.sum_pos (fun k _ => by dsimp [B]; positivity) ⟨0, by simp⟩
  · intro R k hk y
    have hbound : ‖iteratedDeriv k (shellCut R) y‖ ≤ B k := by
      by_cases hR : R = 1
      · subst R
        exact (hC 1 k y).trans (by dsimp [B]; linarith [le_abs_self (C 1 k), abs_nonneg (C 0 k)])
      · have he : shellCut R = shellCut 0 := by
          funext z
          simp [shellCut, hR]
        rw [he]
        exact (hC 0 k y).trans (by dsimp [B]; linarith [le_abs_self (C 0 k), abs_nonneg (C 1 k)])
    exact hbound.trans (Finset.single_le_sum (fun j _ => by dsimp [B]; positivity)
      (Finset.mem_range.mpr (by omega)))

theorem liCutoff_tsupport : tsupport liCutoff ⊆ Set.Icc ((3 : ℝ) / 4) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  exact hx (liCutoff_eq_zero_of_notMem h)

/-- `u ↦ G(e^u)` as a complex function. -/
noncomputable def logCut (u : ℝ) : ℂ := (liCutoff (Real.exp u) : ℂ)

theorem logCut_contDiff : ContDiff ℝ (⊤ : ℕ∞) logCut :=
  Complex.ofRealCLM.contDiff.comp ((liCutoff_contDiff (n := ⊤)).comp Real.contDiff_exp)

theorem logCut_tsupport : tsupport logCut ⊆ Icc (Real.log (3 / 4)) (Real.log 2) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hG : liCutoff (Real.exp u) ≠ 0 := by
    intro h
    exact hu (by simp [logCut, h])
  have hs := liCutoff_tsupport (subset_closure hG)
  constructor
  · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 4) hs.1
    simpa using h
  · have h := Real.log_le_log (Real.exp_pos u) hs.2
    simpa using h

theorem logCut_derivatives_bounded :
    ∃ C > 0, ∀ k ≤ 12, ∀ u : ℝ, ‖iteratedDeriv k logCut u‖ ≤ C := by
  have hb (k : ℕ) : ∃ C : ℝ, ∀ u, ‖iteratedDeriv k logCut u‖ ≤ C := by
    have hc := logCut_contDiff.continuous_iteratedDeriv k
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hs : HasCompactSupport (iteratedDeriv k logCut) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        ((Mellin.iteratedDeriv_tsupport_subset _ k).trans logCut_tsupport)
    obtain ⟨y, hy⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport hs.norm
    exact ⟨_, hy⟩
  choose C hC using hb
  refine ⟨∑ k ∈ Finset.range 13, (|C k| + 1), ?_, ?_⟩
  · exact Finset.sum_pos (fun k _ => by positivity) ⟨0, by simp⟩
  · intro k hk u
    exact ((hC k u).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))).trans
      (Finset.single_le_sum (f := fun k => |C k| + 1) (fun j _ => by positivity)
        (Finset.mem_range.mpr (by omega)))

/-! ### The normalized shell -/

/-- `N(v) = F̃_R(R v)`. -/
noncomputable def normShell (F : ℝ → ℂ) (R v : ℝ) : ℂ :=
  shellCut R v • quadraticPoissonTransform F (R * v)

theorem normShell_eq {F : ℝ → ℂ} {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    normShell F R v = arithmeticFourierShell F R (R * v) := by
  unfold normShell shellCut arithmeticFourierShell
  split_ifs with hr
  · subst R; simp
  · have h1 : R * v / R = v := by field_simp
    have h2 : 2 * (R * v) / R = 2 * v := by field_simp
    rw [h1, h2, Complex.real_smul]

theorem normShell_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (normShell F R) :=
  (shellCut_contDiff R).smul
    ((quadraticPoissonTransform_contDiff hF hc).comp
      (contDiff_const.mul contDiff_id))

theorem exists_norm_iteratedDeriv_normShell_le :
    ∃ C > 0, ∀ (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      ∀ R : ℝ, 1 ≤ R → ∀ k ≤ 12, ∀ y : ℝ,
      ‖iteratedDeriv k (normShell F R) y‖ ≤ C * poissonSeminorm F / R ^ (4 : ℕ) := by
  obtain ⟨B, hB, hb⟩ := shellCut_derivatives_bounded
  refine ⟨(2 : ℝ) ^ (28 : ℕ) * B, by positivity, ?_⟩
  intro F hF hc R hR k hk y
  have hR0 : 0 < R := by linarith
  have hA := poissonSeminorm_nonneg F
  have hcut : ContDiff ℝ k (shellCut R) :=
    (shellCut_contDiff R).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hf : ContDiff ℝ k (quadraticPoissonTransform F) :=
    (quadraticPoissonTransform_contDiff hF hc).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hscaled : ContDiff ℝ k (fun z => quadraticPoissonTransform F (R * z)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  unfold normShell
  rw [Mellin.iteratedDeriv_real_smul hcut.contDiffAt hscaled.contDiffAt]
  apply (norm_sum_le _ _).trans
  have hterm (i : ℕ) (hi : i ≤ k) :
      ‖iteratedDeriv i (shellCut R) y •
          iteratedDeriv (k - i) (fun z => quadraticPoissonTransform F (R * z)) y‖ ≤
        B * ((2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F / R ^ (4 : ℕ)) := by
    by_cases hz : iteratedDeriv i (shellCut R) y = 0
    · rw [hz, zero_smul, norm_zero]; positivity
    · have hs := Mellin.iteratedDeriv_tsupport_subset (shellCut R) i (subset_closure hz)
      have hy : R = 1 ∨ 1 / 2 ≤ |y| := by
        by_cases hr : R = 1
        · exact Or.inl hr
        · exact Or.inr (shellCut_tsupport_lower hr hs)
      have hscale := congrFun (iteratedDeriv_comp_const_smul (n := k - i)
        (hf.of_le (by exact_mod_cast (Nat.sub_le k i))) R) y
      rw [hscale]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR0 _)]
      exact mul_le_mul (hb R i (by omega) y)
        (scaled_iteratedDeriv_quadraticPoissonTransform_le hF hc hR hy (by omega)) (by positivity)
        hB.le
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (B * ((2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F / R ^ (4 : ℕ))) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left (hterm i (by simpa using Finset.mem_range.mp hi))
        (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * (B * ((2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F / R ^ (4 : ℕ))) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ (2 : ℝ) ^ (12 : ℕ) * (B * ((2 : ℝ) ^ (16 : ℕ) * poissonSeminorm F / R ^ (4 : ℕ))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by ring

/-! ### Pullback along `u ↦ z e^{-u}` -/

theorem norm_iteratedDeriv_mul_exp_neg_le {z u : ℝ} (hz : |z| ≤ 4) (hu : Real.log (3 / 4) ≤ u)
    (i : ℕ) :
    ‖iteratedDeriv i (fun v => z * Real.exp (-v)) u‖ ≤ 8 := by
  have he : (fun v : ℝ => Real.exp (-v)) = fun v => Real.exp ((-1) * v) := by
    funext v; congr 1; ring
  rw [iteratedDeriv_const_mul_field, he, iteratedDeriv_exp_const_mul]
  simp only [neg_one_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (Real.exp_pos _)]
  have hu' : (1 / 2 : ℝ) ≤ Real.exp u := by
    have hh := Real.exp_le_exp.mpr hu
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)] at hh
    linarith
  have hb : Real.exp (-u) ≤ 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  nlinarith [Real.exp_pos (-u), abs_nonneg z]

/-- Faà di Bruno bound for `u ↦ g(z e^{-u})`. -/
theorem norm_iteratedDeriv_comp_mul_exp_neg_le {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {K : ℝ}
    (hK : ∀ k ≤ 12, ∀ v, ‖iteratedDeriv k g v‖ ≤ K) {z u : ℝ} (hz : |z| ≤ 4)
    (hu : Real.log (3 / 4) ≤ u) {k : ℕ} (hk : k ≤ 12) :
    ‖iteratedDeriv k (fun w => g (z * Real.exp (-w))) u‖ ≤ k.factorial * K * 8 ^ k := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => z * Real.exp (-v)) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)
  have h := norm_iteratedFDeriv_comp_le hg hγ (n := k)
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) u (C := K) (D := 8)
    (fun i hi => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hK i (hi.trans hk) _)
    (fun i hi _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (norm_iteratedDeriv_mul_exp_neg_le hz hu i).trans
        (le_self_pow₀ (by norm_num) (by omega)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h

/-! ### Leibniz bound -/

theorem norm_iteratedDeriv_mul_le {f g : ℝ → ℂ} {n : ℕ} {x : ℝ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ B) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  rw [iteratedDeriv_fun_mul hf hg]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using Finset.mem_range.mp hi
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i hin) (hB (n - i) (Nat.sub_le n i)) (norm_nonneg _) hA0)
        (Nat.cast_nonneg _)
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul]
      have hh : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hh]
      ring

/-! ### The kernel -/

/-- A dyadic Fourier shell vanishes once its argument exceeds `2R` in absolute value. -/
theorem arithmeticFourierShell_eq_zero {F : ℝ → ℂ} {R x : ℝ}
    (hR : 1 ≤ R) (hx : 2 * R ≤ |x|) : arithmeticFourierShell F R x = 0 := by
  unfold arithmeticFourierShell
  split_ifs with hr
  · rw [arithmeticShellCutoff_eq_zero (x := x) (by nlinarith)]
    simp
  · have hR0 : 0 < R := by linarith
    have h1 : 2 ≤ |x / R| := by
      rw [abs_div, abs_of_pos hR0]
      exact (le_div_iff₀ hR0).mpr (by nlinarith)
    have h2 : 2 ≤ |2 * x / R| := by
      rw [abs_div, abs_mul, abs_of_pos hR0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (le_div_iff₀ hR0).mpr
      nlinarith [abs_nonneg x]
    rw [arithmeticShellCutoff_eq_zero h1, arithmeticShellCutoff_eq_zero h2]
    simp

theorem shellMellinKernel_eq_zero_of_le {F : ℝ → ℂ} {R α : ℝ} {ε : ℤ}
    (hR : 1 ≤ R) (hα : 4 * R ≤ α) (hε : |(ε : ℝ)| = 1) (s : ℂ) :
    shellMellinKernel F R α ε s = 0 := by
  have hf : (fun x : ℝ => (liCutoff x : ℂ) * arithmeticFourierShell F R (ε * α / x)) = 0 := by
    funext x
    by_cases hx : liCutoff x = 0
    · simp [hx]
    · have hs := liCutoff_tsupport (subset_closure hx)
      have hx0 : 0 < x := by linarith [hs.1]
      have hα0 : 0 < α := by linarith
      have hb : 2 * R ≤ |(ε : ℝ) * α / x| := by
        rw [abs_div, abs_mul, hε, abs_of_pos hα0, abs_of_pos hx0, one_mul]
        apply (le_div_iff₀ hx0).mpr
        nlinarith [hs.2]
      simp [arithmeticFourierShell_eq_zero hR hb]
  unfold shellMellinKernel
  rw [hf]
  simp [mellinTransform]

/-- The kernel's profile `u ↦ e^{σu} G(e^u) N(z e^{-u})`. -/
noncomputable def shellProfile (F : ℝ → ℂ) (R z σ u : ℝ) : ℂ :=
  ((Real.exp (σ * u) : ℝ) : ℂ) * (logCut u * normShell F R (z * Real.exp (-u)))

theorem shellMellinKernel_eq_fourier {F : ℝ → ℂ} {R : ℝ} (hR : R ≠ 0) (α : ℝ) (ε : ℤ)
    (s : ℂ) :
    shellMellinKernel F R α ε s =
      fourierTransform (shellProfile F R (ε * α / R) s.re) (-s.im) := by
  unfold shellMellinKernel
  conv_lhs => rw [← Complex.re_add_im s]
  rw [Mellin.mellinTransform_eq_fourierTransform]
  congr 1
  funext u
  unfold Mellin.weightedLogProfile shellProfile logCut
  rw [normShell_eq hR, Complex.real_smul]
  have he : R * ((ε : ℝ) * α / R * Real.exp (-u)) = ε * α / Real.exp u := by
    rw [Real.exp_neg]; field_simp
  rw [he]

theorem shellProfile_contDiff {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (R z σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shellProfile F R z σ) :=
  (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
    (logCut_contDiff.mul ((normShell_contDiff hF hc R).comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))))

theorem shellProfile_tsupport (F : ℝ → ℂ) (R z σ : ℝ) :
    tsupport (shellProfile F R z σ) ⊆ Icc (Real.log (3 / 4)) (Real.log 2) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hn : logCut u ≠ 0 := by
    intro hz; exact hu (by simp [shellProfile, hz])
  exact logCut_tsupport (subset_closure hn)

/-- Uniform derivative bound for the profile. -/
theorem exists_norm_iteratedDeriv_shellProfile_le (σ₁ σ₂ : ℝ) :
    ∃ C > 0, ∀ (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      ∀ R : ℝ, 1 ≤ R → ∀ z : ℝ, |z| ≤ 4 → ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ k ≤ 12, ∀ u : ℝ,
      ‖iteratedDeriv k (shellProfile F R z σ) u‖ ≤ C * poissonSeminorm F / R ^ (4 : ℕ) := by
  obtain ⟨A, hA, ha⟩ := exists_norm_iteratedDeriv_normShell_le
  obtain ⟨KG, hKG, hkg⟩ := logCut_derivatives_bounded
  set S : ℝ := |σ₁| + |σ₂| with hS
  have hS0 : 0 ≤ S := by positivity
  set E : ℝ := (1 + S) ^ (12 : ℕ) * Real.exp S with hE
  refine ⟨2 ^ (24 : ℕ) * E * KG * ((Nat.factorial 12 : ℝ) * A * 8 ^ (12 : ℕ)),
    by positivity, ?_⟩
  intro F hF hc R hR z hz σ hσ₁ hσ₂ k hk u
  have hM := poissonSeminorm_nonneg F
  have hR0 : 0 < R := by linarith
  set KQ : ℝ := (Nat.factorial 12 : ℝ) * (A * poissonSeminorm F / R ^ (4 : ℕ)) * 8 ^ (12 : ℕ)
    with hKQ
  have hKQ0 : 0 ≤ KQ := by positivity
  by_cases hu : u ∈ Icc (Real.log (3 / 4)) (Real.log 2)
  · have hσ : |σ| ≤ S := by
      rw [hS]
      rcases le_total 0 σ with h | h
      · rw [abs_of_nonneg h]; linarith [le_abs_self σ₂, abs_nonneg σ₁]
      · rw [abs_of_nonpos h]; linarith [neg_abs_le σ₁, abs_nonneg σ₂]
    have hu1 : |u| ≤ 1 := by
      have h1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h2 : -1 ≤ Real.log (3 / 4) := by
        have := Real.add_one_le_exp (-1 : ℝ)
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h3 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
        linarith
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    have hσu : σ * u ≤ S := by
      calc σ * u ≤ |σ * u| := le_abs_self _
        _ = |σ| * |u| := abs_mul _ _
        _ ≤ S * 1 := mul_le_mul hσ hu1 (abs_nonneg _) hS0
        _ = S := mul_one S
    -- the exponential factor
    have hexp : ∀ i ≤ k, ‖iteratedDeriv i (fun v => ((Real.exp (σ * v) : ℝ) : ℂ)) u‖ ≤ E := by
      intro i hi
      rw [Mellin.iteratedDeriv_ofReal (by fun_prop), iteratedDeriv_exp_const_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul _ (Real.exp_le_exp.mpr hσu) (Real.exp_pos _).le (by positivity)
      calc |σ| ^ i ≤ (1 + S) ^ i := pow_le_pow_left₀ (abs_nonneg σ) (by linarith) i
        _ ≤ (1 + S) ^ (12 : ℕ) := pow_le_pow_right₀ (by linarith) (hi.trans hk)
    -- the pullback factor
    have hQ : ∀ i ≤ k, ‖iteratedDeriv i (fun w => normShell F R (z * Real.exp (-w))) u‖ ≤ KQ := by
      intro i hi
      have h := norm_iteratedDeriv_comp_mul_exp_neg_le (normShell_contDiff hF hc R)
        (fun k hk v => ha F hF hc R hR k hk v) hz hu.1 (hi.trans hk)
      refine h.trans ?_
      rw [hKQ]
      have hf : (i.factorial : ℝ) ≤ (Nat.factorial 12 : ℝ) := by
        exact_mod_cast Nat.factorial_le (hi.trans hk)
      have h8 : (8 : ℝ) ^ i ≤ 8 ^ (12 : ℕ) := pow_le_pow_right₀ (by norm_num) (hi.trans hk)
      have hX : 0 ≤ A * poissonSeminorm F / R ^ (4 : ℕ) := by positivity
      calc (i.factorial : ℝ) * (A * poissonSeminorm F / R ^ (4 : ℕ)) * 8 ^ i
          ≤ (Nat.factorial 12 : ℝ) * (A * poissonSeminorm F / R ^ (4 : ℕ)) * 8 ^ i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hX) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    have hcd1 : ContDiffAt ℝ k (fun v => ((Real.exp (σ * v) : ℝ) : ℂ)) u :=
      ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).of_le hk').contDiffAt
    have hcdG : ∀ m ≤ k, ContDiffAt ℝ m logCut u := fun m hm =>
      (logCut_contDiff.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
    have hcdQ : ∀ m ≤ k, ContDiffAt ℝ m (fun w => normShell F R (z * Real.exp (-w))) u :=
      fun m hm => (((normShell_contDiff hF hc R).comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))).of_le
          (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt
    have hprod : ∀ i ≤ k, ‖iteratedDeriv i
        (fun v => logCut v * normShell F R (z * Real.exp (-v))) u‖ ≤ 2 ^ (12 : ℕ) * KG * KQ := by
      intro i hi
      have h := norm_iteratedDeriv_mul_le (hcdG i hi) (hcdQ i hi)
        (fun j hj => hkg j (hj.trans (hi.trans hk)) u) (fun j hj => hQ j (hj.trans hi))
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ hKQ0
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hi.trans hk)) hKG.le
    have hcdP : ContDiffAt ℝ k (fun v => logCut v * normShell F R (z * Real.exp (-v))) u :=
      (hcdG k le_rfl).mul (hcdQ k le_rfl)
    have h := norm_iteratedDeriv_mul_le hcd1 hcdP hexp hprod
    have hE0 : 0 ≤ E := by positivity
    unfold shellProfile
    refine h.trans ?_
    calc (2 : ℝ) ^ k * E * (2 ^ (12 : ℕ) * KG * KQ)
        ≤ 2 ^ (12 : ℕ) * E * (2 ^ (12 : ℕ) * KG * KQ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hE0
      _ = _ := by rw [hKQ]; ring
  · have hh : iteratedDeriv k (shellProfile F R z σ) u = 0 := by
      by_contra hn
      exact hu (shellProfile_tsupport F R z σ
        (Mellin.iteratedDeriv_tsupport_subset _ k (subset_closure hn)))
    rw [hh, norm_zero]
    positivity

/-- The uniform shell Mellin decay. -/
theorem exists_norm_shellMellinKernel_le (σ₁ σ₂ : ℝ) :
    ∃ C > 0, ∀ (F : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      ∀ R : ℝ, 1 ≤ R → ∀ α : ℝ, 0 < α → ∀ ε : ℤ, |(ε : ℝ)| = 1 →
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖shellMellinKernel F R α ε s‖ ≤
        C * poissonSeminorm F / R ^ (4 : ℕ) / (1 + |s.im|) ^ (12 : ℕ) := by
  obtain ⟨B, hB, hb⟩ := exists_norm_iteratedDeriv_shellProfile_le σ₁ σ₂
  refine ⟨(2 : ℝ) ^ (12 : ℕ) * (4 * B), by positivity, ?_⟩
  intro F hF hc R hR α hα ε hε s hs₁ hs₂
  have hM := poissonSeminorm_nonneg F
  have hR0 : 0 < R := by linarith
  by_cases hαR : α ≤ 4 * R
  · have hz : |(ε : ℝ) * α / R| ≤ 4 := by
      rw [abs_div, abs_mul, hε, abs_of_pos hα, abs_of_pos hR0, one_mul]
      exact (div_le_iff₀ hR0).mpr (by linarith)
    rw [shellMellinKernel_eq_fourier hR0.ne' α ε s]
    set z : ℝ := (ε : ℝ) * α / R
    have hcs := shellProfile_contDiff hF hc R z s.re
    have hcompact : HasCompactSupport (shellProfile F R z s.re) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (shellProfile_tsupport F R z s.re)
    have hf := Mellin.fourierTransform_norm_le_of_compact hcs hcompact 12 (-s.im)
    rw [abs_neg] at hf
    have hwidth : Real.log 2 - Real.log (3 / 4) ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      norm_num at h2
      linarith
    have hlog : Real.log (3 / 4) ≤ Real.log 2 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hL (k : ℕ) (hk : k ≤ 12) :
        (∫ u : ℝ, ‖iteratedDeriv k (shellProfile F R z s.re) u‖) ≤
          2 * (B * poissonSeminorm F / R ^ (4 : ℕ)) := by
      have hh := Mellin.integral_norm_le_of_tsupport_subset_Icc
        (hcs.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
        hlog
        ((Mellin.iteratedDeriv_tsupport_subset _ k).trans (shellProfile_tsupport F R z s.re))
        (hb F hF hc R hR z hz s.re hs₁ hs₂ k hk)
      refine hh.trans ?_
      exact mul_le_mul_of_nonneg_right hwidth (by positivity)
    have h0 := hL 0 (by omega)
    have h12 := hL 12 le_rfl
    simp only [iteratedDeriv_zero] at h0
    refine hf.trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc (2 : ℝ) ^ 12 * ((∫ t, ‖shellProfile F R z s.re t‖) +
          ∫ t, ‖iteratedDeriv 12 (shellProfile F R z s.re) t‖)
        ≤ 2 ^ 12 * (2 * (B * poissonSeminorm F / R ^ (4 : ℕ)) +
          2 * (B * poissonSeminorm F / R ^ (4 : ℕ))) := by gcongr
      _ = _ := by ring
  · rw [shellMellinKernel_eq_zero_of_le hR (le_of_not_ge hαR) hε s, norm_zero]
    positivity

end Mollifier

/-! ### The shell kernels of the finite-mollifier estimate -/

open Mollifier

/-- The kernel `W^ε_{F,R,α_t}` vanishes when `t` exceeds the frequency bound `8RcH₀/(b²D)` of
the shell `F̃_R`. -/
theorem shellMellinKernel_eq_zero_of_large (F : ℝ → ℂ) (D H₀ c b t R : ℝ) (hD : 0 < D)
    (hH₀ : 0 < H₀) (hc : 0 < c) (hb : 0 < b) (hR : ∃ j : ℕ, R = 2 ^ j)
    (ε : ℤ) (hε : ε = -1 ∨ ε = 1) (hlarge : 8 * R * c * H₀ / (b ^ 2 * D) < t) (s : ℂ) :
    shellMellinKernel F R (t * b ^ 2 * D / (2 * c * H₀)) ε s = 0 := by
  rcases hR with ⟨j, hj⟩
  have hR1 : 1 ≤ R := by
    rw [hj]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (by omega : 0 ≤ j)
  have hεe : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  apply shellMellinKernel_eq_zero_of_le hR1 _ hεe s
  apply (le_div_iff₀ (by positivity : 0 < 2 * c * H₀)).mpr
  have hh := (div_lt_iff₀ (by positivity : 0 < b ^ 2 * D)).mp hlarge
  nlinarith

/-- Let `F ∈ C_c^∞(ℝ)`, `R ∈ {2^j : j ≥ 0}`, `α > 0`, `ε ∈ {-1, 1}` and `s ∈ ℂ`. On every fixed
bounded interval of values of `Re s`,
`|W^ε_{F,R,α}(s)| ≪ 𝒜(F) R^{-4} (1 + |Im s|)^{-12}`, with a constant uniform in `F, R, α, ε,
Im s` (it depends only on the interval). -/
theorem shellMellinKernel_decay (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → ℂ) (R α : ℝ) (ε : ℤ) (s : ℂ),
      ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → (∃ j : ℕ, R = 2 ^ j) → 0 < α →
      (ε = -1 ∨ ε = 1) → σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖shellMellinKernel F R α ε s‖ ≤
          C * poissonSeminorm F * R ^ (-4 : ℤ) * (1 + |s.im|) ^ (-12 : ℤ) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_shellMellinKernel_le σ₁ σ₂
  refine ⟨C, hC.le, ?_⟩
  intro F R α ε s hF hc hR hα hε hs₁ hs₂
  obtain ⟨j, rfl⟩ := hR
  have hR1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hεe : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have h := hb F hF hc _ hR1 α hα ε hεe s hs₁ hs₂
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  simpa only [div_eq_mul_inv] using h

end AnalyticRankExpDecay

end
