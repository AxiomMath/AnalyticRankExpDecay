module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.MixedGammaError
import AnalyticRankExpDecay.Detector.GammaDetectorSmooth
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The `L¹` bound for the renormalized Fourier error

The renormalized error is `h_err(t) = ζ_-(t) e^{t/2} (F_Γ(t) - G_f(D,j) e^{-t})`, where `ζ_-` is
the smooth left cutoff. Expanding `∂_y^b h_err^{(ν)}` by Leibniz' rule into derivatives of the
cutoff, of `e^{t/2}` and of the mixed gamma error of `MixedGammaError` gives an `L¹` bound
`O(e^{-ρ j / 2})` for every `b ≤ 32`, `ν ≤ 67`.

## Main results

* `DerivativeKernel.detectorError_L1_bound`: the `L¹` bound for `∂_y^b h_err^{(ν)}`.
* `DerivativeKernel.gammaDetector_joint_contDiffOn`: joint smoothness of the gamma detector.
* `DerivativeKernel.exists_norm_iteratedDeriv_negativeCutoff_le`: the derivatives of `ζ_-` are
  bounded.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.6 (Fourier inversion and the exact
  coefficient identity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Filter MeasureTheory Finset

open scoped Topology ContDiff

namespace DerivativeKernel

/-- The negative cutoff `ζ_-(t) = smoothTransition (t+2)` is smooth. -/
lemma negativeCutoff_contDiff {n : ℕ} : ContDiff ℝ n negativeCutoff := by
  have hshift : ContDiff ℝ (n : ℕ∞) (fun t : ℝ => t + 2) := by fun_prop
  have h := (Real.smoothTransition.contDiff (n := (n : ℕ∞))).comp hshift
  convert h using 1
  ext t
  rfl

lemma negativeCutoff_range (t : ℝ) : negativeCutoff t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  dsimp [negativeCutoff]
  exact ⟨Real.smoothTransition.nonneg (t + 2), Real.smoothTransition.le_one (t + 2)⟩

lemma negativeCutoff_zero {t : ℝ} (ht : t ≤ -2) : negativeCutoff t = 0 := by
  dsimp [negativeCutoff]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma negativeCutoff_one {t : ℝ} (ht : -1 ≤ t) : negativeCutoff t = 1 := by
  dsimp [negativeCutoff]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma negativeCutoff_iteratedDeriv_zero_left (m : ℕ) {t : ℝ} (ht : t ≤ -2) :
    iteratedDeriv m negativeCutoff t = 0 := by
  have he : EqOn negativeCutoff (fun _ => (0 : ℝ)) (Set.Iio (-2 : ℝ)) := by
    intro x hx
    exact negativeCutoff_zero hx.le
  have hm : EqOn (iteratedDeriv m negativeCutoff) (fun _ => (0 : ℝ)) (Set.Iio (-2 : ℝ)) := by
    intro x hx
    simpa only [iteratedDeriv_fun_const_zero] using
      he.iteratedDeriv_of_isOpen isOpen_Iio m hx
  have hc := hm.closure
    (ContDiff.continuous_iteratedDeriv' m (negativeCutoff_contDiff (n := m))) continuous_const
  rw [closure_Iio] at hc
  exact hc ht

lemma negativeCutoff_iteratedDeriv_zero_right (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : -1 ≤ t) :
    iteratedDeriv m negativeCutoff t = 0 := by
  have he : EqOn negativeCutoff (fun _ => (1 : ℝ)) (Set.Ioi (-1 : ℝ)) := by
    intro x hx
    exact negativeCutoff_one hx.le
  have hh : EqOn (iteratedDeriv m negativeCutoff) (fun _ => (0 : ℝ)) (Set.Ioi (-1 : ℝ)) := by
    intro x hx
    simpa only [iteratedDeriv_const, Nat.ne_of_gt hm, ite_false] using
      he.iteratedDeriv_of_isOpen isOpen_Ioi m hx
  have hc := hh.closure
    (ContDiff.continuous_iteratedDeriv' m (negativeCutoff_contDiff (n := m))) continuous_const
  rw [closure_Ioi] at hc
  exact hc ht

lemma exists_norm_iteratedDeriv_negativeCutoff_le (m : ℕ) :
    ∃ C > 0, ∀ t : ℝ, ‖iteratedDeriv m negativeCutoff t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) (-1))).exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedDeriv' m (negativeCutoff_contDiff (n := m))).continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t
  by_cases hm : m = 0
  · subst m
    simp only [iteratedDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (negativeCutoff_range t).1]
    exact (negativeCutoff_range t).2.trans (le_max_left _ _)
  · by_cases hl : t ≤ -2
    · rw [negativeCutoff_iteratedDeriv_zero_left m hl, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · by_cases hr : -1 ≤ t
      · rw [negativeCutoff_iteratedDeriv_zero_right m (Nat.pos_of_ne_zero hm) hr, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
      · exact (hC t ⟨by linarith, by linarith⟩).trans (le_max_right _ _)

/-! ### Joint smoothness of the actual gamma detector -/

/-- The gamma detector with the actual parameters is jointly smooth in `(y, t)` near `y`. -/
lemma gammaDetector_joint_contDiffOn (f : HolomorphicNewform) {ρ D a₀ v y : ℝ} {j : ℕ}
    (hD : 1 < D) (hj : 0 < j) (hv : v ≠ 0) (hy : 1 < conductorScale f D y)
    (ha₀ : 1 < conductorScale f D a₀) :
    ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => gammaDetector
        (preGammaDetector ρ j (conductorDisplacement f D j p.1) (cutoffScaleRatio f D a₀ p.1) v)
        (halfWeight f) (modelShift D j) p.2) (V ×ˢ univ) := by
  set U₀ : Set ℝ := {z | 1 < conductorScale f D z} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_lt continuous_const (contDiff_conductorScale f D).continuous
  have hlog := contDiffOn_logConductor f D
  have hlogpos : ∀ z ∈ U₀, 0 < logConductor f D z := fun z hz => Real.log_pos hz
  have hL : 0 < Real.log D := Real.log_pos hD
  have hδ : 0 < modelShift D j := div_pos (by exact_mod_cast hj) hL
  have hla : 0 < logConductor f D a₀ := Real.log_pos ha₀
  have hdC : ContDiffOn ℝ (⊤ : ℕ∞) (conductorDisplacement f D j) U₀ :=
    (contDiffOn_const.mul hlog).sub contDiffOn_const
  set c := conductorDisplacement f D j y
  set V : Set ℝ := U₀ ∩ conductorDisplacement f D j ⁻¹' Metric.ball c 1
  have hVo : IsOpen V := hdC.continuousOn.isOpen_inter_preimage hU₀o Metric.isOpen_ball
  have hyV : y ∈ V := ⟨hy, Metric.mem_ball_self one_pos⟩
  refine ⟨V, hVo, hyV, ?_⟩
  have hVU : V ⊆ U₀ := inter_subset_left
  have hjd : ∀ z ∈ U₀, (j : ℝ) + conductorDisplacement f D j z =
      modelShift D j * logConductor f D z := fun z _ => by unfold conductorDisplacement; ring
  have hw : ∀ z ∈ U₀, 1 / (v * cutoffScaleRatio f D a₀ z) =
      logConductor f D z / (v * logConductor f D a₀) := fun z hz => by
    unfold cutoffScaleRatio lowerLogScale
    have := (hlogpos z hz).ne'
    field_simp
  have hcurve : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      ((conductorDisplacement f D j p.1, 1 / ((j : ℝ) + conductorDisplacement f D j p.1),
        1 / (v * cutoffScaleRatio f D a₀ p.1), p.2) : ℝ × ℝ × ℝ × ℝ)) (V ×ˢ univ) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => conductorDisplacement f D j p.1)
        (V ×ˢ univ) := (hdC.mono hVU).comp contDiffOn_fst (fun p hp => hp.1)
    have hl1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => logConductor f D p.1) (V ×ˢ univ) :=
      (hlog.mono hVU).comp contDiffOn_fst (fun p hp => hp.1)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 1 / ((j : ℝ) + conductorDisplacement f D j p.1)) (V ×ˢ univ) := by
      have hq : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => 1 / (modelShift D j * logConductor f D p.1)) (V ×ˢ univ) :=
        contDiffOn_const.div (contDiffOn_const.mul hl1) fun p hp =>
          (mul_pos hδ (hlogpos _ (hVU hp.1))).ne'
      refine hq.congr fun p hp => ?_
      simp only [hjd _ (hVU hp.1)]
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 1 / (v * cutoffScaleRatio f D a₀ p.1)) (V ×ˢ univ) := by
      refine (hl1.div_const (v * logConductor f D a₀)).congr fun p hp => ?_
      simp only [hw _ (hVU hp.1)]
    exact h1.prodMk (h2.prodMk (h3.prodMk contDiffOn_snd))
  have hT := (Detector.gammaDetectorLift_contDiff ρ j c
    (lt_of_lt_of_le one_pos (one_le_halfWeight f)) (modelShift D j)).comp_contDiffOn hcurve
  refine hT.congr fun p hp => ?_
  have hd : |conductorDisplacement f D j p.1 - c| ≤ 1 := by
    have := hp.1.2
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
    exact this.le
  exact Detector.gammaDetector_eq_gammaDetectorLift hd _ _ _

/-! ### Derivatives of the elementary factors -/

lemma iteratedDeriv_ofReal_comp (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    iteratedDeriv n (fun s => ((f s : ℝ) : ℂ)) = fun s => ((iteratedDeriv n f s : ℝ) : ℂ) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun s => ((f s : ℝ) : ℂ)) = fun s => ((deriv f s : ℝ) : ℂ) := by
      funext s
      exact (((hf.differentiable (by simp)) s).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', hd, ih (contDiff_infty_iff_deriv.mp hf).2, iteratedDeriv_succ']

lemma iteratedDeriv_exp_half (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (t / 2)) =
      fun t => (1 / 2 : ℝ) ^ n * Real.exp (t / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have := (((hasDerivAt_id t).div_const 2).exp).const_mul ((1 / 2 : ℝ) ^ n)
    simp only [id] at this
    rw [this.deriv]
    ring

lemma iteratedDeriv_exp_neg (n : ℕ) (G : ℝ) :
    iteratedDeriv n (fun s : ℝ => (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ)) =
      fun s => (-1 : ℂ) ^ n * (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h1 : HasDerivAt (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ)) ((-Real.exp (-s) : ℝ) : ℂ) s := by
      have := ((hasDerivAt_neg s).exp).ofReal_comp
      simpa using this
    rw [(h1.const_mul ((-1 : ℂ) ^ n * (G : ℂ))).deriv]
    push_cast
    ring

/-- The weight `w(t) = ζ_-(t) e^{t/2}`. -/
noncomputable def weightFn (t : ℝ) : ℝ := negativeCutoff t * Real.exp (t / 2)

lemma weightFn_contDiff : ContDiff ℝ (⊤ : ℕ∞) weightFn := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) negativeCutoff := by
    rw [contDiff_infty]; intro n; exact negativeCutoff_contDiff
  exact h1.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))

lemma exists_norm_iteratedDeriv_weightFn_le (i : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
    ‖iteratedDeriv i weightFn t‖ ≤ K * Real.exp (t / 2) ∧
      (t ≤ -2 → iteratedDeriv i weightFn t = 0) := by
  choose B hBpos hB using exists_norm_iteratedDeriv_negativeCutoff_le
  have h1 : ContDiff ℝ (⊤ : ℕ∞) negativeCutoff := by
    rw [contDiff_infty]; intro n; exact negativeCutoff_contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (t / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2)
  have hL : ∀ t, iteratedDeriv i weightFn t = ∑ k ∈ Finset.range (i + 1),
      (i.choose k : ℝ) * iteratedDeriv k negativeCutoff t *
        ((1 / 2 : ℝ) ^ (i - k) * Real.exp (t / 2)) := by
    intro t
    have := iteratedDeriv_fun_mul (n := i) (x := t) (h1.contDiffAt.of_le (by simp))
      (h2.contDiffAt.of_le (by simp))
    unfold weightFn
    rw [this]
    simp only [iteratedDeriv_exp_half]
  refine ⟨∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k,
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hBpos k).le, fun t => ⟨?_, ?_⟩⟩
  · rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hn : ‖(i.choose k : ℝ) * iteratedDeriv k negativeCutoff t *
        ((1 / 2 : ℝ) ^ (i - k) * Real.exp (t / 2))‖ = (i.choose k : ℝ) *
        ‖iteratedDeriv k negativeCutoff t‖ * ((1 / 2 : ℝ) ^ (i - k) * Real.exp (t / 2)) := by
      rw [norm_mul, norm_mul, Real.norm_natCast,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i - k) * Real.exp (t / 2))]
    rw [hn]
    have hk := hB k t
    have hBk := (hBpos k).le
    have hp : (1 / 2 : ℝ) ^ (i - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he := (Real.exp_pos (t / 2)).le
    calc (i.choose k : ℝ) * ‖iteratedDeriv k negativeCutoff t‖ *
          ((1 / 2 : ℝ) ^ (i - k) * Real.exp (t / 2))
        ≤ (i.choose k : ℝ) * B k * (1 * Real.exp (t / 2)) := by gcongr
      _ = (i.choose k : ℝ) * B k * Real.exp (t / 2) := by rw [one_mul]
  · intro ht
    rw [hL]
    exact Finset.sum_eq_zero fun k _ => by
      rw [negativeCutoff_iteratedDeriv_zero_left k ht]; ring

lemma detectorError_eq_weight (FΓ : ℝ → ℂ) (G : ℝ) :
    detectorError FΓ G = fun t => ((weightFn t : ℝ) : ℂ) *
      (FΓ t - (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) := by
  funext t
  unfold detectorError weightFn
  push_cast
  ring

/-! ### The Leibniz argument for an abstract jointly smooth detector -/

lemma expNeg_contDiff (G : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ)) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg))

lemma integrable_and_integral_weightFn_le {F : ℝ → ℝ → ℂ} {V : Set ℝ} (hVo : IsOpen V) {y : ℝ}
    (hyV : y ∈ V)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) (V ×ˢ Set.univ)) (G : ℝ) (b ν : ℕ)
    (K : ℕ → ℝ) (hK0 : ∀ i, 0 ≤ K i)
    (hK : ∀ i t, ‖iteratedDeriv i weightFn t‖ ≤ K i * Real.exp (t / 2) ∧
      (t ≤ -2 → iteratedDeriv i weightFn t = 0))
    (Cm : ℕ → ℝ)
    (hint : ∀ m ≤ ν, IntegrableOn (fun t : ℝ => Real.exp (t / 2) *
      ‖iteratedDeriv b (fun y' : ℝ => iteratedDeriv m (F y') t -
        (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) y‖) (Ioi (-2 : ℝ)))
    (hbd : ∀ m ≤ ν, ∫ t in Ioi (-2 : ℝ), Real.exp (t / 2) *
      ‖iteratedDeriv b (fun y' : ℝ => iteratedDeriv m (F y') t -
        (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) y‖ ≤ Cm m) :
    Integrable (fun t : ℝ =>
      ‖iteratedDeriv b (fun y' : ℝ => iteratedDeriv ν (detectorError (F y') G) t) y‖) ∧
    ∫ t : ℝ, ‖iteratedDeriv b (fun y' : ℝ => iteratedDeriv ν (detectorError (F y') G) t) y‖ ≤
      ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ) * K i * Cm (ν - i) := by
  -- smoothness in `t` on `V`
  have hFz : ∀ z ∈ V, ContDiff ℝ (⊤ : ℕ∞) (F z) := fun z hz => by
    have h := hF.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (z, t)) Set.univ) (fun t _ => ⟨hz, Set.mem_univ t⟩)
    exact contDiffOn_univ.1 h
  have hΩ : ∀ z ∈ V, ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun s => F z s - (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ)) t =
        iteratedDeriv m (F z) t - (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) := by
    intro z hz m t
    rw [iteratedDeriv_fun_sub ((hFz z hz).contDiffAt.of_le (by simp))
      ((expNeg_contDiff G).contDiffAt.of_le (by simp)), iteratedDeriv_exp_neg]
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((weightFn t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp weightFn_contDiff
  have hLeib : ∀ z ∈ V, ∀ t, iteratedDeriv ν (detectorError (F z) G) t =
      ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℂ) * ((iteratedDeriv i weightFn t : ℝ) : ℂ) *
        (iteratedDeriv (ν - i) (F z) t -
          (-1 : ℂ) ^ (ν - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) := by
    intro z hz t
    rw [detectorError_eq_weight, iteratedDeriv_fun_mul (hW.contDiffAt.of_le (by simp))
      (((hFz z hz).sub (expNeg_contDiff G)).contDiffAt.of_le (by simp))]
    simp only [iteratedDeriv_ofReal_comp _ weightFn_contDiff, hΩ z hz]
  -- regularity in `y`
  have hZcd : ∀ (m : ℕ) (t : ℝ), ContDiffAt ℝ b (fun z => iteratedDeriv m (F z) t -
      (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) y := by
    intro m t
    have h2 := contDiffOn_iteratedDeriv_partialSnd hF (hVo.prod isOpen_univ) m
    have h3 := h2.comp (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ => (z, t)) V) (fun z hz => ⟨hz, Set.mem_univ t⟩)
    exact ((h3.contDiffAt (hVo.mem_nhds hyV)).sub contDiffAt_const).of_le (by simp)
  set Z : ℕ → ℝ → ℂ := fun m t => iteratedDeriv b (fun z => iteratedDeriv m (F z) t -
      (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) y with hZdef
  have hX : ∀ t, iteratedDeriv b (fun y' => iteratedDeriv ν (detectorError (F y') G) t) y =
      ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℂ) * ((iteratedDeriv i weightFn t : ℝ) : ℂ) *
        Z (ν - i) t := by
    intro t
    have hev : (fun y' => iteratedDeriv ν (detectorError (F y') G) t) =ᶠ[𝓝 y]
        (fun z => ∑ i ∈ Finset.range (ν + 1),
          (ν.choose i : ℂ) * ((iteratedDeriv i weightFn t : ℝ) : ℂ) *
            (iteratedDeriv (ν - i) (F z) t -
              (-1 : ℂ) ^ (ν - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ))) := by
      filter_upwards [hVo.mem_nhds hyV] with z hz
      exact hLeib z hz t
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sum fun i _ =>
      contDiffAt_const.mul (hZcd (ν - i) t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_const_mul_field]
  -- continuity in `t`
  have hXc : Continuous (fun t : ℝ =>
      iteratedDeriv b (fun y' => iteratedDeriv ν (detectorError (F y') G) t) y) := by
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => detectorError (F p.1) G p.2)
        (V ×ˢ Set.univ) := by
      have e : (fun p : ℝ × ℝ => detectorError (F p.1) G p.2) = fun p =>
          ((weightFn p.2 : ℝ) : ℂ) * (F p.1 p.2 - (G : ℂ) * ((Real.exp (-p.2) : ℝ) : ℂ)) := by
        funext p; rw [detectorError_eq_weight]
      rw [e]
      exact (hW.comp contDiff_snd).contDiffOn.mul
        (hF.sub ((expNeg_contDiff G).comp contDiff_snd).contDiffOn)
    have h1 := contDiffOn_iteratedDeriv_partialSnd hH (hVo.prod isOpen_univ) ν
    have h2 := contDiffOn_iteratedDeriv_partialFst h1 (hVo.prod isOpen_univ) b
    have h3 := h2.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (y, t)) Set.univ) (fun t _ => ⟨hyV, Set.mem_univ t⟩)
    exact (contDiffOn_univ.1 h3).continuous
  -- the dominating function
  set g : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ) * K i *
      (Ioi (-2 : ℝ)).indicator (fun t => Real.exp (t / 2) * ‖Z (ν - i) t‖) t with hgdef
  have hpt : ∀ t, ‖iteratedDeriv b (fun y' => iteratedDeriv ν (detectorError (F y') G) t) y‖ ≤
      g t := by
    intro t
    rw [hX t]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real]
    have hc : (0 : ℝ) ≤ ν.choose i := Nat.cast_nonneg _
    by_cases ht : t ≤ -2
    · rw [(hK i t).2 ht, norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hc (hK0 i)) (Set.indicator_nonneg
        (fun s _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) t)
    · rw [Set.indicator_of_mem (show t ∈ Ioi (-2 : ℝ) from lt_of_not_ge ht)]
      calc (ν.choose i : ℝ) * ‖iteratedDeriv i weightFn t‖ * ‖Z (ν - i) t‖
          ≤ (ν.choose i : ℝ) * (K i * Real.exp (t / 2)) * ‖Z (ν - i) t‖ := by
            gcongr; exact (hK i t).1
        _ = _ := by ring
  have hgi : Integrable g := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((hint (ν - i) (Nat.sub_le ν i)).integrable_indicator measurableSet_Ioi).const_mul _
  have hXi : Integrable (fun t : ℝ =>
      ‖iteratedDeriv b (fun y' => iteratedDeriv ν (detectorError (F y') G) t) y‖) :=
    hgi.mono' hXc.norm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [norm_norm]; exact hpt t)
  refine ⟨hXi, (integral_mono hXi hgi hpt).trans ?_⟩
  rw [hgdef, integral_finsetSum _ fun i _ =>
    ((hint (ν - i) (Nat.sub_le ν i)).integrable_indicator measurableSet_Ioi).const_mul _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul, integral_indicator measurableSet_Ioi]
  exact mul_le_mul_of_nonneg_left (hbd (ν - i) (Nat.sub_le ν i))
    (mul_nonneg (Nat.cast_nonneg _) (hK0 i))

end DerivativeKernel

/-- **`L¹` bound for the derivatives of the renormalized Fourier error.** Fix a newform `f` and
`0 < a_e < a₀ < a₁ < a_f` (so `I^ext = [a_e, a_f]`). There is a fixed threshold `D₀` such that for
every `0 < ρ ≤ ϱ`, `b ≤ 32`, `ν ≤ 67` there is a constant `C > 0` (depending on `f, ρ, b, ν` and the
fixed intervals only) such that for all `D ≥ D₀`, `J₀ ≤ j ≤ L/32` (`L = log D`), `0 < v ≤ 1/2`,
`y ∈ I^ext`, the function `t ↦ ‖∂_y^b h_err^{(ν)}(t)‖` is integrable on `ℝ` with `L¹` norm at
most `C e^{-ρ j/2}`.
Here `h_err(t) = ζ_-(t) e^{t/2} (F_Γ(t) - G_f(D,j) e^{-t})` (`detectorError`), where `F_Γ = F_Γ(y)`
is the gamma-convolved detector with the actual parameters `κ = κ_f`, `δ = j/L`,
`F₀ = F_{0;ρ,j,d,γ,v}` with `d = d_f(D,j,y)`, `γ = c_- / c_f(D,y)`; `h_err^{(ν)}` is the `ν`-th
derivative in `t`, and `∂_y^b` is the `b`-th derivative in `y`. -/
theorem exists_integral_norm_iteratedDeriv_detectorError_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ) (j : ℕ) (v y : ℝ),
        D₀ ≤ D → initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
        0 < v → v ≤ 1 / 2 → y ∈ Set.Icc ae af →
          MeasureTheory.Integrable
              (fun t : ℝ =>
                ‖iteratedDeriv b (fun y' : ℝ =>
                    iteratedDeriv ν
                      (detectorError
                        (gammaDetector
                          (preGammaDetector ρ j (conductorDisplacement f D j y')
                            (cutoffScaleRatio f D a₀ y') v)
                          (halfWeight f) (modelShift D j))
                        (gammaNormalizer f D j)) t) y‖) ∧
          ∫ t : ℝ,
              ‖iteratedDeriv b (fun y' : ℝ =>
                  iteratedDeriv ν
                    (detectorError
                      (gammaDetector
                        (preGammaDetector ρ j (conductorDisplacement f D j y')
                          (cutoffScaleRatio f D a₀ y') v)
                        (halfWeight f) (modelShift D j))
                      (gammaNormalizer f D j)) t) y‖
            ≤ C * Real.exp (-(ρ * j) / 2) := by
  classical
  obtain ⟨D₁, hD₁⟩ := exists_integral_mixedGammaError_le f ae a₀ a₁ af hae h0 h01 h1
  have hq : 0 < Real.sqrt (level f : ℝ) :=
    Real.sqrt_pos.2 (by have := f.one_le_q; unfold level; exact_mod_cast this)
  refine ⟨max D₁ (max 2 (2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1)), ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  choose K hK0 hK using DerivativeKernel.exists_norm_iteratedDeriv_weightFn_le
  have hspec := fun m (hm : m ≤ ν) => hD₁ ρ hρ hρϱ b m hb (hm.trans hν)
  set Cf : ℕ → ℝ := fun m => if hm : m ≤ ν then Classical.choose (hspec m hm) else 1 with hCf
  have hCf_pos : ∀ m, 0 < Cf m := fun m => by
    by_cases hm : m ≤ ν
    · simp only [hCf, hm, ↓reduceDIte]; exact (Classical.choose_spec (hspec m hm)).1
    · simp only [hCf, hm, ↓reduceDIte]; exact one_pos
  refine ⟨∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ) * K i * Cf (ν - i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK0 i)) (hCf_pos _).le) one_pos, ?_⟩
  intro D j v y hD hj hjL hv hv' hy
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD2 : 2 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD3 : 2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hcs : ∀ z, ae ≤ z → 1 < conductorScale f D z := by
    intro z hz
    have hpos : 0 < Real.sqrt (level f : ℝ) * ae := mul_pos hq hae
    have h1 : 2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) < D := by linarith
    rw [div_lt_iff₀ hpos] at h1
    have h2 : 2 * Real.pi < Real.sqrt (level f : ℝ) * D * ae := by linarith
    have h3 : 1 < conductorScale f D ae := by
      unfold conductorScale
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le h3 (conductorScale_mono f (by linarith) hz)
  have hj0 : 0 < j := lt_of_lt_of_le (by unfold initialDerivativeOrder; positivity) hj
  obtain ⟨V, hVo, hyV, hΨ⟩ := DerivativeKernel.gammaDetector_joint_contDiffOn f (ρ := ρ) (v := v)
    (by linarith) hj0 hv.ne' (hcs y hy.1) (hcs a₀ h0.le)
  have hmain := DerivativeKernel.integrable_and_integral_weightFn_le hVo hyV hΨ
      (gammaNormalizer f D j) b ν K hK0
    (fun i t => hK i t) (fun m => Cf m * Real.exp (-(ρ * j) / 2))
    (fun m hm => ((Classical.choose_spec (hspec m hm)).2 D j v y hD1 hj hjL hv hv' hy).1)
    (fun m hm => by
      have := ((Classical.choose_spec (hspec m hm)).2 D j v y hD1 hj hjL hv hv' hy).2
      simp only [hCf, hm, ↓reduceDIte]
      exact this)
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  have he := (Real.exp_pos (-(ρ * j) / 2)).le
  have : ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ) * K i * (Cf (ν - i) *
      Real.exp (-(ρ * j) / 2)) = ∑ i ∈ Finset.range (ν + 1), (ν.choose i : ℝ) * K i *
      Cf (ν - i) * Real.exp (-(ρ * j) / 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

end AnalyticRankExpDecay

end
