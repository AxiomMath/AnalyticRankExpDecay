module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.DerivativeKernel.GammaDifferentiation
import AnalyticRankExpDecay.DerivativeKernel.GammaErrorIntegrals
import AnalyticRankExpDecay.DerivativeKernel.GammaTails
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.Detector.GammaDetectorSmooth
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The mixed gamma-convolution error

Combining differentiation under the Gamma convolution with the bounds on the central range and on
both tails (`GammaDifferentiation`, `GammaErrorIntegrals`, `GammaTails`): the `y`-derivatives of
`F_Γ^{(ν)}(t) - (-1)^ν G_f(D,j) e^{-t}` are integrable against `e^{t/2}` on `(-2, ∞)`, with
integral `O(e^{-ρ j / 2})`. The identity uses the moments `∫ x^δ dμ_κ = Γ(κ + δ)/Γ(κ)` of the
Gamma law and joint smoothness of the pre-gamma detector in `(y, r)`.

## Main results

* `exists_integral_mixedGammaError_le`: the mixed gamma error.
* `contDiff_conductorScale`, `contDiffOn_logConductor`, `conductorScale_mono`: the conductor
  scale is smooth and monotone.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.5 (Gamma integration: the local
  region and both tails).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped ENNReal ContDiff Topology

/-! ### Iterated derivatives of elementary functions -/

/-- Subtracting a constant from the function does not change iterated derivatives of positive
order below the first one. -/
private lemma iteratedDeriv_succ_sub_const (g : ℝ → ℂ) (c : ℂ) (b : ℕ) (y : ℝ) :
    iteratedDeriv (b + 1) (fun z => g z - c) y = iteratedDeriv (b + 1) g y := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext z
  exact deriv_sub_const c

/-- The `n`-th iterated derivative of `e^{-x}` is `(-1)^n e^{-x}`. -/
private lemma iteratedDeriv_ofReal_exp_neg_apply (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ)) x =
      ((-1 : ℂ) ^ n) * ((Real.exp (-x) : ℝ) : ℂ) :=
  congrFun (iteratedDeriv_ofReal_exp_neg n) x

/-! ### The Gamma measure is supported on the positive axis -/

/-- The Gamma measure is supported on `(0, ∞)`. -/
private lemma gammaMeasure_restrict_self (κ : ℝ) :
    (gammaMeasure κ).restrict (Ioi (0 : ℝ)) = gammaMeasure κ := by
  apply Measure.ext
  intro A hA
  have hz : gammaMeasure κ {x : ℝ | x ≤ 0} = 0 := by
    unfold gammaMeasure
    rw [show (volume.withDensity (fun x : ℝ =>
        ENNReal.ofReal (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0)))
            {x : ℝ | x ≤ 0} = _
        from (MeasureTheory.withDensity_apply (μ := volume)
          (f := fun x : ℝ => ENNReal.ofReal
              (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0))
          (by exact measurableSet_le measurable_id
                (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))))]
    have hc : (fun a : ℝ => ENNReal.ofReal
        (if 0 < a then Real.rpow a (κ - 1) * Real.exp (-a) / Real.Gamma κ else 0))
            =ᵐ[volume.restrict {x : ℝ | x ≤ 0}] 0 := by
      exact (ae_restrict_iff' (by exact measurableSet_le measurable_id
                                    (measurable_const : Measurable fun _ : ℝ => (0 : ℝ)))).mpr (by
        filter_upwards [] with a
        intro ha
        have ha0 : ¬ 0 < a := not_lt_of_ge ha
        simp [ha0])
    rw [lintegral_congr_ae hc]
    simp
  rw [Measure.restrict_apply hA]
  have hAeq : A = (A ∩ Ioi (0 : ℝ)) ∪ (A \ Ioi (0 : ℝ)) := by
    ext x
    by_cases h : 0 < x
    · simp
    · have hx : x ≤ 0 := le_of_not_gt h
      simp
  have hdis : Disjoint (A ∩ Ioi (0 : ℝ)) (A \ Ioi (0 : ℝ)) := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    by_cases h : 0 < x <;> simp
  have hzr : gammaMeasure κ (A \ Ioi (0 : ℝ)) = 0 := by
    apply le_antisymm
    · exact (measure_mono (by intro x hx; exact le_of_not_gt hx.2)).trans_eq hz
    · exact zero_le
  have hfin : gammaMeasure κ A = gammaMeasure κ (A ∩ Ioi (0 : ℝ)) := by
    conv_lhs => rw [hAeq]
    rw [MeasureTheory.measure_union hdis (hA.diff measurableSet_Ioi)]
    rw [hzr, add_zero]
  exact hfin.symm

/-! ### Smoothness of the pre-gamma detector in (y, r), for measurability -/

/-- The mixed partials of a jointly smooth function remain jointly smooth. -/
private lemma complex_smooth_parameter_spatial_partial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E × ℝ → ℂ} {U : Set (E × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : E × ℝ => iteratedDeriv k (fun r => F (p.1, r)) p.2) U := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ
        (fun q : E × ℝ => iteratedDeriv k (fun r => F (q.1, r)) q.2) p (0, 1)) U :=
      (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    apply hd.congr
    intro p hp
    have hh := ((ih.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun r : ℝ => (p.1, r)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa only [iteratedDeriv_succ, Function.comp_def] using (hh.comp_hasDerivAt p.2 hc).deriv

/-- The pre-gamma detector is smooth in `r` for every choice of parameters. -/
private lemma contDiff_preGammaDetector (ρ : ℝ) (j : ℕ) (d γ v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (preGammaDetector ρ j d γ v) := by
  have hT := (Detector.preGammaDetectorLift_hasTemperateGrowth ρ j d).1
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      (fun r : ℝ => ((d, 1 / ((j : ℝ) + d), 1 / (v * γ), r) : ℝ × ℝ × ℝ × ℝ)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h := hT.comp hc
  convert h using 1
  funext r
  exact (Detector.preGammaDetectorLift_eq (by simp) r).symm

/-- The conductor scale is smooth. -/
lemma contDiff_conductorScale (f : HolomorphicNewform) (D : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (conductorScale f D) := by
  unfold conductorScale
  fun_prop

/-- The log conductor is smooth where the conductor scale exceeds one. -/
lemma contDiffOn_logConductor (f : HolomorphicNewform) (D : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (logConductor f D) {z | 1 < conductorScale f D z} := by
  unfold logConductor
  refine Real.contDiffOn_log.comp (contDiff_conductorScale f D).contDiffOn fun z hz => ?_
  have hz' : 1 < conductorScale f D z := hz
  exact (lt_trans one_pos hz').ne'

lemma conductorScale_mono (f : HolomorphicNewform) {D : ℝ} (hD : 0 < D) {a b : ℝ}
    (hab : a ≤ b) : conductorScale f D a ≤ conductorScale f D b := by
  unfold conductorScale
  have : 0 ≤ Real.sqrt (level f : ℝ) * D := mul_nonneg (Real.sqrt_nonneg _) hD.le
  gcongr

/-- The pre-gamma detector with the actual parameters is jointly smooth in `(y, r)` near `y`. -/
private lemma preGammaDetector_joint_contDiffOn (f : HolomorphicNewform) {ρ D a₀ v y : ℝ} {j : ℕ}
    (hD : 1 < D) (hj : 0 < j) (hv : v ≠ 0) (hy : 1 < conductorScale f D y)
    (ha₀ : 1 < conductorScale f D a₀) :
    ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => preGammaDetector ρ j
        (conductorDisplacement f D j p.1) (cutoffScaleRatio f D a₀ p.1) v p.2) (V ×ˢ univ) := by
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
  have hT := (Detector.preGammaDetectorLift_hasTemperateGrowth ρ j c).1.comp_contDiffOn hcurve
  refine hT.congr fun p hp => ?_
  have hd : |conductorDisplacement f D j p.1 - c| ≤ 1 := by
    have := hp.1.2
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
    exact this.le
  exact (Detector.preGammaDetectorLift_eq hd _).symm

/-! ### The identity `∂_y^b (F_Γ^{(ν)} - (-1)^ν G e^{-t}) = ∫ ∂_y^b ∂_r^ν (F₀ - e^{-r})` -/

/-- The `δ`-th moment of the Gamma measure on `(0, ∞)`, as a complex integral, with
integrability. -/
private lemma gammaMeasure_restrict_rpow_moment {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    Integrable (fun x : ℝ => x ^ δ) ((gammaMeasure κ).restrict (Ioi 0)) ∧
      ∫ x in Ioi (0 : ℝ), x ^ δ ∂(gammaMeasure κ) = Real.Gamma (κ + δ) / Real.Gamma κ := by
  rw [gammaMeasure_restrict_self κ]
  have hm := gammaMeasure_moment hκ (h := δ) (by linarith)
  refine ⟨?_, hm⟩
  by_contra hni
  rw [integral_undef hni] at hm
  have : 0 < Real.Gamma (κ + δ) / Real.Gamma κ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hκ)
  linarith

private lemma iteratedDeriv_gammaIntegral_eq {P : ℝ → ℝ → ℂ} (hP : ∀ y', ContDiff ℝ (⊤ : ℕ∞) (P y'))
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (b ν : ℕ) (y t : ℝ)
    (hint : IntegrableOn (fun x : ℝ => iteratedDeriv b
      (fun y' => iteratedDeriv ν (P y') (t - δ * Real.log x)) y) (Ioi 0) (gammaMeasure κ))
    (hdiff : iteratedDeriv b (fun y' => iteratedDeriv ν
        (fun t' => gammaDetector (P y') κ δ t') t) y =
      ∫ x in Ioi (0 : ℝ), iteratedDeriv b
        (fun y' => iteratedDeriv ν (P y') (t - δ * Real.log x)) y ∂(gammaMeasure κ)) :
    iteratedDeriv b (fun y' => iteratedDeriv ν (gammaDetector (P y') κ δ) t -
        (-1 : ℂ) ^ ν * ((Real.Gamma (κ + δ) / Real.Gamma κ : ℝ) : ℂ) *
          ((Real.exp (-t) : ℝ) : ℂ)) y =
      ∫ x in Ioi (0 : ℝ), iteratedDeriv b (fun y' => iteratedDeriv ν
        (fun r => P y' r - ((Real.exp (-r) : ℝ) : ℂ)) (t - δ * Real.log x)) y
        ∂(gammaMeasure κ) := by
  have hsub : ∀ y' s, iteratedDeriv ν (fun r => P y' r - ((Real.exp (-r) : ℝ) : ℂ)) s =
      iteratedDeriv ν (P y') s - (-1 : ℂ) ^ ν * ((Real.exp (-s) : ℝ) : ℂ) := by
    intro y' s
    rw [iteratedDeriv_fun_sub ((hP y').contDiffAt.of_le (by simp))
      (contDiff_ofReal_exp_neg.contDiffAt.of_le (by simp)), iteratedDeriv_ofReal_exp_neg_apply]
  simp_rw [hsub]
  cases b with
  | zero =>
    simp only [iteratedDeriv_zero] at hint hdiff ⊢
    obtain ⟨hmi, hmv⟩ := gammaMeasure_restrict_rpow_moment hκ hδ
    have hexp_eq : ∀ᵐ x ∂((gammaMeasure κ).restrict (Ioi 0)),
        (-1 : ℂ) ^ ν * ((Real.exp (-(t - δ * Real.log x)) : ℝ) : ℂ) =
          ((-1 : ℂ) ^ ν * ((Real.exp (-t) : ℝ) : ℂ)) * ((x ^ δ : ℝ) : ℂ) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx' : (0 : ℝ) < x := hx
      rw [Real.rpow_def_of_pos hx', mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    have hexp_int : Integrable (fun x : ℝ => (-1 : ℂ) ^ ν *
        ((Real.exp (-(t - δ * Real.log x)) : ℝ) : ℂ)) ((gammaMeasure κ).restrict (Ioi 0)) :=
      (hmi.ofReal.const_mul ((-1 : ℂ) ^ ν * ((Real.exp (-t) : ℝ) : ℂ))).congr
        (hexp_eq.mono fun x hx => hx.symm)
    rw [integral_sub hint hexp_int, ← hdiff, integral_congr_ae hexp_eq, integral_const_mul,
      integral_complex_ofReal, hmv]
    ring
  | succ b =>
    rw [iteratedDeriv_succ_sub_const (fun y' => iteratedDeriv ν (gammaDetector (P y') κ δ) t)]
    have hfun : ∀ x : ℝ, iteratedDeriv (b + 1) (fun y' => iteratedDeriv ν (P y')
        (t - δ * Real.log x) - (-1 : ℂ) ^ ν * ((Real.exp (-(t - δ * Real.log x)) : ℝ) : ℂ)) y =
        iteratedDeriv (b + 1) (fun y' => iteratedDeriv ν (P y') (t - δ * Real.log x)) y :=
      fun x => iteratedDeriv_succ_sub_const
        (fun y' => iteratedDeriv ν (P y') (t - δ * Real.log x)) _ b y
    simp_rw [hfun]
    exact hdiff

/-! ### Measurability and the integrated bound -/

private lemma continuous_iteratedDeriv_sub_exp_neg {P : ℝ → ℝ → ℂ} {V : Set ℝ}
    (hVo : IsOpen V) {y : ℝ}
    (hyV : y ∈ V) (hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P p.1 p.2) (V ×ˢ univ))
    (b ν : ℕ) :
    Continuous (fun s : ℝ => iteratedDeriv b (fun y' => iteratedDeriv ν
      (fun r => P y' r - ((Real.exp (-r) : ℝ) : ℂ)) s) y) := by
  have hU : IsOpen (V ×ˢ (univ : Set ℝ)) := hVo.prod isOpen_univ
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => P p.1 p.2 - ((Real.exp (-p.2) : ℝ) : ℂ)) (V ×ˢ univ) :=
    hP.sub (contDiff_ofReal_exp_neg.comp contDiff_snd).contDiffOn
  have h1 := complex_smooth_parameter_spatial_partial (E := ℝ) hQ hU ν
  have h2 := contDiffOn_iteratedDeriv_partialFst h1 hU b
  have h3 := h2.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun s : ℝ => (y, s)) univ) (fun s _ => ⟨hyV, mem_univ s⟩)
  exact (contDiffOn_univ.1 h3).continuous

private lemma sFinite_gammaMeasure (κ : ℝ) : SFinite (gammaMeasure κ) := by
  unfold gammaMeasure
  infer_instance

/-- If the central range and both tails of the absolute double integral of
`e^{t/2} |H(t - δ log x)|` are bounded, then `e^{t/2} |G(t)|` is integrable on `(-2, ∞)`, where
`G(t) = ∫ H(t - δ log x) dμ_κ(x)`, with integral at most the sum of the three bounds. -/
private lemma mixed_gamma_error_core {Hb : ℝ → ℂ} (hHb : Continuous Hb) {κ δ T E : ℝ}
    (hE : 0 ≤ E) {Gf : ℝ → ℂ}
    (hG : ∀ t, Gf t = ∫ x in Ioi (0 : ℝ), Hb (t - δ * Real.log x) ∂(gammaMeasure κ))
    {C₁ C₂ C₃ : ℝ}
    (h₁ : ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in {x : ℝ | 0 < x ∧ |t - δ * Real.log x| ≤ T},
      ENNReal.ofReal (Real.exp (t / 2) * ‖Hb (t - δ * Real.log x)‖) ∂(gammaMeasure κ) ≤
        ENNReal.ofReal (C₁ * E))
    (h₂ : ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in {x : ℝ | 0 < x ∧ T ≤ t - δ * Real.log x},
      ENNReal.ofReal (Real.exp (t / 2) * ‖Hb (t - δ * Real.log x)‖) ∂(gammaMeasure κ) ≤
        ENNReal.ofReal (C₂ * E))
    (h₃ : ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x in {x : ℝ | 0 < x ∧ t - δ * Real.log x < -T},
      ENNReal.ofReal (Real.exp (t / 2) * ‖Hb (t - δ * Real.log x)‖) ∂(gammaMeasure κ) ≤
        ENNReal.ofReal (C₃ * E)) :
    IntegrableOn (fun t : ℝ => Real.exp (t / 2) * ‖Gf t‖) (Ioi (-2 : ℝ)) ∧
      ∫ t in Ioi (-2 : ℝ), Real.exp (t / 2) * ‖Gf t‖ ≤
        (max C₁ 0 + max C₂ 0 + max C₃ 0 + 1) * E := by
  have := sFinite_gammaMeasure κ
  set μ := gammaMeasure κ with hμ
  set g : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (p.1 / 2) * ‖Hb (p.1 - δ * Real.log p.2)‖) with hg
  have hs : Measurable (fun p : ℝ × ℝ => p.1 - δ * Real.log p.2) :=
    measurable_fst.sub (measurable_const.mul (Real.measurable_log.comp measurable_snd))
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.measurable.comp (measurable_fst.div_const 2))).mul
        (hHb.measurable.comp hs).norm)
  -- the three regions as measurable subsets of `ℝ × ℝ`
  set S₁ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ |p.1 - δ * Real.log p.2| ≤ T}
  set S₂ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ T ≤ p.1 - δ * Real.log p.2}
  set S₃ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 - δ * Real.log p.2 < -T}
  have hpos : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hS₁ : MeasurableSet S₁ := hpos.inter
      (measurableSet_le (continuous_abs.measurable.comp hs) measurable_const)
  have hS₂ : MeasurableSet S₂ := hpos.inter (measurableSet_le measurable_const hs)
  have hS₃ : MeasurableSet S₃ := hpos.inter (measurableSet_lt hs measurable_const)
  have hA : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      Measurable (fun t : ℝ => ∫⁻ x in Prod.mk t ⁻¹' S, g (t, x) ∂μ) := by
    intro S hS
    have heq : (fun t : ℝ => ∫⁻ x in Prod.mk t ⁻¹' S, g (t, x) ∂μ) =
        fun t => ∫⁻ x, S.indicator g (t, x) ∂μ := by
      funext t
      rw [← lintegral_indicator (measurable_prodMk_left hS)]
      congr 1
    rw [heq]
    exact Measurable.lintegral_prod_right' (ν := μ) (hgm.indicator hS)
  set A₁ : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Prod.mk t ⁻¹' S₁, g (t, x) ∂μ
  set A₂ : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Prod.mk t ⁻¹' S₂, g (t, x) ∂μ
  set A₃ : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Prod.mk t ⁻¹' S₃, g (t, x) ∂μ
  have hA₁ : Measurable A₁ := hA S₁ hS₁
  have hA₂ : Measurable A₂ := hA S₂ hS₂
  -- pointwise bound
  have hpt : ∀ t, ENNReal.ofReal (Real.exp (t / 2) * ‖Gf t‖) ≤ A₁ t + A₂ t + A₃ t := by
    intro t
    have he : 0 ≤ Real.exp (t / 2) := (Real.exp_pos _).le
    calc ENNReal.ofReal (Real.exp (t / 2) * ‖Gf t‖)
        = ENNReal.ofReal (Real.exp (t / 2)) * ‖Gf t‖ₑ := by
          rw [ENNReal.ofReal_mul he, ofReal_norm]
      _ ≤ ENNReal.ofReal (Real.exp (t / 2)) *
            ∫⁻ x in Ioi (0 : ℝ), ‖Hb (t - δ * Real.log x)‖ₑ ∂μ := by
          rw [hG t]
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x in Ioi (0 : ℝ), g (t, x) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext x
          simp only [hg]
          rw [ENNReal.ofReal_mul he, ofReal_norm]
      _ ≤ ∫⁻ x in (Prod.mk t ⁻¹' S₁ ∪ Prod.mk t ⁻¹' S₂) ∪ Prod.mk t ⁻¹' S₃, g (t, x) ∂μ := by
          apply lintegral_mono_set
          intro x hx
          have hx' : (0 : ℝ) < x := hx
          by_cases h1 : |t - δ * Real.log x| ≤ T
          · exact Or.inl (Or.inl ⟨hx', h1⟩)
          · rw [abs_le, not_and_or, not_le, not_le] at h1
            rcases h1 with h1 | h1
            · exact Or.inr ⟨hx', h1⟩
            · exact Or.inl (Or.inr ⟨hx', h1.le⟩)
      _ ≤ A₁ t + A₂ t + A₃ t :=
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
  -- the integrated bound
  have hlint : ∫⁻ t in Ioi (-2 : ℝ), ENNReal.ofReal (Real.exp (t / 2) * ‖Gf t‖) ≤
      ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0 + 1) * E) := by
    calc ∫⁻ t in Ioi (-2 : ℝ), ENNReal.ofReal (Real.exp (t / 2) * ‖Gf t‖)
        ≤ ∫⁻ t in Ioi (-2 : ℝ), (A₁ t + A₂ t + A₃ t) := lintegral_mono hpt
      _ ≤ ∫⁻ t in Ici (-2 : ℝ), (A₁ t + A₂ t + A₃ t) := lintegral_mono_set Ioi_subset_Ici_self
      _ = (∫⁻ t in Ici (-2 : ℝ), A₁ t) + (∫⁻ t in Ici (-2 : ℝ), A₂ t) +
            ∫⁻ t in Ici (-2 : ℝ), A₃ t := by
          rw [lintegral_add_left (f := fun t => A₁ t + A₂ t) (hA₁.add hA₂), lintegral_add_left hA₁]
      _ ≤ ENNReal.ofReal (C₁ * E) + ENNReal.ofReal (C₂ * E) + ENNReal.ofReal (C₃ * E) :=
          add_le_add (add_le_add h₁ h₂) h₃
      _ ≤ ENNReal.ofReal (max C₁ 0 * E) + ENNReal.ofReal (max C₂ 0 * E) +
            ENNReal.ofReal (max C₃ 0 * E) := by
          gcongr <;> exact le_max_left _ _
      _ = ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0) * E) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0 + 1) * E) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hE)
  -- measurability of the integrand
  have hGm : StronglyMeasurable Gf := by
    have heq : Gf = fun t => ∫ x, (fun p : ℝ × ℝ => Hb (p.1 - δ * Real.log p.2)) (t, x)
        ∂(μ.restrict (Ioi 0)) := funext hG
    rw [heq]
    exact ((hHb.measurable.comp hs).stronglyMeasurable).integral_prod_right'
  have hφm : AEStronglyMeasurable (fun t : ℝ => Real.exp (t / 2) * ‖Gf t‖)
      (volume.restrict (Ioi (-2 : ℝ))) :=
    ((Real.continuous_exp.measurable.comp (measurable_id.div_const 2)).mul
      hGm.measurable.norm).aestronglyMeasurable
  have hφ0 : 0 ≤ᵐ[volume.restrict (Ioi (-2 : ℝ))] fun t : ℝ => Real.exp (t / 2) * ‖Gf t‖ :=
    Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hCE : 0 ≤ (max C₁ 0 + max C₂ 0 + max C₃ 0 + 1) * E := by positivity
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hφm hφ0).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hφ0 hφm]
  exact ENNReal.toReal_le_of_le_ofReal hCE hlint

/-- **Mixed gamma error.** Fix a newform `f` and `0 < a_e < a₀ < a₁ < a_f` (so
`I^ext = [a_e, a_f]`). There is a fixed threshold `D₀` such that for every `0 < ρ ≤ ϱ`, `b ≤ 32`,
`ν ≤ 67` there is a constant `C > 0` (depending on `f, ρ, b, ν` and the fixed intervals only) such
that for all `D ≥ D₀`, `J₀ ≤ j ≤ L/32` (`L = log D`), `0 < v ≤ 1/2`, `y ∈ I^ext`, the function
`t ↦ e^{t/2} ‖∂_y^b {F_Γ^{(ν)}(t) - (-1)^ν G_f(D,j) e^{-t}}‖` is integrable on `(-2, ∞)` with
integral at most `C e^{-ρ j/2}`. Here `F_Γ = F_Γ(y)` is the gamma-convolved detector with the actual
parameters `κ = κ_f`, `δ = j/L`, `F₀ = F_{0;ρ,j,d,γ,v}` with `d = d_f(D,j,y)`, `γ = c_- / c_f(D,y)`;
`F_Γ^{(ν)}` is the `ν`-th derivative in `t`, and `∂_y^b` is the `b`-th derivative in `y`. -/
theorem exists_integral_mixedGammaError_le (f : HolomorphicNewform) (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b ν : ℕ, b ≤ 32 → ν ≤ 67 →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ) (j : ℕ) (v y : ℝ),
        D₀ ≤ D → initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
        0 < v → v ≤ 1 / 2 → y ∈ Set.Icc ae af →
          MeasureTheory.IntegrableOn
              (fun t : ℝ => Real.exp (t / 2) *
                ‖iteratedDeriv b (fun y' : ℝ =>
                    iteratedDeriv ν
                      (gammaDetector
                        (preGammaDetector ρ j (conductorDisplacement f D j y')
                          (cutoffScaleRatio f D a₀ y') v)
                        (halfWeight f) (modelShift D j)) t -
                      (-1 : ℂ) ^ ν * ((gammaNormalizer f D j : ℝ) : ℂ) *
                        ((Real.exp (-t) : ℝ) : ℂ)) y‖)
              (Set.Ioi (-2 : ℝ)) ∧
          ∫ t in Set.Ioi (-2 : ℝ), Real.exp (t / 2) *
              ‖iteratedDeriv b (fun y' : ℝ =>
                  iteratedDeriv ν
                    (gammaDetector
                      (preGammaDetector ρ j (conductorDisplacement f D j y')
                        (cutoffScaleRatio f D a₀ y') v)
                      (halfWeight f) (modelShift D j)) t -
                    (-1 : ℂ) ^ ν * ((gammaNormalizer f D j : ℝ) : ℂ) *
                      ((Real.exp (-t) : ℝ) : ℂ)) y‖
            ≤ C * Real.exp (-(ρ * j) / 2) := by
  classical
  obtain ⟨Dd, hDd⟩ := iteratedDeriv_gammaDetector_eq_integral f hae h0 h01 h1
  obtain ⟨Dl, hDl⟩ := lintegral_gammaError_central_le f hae h0 h01 h1
  obtain ⟨Dr, hDr⟩ := lintegral_gammaError_rightTail_le f hae h0 h01 h1
  obtain ⟨Dt, hDt⟩ := lintegral_gammaError_leftTail_le f hae h0
  have hq : 0 < Real.sqrt (level f : ℝ) :=
    Real.sqrt_pos.2 (by have := f.one_le_q; unfold level; exact_mod_cast this)
  refine ⟨max (max (max Dd Dl) (max Dr Dt))
    (max 2 (2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1)), ?_⟩
  intro ρ hρ hρϱ b ν hb hν
  obtain ⟨C₁, hC₁⟩ := hDl ρ hρ hρϱ b ν hb hν
  obtain ⟨C₂, hC₂⟩ := hDr ρ hρ hρϱ b ν hb hν
  obtain ⟨C₃, hC₃⟩ := hDt ρ hρ hρϱ b ν hb hν
  refine ⟨max C₁ 0 + max C₂ 0 + max C₃ 0 + 1, by positivity, ?_⟩
  intro D j v y hD hj hjL hv hv' hy
  have hDA : max (max Dd Dl) (max Dr Dt) ≤ D := le_trans (le_max_left _ _) hD
  have hDB : max 2 (2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1) ≤ D :=
    le_trans (le_max_right _ _) hD
  have hDd' : Dd ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDA
  have hDl' : Dl ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDA
  have hDr' : Dr ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDA
  have hDt' : Dt ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDA
  have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hDB
  have hD3 : 2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1 ≤ D :=
    le_trans (le_max_right _ _) hDB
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
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  have hδ : 0 ≤ modelShift D j :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_pos (by linarith : (1 : ℝ) < D)).le
  set P : ℝ → ℝ → ℂ := fun y' => preGammaDetector ρ j (conductorDisplacement f D j y')
    (cutoffScaleRatio f D a₀ y') v with hPdef
  have hP : ∀ y', ContDiff ℝ (⊤ : ℕ∞) (P y') := fun y' => contDiff_preGammaDetector _ _ _ _ _
  obtain ⟨V, hVo, hyV, hPV⟩ := preGammaDetector_joint_contDiffOn f (ρ := ρ) (v := v)
    (by linarith) hj0 hv.ne' (hcs y hy.1) (hcs a₀ h0.le)
  have hHb := continuous_iteratedDeriv_sub_exp_neg hVo hyV (P := P) hPV b ν
  have hdiff := fun t => hDd D hDd' ρ hρ hρϱ j hj hjL v hv hv' y hy.1 hy.2 b ν hb hν
    (fun y' r => P y' r) (fun _ _ => rfl) t
  have hE : Real.exp (-ρ * (j : ℝ) / 2) = Real.exp (-(ρ * j) / 2) := by ring_nf
  have h₁ := hC₁ D hDl' j hj hjL v hv hv' y hy.1 hy.2 (fun y' r => P y' r) (fun _ _ => rfl)
  have h₂ := hC₂ D hDr' j hj hjL v hv hv' y hy.1 hy.2 (fun y' r => P y' r) (fun _ _ => rfl)
  have h₃ := hC₃ D hDt' j hj hjL v hv hv' y hy.1 hy.2 (fun y' r => P y' r) (fun _ _ => rfl)
  rw [hE] at h₁ h₂ h₃
  exact mixed_gamma_error_core hHb (Real.exp_pos _).le
    (fun t => iteratedDeriv_gammaIntegral_eq hP hκ hδ b ν y t (hdiff t).1 (hdiff t).2) h₁ h₂ h₃

end AnalyticRankExpDecay

end
