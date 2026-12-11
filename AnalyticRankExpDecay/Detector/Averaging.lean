module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.Detector.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TransferLift
import Aesop.Main
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Averaging-variable chain rule for the pre-gamma detector

Shared machinery for the estimates of the pre-gamma detector after Gamma integration:

* lintegral forms of the Gamma moments and of the exponential envelopes after Gamma integration;
* the analytic error `P_{ρ,j,d}(1 - t/(j+d)) - e^{-t}` is jointly smooth in `(d, t)` away from
  `j + d = 0`, and so are its spatial derivatives as functions of `d` (the Taylor coefficients
  `q_h(j, d)` are entire in `d`, `differentiable_detectorTaylorCoeff`);
* where the cutoff argument exceeds its support, the pre-gamma detector agrees near a point with
  the analytic error, so a variable cutoff ratio does not contribute to averaging derivatives;
* a Faà di Bruno bound turns bounds on displacement derivatives into bounds on derivatives in
  the averaging variable.

## Main results

* `lintegral_gamma_exp_envelope_uniform`: the exponential envelopes integrate against `μ_κ`
  uniformly.
* `analyticError_contDiffOn`: joint smoothness of the analytic error off `j + d = 0`.
* `preGammaDetector_curve_iteratedDeriv_eq`, `preGammaDetector_fixed_iteratedDeriv_eq`: the
  pre-gamma detector and the analytic error have the same derivatives where the cutoff is absent.
* `norm_iteratedDeriv_curve_le`: the Faà di Bruno bound in the averaging variable.
* `norm_iteratedDeriv_analyticError_le`: bounds for the derivatives of the analytic error.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.2 (coefficient growth and
  averaging derivatives) and §11.4 (the global envelope with all parameter derivatives).
-/

@[expose] public section

namespace AnalyticRankExpDecay.Detector

open MeasureTheory Set Filter

open scoped Topology ContDiff

/-! ## Gamma lintegrals -/

/-- The lintegral of a Gamma moment is the Gamma ratio. -/
theorem gammaMeasure_lintegral_rpow {κ h : ℝ} (hκ : 0 < κ) (hh : -κ < h) :
    ∫⁻ x, ENNReal.ofReal (x ^ h) ∂(gammaMeasure κ) =
      ENNReal.ofReal (Real.Gamma (κ + h) / Real.Gamma κ) := by
  rw [← gammaMeasure_moment hκ hh, ofReal_integral_eq_lintegral_ofReal
    (gammaMeasure_integrable_rpow hκ hh)]
  filter_upwards [gammaMeasure_ae_pos κ] with x hx
  exact Real.rpow_nonneg hx.le h

/-- Exact lintegral of a negative exponential on a right ray. -/
theorem lintegral_exp_neg_Ici (a c : ℝ) (hc : 0 < c) :
    ∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-c * t)) =
      ENNReal.ofReal (Real.exp (-c * a) / c) := by
  have hint : IntegrableOn (fun t => Real.exp (-c * t)) (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_exp_mul_Ioi (by linarith) a)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))]
  congr 1
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -c < 0)]
  ring

/-- The double lintegral of one exponential envelope after Gamma integration. -/
theorem lintegral_gamma_exp_envelope {κ β δ : ℝ} (hκ : 0 < κ) (hβ : 1 / 2 < β)
    (hh : -κ < β * δ) :
    ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x,
        ENNReal.ofReal (Real.exp (t / 2) * Real.exp (-β * (t - δ * Real.log x)))
          ∂(gammaMeasure κ) =
      ENNReal.ofReal ((Real.exp (2 * (β - 1 / 2)) / (β - 1 / 2)) *
        (Real.Gamma (κ + β * δ) / Real.Gamma κ)) := by
  have hc : 0 < β - 1 / 2 := by linarith
  calc
    ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x,
        ENNReal.ofReal (Real.exp (t / 2) * Real.exp (-β * (t - δ * Real.log x)))
          ∂(gammaMeasure κ)
        = ∫⁻ t in Ici (-2 : ℝ),
            ENNReal.ofReal (Real.exp (-(β - 1 / 2) * t)) *
              ∫⁻ x, ENNReal.ofReal (x ^ (β * δ)) ∂(gammaMeasure κ) := by
          apply lintegral_congr
          intro t
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply lintegral_congr_ae
          filter_upwards [gammaMeasure_ae_pos κ] with x hx
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
    _ = ENNReal.ofReal (Real.Gamma (κ + β * δ) / Real.Gamma κ) *
          ∫⁻ t in Ici (-2 : ℝ), ENNReal.ofReal (Real.exp (-(β - 1 / 2) * t)) := by
          rw [gammaMeasure_lintegral_rpow hκ hh, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            mul_comm]
    _ = _ := by
          rw [lintegral_exp_neg_Ici _ _ hc, ← ENNReal.ofReal_mul
            (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hκ).le)]
          congr 1
          ring_nf

/-- Uniform bound for the exponential envelopes with slopes in `[1, 2]`. -/
theorem lintegral_gamma_exp_envelope_uniform {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β ∈ Icc (1 : ℝ) 2, ∀ δ ∈ Icc (0 : ℝ) (1 / 32),
      ∫⁻ t in Ici (-2 : ℝ), ∫⁻ x,
          ENNReal.ofReal (Real.exp (t / 2) * Real.exp (-β * (t - δ * Real.log x)))
            ∂(gammaMeasure κ) ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, hG⟩ := gammaRatio_uniform hκ (by norm_num : (0 : ℝ) ≤ 1 / 16)
  refine ⟨(Real.exp 3 / (1 / 2)) * C, by positivity, ?_⟩
  intro β hβ δ hδ
  have hp : 0 ≤ β * δ := mul_nonneg (by linarith [hβ.1]) hδ.1
  have hp' : β * δ ≤ 1 / 16 := by
    calc β * δ ≤ 2 * (1 / 32) := mul_le_mul hβ.2 hδ.2 hδ.1 (by norm_num)
      _ = _ := by norm_num
  rw [lintegral_gamma_exp_envelope hκ (by linarith [hβ.1]) (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul _ (hG (β * δ) ⟨hp, hp'⟩).2
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hκ).le)
    (by positivity)
  have h1 : (1 / 2 : ℝ) ≤ β - 1 / 2 := by linarith [hβ.1]
  calc Real.exp (2 * (β - 1 / 2)) / (β - 1 / 2) ≤ Real.exp 3 / (β - 1 / 2) := by
        gcongr; linarith [hβ.2]
    _ ≤ Real.exp 3 / (1 / 2) := by gcongr

/-! ## Smoothness of the analytic error -/

/-- Partial differentiation in the second variable preserves smoothness on an open set. -/
theorem contDiffOn_iteratedDeriv_snd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : 𝕜 × 𝕜 → ℂ} [NormedAlgebra 𝕜 ℂ] {s : Set (𝕜 × 𝕜)}
    (hF : ContDiffOn 𝕜 (⊤ : ℕ∞) F s) (hs : IsOpen s) (r : ℕ) :
    ContDiffOn 𝕜 (⊤ : ℕ∞) (fun p : 𝕜 × 𝕜 => iteratedDeriv r (fun y => F (p.1, y)) p.2) s := by
  induction r with
  | zero => simpa using hF
  | succ r ih =>
    have hd : ContDiffOn 𝕜 (⊤ : ℕ∞) (fun p => fderiv 𝕜
        (fun q : 𝕜 × 𝕜 => iteratedDeriv r (fun y => F (q.1, y)) q.2) p (0, 1)) s :=
      (ih.fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const
    apply hd.congr
    intro p hp
    have hh := ((ih.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun y : 𝕜 => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa only [iteratedDeriv_succ, Function.comp_def] using (hh.comp_hasDerivAt p.2 hc).deriv

/-- The real analytic error `P_{ρ,j,e}(1 - t/(j+e)) - e^{-t}`, before inserting the cutoff. -/
noncomputable def analyticError (ρ : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℂ :=
  parameterDetectorPolynomial ρ j ((p.1 : ℝ) : ℂ) (((1 - p.2 / ((j : ℝ) + p.1) : ℝ)) : ℂ) -
    ((Real.exp (-p.2) : ℝ) : ℂ)

/-- The real polynomial part `P_{ρ,j,e}(1 - t/(j+e))`. -/
noncomputable def analyticMain (ρ : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℂ :=
  parameterDetectorPolynomial ρ j ((p.1 : ℝ) : ℂ) (((1 - p.2 / ((j : ℝ) + p.1) : ℝ)) : ℂ)

/-- The polar set `j + e ≠ 0`. -/
private lemma isOpen_pole (j : ℕ) : IsOpen {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0} :=
  isOpen_ne_fun (f := fun p : ℝ × ℝ => (j : ℝ) + p.1) (g := fun _ => (0 : ℝ)) (by fun_prop)
    continuous_const

theorem analyticMain_contDiffOn (ρ : ℝ) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (analyticMain ρ j) {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0} := by
  have hsR : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - p.2 / ((j : ℝ) + p.1))
      {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0} :=
    contDiffOn_const.sub (contDiffOn_snd.div (contDiffOn_const.add contDiffOn_fst)
      (fun p hp => hp))
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (((1 - p.2 / ((j : ℝ) + p.1) : ℝ)) : ℂ))
      {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsR
  have hc (h : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => detectorTaylorCoeff j h
      ((p.1 : ℝ) : ℂ)) :=
    ((differentiable_detectorTaylorCoeff j h).contDiff.restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  unfold analyticMain parameterDetectorPolynomial detectorTaylorPolynomial
  apply (hs.pow j).mul
  apply ContDiffOn.sum
  intro h _
  exact (hc h).contDiffOn.mul (((hs.pow 2).sub contDiffOn_const).pow h)

theorem analyticError_contDiffOn (ρ : ℝ) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (analyticError ρ j) {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0} := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ((Real.exp (-p.2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_snd.neg)
  exact (analyticMain_contDiffOn ρ j).sub he.contDiffOn

/-- Spatial derivatives of a jointly smooth function are smooth in the displacement. -/
theorem contDiffOn_partial_of_joint {Φ : ℝ × ℝ → ℂ} {j : ℕ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0}) (ν : ℕ) (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun e : ℝ => iteratedDeriv ν (fun t => Φ (e, t)) r)
      {e : ℝ | (j : ℝ) + e ≠ 0} := by
  have h := contDiffOn_iteratedDeriv_snd hΦ (isOpen_pole j) ν
  refine h.comp (contDiffOn_id.prodMk contDiffOn_const) ?_
  intro e he
  exact he

/-! ## The cutoff is locally absent -/

/-- Mixed derivatives depend only on the joint germ. -/
theorem iteratedDeriv_mixed_congr {F G : ℝ × ℝ → ℂ} {d r : ℝ}
    (h : F =ᶠ[𝓝 (d, r)] G) (a ν : ℕ) :
    iteratedDeriv a (fun e => iteratedDeriv ν (fun t => F (e, t)) r) d =
      iteratedDeriv a (fun e => iteratedDeriv ν (fun t => G (e, t)) r) d := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [hs] with e he
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [ht] with u hu
  exact hst (show (e, u) ∈ s ×ˢ t from ⟨he, hu⟩)

/-- Along a displacement curve `d` and a cutoff-ratio curve `γ`, the pre-gamma detector minus
`e^{-t}` agrees near `(y, r)` with the analytic error, provided the cutoff argument exceeds its
support there. -/
theorem preGammaDetector_curve_eventuallyEq {ρ : ℝ} {j : ℕ} {d γ : ℝ → ℝ} {y v r : ℝ}
    (hd : ContinuousAt d y) (hγ : ContinuousAt γ y) (hA : (j : ℝ) + d y ≠ 0)
    (hvg : 0 < v * γ y) (hs : v * γ y < 1 - r / (j + d y)) :
    (fun p : ℝ × ℝ => preGammaDetector ρ j (d p.1) (γ p.1) v p.2 - ((Real.exp (-p.2) : ℝ) : ℂ))
      =ᶠ[𝓝 (y, r)] (fun p : ℝ × ℝ => analyticError ρ j (d p.1, p.2)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => 1 - p.2 / ((j : ℝ) + d p.1) - v * γ p.1) (y, r) :=
    (continuousAt_const.sub (continuousAt_snd.div
      (continuousAt_const.add (hd.comp continuousAt_fst)) hA)).sub
      (continuousAt_const.mul (hγ.comp continuousAt_fst))
  have hvγ : ContinuousAt (fun p : ℝ × ℝ => v * γ p.1) (y, r) :=
    continuousAt_const.mul (hγ.comp continuousAt_fst)
  filter_upwards [hc.eventually (Ioi_mem_nhds (by linarith : 0 < 1 - r / (j + d y) - v * γ y)),
    hvγ.eventually (Ioi_mem_nhds hvg)] with p hp hpv
  have hp' : 0 < 1 - p.2 / ((j : ℝ) + d p.1) - v * γ p.1 := hp
  have hpv' : 0 < v * γ p.1 := hpv
  have hcut : detectorCutoff (2 * (1 - p.2 / ((j : ℝ) + d p.1)) / (v * γ p.1) - 1) = 1 := by
    apply detectorCutoff_eq_one
    have hh := (lt_div_iff₀ hpv').mpr (by linarith :
      2 * (v * γ p.1) < 2 * (1 - p.2 / ((j : ℝ) + d p.1)))
    linarith
  simp only [preGammaDetector, hcut, Complex.ofReal_one, one_mul, analyticError]

/-- The same germ statement for the pre-gamma detector itself and the polynomial part. -/
theorem preGammaDetector_eventuallyEq_analyticMain {ρ : ℝ} {j : ℕ} {d γ : ℝ → ℝ} {y v r : ℝ}
    (hd : ContinuousAt d y) (hγ : ContinuousAt γ y) (hA : (j : ℝ) + d y ≠ 0)
    (hvg : 0 < v * γ y) (hs : v * γ y < 1 - r / (j + d y)) :
    (fun p : ℝ × ℝ => preGammaDetector ρ j (d p.1) (γ p.1) v p.2)
      =ᶠ[𝓝 (y, r)] (fun p : ℝ × ℝ => analyticMain ρ j (d p.1, p.2)) := by
  filter_upwards [preGammaDetector_curve_eventuallyEq (ρ := ρ) hd hγ hA hvg hs] with p hp
  simp only [analyticError] at hp
  simpa [analyticMain] using hp

/-! ## Faà di Bruno in the averaging variable -/

/-- Scalar composition estimate on open domains, in iterated-derivative notation. -/
theorem norm_iteratedDeriv_comp_le_of_isOpen {g : ℝ → ℂ} {d : ℝ → ℝ} {s t : Set ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g t) (ht : IsOpen t) (hd : ContDiffOn ℝ (⊤ : ℕ∞) d s)
    (hs : IsOpen s) (hmap : MapsTo d s t) {y : ℝ} (hy : y ∈ s)
    {C K : ℝ} (hC : ∀ i ≤ n, ‖iteratedDeriv i g (d y)‖ ≤ C)
    (hK : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDeriv i d y‖ ≤ K ^ i) :
    ‖iteratedDeriv n (fun z => g (d z)) y‖ ≤ (n.factorial : ℝ) * C * K ^ n := by
  have hb := norm_iteratedFDerivWithin_comp_le hg hd (by exact_mod_cast le_top) ht.uniqueDiffOn
    hs.uniqueDiffOn hmap hy (C := C) (D := K)
    (fun i hi => by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        iteratedDerivWithin_of_isOpen ht (hmap hy)]
      exact hC i hi)
    (fun i hi hin => by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        iteratedDerivWithin_of_isOpen hs hy]
      exact hK i hi hin)
  rwa [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen hs hy] at hb

/-- **Averaging chain rule.** Bounds on the displacement derivatives of the spatial
derivatives of a jointly smooth `Φ` (smooth off `j + e = 0`) at `d y` give bounds on the
derivatives along a smooth displacement curve `d`. -/
theorem norm_iteratedDeriv_curve_le {Φ : ℝ × ℝ → ℂ} {j : ℕ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ {p : ℝ × ℝ | (j : ℝ) + p.1 ≠ 0}) (ν b : ℕ) (r : ℝ)
    {d : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hd : ContDiffOn ℝ (⊤ : ℕ∞) d V)
    (hA : ∀ z ∈ V, (j : ℝ) + d z ≠ 0) {y : ℝ} (hy : y ∈ V) {C K : ℝ}
    (hC : ∀ a ≤ b, ‖iteratedDeriv a (fun e => iteratedDeriv ν (fun t => Φ (e, t)) r) (d y)‖ ≤ C)
    (hK : ∀ i, 1 ≤ i → i ≤ b → ‖iteratedDeriv i d y‖ ≤ K ^ i) :
    ‖iteratedDeriv b (fun z => iteratedDeriv ν (fun t => Φ (d z, t)) r) y‖ ≤
      (b.factorial : ℝ) * C * K ^ b :=
  norm_iteratedDeriv_comp_le_of_isOpen (g := fun e => iteratedDeriv ν (fun t => Φ (e, t)) r)
    (contDiffOn_partial_of_joint hΦ ν r)
    (isOpen_ne_fun (f := fun e : ℝ => (j : ℝ) + e) (g := fun _ => (0 : ℝ)) (by fun_prop)
      continuous_const)
    hd hV (fun z hz => hA z hz) hy hC hK

/-! ## Packaged germ identities -/

/-- Along curves, the averaging derivatives of the error see only the analytic error. -/
theorem preGammaDetector_curve_iteratedDeriv_eq {ρ : ℝ} {j : ℕ} {d γ : ℝ → ℝ} {y v r : ℝ}
    (hd : ContinuousAt d y) (hγ : ContinuousAt γ y) (hA : (j : ℝ) + d y ≠ 0)
    (hvg : 0 < v * γ y) (hs : v * γ y < 1 - r / (j + d y)) (b ν : ℕ) :
    iteratedDeriv b (fun z => iteratedDeriv ν
        (fun t => preGammaDetector ρ j (d z) (γ z) v t - ((Real.exp (-t) : ℝ) : ℂ)) r) y =
      iteratedDeriv b (fun z => iteratedDeriv ν (fun t => analyticError ρ j (d z, t)) r) y :=
  iteratedDeriv_mixed_congr (F := fun p : ℝ × ℝ =>
      preGammaDetector ρ j (d p.1) (γ p.1) v p.2 - ((Real.exp (-p.2) : ℝ) : ℂ))
    (G := fun p : ℝ × ℝ => analyticError ρ j (d p.1, p.2))
    (preGammaDetector_curve_eventuallyEq hd hγ hA hvg hs) b ν

/-- For a fixed cutoff ratio, displacement derivatives of the error see only the analytic
error. -/
theorem preGammaDetector_fixed_iteratedDeriv_eq {ρ : ℝ} {j : ℕ} {γ v e₀ r : ℝ}
    (hA : (j : ℝ) + e₀ ≠ 0) (hvg : 0 < v * γ) (hs : v * γ < 1 - r / (j + e₀)) (a ν : ℕ) :
    iteratedDeriv a (fun e => iteratedDeriv ν
        (fun t => preGammaDetector ρ j e γ v t - ((Real.exp (-t) : ℝ) : ℂ)) r) e₀ =
      iteratedDeriv a (fun e => iteratedDeriv ν (fun t => analyticError ρ j (e, t)) r) e₀ :=
  iteratedDeriv_mixed_congr (F := fun p : ℝ × ℝ =>
      preGammaDetector ρ j p.1 γ v p.2 - ((Real.exp (-p.2) : ℝ) : ℂ))
    (G := fun p : ℝ × ℝ => analyticError ρ j (p.1, p.2))
    (preGammaDetector_curve_eventuallyEq (d := id) (γ := fun _ => γ) continuousAt_id
      continuousAt_const hA hvg hs) a ν

/-- For a fixed cutoff ratio, displacement derivatives of the detector see only the polynomial
part. -/
theorem iteratedDeriv_preGammaDetector_eq_analyticMain {ρ : ℝ} {j : ℕ} {γ v e₀ r : ℝ}
    (hA : (j : ℝ) + e₀ ≠ 0) (hvg : 0 < v * γ) (hs : v * γ < 1 - r / (j + e₀)) (a ν : ℕ) :
    iteratedDeriv a (fun e => iteratedDeriv ν (fun t => preGammaDetector ρ j e γ v t) r) e₀ =
      iteratedDeriv a (fun e => iteratedDeriv ν (fun t => analyticMain ρ j (e, t)) r) e₀ :=
  iteratedDeriv_mixed_congr (F := fun p : ℝ × ℝ => preGammaDetector ρ j p.1 γ v p.2)
    (G := fun p : ℝ × ℝ => analyticMain ρ j (p.1, p.2))
    (preGammaDetector_eventuallyEq_analyticMain (d := id) (γ := fun _ => γ) continuousAt_id
      continuousAt_const hA hvg hs) a ν

/-- The analytic error is the polynomial part minus `e^{-t}`, also after differentiation. -/
theorem norm_iteratedDeriv_analyticError_le {ρ : ℝ} {j : ℕ} {e₀ : ℝ} (hA : (j : ℝ) + e₀ ≠ 0)
    (a ν : ℕ) (r : ℝ) :
    ‖iteratedDeriv a (fun e => iteratedDeriv ν (fun t => analyticError ρ j (e, t)) r) e₀‖ ≤
      ‖iteratedDeriv a (fun e => iteratedDeriv ν (fun t => analyticMain ρ j (e, t)) r) e₀‖ +
        Real.exp (-r) := by
  set c : ℂ := iteratedDeriv ν (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) r with hc
  have hcn : ‖c‖ = Real.exp (-r) := by
    rw [hc, iteratedDeriv_ofReal_exp_neg]
    simp [norm_pow, Complex.norm_exp]
  have hU : IsOpen {e : ℝ | (j : ℝ) + e ≠ 0} :=
    isOpen_ne_fun (f := fun e : ℝ => (j : ℝ) + e) (g := fun _ => (0 : ℝ)) (by fun_prop)
      continuous_const
  have hmainC (e : ℝ) (he : (j : ℝ) + e ≠ 0) :
      ContDiff ℝ (⊤ : ℕ∞) (fun t => analyticMain ρ j (e, t)) := by
    have h := (analyticMain_contDiffOn ρ j).comp (contDiffOn_const.prodMk contDiffOn_id)
      (s := univ) (fun t _ => (show (j : ℝ) + e ≠ 0 from he))
    exact contDiffOn_univ.mp h
  have hexpC : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)
  have heq : (fun e => iteratedDeriv ν (fun t => analyticError ρ j (e, t)) r) =ᶠ[𝓝 e₀]
      (fun e => iteratedDeriv ν (fun t => analyticMain ρ j (e, t)) r - c) := by
    filter_upwards [hU.mem_nhds hA] with e he
    exact iteratedDeriv_fun_sub ((hmainC e he).contDiffAt.of_le (by exact_mod_cast le_top))
      (hexpC.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [heq.iteratedDeriv_eq]
  have hKC : ContDiffAt ℝ (a : ℕ∞) (fun e => iteratedDeriv ν (fun t => analyticMain ρ j (e, t)) r)
      e₀ :=
    (((contDiffOn_partial_of_joint (analyticMain_contDiffOn ρ j) ν r).contDiffAt
      (hU.mem_nhds hA))).of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_fun_sub hKC contDiffAt_const]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    simp [hcn]
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    simp [iteratedDeriv_succ', (Real.exp_pos _).le]

end AnalyticRankExpDecay.Detector
