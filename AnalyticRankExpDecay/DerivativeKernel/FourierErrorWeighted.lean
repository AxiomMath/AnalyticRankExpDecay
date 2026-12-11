module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import AnalyticRankExpDecay.Analysis.Calculus.ShiftIntegral
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.LogMoments
import AnalyticRankExpDecay.DerivativeKernel.FourierErrorL1
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.MixedGammaError
import AnalyticRankExpDecay.Detector.GammaDetectorSmooth
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.TypeStar

/-!
# The weighted `L¹` bound for the Fourier transform of the renormalized error

The `y`-derivatives are moved inside the Fourier integral by dominated differentiation, using
smoothness of the gamma-convolved detector in all its parameters. The `L¹` bounds of
`FourierErrorL1` for `ν = 0` and, after integrating by parts `67` times, for `ν = 67` give
`|∂_y^b ĥ_err(u)| ≪ e^{-ρ j / 2} min {1, |u|^{-67}}`; integrating against `(1 + |u|)^64` gives
the weighted bound.

## Main results

* `DerivativeKernel.detectorError_fourier_weighted_bound`:
  `∫ ‖∂_y^b ĥ_err(u)‖ (1 + |u|)^64 du ≪ e^{-ρ j / 2}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.6 (Fourier inversion and the exact
  coefficient identity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter AnalyticRankExpDecay.Fourier

open scoped Topology

namespace DerivativeKernel

universe u

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem shift_bound' {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) {p₀ p : E} (hp : p ∈ Metric.ball p₀ 1) (e : E) (s : ℝ) :
    ‖g (p + s • e)‖ ≤ C * (2 + ‖p₀‖ + ‖e‖) ^ k * (1 + |s|) ^ k := by
  calc ‖g (p + s • e)‖ ≤ C * (1 + ‖p + s • e‖) ^ k := hb _
    _ ≤ C * ((2 + ‖p₀‖ + ‖e‖) * (1 + |s|)) ^ k := by
        gcongr
        exact ShiftIntegral.one_add_norm_shift_le hp e s
    _ = _ := by rw [mul_pow]; ring

private theorem hasFDerivAt_shift [IsFiniteMeasure μ] {φ : α → ℝ} (hφ : AEMeasurable φ μ)
    (hmom : ∀ K : ℕ, Integrable (fun a => (1 + |φ a|) ^ K) μ) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E) {g : E → F} (hg : g.HasTemperateGrowth) (p₀ : E) :
    HasFDerivAt (fun p => ∫ a, g (p + φ a • e) ∂μ) (∫ a, fderiv ℝ g (p₀ + φ a • e) ∂μ) p₀ := by
  obtain ⟨k, C, hC, hb⟩ := hg.norm_iteratedFDeriv_le_uniform 1
  have hb0 : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k := fun x => by
    simpa using hb 0 (by norm_num) x
  have hb1 : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ k := fun x => by
    have := hb 1 le_rfl x
    rwa [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ g), norm_iteratedFDeriv_fderiv]
  have hbi : Integrable (fun a => C * (2 + ‖p₀‖ + ‖e‖) ^ k * (1 + |φ a|) ^ k) μ :=
    (hmom k).const_mul _
  have hdiff : Differentiable ℝ g := hg.1.differentiable (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ one_pos)
    (Eventually.of_forall fun p =>
      ShiftIntegral.aestronglyMeasurable_comp_shift hφ e hg.1.continuous p)
    (hbi.mono' (ShiftIntegral.aestronglyMeasurable_comp_shift hφ e hg.1.continuous p₀)
      (ae_of_all _ fun a => shift_bound' hC hb0 (Metric.mem_ball_self one_pos) e (φ a)))
    (ShiftIntegral.aestronglyMeasurable_comp_shift (F := E →L[ℝ] F) hφ e
      (hg.1.continuous_fderiv (by simp)) p₀)
    (ae_of_all _ fun a p hp => shift_bound' hC hb1 hp e (φ a)) hbi
    (ae_of_all _ fun a p _ => ?_)
  exact (hdiff (p + φ a • e)).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (φ a • e))

/-- The derivatives of a shifted integral are bounded by the integrals of the derivatives. -/
private theorem norm_iteratedFDeriv_shift_le [IsFiniteMeasure μ] {φ : α → ℝ}
    (hφ : AEMeasurable φ μ) (hmom : ∀ K : ℕ, Integrable (fun a => (1 + |φ a|) ^ K) μ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) (m : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : E → F),
      g.HasTemperateGrowth → ∀ p : E,
        ‖iteratedFDeriv ℝ m (fun p => ∫ a, g (p + φ a • e) ∂μ) p‖ ≤
          ∫ a, ‖iteratedFDeriv ℝ m g (p + φ a • e)‖ ∂μ := by
  induction m with
  | zero =>
    intro F _ _ _ g hg p
    simp only [norm_iteratedFDeriv_zero]
    exact norm_integral_le_integral_norm _
  | succ m ih =>
    intro F _ _ _ g hg p
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (fun p => ∫ a, g (p + φ a • e) ∂μ) =
        fun p => ∫ a, fderiv ℝ g (p + φ a • e) ∂μ :=
      funext fun p => (hasFDerivAt_shift hφ hmom e hg p).fderiv
    rw [hfd]
    refine (ih (fderiv ℝ g) (ShiftIntegral.hasTemperateGrowth_fderiv hg) p).trans (le_of_eq ?_)
    congr 1
    funext a
    rw [norm_iteratedFDeriv_fderiv]

/-- Logarithmic moments of the gamma law, weighted by `x ^ a`. -/
private theorem integrable_log_pow_mul_rpow {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) (K : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    Integrable (fun x => (1 + |-δ * Real.log x|) ^ K * x ^ a)
      ((gammaMeasure κ).restrict (Ioi 0)) := by
  apply GammaLaw.integrable_of_density hκ
  set ε : ℝ := κ / (2 * (K + 1))
  have hε : 0 < ε := by positivity
  have hεK : ε * K < κ := by
    have : ε * K = κ * (K / (2 * (K + 1))) := by ring
    rw [this]
    have : (K : ℝ) / (2 * (K + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    nlinarith
  have hεK0 : 0 ≤ ε * K := by positivity
  set A := (1 + 2 * |δ| / ε) ^ K
  have i1 := Real.GammaIntegral_convergent (s := κ + a + ε * K) (by linarith)
  have i2 := Real.GammaIntegral_convergent (s := κ + a - ε * K) (by linarith)
  have hbound : IntegrableOn (fun x => A / Real.Gamma κ *
      (Real.exp (-x) * x ^ (κ + a + ε * K - 1) + Real.exp (-x) * x ^ (κ + a - ε * K - 1)))
      (Ioi 0) :=
    (i1.add i2).const_mul _
  refine hbound.mono' ?_ ?_
  · refine ((GammaLaw.measurable_density κ).mul ?_).aestronglyMeasurable
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx : 0 < x := hx
    have hd : GammaLaw.density κ x = x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ := by
      simp [GammaLaw.density, hx]
    have hG := Real.Gamma_pos_of_pos hκ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (GammaLaw.density_nonneg hκ x)
      (by positivity)), hd]
    have hp := GammaLaw.one_add_abs_log_pow_le hx hε δ K
    have e1 : x ^ (κ + a + ε * K - 1) = x ^ (κ - 1) * x ^ a * x ^ (ε * K) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf
    have e2 : x ^ (κ + a - ε * K - 1) = x ^ (κ - 1) * x ^ a * x ^ (-(ε * K)) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf
    rw [e1, e2]
    have hxk : 0 ≤ x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ * x ^ a := by positivity
    calc x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ * ((1 + |-δ * Real.log x|) ^ K * x ^ a)
        = x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ * x ^ a * (1 + |-δ * Real.log x|) ^ K := by
          ring
      _ ≤ x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ * x ^ a *
            (A * (x ^ (ε * K) + x ^ (-(ε * K)))) := mul_le_mul_of_nonneg_left hp hxk
      _ = _ := by ring

open Detector in
/-- The damped detector and all its derivatives vanish where the cutoff argument is negative. -/
private theorem preGammaDetectorLift_iteratedFDeriv_eq_zero (ρ : ℝ) (j : ℕ) (c : ℝ) (m : ℕ)
    {q : ℝ × ℝ × ℝ × ℝ} (hq : 2 * (1 - q.2.2.2 * q.2.1) * q.2.2.1 - 1 < 0) :
    iteratedFDeriv ℝ m (preGammaDetectorLift ρ j c) q = 0 := by
  have hopen : IsOpen {q : ℝ × ℝ × ℝ × ℝ | 2 * (1 - q.2.2.2 * q.2.1) * q.2.2.1 - 1 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : preGammaDetectorLift ρ j c =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    unfold preGammaDetectorLift detectorCutoff
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hq')]
    simp
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

private theorem norm_prod4_le (a b c d : ℝ) :
    ‖((a, b, c, d) : ℝ × ℝ × ℝ × ℝ)‖ ≤ |a| + |b| + |c| + |d| := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; have := abs_nonneg d
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

open Detector in
/-- Decay of every derivative of the smoothed gamma detector as the last variable grows. -/
private theorem gammaDetectorLift_decay (ρ : ℝ) (j : ℕ) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) {δ : ℝ}
    (hδ : 0 < δ) (m : ℕ) {u₁ B : ℝ} (hu₁ : 0 < u₁) (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℝ × ℝ × ℝ × ℝ, |p.1| ≤ B → |p.2.1| ≤ B → |p.2.2.1| ≤ B →
      u₁ ≤ p.2.1 → 0 ≤ p.2.2.1 → -2 ≤ p.2.2.2 →
        ‖iteratedFDeriv ℝ m (gammaDetectorLift ρ j c κ δ) p‖ ≤ A * Real.exp (-(2 * p.2.2.2)) := by
  have := GammaLaw.isFiniteMeasure_restrict hκ
  obtain ⟨N, C, hC, hb⟩ :=
    (preGammaDetectorLift_hasTemperateGrowth ρ j c).norm_iteratedFDeriv_le_uniform m
  set R : ℝ := 1 / u₁ with hRdef
  set a : ℝ := ((N : ℝ) + 2) * δ with hadef
  have ha : 0 ≤ a := by positivity
  set μ := (gammaMeasure κ).restrict (Ioi (0 : ℝ)) with hμ
  have hIi := integrable_log_pow_mul_rpow hκ δ N ha
  set I : ℝ := ∫ x, (1 + |-δ * Real.log x|) ^ N * x ^ a ∂μ with hIdef
  have hI0 : 0 ≤ I := by
    refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx => ?_))
    have hx : 0 < x := hx
    have := Real.rpow_nonneg hx.le a
    positivity
  refine ⟨C * (1 + 3 * B) ^ N * Real.exp (4 * N + (N + 2) * R) * I, by positivity, ?_⟩
  rintro ⟨p1, p2, p3, r⟩ h1 h2 h3 hu hw hr
  simp only at h1 h2 h3 hu hw hr ⊢
  have hmain := norm_iteratedFDeriv_shift_le (μ := μ) (φ := fun x => -δ * Real.log x)
    ((Real.measurable_log.const_mul _).aemeasurable)
    (GammaLaw.integrable_one_add_abs_log_pow hκ δ) lastBasisVector m (preGammaDetectorLift ρ j c)
    (preGammaDetectorLift_hasTemperateGrowth ρ j c) (p1, p2, p3, r)
  have hT : gammaDetectorLift ρ j c κ δ =
      fun p => ∫ x, preGammaDetectorLift ρ j c (p + (-δ * Real.log x) • lastBasisVector) ∂μ := rfl
  rw [hT]
  refine hmain.trans ?_
  set Pb : ℝ := C * (1 + 3 * B + |r|) ^ N * Real.exp (-((N : ℝ) + 2) * (r - R)) with hPb
  have hPb0 : 0 ≤ Pb := by positivity
  have hpt : ∀ x : ℝ, 0 < x → ‖iteratedFDeriv ℝ m (preGammaDetectorLift ρ j c)
      ((p1, p2, p3, r) + (-δ * Real.log x) • lastBasisVector)‖ ≤
        Pb * ((1 + |-δ * Real.log x|) ^ N * x ^ a) := by
    intro x hx
    set s := -δ * Real.log x with hs
    have hxa := Real.rpow_nonneg hx.le a
    have hq : ((p1, p2, p3, r) : ℝ × ℝ × ℝ × ℝ) + s • lastBasisVector = (p1, p2, p3, r + s) := by
      simp [lastBasisVector]
    rw [hq]
    by_cases hcase : R < r + s
    · rw [preGammaDetectorLift_iteratedFDeriv_eq_zero ρ j c m, norm_zero]
      · positivity
      · simp only
        have hR : R * u₁ = 1 := by rw [hRdef]; field_simp
        have h0 : 0 < r + s - R := by linarith
        have hR0 : 0 < R := by rw [hRdef]; positivity
        have hrs : 0 < r + s := by linarith
        have e1 := mul_pos h0 hu₁
        have e2 := mul_le_mul_of_nonneg_left hu hrs.le
        have : 1 < (r + s) * p2 := by nlinarith
        nlinarith
    · push Not at hcase
      have hx1 : 1 ≤ Real.exp (-((N : ℝ) + 2) * (r - R)) * x ^ a := by
        rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
        apply Real.one_le_exp
        have : r - R ≤ δ * Real.log x := by rw [hs] at hcase; linarith
        have hN : (0 : ℝ) ≤ (N : ℝ) + 2 := by positivity
        rw [hadef]
        nlinarith
      have hnorm : 1 + ‖((p1, p2, p3, r + s) : ℝ × ℝ × ℝ × ℝ)‖ ≤
          (1 + 3 * B + |r|) * (1 + |s|) := by
        have := norm_prod4_le p1 p2 p3 (r + s)
        have := abs_add_le r s
        nlinarith [abs_nonneg r, abs_nonneg s]
      calc ‖iteratedFDeriv ℝ m (preGammaDetectorLift ρ j c) (p1, p2, p3, r + s)‖
          ≤ C * (1 + ‖((p1, p2, p3, r + s) : ℝ × ℝ × ℝ × ℝ)‖) ^ N := hb m le_rfl _
        _ ≤ C * ((1 + 3 * B + |r|) * (1 + |s|)) ^ N := by gcongr
        _ = C * (1 + 3 * B + |r|) ^ N * (1 + |s|) ^ N * 1 := by rw [mul_pow]; ring
        _ ≤ C * (1 + 3 * B + |r|) ^ N * (1 + |s|) ^ N *
            (Real.exp (-((N : ℝ) + 2) * (r - R)) * x ^ a) := by gcongr
        _ = Pb * ((1 + |s|) ^ N * x ^ a) := by rw [hPb]; ring
  have hk1 : 1 + 3 * B + |r| ≤ (1 + 3 * B) * Real.exp (r + 4) := by
    have h := Real.add_one_le_exp (r + 4)
    have : |r| ≤ r + 4 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hk2 : (1 + 3 * B + |r|) ^ N ≤ (1 + 3 * B) ^ N * Real.exp (N * (r + 4)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk1 N
  have hexp : Real.exp (N * (r + 4)) * Real.exp (-((N : ℝ) + 2) * (r - R)) =
      Real.exp (4 * N + (N + 2) * R) * Real.exp (-(2 * r)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ∫ x, ‖iteratedFDeriv ℝ m (preGammaDetectorLift ρ j c)
          ((p1, p2, p3, r) + (-δ * Real.log x) • lastBasisVector)‖ ∂μ
      ≤ ∫ x, Pb * ((1 + |-δ * Real.log x|) ^ N * x ^ a) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hIi.const_mul Pb) ?_
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => hpt x hx)
    _ = Pb * I := integral_const_mul _ _
    _ = C * I * ((1 + 3 * B + |r|) ^ N * Real.exp (-((N : ℝ) + 2) * (r - R))) := by
        rw [hPb]; ring
    _ ≤ C * I * ((1 + 3 * B) ^ N * Real.exp (N * (r + 4)) *
          Real.exp (-((N : ℝ) + 2) * (r - R))) := by gcongr
    _ = C * (1 + 3 * B) ^ N * Real.exp (4 * N + (N + 2) * R) * I * Real.exp (-(2 * r)) := by
        rw [mul_assoc ((1 + 3 * B) ^ N), hexp]; ring

/-! ### Directional derivatives in the last variable -/

open Detector in
/-- The `m`-th derivative of `T` in the direction `lastBasisVector`. -/
private noncomputable def tdir (T : ℝ × ℝ × ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ × ℝ × ℝ → ℂ
  | 0 => T
  | m + 1 => fun p => fderiv ℝ (tdir T m) p lastBasisVector

private theorem tdir_contDiff {T : ℝ × ℝ × ℝ × ℝ → ℂ} (hT : ContDiff ℝ (⊤ : ℕ∞) T) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (tdir T m) := by
  induction m with
  | zero => exact hT
  | succ m ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

open Detector in
private theorem tdir_norm_le {T : ℝ × ℝ × ℝ × ℝ → ℂ} (hT : ContDiff ℝ (⊤ : ℕ∞) T) (m : ℕ) :
    ∀ (l : ℕ) (p : ℝ × ℝ × ℝ × ℝ),
      ‖iteratedFDeriv ℝ l (tdir T m) p‖ ≤ ‖iteratedFDeriv ℝ (l + m) T p‖ := by
  induction m with
  | zero => intro l p; simp [tdir]
  | succ m ih =>
    intro l p
    have he : ‖lastBasisVector‖ = 1 := by simp [lastBasisVector]
    have h1 := norm_iteratedFDeriv_clm_apply_const (c := lastBasisVector) (x := p) (n := l)
      (((tdir_contDiff hT m).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt)
      (by exact_mod_cast le_top)
    rw [he, one_mul, norm_iteratedFDeriv_fderiv] at h1
    calc ‖iteratedFDeriv ℝ l (tdir T (m + 1)) p‖ ≤ ‖iteratedFDeriv ℝ (l + 1) (tdir T m) p‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ (l + 1 + m) T p‖ := ih (l + 1) p
      _ = ‖iteratedFDeriv ℝ (l + (m + 1)) T p‖ := by rw [show l + 1 + m = l + (m + 1) by omega]

open Detector in
private theorem tdir_iteratedDeriv {T : ℝ × ℝ × ℝ × ℝ → ℂ} (hT : ContDiff ℝ (⊤ : ℕ∞) T)
    (q : ℝ × ℝ × ℝ × ℝ) (m : ℕ) : ∀ m' : ℕ,
      iteratedDeriv m (fun t : ℝ => tdir T m' (q + t • lastBasisVector)) =
        fun t : ℝ => tdir T (m' + m) (q + t • lastBasisVector) := by
  induction m with
  | zero => intro m'; simp
  | succ m ih =>
    intro m'
    have hd : deriv (fun t : ℝ => tdir T m' (q + t • lastBasisVector)) =
        fun t : ℝ => tdir T (m' + 1) (q + t • lastBasisVector) := by
      funext t
      have hc : HasDerivAt (fun t : ℝ => q + t • lastBasisVector) lastBasisVector t := by
        simpa using ((hasDerivAt_id t).smul_const lastBasisVector).const_add q
      have hf :=
          (((tdir_contDiff hT m').differentiable (by simp)) (q + t • lastBasisVector)).hasFDerivAt
      exact (hf.comp_hasDerivAt t hc).deriv
    rw [iteratedDeriv_succ', hd, ih (m' + 1)]
    funext t
    rw [show m' + 1 + m = m' + (m + 1) by omega]

private theorem norm_iteratedDeriv_sub_const_le {X : ℝ → ℂ} {y : ℝ} {k : ℕ}
    (hX : ContDiffAt ℝ k X y) (K : ℂ) :
    ‖iteratedDeriv k (fun z => X z - K) y‖ ≤ ‖iteratedDeriv k X y‖ + ‖K‖ := by
  rw [iteratedDeriv_fun_sub hX contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rcases k with _ | k
  · simp
  · simp [iteratedDeriv_const]

/-- The parameter curve `y ↦ (d, 1/(j+d), 1/(vγ), 0)` of the damped detector. -/
private noncomputable def curve (f : HolomorphicNewform) (a₀ D : ℝ) (j : ℕ) (v z : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (conductorDisplacement f D j z, 1 / ((j : ℝ) + conductorDisplacement f D j z),
    1 / (v * cutoffScaleRatio f D a₀ z), 0)

private theorem curve_add (f : HolomorphicNewform) (a₀ D : ℝ) (j : ℕ) (v z s : ℝ) :
    curve f a₀ D j v z + s • Detector.lastBasisVector =
      (conductorDisplacement f D j z, 1 / ((j : ℝ) + conductorDisplacement f D j z),
        1 / (v * cutoffScaleRatio f D a₀ z), s) := by
  simp [curve, Detector.lastBasisVector]

end DerivativeKernel

open DerivativeKernel Detector

/-- The renormalized error `h_err` as a function of the averaging variable `y` and of `t`. -/
private noncomputable def hErr (f : HolomorphicNewform) (a₀ ρ D : ℝ) (j : ℕ) (v y : ℝ) :
    ℝ → ℂ :=
  detectorError
    (gammaDetector (preGammaDetector ρ j (conductorDisplacement f D j y)
      (cutoffScaleRatio f D a₀ y) v) (halfWeight f) (modelShift D j))
    (gammaNormalizer f D j)

/-- **Qualitative regularity of `h_err`**: on the open interval `(a_e, a_f)`, for `D` large,
`h_err(y, ·)` is `C^67`, every `∂_t^n h_err(·, t)` (`n ≤ 67`) is `C^32` in `y` and continuous in
`t` after `y`-differentiation, and the mixed derivatives `∂_y^k ∂_t^n h_err(y, t)` (`k ≤ 32`,
`n ≤ 67`) have an integrable majorant in `t` uniform in `y`. The proof combines the joint
smoothness of the gamma detector with the Leibniz expansion of `FourierErrorL1`. -/
private theorem hErr_regularity (f : HolomorphicNewform) (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ (D : ℝ) (j : ℕ) (v : ℝ),
      D₀ ≤ D → initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      0 < v → v ≤ 1 / 2 →
        (∀ y ∈ Ioo ae af, ContDiff ℝ 67 (hErr f a₀ ρ D j v y)) ∧
        (∀ n ≤ 67, ∀ t : ℝ, ∀ y ∈ Ioo ae af,
          ContDiffAt ℝ 32 (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) y) ∧
        (∀ n ≤ 67, ∀ k ≤ 32, ∀ y ∈ Ioo ae af,
          Continuous fun t => iteratedDeriv k
              (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) y) ∧
        (∀ n ≤ 67, ∀ k ≤ 32, ∃ bound : ℝ → ℝ, Integrable bound ∧ ∀ t : ℝ, ∀ y ∈ Ioo ae af,
          ‖iteratedDeriv k (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) y‖ ≤ bound t) := by
  classical
  have hq : 0 < Real.sqrt (level f : ℝ) :=
    Real.sqrt_pos.2 (by have := f.one_le_q; unfold level; exact_mod_cast this)
  refine ⟨max 2 (2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1), ?_⟩
  intro ρ hρ hρϱ D j v hD hj hjL hv hv'
  have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hD
  have hD3 : 2 * Real.pi / (Real.sqrt (level f : ℝ) * ae) + 1 ≤ D :=
    le_trans (le_max_right _ _) hD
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
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((DerivativeKernel.weightFn t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp DerivativeKernel.weightFn_contDiff
  -- joint smoothness near each point
  have joint : ∀ y, ae ≤ y → ∃ V : Set ℝ, IsOpen V ∧ y ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => hErr f a₀ ρ D j v p.1 p.2) (V ×ˢ univ) := by
    intro y hy
    obtain ⟨V, hVo, hyV, hΨ⟩ := DerivativeKernel.gammaDetector_joint_contDiffOn f (ρ := ρ) (v := v)
      (by linarith) hj0 hv.ne' (hcs y hy) (hcs a₀ h0.le)
    refine ⟨V, hVo, hyV, ?_⟩
    have e : (fun p : ℝ × ℝ => hErr f a₀ ρ D j v p.1 p.2) = fun p =>
        ((DerivativeKernel.weightFn p.2 : ℝ) : ℂ) * (gammaDetector
          (preGammaDetector ρ j (conductorDisplacement f D j p.1)
            (cutoffScaleRatio f D a₀ p.1) v) (halfWeight f) (modelShift D j) p.2 -
          (gammaNormalizer f D j : ℂ) * ((Real.exp (-p.2) : ℝ) : ℂ)) := by
      funext p; unfold hErr; rw [DerivativeKernel.detectorError_eq_weight]
    rw [e]
    exact (hW.comp contDiff_snd).contDiffOn.mul
      (hΨ.sub ((DerivativeKernel.expNeg_contDiff _).comp contDiff_snd).contDiffOn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨V, hVo, hyV, hH⟩ := joint y hy.1.le
    have h := hH.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (y, t)) univ) (fun t _ => ⟨hyV, mem_univ t⟩)
    exact (contDiffOn_univ.1 h).of_le (WithTop.coe_le_coe.2 le_top)
  · intro n hn t y hy
    obtain ⟨V, hVo, hyV, hH⟩ := joint y hy.1.le
    have h2 := contDiffOn_iteratedDeriv_partialSnd hH (hVo.prod isOpen_univ) n
    have h3 := h2.comp (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ => (z, t)) V) (fun z hz => ⟨hz, mem_univ t⟩)
    exact (h3.contDiffAt (hVo.mem_nhds hyV)).of_le (WithTop.coe_le_coe.2 le_top)
  · intro n hn k hk y hy
    obtain ⟨V, hVo, hyV, hH⟩ := joint y hy.1.le
    have h1 := contDiffOn_iteratedDeriv_partialSnd hH (hVo.prod isOpen_univ) n
    have h2 := contDiffOn_iteratedDeriv_partialFst h1 (hVo.prod isOpen_univ) k
    have h3 := h2.comp (contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (y, t)) univ) (fun t _ => ⟨hyV, mem_univ t⟩)
    exact (contDiffOn_univ.1 h3).continuous
  -- the uniform integrable majorant
  intro n hn k hk
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  have hL : 0 < Real.log D := Real.log_pos (by linarith)
  have hδ : 0 < modelShift D j := div_pos (by exact_mod_cast hj0) hL
  set U₀ : Set ℝ := {z | 1 < conductorScale f D z} with hU₀
  have hU₀o : IsOpen U₀ :=
    isOpen_lt continuous_const (contDiff_conductorScale f D).continuous
  have hlog := contDiffOn_logConductor f D
  have hlogpos : ∀ z ∈ U₀, 0 < logConductor f D z := fun z hz => Real.log_pos hz
  have hla : 0 < logConductor f D a₀ := Real.log_pos (hcs a₀ h0.le)
  have hdC : ContDiffOn ℝ (⊤ : ℕ∞) (conductorDisplacement f D j) U₀ :=
    (contDiffOn_const.mul hlog).sub contDiffOn_const
  have hjd : ∀ z, (j : ℝ) + conductorDisplacement f D j z =
      modelShift D j * logConductor f D z := fun z => by unfold conductorDisplacement; ring
  have hw : ∀ z ∈ U₀, 1 / (v * cutoffScaleRatio f D a₀ z) =
      logConductor f D z / (v * logConductor f D a₀) := fun z hz => by
    unfold cutoffScaleRatio lowerLogScale
    have := (hlogpos z hz).ne'
    field_simp
  have hcurve : ContDiffOn ℝ (⊤ : ℕ∞) (curve f a₀ D j v) U₀ := by
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => 1 / ((j : ℝ) + conductorDisplacement f D j z)) U₀ := by
      have hq' : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => 1 / (modelShift D j * logConductor f D z)) U₀ :=
        contDiffOn_const.div (contDiffOn_const.mul hlog) fun z hz =>
          (mul_pos hδ (hlogpos z hz)).ne'
      exact hq'.congr fun z _ => by simp only [hjd]
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 1 / (v * cutoffScaleRatio f D a₀ z)) U₀ :=
      (hlog.div_const (v * logConductor f D a₀)).congr fun z hz => by simp only [hw z hz]
    exact hdC.prodMk (h2.prodMk (h3.prodMk contDiffOn_const))
  have hIcc : Icc ae af ⊆ U₀ := fun z hz => hcs z hz.1
  -- compactness bounds on the curve
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcurve.continuousOn.mono hIcc)
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hBc : ∀ z ∈ Icc ae af, |conductorDisplacement f D j z| ≤ B' ∧
      |1 / ((j : ℝ) + conductorDisplacement f D j z)| ≤ B' ∧
      |1 / (v * cutoffScaleRatio f D a₀ z)| ≤ B' := by
    intro z hz
    have h := (hB z hz).trans (le_max_left B 0)
    simp only [curve, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hu_cont : ContinuousOn (fun z => 1 / ((j : ℝ) + conductorDisplacement f D j z))
      (Icc ae af) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn (hcurve.continuousOn.mono hIcc)
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hu_cont
  set u₁ := 1 / ((j : ℝ) + conductorDisplacement f D j z₀) with hu₁def
  have hu₁ : 0 < u₁ := by
    rw [hu₁def, hjd]; exact one_div_pos.2 (mul_pos hδ (hlogpos z₀ (hIcc hz₀)))
  have hu₁le : ∀ z ∈ Icc ae af, u₁ ≤ 1 / ((j : ℝ) + conductorDisplacement f D j z) :=
    fun z hz => isMinOn_iff.1 hmin z hz
  have hwpos : ∀ z ∈ Icc ae af, 0 ≤ 1 / (v * cutoffScaleRatio f D a₀ z) := by
    intro z hz
    unfold cutoffScaleRatio lowerLogScale
    have := hlogpos z (hIcc hz)
    positivity
  obtain ⟨Bγ, hBγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun z => ∑ i ∈ Finset.range 33, ‖iteratedFDerivWithin ℝ i (curve f a₀ D j v) U₀ z‖)
    (continuousOn_finsetSum _ fun i _ => ((hcurve.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hU₀o.uniqueDiffOn).norm).mono hIcc)
  set Dγ := max 1 Bγ with hDγdef
  have hDγ1 : 1 ≤ Dγ := le_max_left _ _
  have hDγ : ∀ z ∈ Icc ae af, ∀ i, 1 ≤ i → i ≤ 32 →
      ‖iteratedFDerivWithin ℝ i (curve f a₀ D j v) U₀ z‖ ≤ Dγ ^ i := by
    intro z hz i hi1 hi
    have h1 := hBγ z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    have h2 := Finset.single_le_sum
      (f := fun i => ‖iteratedFDerivWithin ℝ i (curve f a₀ D j v) U₀ z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega : i < 33))
    calc _ ≤ Bγ := h2.trans h1
      _ ≤ Dγ := le_max_right _ _
      _ ≤ Dγ ^ i := le_self_pow₀ hDγ1 (by omega)
  -- the bound near one center of the damping bump
  have hcenter : ∀ c : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, ∀ y ∈ Icc ae af,
      |conductorDisplacement f D j y - c| < 1 →
        ‖iteratedDeriv k (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) y‖ ≤
          A * (Ioi (-2 : ℝ)).indicator (fun t => Real.exp (-(1 / 2) * t)) t := by
    intro c
    set T := gammaDetectorLift ρ j c (halfWeight f) (modelShift D j) with hTdef
    have hT : ContDiff ℝ (⊤ : ℕ∞) T := gammaDetectorLift_contDiff ρ j c hκ _
    choose Aof hAof0 hAof using fun i : ℕ => gammaDetectorLift_decay ρ j c hκ hδ i hu₁ hB0
    set Aall := ∑ i ∈ Finset.range 100, Aof i with hAall
    have hAall0 : 0 ≤ Aall := Finset.sum_nonneg fun i _ => hAof0 i
    choose K hK0 hK using DerivativeKernel.exists_norm_iteratedDeriv_weightFn_le
    set G := gammaNormalizer f D j with hG
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i *
      (((32).factorial : ℝ) * (Aall * Real.exp 2) * Dγ ^ 32 + ‖(G : ℂ)‖),
      Finset.sum_nonneg fun i _ => by have := hK0 i; positivity, ?_⟩
    intro t y hy hyc
    set S : Set ℝ := U₀ ∩ conductorDisplacement f D j ⁻¹' Metric.ball c 1 with hS
    have hSo : IsOpen S := hdC.continuousOn.isOpen_inter_preimage hU₀o Metric.isOpen_ball
    have hyU : y ∈ U₀ := hIcc hy
    have hyS : y ∈ S := ⟨hyU, by rw [mem_preimage, Metric.mem_ball, Real.dist_eq]; exact hyc⟩
    have hrep : ∀ z ∈ S, hErr f a₀ ρ D j v z = fun s => ((DerivativeKernel.weightFn s : ℝ) : ℂ) *
        (T (curve f a₀ D j v z + s • lastBasisVector) - (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ)) := by
      intro z hz
      have hd : |conductorDisplacement f D j z - c| ≤ 1 := by
        have := hz.2
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
        exact this.le
      funext s
      rw [curve_add]
      unfold hErr
      rw [DerivativeKernel.detectorError_eq_weight]
      dsimp only
      rw [gammaDetector_eq_gammaDetectorLift hd]
    have hTs : ∀ z, ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ => T (curve f a₀ D j v z + s • lastBasisVector)) :=
      fun z => hT.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hΩ : ∀ (m : ℕ) (z s : ℝ), iteratedDeriv m
        (fun s : ℝ => T (curve f a₀ D j v z + s • lastBasisVector) -
        (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ)) s =
          tdir T m (curve f a₀ D j v z + s • lastBasisVector) -
            (-1 : ℂ) ^ m * (G : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) := by
      intro m z s
      rw [iteratedDeriv_fun_sub ((hTs z).contDiffAt.of_le (by exact_mod_cast le_top))
        ((DerivativeKernel.expNeg_contDiff G).contDiffAt.of_le (by exact_mod_cast le_top)),
        DerivativeKernel.iteratedDeriv_exp_neg]
      have := congrFun (tdir_iteratedDeriv hT (curve f a₀ D j v z) m 0) s
      simp only [zero_add] at this
      rw [show (fun s : ℝ => T (curve f a₀ D j v z + s • lastBasisVector)) =
        fun s => tdir T 0 (curve f a₀ D j v z + s • lastBasisVector) from rfl, this]
    have hLeib : ∀ z ∈ S, iteratedDeriv n (hErr f a₀ ρ D j v z) t =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
          ((iteratedDeriv i DerivativeKernel.weightFn t : ℝ) : ℂ) *
            (tdir T (n - i) (curve f a₀ D j v z + t • lastBasisVector) -
              (-1 : ℂ) ^ (n - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) := by
      intro z hz
      rw [hrep z hz, iteratedDeriv_fun_mul (hW.contDiffAt.of_le (by exact_mod_cast le_top))
        (((hTs z).sub (DerivativeKernel.expNeg_contDiff G)).contDiffAt.of_le
          (by exact_mod_cast le_top))]
      simp only [DerivativeKernel.iteratedDeriv_ofReal_comp _
          DerivativeKernel.weightFn_contDiff, hΩ]
    have hZcd : ∀ m : ℕ, ContDiffAt ℝ k
        (fun z => tdir T m (curve f a₀ D j v z + t • lastBasisVector)) y := fun m =>
      (((tdir_contDiff hT m).comp_contDiffOn (hcurve.add contDiffOn_const)).contDiffAt
        (hU₀o.mem_nhds hyU)).of_le (by exact_mod_cast le_top)
    have hX : iteratedDeriv k (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) y =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
          ((iteratedDeriv i DerivativeKernel.weightFn t : ℝ) : ℂ) *
            iteratedDeriv k (fun z => tdir T (n - i) (curve f a₀ D j v z + t • lastBasisVector) -
              (-1 : ℂ) ^ (n - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ)) y := by
      have hev : (fun y' => iteratedDeriv n (hErr f a₀ ρ D j v y') t) =ᶠ[𝓝 y]
          (fun z => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
            ((iteratedDeriv i DerivativeKernel.weightFn t : ℝ) : ℂ) *
              (tdir T (n - i) (curve f a₀ D j v z + t • lastBasisVector) -
                (-1 : ℂ) ^ (n - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ))) := by
        filter_upwards [hSo.mem_nhds hyS] with z hz
        exact hLeib z hz
      rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sum fun i _ =>
        contDiffAt_const.mul ((hZcd (n - i)).sub contDiffAt_const)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedDeriv_const_mul_field]
    have hFdB : ∀ m ≤ 67, -2 < t →
        ‖iteratedDeriv k (fun z => tdir T m (curve f a₀ D j v z + t • lastBasisVector)) y‖ ≤
          (k.factorial : ℝ) * (Aall * Real.exp (-(2 * t))) * Dγ ^ k := by
      intro m hm ht
      set g : ℝ × ℝ × ℝ × ℝ → ℂ := fun q => tdir T m (q + t • lastBasisVector) with hg
      have hgc : ContDiff ℝ (⊤ : ℕ∞) g :=
        (tdir_contDiff hT m).comp (contDiff_id.add contDiff_const)
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        ← iteratedFDerivWithin_of_isOpen k hU₀o hyU]
      refine norm_iteratedFDerivWithin_comp_le (g := g) (f := curve f a₀ D j v) (t := univ)
        hgc.contDiffOn hcurve (by exact_mod_cast le_top) uniqueDiffOn_univ
        hU₀o.uniqueDiffOn (mapsTo_univ _ _) hyU ?_ ?_
      · intro i hi
        rw [iteratedFDerivWithin_univ, hg, iteratedFDeriv_comp_add_right]
        refine (tdir_norm_le hT m i _).trans ?_
        have hb := hBc y hy
        have hpt := curve_add f a₀ D j v y t
        have h4 : (curve f a₀ D j v y + t • lastBasisVector).2.2.2 = t := by rw [hpt]
        have := hAof (i + m) (curve f a₀ D j v y + t • lastBasisVector) (by rw [hpt]; exact hb.1)
          (by rw [hpt]; exact hb.2.1) (by rw [hpt]; exact hb.2.2) (by rw [hpt]; exact hu₁le y hy)
          (by rw [hpt]; exact hwpos y hy) (by rw [h4]; exact ht.le)
        rw [h4] at this
        refine this.trans ?_
        gcongr
        exact Finset.single_le_sum (fun i _ => hAof0 i) (Finset.mem_range.2 (by omega))
      · intro i hi1 hi
        exact hDγ y hy i hi1 (hi.trans hk)
    rw [hX]
    by_cases ht : t ≤ -2
    · have h0 : ∀ i, iteratedDeriv i DerivativeKernel.weightFn t = 0 := fun i => (hK i t).2 ht
      simp only [h0, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero, norm_zero]
      refine mul_nonneg (Finset.sum_nonneg fun i _ => by have := hK0 i; positivity)
        (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) t)
    · push Not at ht
      rw [indicator_of_mem (show t ∈ Ioi (-2 : ℝ) from ht), Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : n - i ≤ 67 := (Nat.sub_le n i).trans hn
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real]
      have hZ := (norm_iteratedDeriv_sub_const_le (hZcd (n - i))
        ((-1 : ℂ) ^ (n - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ))).trans
          (add_le_add (hFdB (n - i) hi' ht) le_rfl)
      have hKn : ‖((-1 : ℂ) ^ (n - i) * (G : ℂ) * ((Real.exp (-t) : ℝ) : ℂ))‖ =
          ‖(G : ℂ)‖ * Real.exp (-t) := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_of_nonneg (Real.exp_pos _).le]
      rw [hKn] at hZ
      have hWi := (hK i t).1
      have hKi := hK0 i
      have hfac : (k.factorial : ℝ) ≤ ((32).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hk
      have hpow : Dγ ^ k ≤ Dγ ^ 32 := pow_le_pow_right₀ hDγ1 hk
      have hE1 : Real.exp (t / 2) * Real.exp (-(2 * t)) ≤
          Real.exp (-(1 / 2) * t) * Real.exp 2 := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have hE2 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(1 / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ (n.choose i : ℝ) * (K i * Real.exp (t / 2)) *
            ((k.factorial : ℝ) * (Aall * Real.exp (-(2 * t))) * Dγ ^ k +
              ‖(G : ℂ)‖ * Real.exp (-t)) := by gcongr
        _ = (n.choose i : ℝ) * K i * ((k.factorial : ℝ) * Aall * Dγ ^ k *
              (Real.exp (t / 2) * Real.exp (-(2 * t))) +
              ‖(G : ℂ)‖ * (Real.exp (t / 2) * Real.exp (-t))) := by ring
        _ ≤ (n.choose i : ℝ) * K i * (((32).factorial : ℝ) * Aall * Dγ ^ 32 *
              (Real.exp (-(1 / 2) * t) * Real.exp 2) +
              ‖(G : ℂ)‖ * Real.exp (-(1 / 2) * t)) := by rw [hE2]; gcongr
        _ = _ := by ring
  -- finitely many centers cover the range of the displacement
  choose Ac hAc0 hAc using hcenter
  set M := ⌈2 * B'⌉₊ with hM
  refine ⟨fun t => (∑ i ∈ Finset.range (M + 1), Ac (-B' + i)) *
      (Ioi (-2 : ℝ)).indicator (fun t => Real.exp (-(1 / 2) * t)) t,
    ((exp_neg_integrableOn_Ioi (-2) (by norm_num : (0 : ℝ) < 1 / 2)).integrable_indicator
      measurableSet_Ioi).const_mul _, ?_⟩
  intro t y hy
  dsimp only
  have hyI : y ∈ Icc ae af := ⟨hy.1.le, hy.2.le⟩
  have hdb := (hBc y hyI).1
  have hx0 : 0 ≤ conductorDisplacement f D j y + B' := by
    linarith [neg_abs_le (conductorDisplacement f D j y)]
  have hi1 := Nat.floor_le hx0
  have hi2 := Nat.lt_floor_add_one (conductorDisplacement f D j y + B')
  have hiM : ⌊conductorDisplacement f D j y + B'⌋₊ ∈ Finset.range (M + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h2B : conductorDisplacement f D j y + B' ≤ 2 * B' := by
      linarith [le_abs_self (conductorDisplacement f D j y)]
    have : (⌊conductorDisplacement f D j y + B'⌋₊ : ℝ) ≤ M :=
      hi1.trans (h2B.trans (Nat.le_ceil _))
    exact_mod_cast this
  have hyc : |conductorDisplacement f D j y -
      (-B' + (⌊conductorDisplacement f D j y + B'⌋₊ : ℝ))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  refine (hAc _ t y hyI hyc).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : ℕ => Ac (-B' + i))
    (fun i _ => hAc0 _) hiM) (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) t)

/-- **Weighted Fourier error bound.** Fix a newform `f` and `0 < a_e < a₀ < a₁ < a_f` (so
`I^ext = [a_e, a_f]`). There is a fixed threshold `D₀` such that for every `0 < ρ ≤ ϱ` and `b ≤ 32`
there is a constant `C > 0` (depending on `f, ρ, b` and the fixed intervals only) such that for all
`D ≥ D₀`, `J₀ ≤ j ≤ L/32` (`L = log D`), `0 < v ≤ 1/2`, `y ∈ I^ext`, the function
`u ↦ ‖∂_y^b ĥ_err(u)‖ (1 + |u|)^64` is integrable on `ℝ` with integral at most `C e^{-ρ j/2}`.
Here `ĥ_err(u) = ∫ h_err(t) e^{-itu} dt` is the Fourier transform (`fourierTransform`) of
`h_err(t) = ζ_-(t) e^{t/2} (F_Γ(t) - G_f(D,j) e^{-t})` (`detectorError`), where `F_Γ = F_Γ(y)` is
the gamma-convolved detector with the actual parameters `κ = κ_f`, `δ = j/L`,
`F₀ = F_{0;ρ,j,d,γ,v}` with `d = d_f(D,j,y)`, `γ = c_- / c_f(D,y)`; `∂_y^b` is the `b`-th derivative
in `y`. -/
theorem exists_integral_norm_iteratedDeriv_fourier_detectorError_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ)
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af) :
    ∃ D₀ : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∀ b : ℕ, b ≤ 32 →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ) (j : ℕ) (v y : ℝ),
        D₀ ≤ D → initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
        0 < v → v ≤ 1 / 2 → y ∈ Set.Icc ae af →
          MeasureTheory.Integrable
              (fun u : ℝ =>
                ‖iteratedDeriv b (fun y' : ℝ =>
                    fourierTransform
                      (detectorError
                        (gammaDetector
                          (preGammaDetector ρ j (conductorDisplacement f D j y')
                            (cutoffScaleRatio f D a₀ y') v)
                          (halfWeight f) (modelShift D j))
                        (gammaNormalizer f D j)) u) y‖ * (1 + |u|) ^ 64) ∧
          ∫ u : ℝ,
              ‖iteratedDeriv b (fun y' : ℝ =>
                  fourierTransform
                    (detectorError
                      (gammaDetector
                        (preGammaDetector ρ j (conductorDisplacement f D j y')
                          (cutoffScaleRatio f D a₀ y') v)
                        (halfWeight f) (modelShift D j))
                      (gammaNormalizer f D j)) u) y‖ * (1 + |u|) ^ 64
            ≤ C * Real.exp (-(ρ * j) / 2) := by
  -- regularity and integrability on the enlarged open interval `(a_e/2, a_f+1)`
  have hae' : 0 < ae / 2 := by linarith
  have h0' : ae / 2 < a₀ := by linarith
  have h1' : a₁ < af + 1 := by linarith
  obtain ⟨Dr, hreg⟩ := hErr_regularity f (ae / 2) a₀ a₁ (af + 1) hae' h0' h01 h1'
  obtain ⟨Di, hint⟩ :=
      exists_integral_norm_iteratedDeriv_detectorError_le f (ae / 2) a₀ a₁ (af + 1) hae' h0' h01 h1'
  obtain ⟨Dq, hquant⟩ :=
      exists_integral_norm_iteratedDeriv_detectorError_le f ae a₀ a₁ af hae h0 h01 h1
  obtain ⟨K, hK0, hK⟩ := weighted_norm_integral_le_of_polynomial_decay
  refine ⟨max Dr (max Di Dq), ?_⟩
  intro ρ hρ hρϱ b hb
  obtain ⟨C₀, hC₀, hq0⟩ := hquant ρ hρ hρϱ b 0 hb (by norm_num)
  obtain ⟨C₁, hC₁, hq1⟩ := hquant ρ hρ hρϱ b 67 hb le_rfl
  refine ⟨K * (2 ^ 67 * (C₀ + C₁)), by positivity, ?_⟩
  intro D j v y hD hj hjL hv hv' hy
  have hDr : Dr ≤ D := le_trans (le_max_left _ _) hD
  have hDi : Di ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDq : Dq ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hreg ρ hρ hρϱ D j v hDr hj hjL hv hv'
  set H : ℝ → ℝ → ℂ := hErr f a₀ ρ D j v with hH
  set U : Set ℝ := Ioo (ae / 2) (af + 1) with hU
  have hyU : y ∈ U := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hUI : ∀ z ∈ U, z ∈ Icc (ae / 2) (af + 1) := fun z hz => ⟨hz.1.le, hz.2.le⟩
  -- integrability of every mixed derivative on `U`
  have hmix : ∀ n ≤ 67, ∀ k ≤ 32, ∀ z ∈ U,
      Integrable fun t => iteratedDeriv k (fun y' => iteratedDeriv n (H y') t) z := by
    intro n hn k hk z hz
    obtain ⟨C, -, hC⟩ := hint ρ hρ hρϱ k n hk hn
    have hI := (hC D j v z hDi hj hjL hv hv' (hUI z hz)).1
    exact (integrable_norm_iff (hR3 n hn k hk z hz).aestronglyMeasurable).mp hI
  -- step 1: parameter derivatives pass through the transform
  have hpar : ∀ n ≤ 67, ∀ u : ℝ,
      iteratedDeriv b (fun z => fourierTransform (fun t => iteratedDeriv n (H z) t) u) y =
        fourierTransform (fun t => iteratedDeriv b (fun z => iteratedDeriv n (H z) t) y) u := by
    intro n hn u
    apply iteratedDeriv_fourierTransform_parameter (F := fun z t => iteratedDeriv n (H z) t)
        isOpen_Ioo b
    · intro z hz t
      exact (hR2 n hn t z hz).of_le (by exact_mod_cast hb)
    · intro k hk z hz
      exact hmix n hn k (le_trans hk hb) z hz
    · intro k hk
      obtain ⟨bound, hbound, hbnd⟩ := hR4 n hn k (le_trans hk hb)
      exact ⟨bound, hbound, Eventually.of_forall fun t z hz => hbnd t z hz⟩
    · exact hyU
  -- step 2: the high-frequency identity
  have hspat : ∀ u : ℝ,
      iteratedDeriv b (fun z => fourierTransform (iteratedDeriv 67 (H z)) u) y =
        (Complex.I * (u : ℂ)) ^ 67 * iteratedDeriv b (fun z => fourierTransform (H z) u) y := by
    intro u
    apply fourierTransform_parameter_spatial_identity
    · filter_upwards [isOpen_Ioo.mem_nhds hyU] with z hz
      exact hR1 z hz
    · filter_upwards [isOpen_Ioo.mem_nhds hyU] with z hz
      intro k hk
      have := hmix k hk 0 (by norm_num) z hz
      simpa only [iteratedDeriv_zero] using this
  -- the function whose transform we control
  set g : ℝ → ℂ := fun t => iteratedDeriv b (fun z => H z t) y with hg
  have hg_int : Integrable g := by
    have := hmix 0 (by norm_num) b hb y hyU
    simpa only [iteratedDeriv_zero] using this
  have hFT : ∀ u : ℝ, iteratedDeriv b (fun z => fourierTransform (H z) u) y =
      fourierTransform g u := by
    intro u
    have := hpar 0 (by norm_num) u
    simpa only [iteratedDeriv_zero] using this
  have hlow : ∀ u : ℝ, ‖iteratedDeriv b (fun z => fourierTransform (H z) u) y‖ ≤
      C₀ * Real.exp (-(ρ * j) / 2) := by
    intro u
    rw [hFT]
    refine (norm_fourierTransform_le g u).trans ?_
    have := (hq0 D j v y hDq hj hjL hv hv' hy).2
    simp only [iteratedDeriv_zero] at this
    simp only [hg, hH, hErr]
    exact this
  have hhigh : ∀ u : ℝ, |u| ^ 67 * ‖iteratedDeriv b (fun z => fourierTransform (H z) u) y‖ ≤
      C₁ * Real.exp (-(ρ * j) / 2) := by
    intro u
    have e1 := hspat u
    rw [show (fun z => fourierTransform (iteratedDeriv 67 (H z)) u) =
      (fun z => fourierTransform (fun t => iteratedDeriv 67 (H z) t) u) from rfl,
      hpar 67 le_rfl u] at e1
    have hn := norm_fourierTransform_le
        (fun t => iteratedDeriv b (fun z => iteratedDeriv 67 (H z) t) y) u
    rw [e1, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hn
    exact hn.trans (hq1 D j v y hDq hj hjL hv hv' hy).2
  have hdecay : ∀ u : ℝ, (1 + |u|) ^ (64 + 3) *
      ‖iteratedDeriv b (fun z => fourierTransform (H z) u) y‖ ≤
        2 ^ 67 * (C₀ * Real.exp (-(ρ * j) / 2) + C₁ * Real.exp (-(ρ * j) / 2)) := by
    intro u
    exact one_add_abs_pow_mul_norm_fourierTransform_le (norm_nonneg _) (by positivity)
        (by positivity)
      (hlow u) (hhigh u)
  have hcont : Continuous fun u => iteratedDeriv b (fun z => fourierTransform (H z) u) y := by
    simp_rw [hFT]
    exact continuous_fourierTransform _
  have hB0 : 0 ≤ 2 ^ 67 * (C₀ * Real.exp (-(ρ * j) / 2) + C₁ * Real.exp (-(ρ * j) / 2)) := by
    positivity
  refine ⟨integrable_weighted_of_polynomial_decay hcont hdecay, ?_⟩
  calc _ ≤ K * (2 ^ 67 * (C₀ * Real.exp (-(ρ * j) / 2) + C₁ * Real.exp (-(ρ * j) / 2))) :=
        hK _ 64 _ hcont hB0 hdecay
    _ = K * (2 ^ 67 * (C₀ + C₁)) * Real.exp (-(ρ * j) / 2) := by ring

end AnalyticRankExpDecay

end
