module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.CompletedNorm
import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.MonomialSeminorm
import AnalyticRankExpDecay.Detector.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.Mollifier.TransferSeminorm
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Monomial expansion and seminorms of the polynomial transfer profiles

The polynomial transfer profiles are finite sums over `a ≤ H_ρ(j)` of the coefficients
`b_a(j, d_f(D, j, y))` times lifted monomial profiles. The `y`-derivatives of the coefficients
are bounded by the envelope `U_{a,b}`, whose sum over `a` is `≪ e^{a_ρ j}`
(`CentralError`); combined with the monomial seminorms of the detector, this bounds the full and
the band seminorms of the polynomial profiles.

## Main results

* `polynomialProfile_eq_sum`: the monomial expansion of `W^P`.
* `norm_iteratedDeriv_detectorMonomialCoeff_le_envelope`: the envelope bounds the coefficient
  derivatives on `I^ext`.
* `contDiff_transferLift_monomial`: smoothness of lifted monomial profiles.
* `le_add_two_mul_and_le_of_mem_range_degreeCutoff`: the range of the monomial degrees `j + 2a`.
* `transferSeminorm_polynomialTransferProfile_le`: the full polynomial seminorm.
* `transferSeminorm_polynomialBandTransferProfile_le`: the polynomial band seminorm.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### The monomial expansion of the polynomial transfer profiles -/

theorem integrable_pow_gammaMeasure {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) ((gammaMeasure κ).restrict (Ioi 0)) := by
  rw [gammaMeasure, restrict_withDensity measurableSet_Ioi]
  have hmeas : AEMeasurable (fun x : ℝ =>
      Real.toNNReal (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0))
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aemeasurable
    apply Measurable.real_toNNReal
    apply Measurable.ite measurableSet_Ioi _ measurable_const
    simp only [Real.rpow_eq_pow]
    fun_prop
  change Integrable _ ((volume.restrict (Ioi 0)).withDensity fun x =>
    ((Real.toNNReal (if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0) :
      NNReal) : ENNReal))
  rw [integrable_withDensity_iff_integrable_smul₀ hmeas]
  have hG := Real.GammaIntegral_convergent (show 0 < κ + m by positivity)
  have hG' := hG.const_mul (Real.Gamma κ)⁻¹
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hG'
  intro x hx
  have hx' : 0 < x := hx
  simp only [ite_eq_left hx', NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (by simp only [Real.rpow_eq_pow]; positivity)]
  rw [show κ + (m : ℝ) - 1 = (κ - 1) + (m : ℝ) by ring, Real.rpow_add hx', Real.rpow_natCast]
  simp only [Real.rpow_eq_pow]
  field_simp

theorem integrable_monomial_term {κ c cmin v n : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n) (m : ℕ) :
    Integrable (fun x : ℝ => detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
        (Real.log (Real.exp c * x / n) / c) ^ m) ((gammaMeasure κ).restrict (Ioi 0)) := by
  refine ((integrable_pow_gammaMeasure hκ m).const_mul ((Real.exp c / (n * c)) ^ m)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have hcut : Measurable detectorCutoff := Real.smoothTransition.continuous.measurable
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : 0 < x := hx
    set ℓ := Real.log (Real.exp c * x / n) with hℓ
    by_cases hl : ℓ ≤ 0
    · have h0 : detectorCutoff (2 * ℓ / (v * cmin) - 1) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        have : 2 * ℓ / (v * cmin) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      rw [h0, zero_mul, norm_zero]
      positivity
    · push Not at hl
      have hcut0 : 0 ≤ detectorCutoff (2 * ℓ / (v * cmin) - 1) := Real.smoothTransition.nonneg _
      have hcut1 : detectorCutoff (2 * ℓ / (v * cmin) - 1) ≤ 1 := Real.smoothTransition.le_one _
      have hpos : 0 < Real.exp c * x / n := by positivity
      have hle : ℓ ≤ Real.exp c * x / n := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcut0,
        abs_of_nonneg (by positivity)]
      calc detectorCutoff (2 * ℓ / (v * cmin) - 1) * (ℓ / c) ^ m ≤ 1 * (ℓ / c) ^ m :=
            mul_le_mul_of_nonneg_right hcut1 (by positivity)
        _ ≤ ((Real.exp c / (n * c)) * x) ^ m := by
            rw [one_mul]
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_iff₀ hc]
            calc ℓ ≤ Real.exp c * x / n := hle
              _ = Real.exp c / (n * c) * x * c := by field_simp
        _ = (Real.exp c / (n * c)) ^ m * x ^ m := by rw [mul_pow]

/-- The finite monomial expansion of the polynomial profile `W^P` (all parameters). -/
theorem polynomialProfile_eq_sum (ρ D κ c cmin v n : ℝ) (j : ℕ) :
    polynomialProfile ρ D κ c cmin v n j =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)) *
          ((monomialProfile κ c cmin v (j + 2 * a) n : ℝ) : ℂ) := by
  unfold polynomialProfile monomialProfile
  by_cases h : 0 < κ ∧ 0 < c ∧ 0 < cmin ∧ 0 < v ∧ 0 < n
  · simp only [ite_eq_left h]
    obtain ⟨hκ, hc, hcmin, hv, hn⟩ := h
    simp_rw [detectorPolynomial_eq_sum, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_complex_ofReal, ← integral_const_mul]
      congr 1
      funext x
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · intro a _
      have hI : Integrable (fun x : ℝ =>
          (((detectorCutoff (2 * Real.log (Real.exp c * x / n) / (v * cmin) - 1) *
            (Real.log (Real.exp c * x / n) / c) ^ (j + 2 * a) : ℝ)) : ℂ))
          ((gammaMeasure κ).restrict (Ioi 0)) :=
        (integrable_monomial_term hκ hc hcmin hv hn (j + 2 * a)).ofReal
      refine (hI.const_mul
        (detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (c : ℂ) - (j : ℂ)))).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
  · simp only [ite_eq_right h, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]

/-- The detector coefficients `y ↦ b_a(j, d_f(D, j, y))` are smooth on `y > 0`. -/
theorem contDiffOn_detectorMonomialCoeff_conductor (f : HolomorphicNewform) {D : ℝ}
    (hD : 0 < D) (ρ : ℝ)
    (j a : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : ℝ => detectorMonomialCoeff ρ j a ((conductorDisplacement f D j y : ℝ) : ℂ))
      (Ioi 0) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply (detectorMonomialCoeff_contDiff ρ j a).contDiffAt.comp y
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp y
  change ContDiffAt ℝ _ (fun y => modelShift D j * logConductor f D y - (j : ℝ)) y
  exact (contDiffAt_const.mul (contDiffAt_logConductor f hD hy)).sub contDiffAt_const

/-- The envelope `U_{a,b}` bounds the coefficient derivatives on `I^ext`. -/
theorem norm_iteratedDeriv_detectorMonomialCoeff_le_envelope (f : HolomorphicNewform) {D ae af : ℝ}
    (hD : 0 < D)
    (hae : 0 < ae) (ρ : ℝ) (j a k : ℕ) {t : ℝ} (ht : t ∈ Icc ae af) :
    ‖iteratedDeriv k
        (fun y : ℝ => detectorMonomialCoeff ρ j a ((conductorDisplacement f D j y : ℝ) : ℂ)) t‖ ≤
      coefficientEnvelope f ρ D ae af j a k := by
  have hsub : Icc ae af ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le hae hy.1
  have hcont : ContinuousOn (iteratedDeriv k
      (fun y : ℝ => detectorMonomialCoeff ρ j a ((conductorDisplacement f D j y : ℝ) : ℂ)))
      (Ioi 0) :=
    ((contDiffOn_detectorMonomialCoeff_conductor f hD ρ j a).continuousOn_iteratedDerivWithin
      (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn).congr
      (fun y hy => (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm)
  have hbdd := isCompact_Icc.bddAbove_image ((hcont.mono hsub).norm)
  exact le_csSup hbdd (mem_image_of_mem _ ht)

theorem coefficientEnvelope_nonneg (f : HolomorphicNewform) (ρ D ae af : ℝ) (j a k : ℕ) :
    0 ≤ coefficientEnvelope f ρ D ae af j a k := by
  unfold coefficientEnvelope
  apply Real.sSup_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact norm_nonneg _

/-- Joint smoothness of a lift of a monomial-type profile. -/
theorem contDiff_transferLift_monomial (f : HolomorphicNewform) {D ae a₀ a₁ af Y : ℝ}
    (hD : 0 < D) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₁f : a₁ < af)
    (hc : ∀ y ∈ Icc ae af, 0 < logConductor f D y) (g : ℝ → ℝ → ℂ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => transferLift ae a₀ a₁ af Y (fun y n => g (logConductor f D y) n) p.1
          p.2) := by
  apply transferLift_contDiff_of hea₀ ha₁f
  rintro ⟨y, n⟩ ⟨hy, hn⟩
  have hn' : (0 : ℝ) < n := hn
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hgat : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) (logConductor f D y, n) :=
    hg.contDiffAt (hopen.mem_nhds ⟨hc y hy, hn'⟩)
  have hin : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (logConductor f D q.1, q.2)) (y, n) :=
    ((contDiffAt_logConductor f hD (lt_of_lt_of_le hae hy.1)).comp (y, n)
      contDiffAt_fst).prodMk contDiffAt_snd
  exact hgat.comp (y, n) hin

private theorem monomialProfile_contDiffOn_complex {κ cmin v : ℝ} (hκ : 0 < κ)
    (hcmin : 0 < cmin) (hv : 0 < v) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ((monomialProfile κ p.1 cmin v m p.2 : ℝ) : ℂ))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (monomialProfile_contDiffOn hκ hcmin hv m)

private theorem transferLift_eq_zero_of_not_mem_Ioo {ae a₀ a₁ af Y : ℝ} (W : ℝ → ℝ → ℂ) {s : ℝ}
    (hs : s ∉ Ioo ae af) (y : ℝ) : transferLift ae a₀ a₁ af Y W s y = 0 := by
  unfold transferLift
  rw [ite_eq_right]
  rintro ⟨h1, h2, _⟩
  exact hs ⟨h1, h2⟩

/-- The full polynomial transfer profile is the coefficient-weighted sum of the monomial ones. -/
private theorem polynomialTransfer_eq_sum (f : HolomorphicNewform) (ρ D ae a₀ a₁ af v : ℝ)
    (j : ℕ) (s y : ℝ) :
    polynomialTransferProfile f ρ D ae a₀ a₁ af v j s y =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a ((conductorDisplacement f D j s : ℝ) : ℂ) *
          monomialTransferProfile f D ae a₀ a₁ af v (j + 2 * a) s y := by
  unfold polynomialTransferProfile monomialTransferProfile transferLift
  split_ifs with h
  · simp only []
    rw [polynomialProfile_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold conductorDisplacement
    push_cast
    ring
  · simp

/-- The band polynomial transfer profile is the coefficient-weighted sum of the monomial ones. -/
private theorem polynomialBandTransfer_eq_sum (f : HolomorphicNewform)
    (ρ D ae a₀ a₁ af u w : ℝ) (j : ℕ) (s y : ℝ) :
    polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j s y =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a ((conductorDisplacement f D j s : ℝ) : ℂ) *
          monomialBandTransferProfile f D ae a₀ a₁ af u w (j + 2 * a) s y := by
  unfold polynomialBandTransferProfile monomialBandTransferProfile transferLift
  split_ifs with h
  · simp only []
    rw [polynomialProfile_eq_sum, polynomialProfile_eq_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold conductorDisplacement
    push_cast
    ring
  · simp

/-- An expansion `H = ∑_a b_a K_a` into lifted profiles with uniformly bounded
derivatives bounds every derivative of `H`, hence `𝓜(H)`. -/
private theorem seminorm_le_of_expansion (f : HolomorphicNewform) {ρ D ae af : ℝ} (hD : 0 < D)
    (hae : 0 < ae) (j : ℕ) (H : ℝ → ℝ → ℂ) (K : ℕ → ℝ → ℝ → ℂ)
    (hexp : ∀ s y, H s y = ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a ((conductorDisplacement f D j s : ℝ) : ℂ) * K a s y)
    (hK : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => K a p.1 p.2))
    (hKv : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ∀ s, s ∉ Ioo ae af → ∀ y, K a s y = 0)
    (Mbar S E : ℝ) (hMbar : 0 ≤ Mbar) (hSE : 0 ≤ S * E)
    (hM : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1), ∀ k ≤ 32, ∀ m ≤ 12, ∀ t x : ℝ,
      ‖iteratedDeriv k (fun s => (logarithmicDerivative^[m] (K a s)) x) t‖ ≤ Mbar)
    (hS : ∀ i ≤ 32, ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      coefficientEnvelope f ρ D ae af j a i ≤ S * E) :
    BddAbove (transferSeminormValues H) ∧ transferSeminorm H ≤ 2 ^ 32 * (S * E) * Mbar := by
  set I := Finset.range (degreeCutoff ρ j + 1) with hI
  have hsub : Icc ae af ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le hae hy.1
  have hpt : ∀ h ≤ 32, ∀ m ≤ 12, ∀ t x : ℝ,
      ‖iteratedDeriv h (fun s => (logarithmicDerivative^[m] (H s)) x) t‖ ≤
        2 ^ 32 * (S * E) * Mbar := by
    intro h hh m hm t x
    have hb := norm_iteratedDeriv_expansion_le I isOpen_Ioi hsub H K
      (fun a s => detectorMonomialCoeff ρ j a ((conductorDisplacement f D j s : ℝ) : ℂ)) hexp hK hKv
      (fun a _ => contDiffOn_detectorMonomialCoeff_conductor f hD ρ j a) h m x
      (fun a k => coefficientEnvelope f ρ D ae af j a k)
      (fun a _ k => coefficientEnvelope_nonneg f ρ D ae af j a k)
      (fun a _ k _ t ht => norm_iteratedDeriv_detectorMonomialCoeff_le_envelope f hD hae ρ j a k ht)
      (fun _ => Mbar) (fun _ _ => hMbar) (fun a ha k hk t => hM a ha k (hk.trans hh) m hm t x) t
    refine hb.trans ?_
    calc ∑ a ∈ I, ∑ i ∈ Finset.range (h + 1),
          (h.choose i : ℝ) * coefficientEnvelope f ρ D ae af j a i * Mbar
        = ∑ i ∈ Finset.range (h + 1), ((h.choose i : ℝ) * Mbar) *
            ∑ a ∈ I, coefficientEnvelope f ρ D ae af j a i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ ∑ i ∈ Finset.range (h + 1), ((h.choose i : ℝ) * Mbar) * (S * E) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ 32 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_left (hS i hi') (by positivity)
      _ = (2 : ℝ) ^ h * (S * E) * Mbar := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hc : (∑ i ∈ Finset.range (h + 1), (h.choose i : ℝ)) = 2 ^ h := by
            exact_mod_cast Nat.sum_range_choose h
          rw [hc]
          ring
      _ ≤ 2 ^ 32 * (S * E) * Mbar := by
          gcongr
          · norm_num
  have hbdd : BddAbove (transferSeminormValues H) := by
    refine ⟨2 ^ 32 * (S * E) * Mbar, ?_⟩
    rintro _ ⟨h, hh, m, hm, t, x, rfl⟩
    exact hpt h hh m hm t x
  refine ⟨hbdd, ?_⟩
  change sSup (transferSeminormValues H) ≤ 2 ^ 32 * (S * E) * Mbar
  have hne : (transferSeminormValues H).Nonempty :=
    Set.nonempty_of_mem (x := ‖iteratedDeriv 0 (fun s => (logarithmicDerivative^[0] (H s)) 0) 0‖)
      ⟨0, by norm_num, 0, by norm_num, 0, 0, rfl⟩
  apply csSup_le hne
  rintro _ ⟨h, hh, m, hm, t, x, rfl⟩
  exact hpt h hh m hm t x

/-- For `D > 2π / a_e`, the conductor logarithm is positive on `[a_e, a_f]`. -/
theorem logConductor_pos_of_mem (f : HolomorphicNewform) {D ae af : ℝ} (hae : 0 < ae)
    (hD : 2 * Real.pi / ae + 1 ≤ D) : ∀ y ∈ Icc ae af, 0 < logConductor f D y := by
  intro y hy
  have hq : (1 : ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
  have hsq : 1 ≤ Real.sqrt (level f : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hq
  have hpi := Real.pi_pos
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hy0 : ae ≤ y := hy.1
  unfold logConductor conductorScale
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 2 * Real.pi < D * ae := by
    have := (div_lt_iff₀ hae).mp (show 2 * Real.pi / ae < D by linarith)
    linarith
  calc 1 * (2 * Real.pi) < D * ae := by linarith
    _ ≤ D * y := by gcongr
    _ ≤ Real.sqrt (level f : ℝ) * D * y := by
        have hy0' : 0 < y := lt_of_lt_of_le hae hy.1
        have : 0 ≤ D * y := by positivity
        nlinarith

theorem le_add_two_mul_and_le_of_mem_range_degreeCutoff (f : HolomorphicNewform) {D ρ : ℝ} {j : ℕ}
    (hD : 1 < D)
    (hj : initialDerivativeOrder f ≤ j) (hjL : (j : ℝ) ≤ logScale D / 32) (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction) (a : ℕ) (ha : a ∈ Finset.range (degreeCutoff ρ j + 1)) :
    268 ≤ j + 2 * a ∧ ((j + 2 * a : ℕ) : ℝ) ≤ logScale D / 16 ∧
      1 + ((j + 2 * a : ℕ) : ℝ) ≤ 3 * (1 + (j : ℝ)) := by
  have hdeg := cast_add_two_mul_degreeCutoff_le hD hjL hρ hρϱ
  have ha' : a ≤ degreeCutoff ρ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hle : ((j + 2 * a : ℕ) : ℝ) ≤ ((j + 2 * degreeCutoff ρ j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j + 2 * a ≤ j + 2 * degreeCutoff ρ j)
  have hϱ : orderFraction ≤ 1 / 2 := by
    unfold orderFraction
    norm_num
  have hj0 : (0 : ℝ) ≤ j := by positivity
  refine ⟨?_, by linarith [hdeg.1, hdeg.2], ?_⟩
  · have : 268 ≤ initialDerivativeOrder f := by
      unfold initialDerivativeOrder
      omega
    omega
  · nlinarith [hdeg.1]

/-- Full polynomial seminorm.

Fix `f`, `0 < a_e < a₀ < a₁ < a_f` and `0 < ρ ≤ ϱ`. Then there are `D₀` and `C > 0` such that for
`D ≥ D₀` and `J₀(f) ≤ j ≤ L/32` the seminorm `𝓜(𝖧^P_{b,j})` of the full polynomial transfer profile
(`b = 1/16`) is finite and at most `C (1 + j)^44 e^{a_ρ j}`. -/
theorem transferSeminorm_polynomialTransferProfile_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (ρ : ℝ) (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 →
        BddAbove (transferSeminormValues (polynomialTransferProfile f ρ D ae a₀ a₁ af bandTop j)) ∧
        transferSeminorm (polynomialTransferProfile f ρ D ae a₀ a₁ af bandTop j) ≤
          C * (1 + (j : ℝ)) ^ 44 * Real.exp (coefficientCost ρ * j) := by
  obtain ⟨Dm, Cm, hCm0, hmono⟩ := monomialTransfer_seminorm_le f hae hea₀ ha₁f
  obtain ⟨De, hcoef⟩ := sum_coefficientEnvelope_le f hae (by linarith : ae ≤ af)
  have hcb := fun b : ℕ => hcoef b hρ hρϱ
  choose Cb hCb0 hCb using hcb
  set S : ℝ := ∑ b ∈ Finset.range 33, Cb b with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => (hCb0 b).le
  have hpi := Real.pi_pos
  refine ⟨max (max Dm De) (2 * Real.pi / ae + 2), (Cm + 1) * 3 ^ 44 * 2 ^ 32 * S, ?_, ?_⟩
  · have : 0 < S := lt_of_lt_of_le (hCb0 0)
      (Finset.single_le_sum (f := Cb) (fun b _ => (hCb0 b).le) (by simp))
    positivity
  intro D hD j hj hjL
  have hDm : Dm ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDe : De ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDp : 2 * Real.pi / ae + 2 ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < 2 * Real.pi / ae := by positivity
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hc := logConductor_pos_of_mem f (af := af) hae (by linarith : 2 * Real.pi / ae + 1 ≤ D)
  have hcmin : 0 < lowerLogScale f D a₀ := hc a₀ ⟨hea₀.le, by linarith⟩
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  have hv : (0 : ℝ) < bandTop := by unfold bandTop; norm_num
  set E := Real.exp (coefficientCost ρ * j) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set Mbar : ℝ := Cm * 3 ^ 44 * (1 + (j : ℝ)) ^ 44 with hMbar
  have hres := seminorm_le_of_expansion f (ρ := ρ) hD0 hae j
    (polynomialTransferProfile f ρ D ae a₀ a₁ af bandTop j)
    (fun a => monomialTransferProfile f D ae a₀ a₁ af bandTop (j + 2 * a))
    (fun s y => polynomialTransfer_eq_sum f ρ D ae a₀ a₁ af bandTop j s y)
    (fun a _ => by
      unfold monomialTransferProfile
      exact contDiff_transferLift_monomial f hD0 hae hea₀ ha₁f hc
        (fun c n => ((monomialProfile (halfWeight f) c (lowerLogScale f D a₀) bandTop (j + 2 * a) n
          : ℝ) : ℂ))
        (monomialProfile_contDiffOn_complex hκ hcmin hv (j + 2 * a)))
    (fun a _ s hs y => by
      unfold monomialTransferProfile
      exact transferLift_eq_zero_of_not_mem_Ioo _ hs y)
    Mbar S E (by positivity) (by positivity)
    (fun a ha k hk m hm t x => by
      obtain ⟨h268, hL, h3⟩ :=
          le_add_two_mul_and_le_of_mem_range_degreeCutoff f hD1 hj hjL hρ hρϱ a ha
      have hb := (hmono D hDm (j + 2 * a) h268 hL).1 k hk m hm t x
      refine hb.trans ?_
      rw [hMbar, mul_assoc, ← mul_pow]
      gcongr)
    (fun i hi => by
      refine (hCb i D hDe j hj hjL).trans ?_
      gcongr
      exact Finset.single_le_sum (f := Cb) (fun b _ => (hCb0 b).le)
        (Finset.mem_range.mpr (by omega)))
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hX : 0 ≤ 3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E := by positivity
  calc 2 ^ 32 * (S * E) * Mbar = Cm * (3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E) := by
        rw [hMbar]; ring
    _ ≤ (Cm + 1) * (3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = (Cm + 1) * 3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E := by ring

/-! ### The sharp envelope of the full polynomial profile -/

/-- Polynomial band seminorm.

Fix `f`, `0 < a_e < a₀ < a₁ < a_f`, `0 < ρ ≤ ϱ`. There are `D₀` and `C > 0` such that for `D ≥ D₀`,
`J₀(f) ≤ j ≤ L/32`, `u/2 ≤ w < u ≤ b` (`b = 1/16`) and `w c_- ≥ 1`
(`c_- = c_f(D, a₀)`), the seminorm of the band transfer profile `𝖧^P_{u,w,j}` is finite and at
most `C (1 + j)^44 e^{a_ρ j} u^j`. -/
theorem transferSeminorm_polynomialBandTransferProfile_le (f : HolomorphicNewform)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (ρ : ℝ) (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ u w : ℝ, u / 2 ≤ w → w < u → u ≤ bandTop →
        1 ≤ w * lowerLogScale f D a₀ →
          BddAbove (transferSeminormValues
              (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j)) ∧
          transferSeminorm (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j) ≤
            C * (1 + (j : ℝ)) ^ 44 * Real.exp (coefficientCost ρ * j) * u ^ j := by
  obtain ⟨Dm, Cm, hCm0, hmono⟩ := monomialBandTransfer_seminorm_le f hae hea₀ ha₀₁ ha₁f
  obtain ⟨De, hcoef⟩ := sum_coefficientEnvelope_le f hae (by linarith : ae ≤ af)
  have hcb := fun b : ℕ => hcoef b hρ hρϱ
  choose Cb hCb0 hCb using hcb
  set S : ℝ := ∑ b ∈ Finset.range 33, Cb b with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => (hCb0 b).le
  have hpi := Real.pi_pos
  refine ⟨max (max Dm De) (2 * Real.pi / ae + 2), (Cm + 1) * 3 ^ 44 * 2 ^ 32 * S, ?_, ?_⟩
  · have : 0 < S := lt_of_lt_of_le (hCb0 0)
      (Finset.single_le_sum (f := Cb) (fun b _ => (hCb0 b).le) (by simp))
    positivity
  intro D hD j hj hjL u w huw hwu hub hwc
  have hDm : Dm ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDe : De ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDp : 2 * Real.pi / ae + 2 ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < 2 * Real.pi / ae := by positivity
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hc := logConductor_pos_of_mem f (af := af) hae (by linarith : 2 * Real.pi / ae + 1 ≤ D)
  have hcmin : 0 < lowerLogScale f D a₀ := hc a₀ ⟨hea₀.le, by linarith⟩
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  have hw : 0 < w := by
    by_contra hw
    push Not at hw
    have : w * lowerLogScale f D a₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw hcmin.le
    linarith
  have hu : 0 < u := lt_trans hw hwu
  have hu1 : u ≤ 1 := le_trans hub (by unfold bandTop; norm_num)
  set E := Real.exp (coefficientCost ρ * j) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set Mbar : ℝ := Cm * 3 ^ 44 * (1 + (j : ℝ)) ^ 44 * u ^ j with hMbar
  have hres := seminorm_le_of_expansion f (ρ := ρ) hD0 hae j
    (polynomialBandTransferProfile f ρ D ae a₀ a₁ af u w j)
    (fun a => monomialBandTransferProfile f D ae a₀ a₁ af u w (j + 2 * a))
    (fun s y => polynomialBandTransfer_eq_sum f ρ D ae a₀ a₁ af u w j s y)
    (fun a _ => by
      unfold monomialBandTransferProfile
      exact contDiff_transferLift_monomial f hD0 hae hea₀ ha₁f hc
        (fun c n => ((monomialProfile (halfWeight f) c (lowerLogScale f D a₀) w (j + 2 * a) n
          : ℝ) : ℂ) - ((monomialProfile (halfWeight f) c (lowerLogScale f D a₀) u (j + 2 * a) n
          : ℝ) : ℂ))
        ((monomialProfile_contDiffOn_complex hκ hcmin hw (j + 2 * a)).sub
          (monomialProfile_contDiffOn_complex hκ hcmin hu (j + 2 * a))))
    (fun a _ s hs y => by
      unfold monomialBandTransferProfile
      exact transferLift_eq_zero_of_not_mem_Ioo _ hs y)
    Mbar S E (by positivity) (by positivity)
    (fun a ha k hk m hm t x => by
      obtain ⟨h268, hL, h3⟩ :=
          le_add_two_mul_and_le_of_mem_range_degreeCutoff f hD1 hj hjL hρ hρϱ a ha
      have hb := (hmono D hDm (j + 2 * a) h268 hL u w huw hwu hub hwc).1 k hk m hm t x
      refine hb.trans ?_
      have hpow : u ^ (j + 2 * a) ≤ u ^ j := pow_le_pow_of_le_one hu.le hu1 (by omega)
      have h44 : (1 + ((j + 2 * a : ℕ) : ℝ)) ^ 44 ≤ 3 ^ 44 * (1 + (j : ℝ)) ^ 44 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h3 44
      calc Cm * (1 + ((j + 2 * a : ℕ) : ℝ)) ^ 44 * u ^ (j + 2 * a)
          ≤ Cm * (3 ^ 44 * (1 + (j : ℝ)) ^ 44) * u ^ j := by gcongr
        _ = Mbar := by rw [hMbar]; ring)
    (fun i hi => by
      refine (hCb i D hDe j hj hjL).trans ?_
      gcongr
      exact Finset.single_le_sum (f := Cb) (fun b _ => (hCb0 b).le)
        (Finset.mem_range.mpr (by omega)))
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hX : 0 ≤ 3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E * u ^ j := by positivity
  calc 2 ^ 32 * (S * E) * Mbar = Cm * (3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E * u ^ j) := by
        rw [hMbar]; ring
    _ ≤ (Cm + 1) * (3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E * u ^ j) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = (Cm + 1) * 3 ^ 44 * 2 ^ 32 * S * (1 + (j : ℝ)) ^ 44 * E * u ^ j := by ring

end AnalyticRankExpDecay

end
