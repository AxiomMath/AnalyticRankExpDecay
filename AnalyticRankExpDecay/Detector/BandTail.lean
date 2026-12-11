module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The band tail of the monomial profile

Let `γ_κ(x) = x^{κ-1} e^{-x} / Γ(κ)` be the gamma density. The monomial profile of the detector is a
`γ_κ`-average of the cutoff `ρ(2u/(v c_-) - 1) (u/c)^m`; this file bounds the difference of two
such profiles over the band `[w, u]` of the averaging variable by a Gaussian tail
`(C + 3) u^m D^{C + 3} e^{-L²/4}`, where `L = log D`. The proof compares the cutoffs pointwise,
integrates against `γ_κ`, and sums the resulting exponential series.

Also collected here: the gamma-measure integral `∫ g dγ_κ = ∫_{x > 0} g γ_κ`, the half moment
`∫ x^{1/2} dγ_κ`, and the elementary bounds `x^κ e^{-x} x^j ≪ e^{-x/2}` and the integrability of
`e^{-c|x|}`, used by the positive-half Mellin identity and the profile derivatives.

The fixed data are those of the detector (`Detector/Defs`): `f` a newform, `s₀ ∈ {±1}`, `r₀`
coprime to `Q_f` with `s₀ r₀ ≡ 1 (mod 4)`, `0 < a_e < a₀ < a₁ < a_f`, `L = log D`, `b = 1/16`.

## Main results

* `setIntegral_gammaMeasure`: integrals against the gamma measure as integrals of the density.
* `rpow_mul_exp_neg_mul_pow_le`: `x^κ e^{-x} x^j ≤ M e^{-x/2}` for `x ≥ 0`.
* `integrable_exp_neg_mul_abs`: `x ↦ e^{-c|x|}` is integrable for `c > 0`.
* `norm_band_tsum_sub_sum_le`: the band difference of two monomial profiles.
* `band_tail_le_gaussian`: the resulting Gaussian tail `(C + 3) u^m D^{C+3} e^{-L²/4}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9, Lemma 9.1 (truncation and
  derivative estimates).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

/-- The gamma density `x^{κ-1} e^{-x} / Γ(κ)`. -/
noncomputable def gammaDensity (κ x : ℝ) : ℝ := x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ

private lemma gammaDensity_nonneg {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) : 0 ≤ gammaDensity κ x :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
    (Real.Gamma_pos_of_pos hκ).le

lemma setIntegral_gammaMeasure {κ : ℝ} (hκ : 0 < κ) (g : ℝ → ℝ) :
    ∫ x in Ioi (0:ℝ), g x ∂gammaMeasure κ = ∫ x in Ioi (0:ℝ), gammaDensity κ x * g x := by
  rw [← integral_indicator measurableSet_Ioi, gammaMeasure_integral hκ]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp [gammaDensity, Set.indicator_of_mem hx]

/-- `∫₀^∞ e^{x/2} dμ_κ`, as a Lebesgue integral. -/
noncomputable def gammaHalfMoment (κ : ℝ) : ℝ :=
  ∫ x in Ioi (0:ℝ), gammaDensity κ x * Real.exp (x / 2)

private lemma gammaHalfMoment_integrableOn {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun x => gammaDensity κ x * Real.exp (x / 2)) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := κ - 1) (b := 1 / 2)
    (by linarith) one_pos (by norm_num)).const_mul (Real.Gamma κ)⁻¹
  refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
  have e : Real.exp (-(1 / 2) * x ^ (1:ℝ)) = Real.exp (-x) * Real.exp (x / 2) := by
    rw [Real.rpow_one, ← Real.exp_add]; ring_nf
  rw [e]; unfold gammaDensity; ring

lemma gammaHalfMoment_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ gammaHalfMoment κ :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hx =>
    mul_nonneg (gammaDensity_nonneg hκ hx) (Real.exp_pos _).le)

private lemma mem_band_of_detectorCutoff_sub_ne_zero {cmin w u t : ℝ}
    (hcmin : 0 < cmin) (hw : 0 < w) (hwu : w ≤ u)
    (hne : detectorCutoff (2 * t / (w * cmin) - 1) - detectorCutoff (2 * t / (u * cmin) - 1) ≠ 0) :
    w*cmin/2 ≤ t ∧ t ≤ u*cmin := by
  have hu := hw.trans_le hwu
  have hwm := mul_pos hw hcmin
  have hum := mul_pos hu hcmin
  constructor
  · by_contra hh
    have ht : t < w*cmin/2 := lt_of_not_ge hh
    have hwz : 2*t/(w*cmin)-1 ≤ 0 := by
      have := (div_le_one hwm).mpr (show 2*t ≤ w*cmin by linarith)
      linarith
    have huz : 2*t/(u*cmin)-1 ≤ 0 := by
      have := (div_le_one hum).mpr (show 2*t ≤ u*cmin by nlinarith)
      linarith
    exact hne (by rw [detectorCutoff_eq_zero hwz, detectorCutoff_eq_zero huz, sub_self])
  · by_contra hh
    have ht : u*cmin < t := lt_of_not_ge hh
    have huo : 1 ≤ 2*t/(u*cmin)-1 := by
      have := (le_div_iff₀ hum).mpr (show 2*(u*cmin) ≤ 2*t by linarith)
      linarith
    have hwo : 1 ≤ 2*t/(w*cmin)-1 := by
      have := (le_div_iff₀ hwm).mpr (show 2*(w*cmin) ≤ 2*t by nlinarith)
      linarith
    exact hne (by rw [detectorCutoff_eq_one huo, detectorCutoff_eq_one hwo, sub_self])

private lemma norm_profileCutoff_mul_pow_le {c cmin v n x : ℝ} (hc : 0 < c)
    (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n) (hx : 0 < x) (m : ℕ) :
    ‖detectorCutoff (2*Real.log (Real.exp c*x/n)/(v*cmin)-1) *
      (Real.log (Real.exp c*x/n)/c)^m‖ ≤ (Real.exp c/(n*c))^m*x^m := by
  by_cases hs : 2*Real.log (Real.exp c*x/n)/(v*cmin)-1 ≤ 0
  · rw [detectorCutoff_eq_zero hs, zero_mul, norm_zero]
    positivity
  have hp : 0 < Real.log (Real.exp c*x/n) := by
    have hvc : 0 < v*cmin := mul_pos hv hcmin
    have hh : v*cmin < 2*Real.log (Real.exp c*x/n) := by
      simpa only [one_mul] using
        (lt_div_iff₀ hvc).mp (by linarith : 1 < 2*Real.log (Real.exp c*x/n)/(v*cmin))
    linarith
  have hr : 0 ≤ Real.log (Real.exp c*x/n)/c := (div_pos hp hc).le
  have hcut := detectorCutoff_mem_Icc (2*Real.log (Real.exp c*x/n)/(v*cmin)-1)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcut.1 (pow_nonneg hr m))]
  calc
    _ ≤ (Real.log (Real.exp c*x/n)/c)^m := mul_le_of_le_one_left (pow_nonneg hr m) hcut.2
    _ ≤ ((Real.exp c*x/n)/c)^m := by
      gcongr
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp

private lemma profileCutoff_mul_pow_integrableOn {κ c cmin v n : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hcmin : 0 < cmin) (hv : 0 < v) (hn : 0 < n) (m : ℕ) :
    IntegrableOn (fun x => gammaDensity κ x *
        (detectorCutoff (2*Real.log (Real.exp c*x/n)/(v*cmin)-1) *
      (Real.log (Real.exp c*x/n)/c)^m)) (Ioi 0) := by
  have hi := (Real.GammaIntegral_convergent (show 0 < κ + m by positivity)).const_mul
    ((Real.exp c/(n*c))^m / Real.Gamma κ)
  refine hi.mono' ?_ ?_
  · have hρ : Measurable detectorCutoff := detectorCutoff_contDiff.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold gammaDensity
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [norm_mul, Real.norm_of_nonneg (gammaDensity_nonneg hκ hx')]
    calc gammaDensity κ x * ‖_‖ ≤ gammaDensity κ x * ((Real.exp c/(n*c))^m*x^m) :=
          mul_le_mul_of_nonneg_left (norm_profileCutoff_mul_pow_le hc hcmin hv hn hx' m)
            (gammaDensity_nonneg hκ hx')
      _ = _ := by
          rw [show κ + (m:ℝ) - 1 = (κ - 1) + (m:ℝ) by ring, Real.rpow_add hx', Real.rpow_natCast]
          unfold gammaDensity
          ring

private lemma abs_monomialProfile_sub_le {κ c cmin w u n : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hcmin : 0 < cmin) (hw : 0 < w) (hwu : w ≤ u) (hn : 0 < n) (m : ℕ) :
    |monomialProfile κ c cmin w m n - monomialProfile κ c cmin u m n| ≤
      (u * cmin / c) ^ m * gammaHalfMoment κ *
        Real.exp (-(n * Real.exp (w * cmin / 2 - c)) / 2) := by
  have hu := hw.trans_le hwu
  set R := n * Real.exp (w * cmin / 2 - c) with hR
  set A := (u * cmin / c) ^ m with hA
  have hA0 : 0 ≤ A := by positivity
  unfold monomialProfile
  rw [ite_eq_left ⟨hκ, hc, hcmin, hw, hn⟩, ite_eq_left ⟨hκ, hc, hcmin, hu, hn⟩,
    setIntegral_gammaMeasure hκ, setIntegral_gammaMeasure hκ,
    ← integral_sub (profileCutoff_mul_pow_integrableOn hκ hc hcmin hw hn m)
      (profileCutoff_mul_pow_integrableOn hκ hc hcmin hu hn m)]
  have hb : ∀ x ∈ Ioi (0:ℝ),
      ‖gammaDensity κ x * (detectorCutoff (2*Real.log (Real.exp c*x/n)/(w*cmin)-1) *
          (Real.log (Real.exp c*x/n)/c)^m) -
        gammaDensity κ x * (detectorCutoff (2*Real.log (Real.exp c*x/n)/(u*cmin)-1) *
          (Real.log (Real.exp c*x/n)/c)^m)‖ ≤
        A * Real.exp (-R/2) * (gammaDensity κ x * Real.exp (x / 2)) := by
    intro x hx
    have hx' : 0 < x := hx
    have hg := gammaDensity_nonneg hκ hx'
    rw [← mul_sub, ← sub_mul]
    set t := Real.log (Real.exp c*x/n)
    by_cases hz : detectorCutoff (2*t/(w*cmin)-1) - detectorCutoff (2*t/(u*cmin)-1) = 0
    · rw [hz, zero_mul, mul_zero, norm_zero]; positivity
    have ht := mem_band_of_detectorCutoff_sub_ne_zero hcmin hw hwu hz
    have htpos : 0 ≤ t := by nlinarith [mul_pos hw hcmin]
    have hRx : R ≤ x := by
      have h1 := ht.1
      simp only [t] at h1
      rw [Real.log_div (mul_pos (Real.exp_pos c) hx').ne' hn.ne',
        Real.log_mul (Real.exp_pos c).ne' hx'.ne', Real.log_exp] at h1
      have hh := Real.exp_le_exp.mpr (show Real.log n + (w*cmin/2 - c) ≤ Real.log x by linarith)
      simpa only [hR, Real.exp_add, Real.exp_log hn, Real.exp_log hx'] using hh
    have hcut : ‖detectorCutoff (2*t/(w*cmin)-1) - detectorCutoff (2*t/(u*cmin)-1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have h₁ := detectorCutoff_mem_Icc (2*t/(w*cmin)-1)
      have h₂ := detectorCutoff_mem_Icc (2*t/(u*cmin)-1)
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have hpow : ‖(t/c)^m‖ ≤ A := by
      rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg htpos hc.le) m), hA]
      gcongr
      exact ht.2
    have hexp : 1 ≤ Real.exp (-R/2) * Real.exp (x / 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hg]
    calc gammaDensity κ x * (‖detectorCutoff (2*t/(w*cmin)-1) - detectorCutoff (2*t/(u*cmin)-1)‖ *
          ‖(t/c)^m‖) ≤ gammaDensity κ x * (1 * A) := by gcongr
      _ = A * 1 * gammaDensity κ x := by ring
      _ ≤ A * (Real.exp (-R/2) * Real.exp (x / 2)) * gammaDensity κ x := by gcongr
      _ = _ := by ring
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ x in Ioi (0:ℝ), A * Real.exp (-R/2) * (gammaDensity κ x * Real.exp (x / 2)) :=
        norm_integral_le_of_norm_le ((gammaHalfMoment_integrableOn hκ).const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono hb)
    _ = A * Real.exp (-R/2) * gammaHalfMoment κ := integral_const_mul _ _
    _ = _ := by rw [hA, hR]; ring_nf

private lemma inv_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) : (1 - Real.exp (-t))⁻¹ ≤ 1 + t⁻¹ := by
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [hp] at hh
  rw [← one_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-t))).mpr
  have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hh' := mul_le_mul_of_nonneg_right hh (inv_pos.mpr ht).le
  nlinarith

private lemma sq_le_mul_exp {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    k ^ 2 ≤ 8 / a ^ 2 * Real.exp (a * k / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * k / 2 by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have ht : 0 ≤ a * k / 2 := by positivity
  nlinarith

private lemma tsum_norm_le_of_exp_tail {E Y M : ℝ} (hE : 0 < E) (hM : 0 ≤ M) (F : ℕ → ℂ)
    (hF : ∀ n : ℕ, ‖F n‖ ≤ M * (if Y < (n:ℝ) + 1 then
      ((n:ℝ) + 1) ^ 2 * Real.exp (-(E * ((n:ℝ) + 1)) / 2) else 0)) :
    Summable (fun n => ‖F n‖) ∧
      ∑' n, ‖F n‖ ≤ M * (128 / E ^ 2 * (1 + 8 / E)) * Real.exp (-(E * Y) / 4) := by
  set a := E / 4 with ha
  have ha0 : 0 < a := by positivity
  set r := Real.exp (-(a / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set K := M * (8 / a ^ 2) * Real.exp (-(a * Y)) * r with hK
  have hK0 : 0 ≤ K := by positivity
  have hg : ∀ n : ℕ, ‖F n‖ ≤ K * r ^ n := by
    intro n
    refine (hF n).trans ?_
    split_ifs with hn
    · set k : ℝ := (n:ℝ) + 1 with hk
      have hk0 : 0 ≤ k := by positivity
      have h1 := sq_le_mul_exp ha0 hk0
      have h2 : r ^ n * r = Real.exp (-(a/2) * k) := by
        rw [hr, ← pow_succ, ← Real.exp_nat_mul, hk]; push_cast; ring_nf
      have hY : Real.exp (-(a * k)) ≤ Real.exp (-(a * Y)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have : k ^ 2 * Real.exp (-(E * k) / 2) ≤
          8 / a ^ 2 * Real.exp (-(a * Y)) * Real.exp (-(a/2) * k) := by
        calc k ^ 2 * Real.exp (-(E * k) / 2)
            ≤ 8 / a ^ 2 * Real.exp (a * k / 2) * Real.exp (-(E * k) / 2) := by gcongr
          _ = 8 / a ^ 2 * (Real.exp (-(a * k)) * Real.exp (-(a/2) * k)) := by
              rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ha]; ring_nf
          _ ≤ 8 / a ^ 2 * (Real.exp (-(a * Y)) * Real.exp (-(a/2) * k)) := by gcongr
          _ = _ := by ring
      calc M * (k ^ 2 * Real.exp (-(E * k) / 2))
          ≤ M * (8 / a ^ 2 * Real.exp (-(a * Y)) * Real.exp (-(a/2) * k)) :=
            mul_le_mul_of_nonneg_left this hM
        _ = K * r ^ n := by rw [hK, mul_assoc _ r, mul_comm r, h2]; ring
    · simp only [mul_zero]; positivity
  have hsum : Summable (fun n : ℕ => K * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have hsF : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hg hsum
  refine ⟨hsF, ?_⟩
  calc ∑' n, ‖F n‖ ≤ ∑' n : ℕ, K * r ^ n := hsF.tsum_le_tsum hg hsum
    _ = K * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ M * (8 / a ^ 2) * Real.exp (-(a * Y)) * (1 + (a / 2)⁻¹) := by
        rw [hK, mul_assoc]
        have hgap := inv_one_sub_exp_neg_le (show 0 < a / 2 by positivity)
        have hr1' : r * (1 - r)⁻¹ ≤ 1 + (a / 2)⁻¹ := by
          have : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
          calc r * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ := by gcongr
            _ ≤ _ := by rw [one_mul]; exact hgap
        gcongr
    _ = _ := by rw [ha]; field_simp; ring

lemma sum_Icc_one_eq_sum_range (g : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, g n = ∑ n ∈ Finset.range K, g (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma norm_band_tsum_sub_sum_le {κ c cmin w u : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hcmin : 0 < cmin)
    (hw : 0 < w) (hwu : w ≤ u) (m N : ℕ) (hN : 0 < N) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ (n : ℝ) ^ 2) :
    ‖(∑' n : ℕ, a (n + 1) *
        (((monomialProfile κ c cmin w m ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
          ((monomialProfile κ c cmin u m ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) -
      ∑ n ∈ Finset.Icc 1 (2 * N), a n *
        (((monomialProfile κ c cmin w m (n : ℝ) : ℝ) : ℂ) -
          ((monomialProfile κ c cmin u m (n : ℝ) : ℝ) : ℂ)) *
        ((numeratorCutoff ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ ≤
      (u * cmin / c) ^ m * gammaHalfMoment κ *
        (128 / Real.exp (w * cmin / 2 - c) ^ 2 * (1 + 8 / Real.exp (w * cmin / 2 - c))) *
        Real.exp (-(Real.exp (w * cmin / 2 - c) * N) / 4) := by
  set E := Real.exp (w * cmin / 2 - c) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set T : ℕ → ℂ := fun n => a n * (((monomialProfile κ c cmin w m (n : ℝ) : ℝ) : ℂ) -
          ((monomialProfile κ c cmin u m (n : ℝ) : ℝ) : ℂ)) with hT
  set ψ : ℕ → ℂ := fun n => ((numeratorCutoff ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) with hψ
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hψ0 : ∀ n : ℕ, 2 * N < n → ψ n = 0 := by
    intro n hn
    simp only [hψ, numeratorCutoff]
    have h2 : (2:ℝ) ≤ (n:ℝ) / N := by
      rw [le_div_iff₀ hNpos]; exact_mod_cast (by omega : 2 * N ≤ n)
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp
  have hψ1 : ∀ n : ℕ, (n:ℝ) ≤ N → ψ n = 1 := by
    intro n hn
    simp only [hψ, numeratorCutoff]
    rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hNpos]; exact hn)]
    simp
  have hψle : ∀ n : ℕ, ‖1 - ψ n‖ ≤ 1 := by
    intro n
    simp only [hψ, numeratorCutoff]
    rw [show (1:ℂ) - ((1 - Real.smoothTransition ((n:ℝ) / N - 1) : ℝ) : ℂ) =
      ((Real.smoothTransition ((n:ℝ) / N - 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hfin : ∑ n ∈ Finset.Icc 1 (2 * N), T n * ψ n = ∑' n : ℕ, T (n + 1) * ψ (n + 1) := by
    rw [tsum_eq_sum (s := Finset.range (2 * N)), sum_Icc_one_eq_sum_range]
    intro n hn
    rw [Finset.mem_range] at hn
    rw [hψ0 (n + 1) (by omega), mul_zero]
  set M := (u * cmin / c) ^ m * gammaHalfMoment κ with hM
  have hM0 : 0 ≤ M := by
    have := gammaHalfMoment_nonneg hκ
    have : 0 ≤ u := (hw.trans_le hwu).le
    positivity
  have hTb : ∀ n : ℕ, ‖T (n + 1)‖ ≤
      M * (((n:ℝ) + 1) ^ 2 * Real.exp (-(E * ((n:ℝ) + 1)) / 2)) := by
    intro n
    simp only [hT]
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := ha (n + 1)
    have h2 := abs_monomialProfile_sub_le hκ hc hcmin hw hwu
      (show (0:ℝ) < ((n + 1 : ℕ) : ℝ) by positivity) m
    push_cast at h1 h2 ⊢
    calc ‖a (n + 1)‖ * |_| ≤ ((n:ℝ) + 1) ^ 2 *
          (M * Real.exp (-(((n:ℝ) + 1) * E) / 2)) := by
          apply mul_le_mul h1 (by rw [hM]; exact h2) (abs_nonneg _) (by positivity)
      _ = _ := by ring_nf
  have hsT := (tsum_norm_le_of_exp_tail (Y := 0) hE0 hM0 (fun n => T (n + 1)) (fun n => by
    rw [ite_eq_left (by positivity)]; exact hTb n)).1
  have hsTψ : Summable (fun n : ℕ => T (n + 1) * ψ (n + 1)) :=
    summable_of_ne_finset_zero (s := Finset.range (2 * N)) (fun n hn => by
      rw [Finset.mem_range] at hn
      rw [hψ0 (n + 1) (by omega), mul_zero])
  have hdiff : (∑' n : ℕ, T (n + 1)) - ∑' n : ℕ, T (n + 1) * ψ (n + 1) =
      ∑' n : ℕ, T (n + 1) * (1 - ψ (n + 1)) := by
    rw [← (Summable.of_norm hsT).tsum_sub hsTψ]
    congr 1; funext n; ring
  have hfinal := tsum_norm_le_of_exp_tail (Y := (N:ℝ)) hE0 hM0
      (fun n => T (n + 1) * (1 - ψ (n + 1)))
    (fun n => by
      split_ifs with hn
      · rw [norm_mul]
        calc ‖T (n + 1)‖ * ‖1 - ψ (n + 1)‖ ≤ ‖T (n + 1)‖ * 1 :=
              mul_le_mul_of_nonneg_left (hψle _) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact hTb n
      · rw [hψ1 (n + 1) (by push_cast; linarith), sub_self, mul_zero, norm_zero, mul_zero])
  change ‖(∑' n : ℕ, T (n + 1)) - ∑ n ∈ Finset.Icc 1 (2 * N), T n * ψ n‖ ≤ _
  rw [hfin, hdiff]
  exact (norm_tsum_le_tsum_norm hfinal.1).trans hfinal.2

lemma band_tail_le_gaussian {u L c cmin β κ₁ D E N K : ℝ} {m : ℕ} (hu : 0 < u)
    (hcge : L / 2 ≤ c) (hLpos : 0 < L) (hcminpos : 0 < cmin) (hdiff : cmin - c ≤ β)
    (hβ0 : 0 ≤ β) (hmL : (m : ℝ) ≤ L / 16) (hE0 : 0 < E) (hEinv : E⁻¹ ≤ κ₁ * D)
    (hEN : L ^ 2 ≤ E * N) (hD1 : 1 ≤ D) (hκ₁pos : 0 < κ₁) (hK0 : 0 ≤ K) :
    (u * cmin / c) ^ m * K * (128 / E ^ 2 * (1 + 8 / E)) * Real.exp (-(E * N) / 4) ≤
      (Real.exp (β / 8) * K * 128 * (κ₁ ^ 2 + 8 * κ₁ ^ 3) + 3) * u ^ m *
        D ^ (Real.exp (β / 8) * K * 128 * (κ₁ ^ 2 + 8 * κ₁ ^ 3) + 3) *
        Real.exp (-(L ^ 2 / 4)) := by
  have hcpos : 0 < c := by linarith
  set C₁ := Real.exp (β / 8) * K * 128 * (κ₁ ^ 2 + 8 * κ₁ ^ 3) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hX1 : (u * cmin / c) ^ m ≤ u ^ m * Real.exp (β / 8) := by
    rw [mul_div_assoc, mul_pow]
    gcongr
    have hratio : cmin / c ≤ 1 + 2 * β / L := by
      rw [div_le_iff₀ hcpos]
      have : β ≤ 2 * β / L * c := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]; nlinarith
      nlinarith
    calc (cmin / c) ^ m ≤ (1 + 2 * β / L) ^ m := by
          gcongr
      _ ≤ (Real.exp (2 * β / L)) ^ m := by
          gcongr
          linarith [Real.add_one_le_exp (2 * β / L)]
      _ = Real.exp (2 * β / L * m) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (β / 8) := by
          apply Real.exp_le_exp.mpr
          rw [div_mul_eq_mul_div, div_le_iff₀ hLpos]
          nlinarith
  have hX3 : 128 / E ^ 2 * (1 + 8 / E) ≤ 128 * (κ₁ * D) ^ 2 * (1 + 8 * (κ₁ * D)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    have h0' : 0 ≤ E⁻¹ := inv_nonneg.mpr hE0.le
    gcongr
  have hX4 : Real.exp (-(E * N) / 4) ≤ Real.exp (-(L ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr; linarith
  have hD3 : (κ₁ * D) ^ 2 * (1 + 8 * (κ₁ * D)) ≤ (κ₁ ^ 2 + 8 * κ₁ ^ 3) * D ^ 3 := by
    have : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
    nlinarith [sq_nonneg κ₁, pow_pos hκ₁pos 3]
  have hDC : D ^ 3 ≤ D ^ (C₁ + 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
  calc (u * cmin / c) ^ m * K * (128 / E ^ 2 * (1 + 8 / E)) * Real.exp (-(E * N) / 4)
      ≤ (u ^ m * Real.exp (β / 8)) * K * (128 * (κ₁ * D) ^ 2 * (1 + 8 * (κ₁ * D))) *
          Real.exp (-(L ^ 2 / 4)) := by gcongr
    _ = u ^ m * (Real.exp (β / 8) * K * 128) * ((κ₁ * D) ^ 2 * (1 + 8 * (κ₁ * D))) *
          Real.exp (-(L ^ 2 / 4)) := by ring
    _ ≤ u ^ m * (Real.exp (β / 8) * K * 128) * ((κ₁ ^ 2 + 8 * κ₁ ^ 3) * D ^ 3) *
          Real.exp (-(L ^ 2 / 4)) := by gcongr
    _ = C₁ * u ^ m * D ^ 3 * Real.exp (-(L ^ 2 / 4)) := by rw [hC₁]; ring
    _ ≤ (C₁ + 3) * u ^ m * D ^ (C₁ + 3) * Real.exp (-(L ^ 2 / 4)) := by
        gcongr
        linarith

/-- `x^κ e^{-x} x^j ≤ M e^{-x/2}` for `x ≥ 0`. -/
lemma rpow_mul_exp_neg_mul_pow_le {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 ≤ y → y ^ κ * Real.exp (-y) * y ^ j ≤ M * Real.exp (-y / 2) := by
  set k := ⌈κ⌉₊
  have hpow : ∀ i : ℕ, ∀ y : ℝ, 0 ≤ y → y ^ i ≤ 2 ^ i * (i.factorial : ℝ) * Real.exp (y / 2) := by
    intro i y hy
    have h := Real.pow_div_factorial_le_exp (y / 2) (by linarith) i
    have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
    nlinarith [h]
  refine ⟨2 ^ j * (j.factorial : ℝ) + 2 ^ (k + j) * ((k + j).factorial : ℝ), by positivity, ?_⟩
  intro y hy
  have hyk : y ^ κ ≤ 1 + y ^ k := by
    rcases le_or_gt y 1 with h1 | h1
    · have : y ^ κ ≤ 1 := Real.rpow_le_one hy h1 hκ.le
      have : 0 ≤ y ^ k := pow_nonneg hy k
      linarith
    · have : y ^ κ ≤ y ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil κ)
      rw [Real.rpow_natCast] at this
      linarith
  have he : Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h1 := hpow j y hy
  have h2 := hpow (k + j) y hy
  have hE := Real.exp_pos (-y / 2)
  calc y ^ κ * Real.exp (-y) * y ^ j ≤ (1 + y ^ k) * Real.exp (-y) * y ^ j := by
        gcongr
    _ = (y ^ j + y ^ (k + j)) * Real.exp (-y / 2) * Real.exp (-y / 2) := by
        rw [he, pow_add]; ring
    _ ≤ ((2 ^ j * (j.factorial : ℝ) + 2 ^ (k + j) * ((k + j).factorial : ℝ)) *
          Real.exp (y / 2)) * Real.exp (-y / 2) * Real.exp (-y / 2) := by
        gcongr
        nlinarith
    _ = _ := by
        rw [mul_assoc _ (Real.exp (y / 2)), mul_comm (Real.exp (y / 2)), hinv]; ring

/-- `e^{-c|x|}` is integrable. -/
lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-(c * |x|))) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + 2 / c ^ 2)).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h2 := Real.pow_div_factorial_le_exp (c * |x|) (by positivity) 2
  have h1 : 1 ≤ Real.exp (c * |x|) := Real.one_le_exp (by positivity)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h2
  have hE := Real.exp_pos (c * |x|)
  have hkey : 1 + x ^ 2 ≤ (1 + 2 / c ^ 2) * Real.exp (c * |x|) := by
    have : x ^ 2 ≤ 2 / c ^ 2 * Real.exp (c * |x|) := by
      rw [hx2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      norm_num at h2
      nlinarith [h2]
    nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hE]
  calc (1:ℝ) ≤ (1 + 2 / c ^ 2) * Real.exp (c * |x|) / (1 + x ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = _ := by ring

end AnalyticRankExpDecay
