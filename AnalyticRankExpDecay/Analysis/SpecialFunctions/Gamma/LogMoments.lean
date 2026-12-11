module

public import AnalyticRankExpDecay.Detector.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Logarithmic moments of the Gamma law

For `κ > 0`, the Gamma law `μ_κ` of `AnalyticRankExpDecay.gammaMeasure` (density `x^{κ-1} e^{-x} / Γ(κ)` on
`x > 0`) restricted to `(0, ∞)` is a finite measure under which every `(1 + |δ log x|)^K` is
integrable: `|log x| ≤ (x^ε + x^{-ε}) / ε` reduces this to the finiteness of the moments
`∫ x^{κ-1±εK} e^{-x} dx` for small `ε`.

## Main results

* `GammaLaw.one_add_abs_log_pow_le`: `(1 + |δ log x|)^K ≤ A (x^{εK} + x^{-εK})`.
* `GammaLaw.integrable_one_add_abs_log_pow`: every logarithmic moment of `μ_κ` is finite.
* `GammaLaw.isFiniteMeasure_restrict`: `μ_κ` restricted to `(0, ∞)` is finite.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace GammaLaw

open MeasureTheory Set

/-- `|log x| ≤ (x^ε + x^{-ε}) / ε` for `x > 0`, `ε > 0`. -/
theorem abs_log_le_rpow_add_rpow_neg {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    |Real.log x| ≤ (x ^ ε + x ^ (-ε)) / ε := by
  have h1 : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (-ε) := Real.rpow_nonneg hx.le _
  rcases le_or_gt 1 x with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    calc Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx.le hε
      _ ≤ _ := by gcongr; linarith
  · rw [abs_of_neg (Real.log_neg hx h), ← Real.log_inv]
    calc Real.log x⁻¹ ≤ x⁻¹ ^ ε / ε := Real.log_le_rpow_div (inv_nonneg.2 hx.le) hε
      _ = x ^ (-ε) / ε := by rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
      _ ≤ _ := by gcongr; linarith

/-- The pointwise bound `(1 + |δ log x|)^K ≤ A (x^{εK} + x^{-εK})`, `A = (1 + 2|δ|/ε)^K`. -/
theorem one_add_abs_log_pow_le {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (δ : ℝ) (K : ℕ) :
    (1 + |-δ * Real.log x|) ^ K ≤
      (1 + 2 * |δ| / ε) ^ K * (x ^ (ε * K) + x ^ (-(ε * K))) := by
  set m := max (x ^ ε) (x ^ (-ε))
  have hm1 : 1 ≤ m := by
    rcases le_or_gt 1 x with h | h
    · exact (Real.one_le_rpow h hε.le).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h.le (by linarith)
  have hlog := abs_log_le_rpow_add_rpow_neg hx hε
  have hsum : x ^ ε + x ^ (-ε) ≤ 2 * m := by
    have := le_max_left (x ^ ε) (x ^ (-ε)); have := le_max_right (x ^ ε) (x ^ (-ε)); linarith
  have hbase : 1 + |-δ * Real.log x| ≤ (1 + 2 * |δ| / ε) * m := by
    rw [abs_mul, abs_neg]
    have : |δ| * |Real.log x| ≤ |δ| * (2 * m / ε) :=
      mul_le_mul_of_nonneg_left (hlog.trans (by gcongr)) (abs_nonneg _)
    have e : (1 + 2 * |δ| / ε) * m = m + |δ| * (2 * m / ε) := by field_simp
    rw [e]; linarith
  have hmK : m ^ K ≤ x ^ (ε * K) + x ^ (-(ε * K)) := by
    have h1 : (x ^ ε) ^ K = x ^ (ε * K) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have h2 : (x ^ (-ε)) ^ K = x ^ (-(ε * K)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_mul]
    have p1 : 0 ≤ x ^ (ε * K) := Real.rpow_nonneg hx.le _
    have p2 : 0 ≤ x ^ (-(ε * K)) := Real.rpow_nonneg hx.le _
    rcases max_cases (x ^ ε) (x ^ (-ε)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [show m = x ^ ε from h, h1]; linarith
    · rw [show m = x ^ (-ε) from h, h2]; linarith
  calc (1 + |-δ * Real.log x|) ^ K ≤ ((1 + 2 * |δ| / ε) * m) ^ K := by
        gcongr
    _ = (1 + 2 * |δ| / ε) ^ K * m ^ K := mul_pow _ _ _
    _ ≤ _ := by gcongr

/-- The gamma density `x^{κ-1} e^{-x} / Γ(κ)` (for `x > 0`). -/
noncomputable def density (κ x : ℝ) : ℝ :=
  if 0 < x then Real.rpow x (κ - 1) * Real.exp (-x) / Real.Gamma κ else 0

theorem density_nonneg {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : 0 ≤ density κ x := by
  unfold density
  split_ifs with h
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg h.le _) (Real.exp_pos _).le)
      (Real.Gamma_pos_of_pos hκ).le
  · exact le_rfl

theorem measurable_density (κ : ℝ) : Measurable (density κ) := by
  unfold density
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  simp only [Real.rpow_eq_pow]
  fun_prop

theorem gammaMeasure_eq (κ : ℝ) :
    gammaMeasure κ = volume.withDensity (fun x => ENNReal.ofReal (density κ x)) := rfl

/-- A function is integrable for the gamma law on `(0,∞)` when its product with the density is
integrable for Lebesgue measure on `(0,∞)`. -/
theorem integrable_of_density {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x => density κ x * g x) (Ioi 0)) :
    Integrable g ((gammaMeasure κ).restrict (Ioi 0)) := by
  rw [gammaMeasure_eq, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (measurable_density κ).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (density_nonneg hκ x)]

/-- Every logarithmic moment of the gamma law is finite. -/
theorem integrable_one_add_abs_log_pow {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) (K : ℕ) :
    Integrable (fun x => (1 + |-δ * Real.log x|) ^ K) ((gammaMeasure κ).restrict (Ioi 0)) := by
  apply integrable_of_density hκ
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
  have i1 := Real.GammaIntegral_convergent (s := κ + ε * K) (by linarith)
  have i2 := Real.GammaIntegral_convergent (s := κ - ε * K) (by linarith)
  have hbound : IntegrableOn (fun x => A / Real.Gamma κ *
      (Real.exp (-x) * x ^ (κ + ε * K - 1) + Real.exp (-x) * x ^ (κ - ε * K - 1))) (Ioi 0) :=
    (i1.add i2).const_mul _
  refine hbound.mono' ?_ ?_
  · refine ((measurable_density κ).mul ?_).aestronglyMeasurable
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx : 0 < x := hx
    have hd : density κ x = x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ := by
      simp [density, hx]
    have hG := Real.Gamma_pos_of_pos hκ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nonneg hκ x) (by positivity)), hd]
    have hp := one_add_abs_log_pow_le hx hε δ K
    have e1 : x ^ (κ + ε * K - 1) = x ^ (κ - 1) * x ^ (ε * K) := by
      rw [← Real.rpow_add hx]; ring_nf
    have e2 : x ^ (κ - ε * K - 1) = x ^ (κ - 1) * x ^ (-(ε * K)) := by
      rw [← Real.rpow_add hx]; ring_nf
    rw [e1, e2]
    have hxk : 0 ≤ x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ := by positivity
    calc x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ * (1 + |-δ * Real.log x|) ^ K
        ≤ x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ *
            (A * (x ^ (ε * K) + x ^ (-(ε * K)))) := mul_le_mul_of_nonneg_left hp hxk
      _ = _ := by ring

/-- The gamma law on `(0, ∞)` is a finite measure. -/
theorem isFiniteMeasure_restrict {κ : ℝ} (hκ : 0 < κ) :
    IsFiniteMeasure ((gammaMeasure κ).restrict (Ioi 0)) := by
  have h := integrable_one_add_abs_log_pow hκ 0 0
  simp only [pow_zero] at h
  exact (integrable_const_iff.1 h).resolve_left one_ne_zero


end GammaLaw


end AnalyticRankExpDecay

end
