module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# First estimates for the proportional-order derivative kernel

Numerical facts about the constants of the derivative kernel: the envelope cost `B_ρ`, the
central radius `T_ρ`, the slope `β = j / A`, the cutoff ratio `γ = c_- / c_f(D, y)`, the
conductor displacement `d` and the root correction `𝒞_ker`. The slope and the cutoff ratio lie
in `[4/5, 5/4]` once `D` is large, uniformly for `y` in the extended averaging interval, and all
derivatives of the kernel parameters in `y` are bounded there. The proofs are direct computations
with `log` and its derivatives.

## Main results

* `conductorScale_pos`, `contDiffAt_logConductor`: positivity and smoothness of the conductor.
* `envelopeCost_le_centralRadius_div_ten`: `B_ρ ≤ T_ρ / 10`.
* `half_rho_le_centralRadius_div_five`: `ρ / 2 ≤ T_ρ / 5`.
* `envelopeSlope_mem_Icc`, `cutoffScaleRatio_mem_Icc`: `β, γ ∈ [4/5, 5/4]` for large `D`.
* `exists_norm_iteratedDeriv_parameters_le`: the `y`-derivatives of the kernel parameters are
  bounded.
* `rootCorrection_norm_le`: `‖𝒞_ker(u)‖ ≤ ‖u‖` for `‖u‖ ≤ 1/2`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.1 (statement with explicit
  constants).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Estimates uniform in `D` -/

/-- The `D`-free part of the log conductor: `log (√q_f / (2π))`. -/
private noncomputable def kappaZero (f : HolomorphicNewform) : ℝ :=
  Real.log (Real.sqrt (level f) / (2 * Real.pi))

private lemma sqrt_level_pos (f : HolomorphicNewform) : 0 < Real.sqrt (level f : ℝ) := by
  apply Real.sqrt_pos.mpr
  have := f.one_le_q
  unfold level; exact_mod_cast this

/-- The conductor scale `√q_f D y / (2π)` is positive. -/
theorem conductorScale_pos (f : HolomorphicNewform) {D y : ℝ} (hD : 0 < D)
    (hy : 0 < y) : 0 < conductorScale f D y := by
  have hq : (1 : ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
  unfold conductorScale
  have : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- The log conductor is smooth on the positive half-line. -/
theorem contDiffAt_logConductor (f : HolomorphicNewform) {D y : ℝ} (hD : 0 < D)
    (hy : 0 < y) : ContDiffAt ℝ (⊤ : ℕ∞) (logConductor f D) y := by
  unfold logConductor
  apply ContDiffAt.log _ (conductorScale_pos f hD hy).ne'
  unfold conductorScale
  fun_prop

private lemma logConductor_eq_add (f : HolomorphicNewform) {D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    logConductor f D y = logScale D + (kappaZero f + Real.log y) := by
  unfold logConductor conductorScale logScale kappaZero
  have hq := sqrt_level_pos f
  rw [show Real.sqrt (level f : ℝ) * D * y / (2 * Real.pi) =
      D * ((Real.sqrt (level f) / (2 * Real.pi)) * y) by ring,
    Real.log_mul hD.ne' (by positivity), Real.log_mul (by positivity) hy.ne']

private lemma abs_log_le_of_mem {ae af y : ℝ} (hae : 0 < ae) (hy : y ∈ Set.Icc ae af) :
    |Real.log y| ≤ |Real.log ae| + |Real.log af| := by
  have h1 : Real.log ae ≤ Real.log y := Real.log_le_log hae hy.1
  have h2 : Real.log y ≤ Real.log af := Real.log_le_log (hae.trans_le hy.1) hy.2
  rw [abs_le]
  constructor <;> cases abs_cases (Real.log ae) <;> cases abs_cases (Real.log af) <;> linarith

private lemma le_logScale_of_exp_le {D M : ℝ} (h : Real.exp M ≤ D) : M ≤ logScale D := by
  unfold logScale
  rw [Real.le_log_iff_exp_le ((Real.exp_pos M).trans_le h)]
  exact h

/-- Derivative of `z ↦ (z ^ r)⁻¹`. -/
private lemma hasDerivAt_inv_pow (r : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ => (z ^ r)⁻¹) (-(r : ℝ) * (y ^ r)⁻¹ / y) y := by
  have := (hasDerivAt_pow r y).inv (pow_ne_zero r hy)
  convert this using 1
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- Derivative of `z ↦ log (K z)`. -/
private lemma hasDerivAt_log_mul {K y : ℝ} (hK : 0 < K) (hy : 0 < y) :
    HasDerivAt (fun z : ℝ => Real.log (K * z)) (y⁻¹) y := by
  have h : HasDerivAt (fun z : ℝ => Real.log (K * z)) (K * 1 / (K * y)) y :=
    ((hasDerivAt_id y).const_mul K).log (mul_pos hK hy).ne'
  convert h using 1
  field_simp

/-- Iterated derivatives of `s log (K y) - e` of order `r + 1` are `s c_r / y^{r+1}`. -/
private lemma iteratedDeriv_log_mul_formula (r : ℕ) :
    ∃ c : ℝ, ∀ K s e : ℝ, 0 < K → ∀ y : ℝ, 0 < y →
      iteratedDeriv (r + 1) (fun z : ℝ => s * Real.log (K * z) - e) y = s * c *
          (y ^ (r + 1))⁻¹ := by
  induction r with
  | zero =>
    refine ⟨1, fun K s e hK y hy => ?_⟩
    rw [iteratedDeriv_one]
    have h := ((hasDerivAt_log_mul hK hy).const_mul s).sub_const e
    rw [h.deriv]; simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-((n : ℝ) + 1) * c, fun K s e hK y hy => ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (n + 1) (fun z : ℝ => s * Real.log (K * z) - e) =ᶠ[nhds y]
        fun z => s * c * (z ^ (n + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact hc K s e hK z hz
    rw [hev.deriv_eq]
    have h := (hasDerivAt_inv_pow (n + 1) hy.ne').const_mul (s * c)
    rw [h.deriv]
    push_cast
    rw [pow_succ y (n + 1)]
    field_simp

/-- Iterated derivatives of `c₀ / log (K y)`: `c₀ P_r(ψ) ψ / y^r` with `ψ = 1 / log (K y)` and a
polynomial `P_r` independent of `K` and `c₀`. -/
private lemma iteratedDeriv_inv_log_formula (r : ℕ) :
    ∃ P : Polynomial ℝ, ∀ K c₀ : ℝ, 0 < K → ∀ y : ℝ, 0 < y → 0 < Real.log (K * y) →
      iteratedDeriv r (fun z : ℝ => c₀ * (Real.log (K * z))⁻¹) y =
        c₀ * P.eval (Real.log (K * y))⁻¹ * (Real.log (K * y))⁻¹ * (y ^ r)⁻¹ := by
  induction r with
  | zero =>
    refine ⟨1, fun K c₀ hK y hy hl => ?_⟩
    simp
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨-(Polynomial.X ^ 2 * Polynomial.derivative P + Polynomial.X * P +
      Polynomial.C (n : ℝ) * P), fun K c₀ hK y hy hl => ?_⟩
    rw [iteratedDeriv_succ]
    have hcont : ContinuousAt (fun z : ℝ => Real.log (K * z)) y :=
      (hasDerivAt_log_mul hK hy).continuousAt
    have hev : iteratedDeriv n (fun z : ℝ => c₀ * (Real.log (K * z))⁻¹) =ᶠ[nhds y]
        fun z => c₀ * P.eval (Real.log (K * z))⁻¹ * (Real.log (K * z))⁻¹ * (z ^ n)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hy, hcont.eventually (Ioi_mem_nhds hl)] with z hz hlz
      exact hP K c₀ hK z hz hlz
    rw [hev.deriv_eq]
    have hψ := (hasDerivAt_log_mul hK hy).inv hl.ne'
    have hPψ := (P.hasDerivAt ((Real.log (K * y))⁻¹)).comp y hψ
    have h := (((hPψ.const_mul c₀).mul hψ).mul (hasDerivAt_inv_pow n hy.ne'))
    refine Eq.trans h.deriv ?_
    simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Function.comp_apply,
      Pi.mul_apply, Pi.inv_apply]
    rw [pow_succ y n]
    have hl' := hl.ne'
    field_simp
    ring

/-- The common threshold: with `M = |κ₀| + |log a_e| + |log a_f| + |log a₀|` and `D ≥ e^{9M+2}`,
the slope and cutoff ratio lie in `[4/5, 5/4]` and the log conductor is at least `1`. -/
private lemma core_bounds (f : HolomorphicNewform) {ae a₀ af : ℝ} (hae : 0 < ae) (ha₀ : 0 < a₀) :
    ∀ D : ℝ, Real.exp (9 * (|kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log a₀|) +
        2) ≤ D →
      ∀ y ∈ Set.Icc ae af,
        4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4 ∧
        1 ≤ logConductor f D y ∧ 4 / 5 ≤ logScale D / logConductor f D y ∧
        logScale D / logConductor f D y ≤ 5 / 4 ∧
        |logConductor f D y - logScale D| ≤
          |kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log a₀| ∧ 0 < logScale D := by
  intro D hD y hy
  set M := |kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log a₀| with hM
  have hDpos : 0 < D := (Real.exp_pos _).trans_le hD
  have hL : 9 * M + 2 ≤ logScale D := le_logScale_of_exp_le hD
  have hyp : 0 < y := hae.trans_le hy.1
  have hM0 : 0 ≤ M := by positivity
  have hk : |kappaZero f + Real.log y| ≤ M := by
    have := abs_log_le_of_mem hae hy
    have := abs_add_le (kappaZero f) (Real.log y)
    have := abs_nonneg (Real.log a₀)
    linarith
  have hk₀ : |kappaZero f + Real.log a₀| ≤ M := by
    have := abs_add_le (kappaZero f) (Real.log a₀)
    have := abs_nonneg (Real.log ae)
    have := abs_nonneg (Real.log af)
    linarith
  have hc := logConductor_eq_add f hDpos hyp
  have hc₀ := logConductor_eq_add f hDpos ha₀
  unfold cutoffScaleRatio lowerLogScale
  rw [hc, hc₀]
  rw [abs_le] at hk hk₀
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hk3, hk4⟩ := hk₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
  · linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [abs_le]; constructor <;> linarith
  · linarith

/-- **Envelope cost relative to central radius.** For `0 < ρ ≤ ϱ`, `B_ρ ≤ T_ρ / 10`. -/
theorem envelopeCost_le_centralRadius_div_ten {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    envelopeCost ρ ≤ centralRadius ρ / 10 := by
  have hs0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  set s := Real.sqrt ρ with hs
  have hρs : ρ = s ^ 2 := (Real.sq_sqrt hρ.le).symm
  have hs1 : s ≤ (2 : ℝ) ^ (-(12 : ℤ)) := by
    rw [hs]
    have : orderFraction = ((2 : ℝ) ^ (-(12 : ℤ))) ^ 2 := by
      unfold orderFraction; rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [this] at hρϱ
    calc Real.sqrt ρ ≤ Real.sqrt (((2 : ℝ) ^ (-(12 : ℤ))) ^ 2) := Real.sqrt_le_sqrt hρϱ
      _ = _ := Real.sqrt_sq (by positivity)
  set s₀ : ℝ := (2 : ℝ) ^ (-(12 : ℤ)) with hs₀
  have hs₀pos : 0 < s₀ := by positivity
  have hs₀v : s₀ = 1 / 4096 := by rw [hs₀]; norm_num
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log (2 / s) = log (2 / s₀) + log (s₀ / s) ≤ 13 log 2 + (s₀ / s - 1)`
  have hsplit : Real.log (2 / s) = Real.log (2 / s₀) + Real.log (s₀ / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h2s₀ : Real.log (2 / s₀) = 13 * Real.log 2 := by
    rw [hs₀v, show (2 : ℝ) / (1 / 4096) = 2 ^ 13 by norm_num, Real.log_pow]; norm_num
  have hle : Real.log (s₀ / s) ≤ s₀ / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have key : s * (1 / 2 + Real.log (2 / s)) ≤ s₀ * (1 / 2 + 13 * Real.log 2) + s₀ := by
    rw [hsplit, h2s₀]
    have h1 : s * Real.log (s₀ / s) ≤ s₀ - s := by
      have := mul_le_mul_of_nonneg_left hle hs0.le
      calc s * Real.log (s₀ / s) ≤ s * (s₀ / s - 1) := this
        _ = s₀ - s := by field_simp
    have h2 : s * (1 / 2 + 13 * Real.log 2) ≤ s₀ * (1 / 2 + 13 * Real.log 2) :=
      mul_le_mul_of_nonneg_right hs1 (by positivity)
    nlinarith
  unfold envelopeCost coefficientCost centralRadius coefficientRadius
  rw [← hs, hρs]
  have hs3 : s ^ 3 ≤ s₀ ^ 3 := pow_le_pow_left₀ hs0.le hs1 3
  have : s * (1 / 2 + Real.log (2 / s)) + 4 * s ^ 3 ≤ 1 / 320 := by
    rw [hs₀v] at key hs3; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hs0.le]

/-- **Right-tail rate comparison.** For `0 < ρ ≤ ϱ`, `T_ρ / 5 ≥ ρ / 2`. -/
theorem half_rho_le_centralRadius_div_five {ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ρ / 2 ≤ centralRadius ρ / 5 := by
  unfold centralRadius coefficientRadius
  have hs0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hρs : ρ = Real.sqrt ρ ^ 2 := (Real.sq_sqrt hρ.le).symm
  have hs1 : Real.sqrt ρ ≤ 1 / 80 := by
    have : orderFraction ≤ (1 / 80) ^ 2 := by unfold orderFraction; norm_num
    calc Real.sqrt ρ ≤ Real.sqrt ((1 / 80) ^ 2) := Real.sqrt_le_sqrt (hρϱ.trans this)
      _ = 1 / 80 := Real.sqrt_sq (by norm_num)
  set s := Real.sqrt ρ
  rw [hρs]
  nlinarith

/-- **Uniform slope range.** After one fixed lower bound on `D`, `4/5 ≤ β ≤ 5/4` for
`J₀(f) ≤ j ≤ L/32` and every `y ∈ I^ext = [a_e, a_f]`, where `β = j / A` is the envelope slope and
`L = log D`. The interval `I^ext` is any compact interval in `(0, ∞)`. -/
theorem envelopeSlope_mem_Icc (f : HolomorphicNewform) {ae af : ℝ} (hae : 0 < ae) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ y ∈ Set.Icc ae af,
        4 / 5 ≤ envelopeSlope f D j y ∧ envelopeSlope f D j y ≤ 5 / 4 := by
  refine ⟨Real.exp (9 * (|kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log ae|) + 2),
    fun D hD j hj _ y hy => ?_⟩
  obtain ⟨-, -, hc1, hb1, hb2, -, hL⟩ := core_bounds f hae hae D hD y hy
  have hj0 : (j : ℝ) ≠ 0 := by
    have : 0 < j := lt_of_lt_of_le (by unfold initialDerivativeOrder; positivity) hj
    exact_mod_cast this.ne'
  have hβ : envelopeSlope f D j y = logScale D / logConductor f D y := by
    unfold envelopeSlope scaledLogConductor conductorDisplacement modelShift
    rw [show (j : ℝ) + ((j : ℝ) / logScale D * logConductor f D y - j) =
      j * logConductor f D y / logScale D by ring]
    have : logConductor f D y ≠ 0 := by linarith
    field_simp
  rw [hβ]
  exact ⟨hb1, hb2⟩

/-- **Uniform cutoff ratio range.** After one fixed lower bound on `D`, `4/5 ≤ γ ≤ 5/4` for every
`y ∈ I^ext = [a_e, a_f]`, where `γ = c_- / c_f(D, y)` and `c_- = c_f(D, a₀)`. The numbers `a₀` and
the interval `I^ext` are any positive reals with `a_e ≤ a_f`. -/
theorem cutoffScaleRatio_mem_Icc (f : HolomorphicNewform) {ae a₀ af : ℝ} (hae : 0 < ae)
    (ha₀ : 0 < a₀) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ y ∈ Set.Icc ae af,
      4 / 5 ≤ cutoffScaleRatio f D a₀ y ∧ cutoffScaleRatio f D a₀ y ≤ 5 / 4 := by
  refine ⟨Real.exp (9 * (|kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log a₀|) + 2),
      fun D hD y hy => ?_⟩
  obtain ⟨h1, h2, -⟩ := core_bounds f hae ha₀ D hD y hy
  exact ⟨h1, h2⟩

/-- **Derivatives of the kernel parameters.** For `I^ext = [a_e, a_f] ⊂ (0, ∞)` and `a₀ > 0`
there is one threshold `D₀` such that, for every fixed order `r ≥ 0`, there is a constant `C`
(depending on `f`, `r`, `a_e`, `a_f`, `a₀`) with
`|∂_y^r d| + |∂_y^r γ| ≤ C` for all `D ≥ D₀`, `0 ≤ j ≤ L/32` and `y ∈ I^ext`; here
`d = d_f(D, j, y)` is the conductor displacement and `γ = c_- / c_f(D, y)` the cutoff scale ratio,
both regarded as functions of `y`. -/
theorem exists_norm_iteratedDeriv_parameters_le (f : HolomorphicNewform) {ae a₀ af : ℝ}
    (hae : 0 < ae)
    (ha₀ : 0 < a₀) :
    ∃ D₀ : ℝ, ∀ r : ℕ, ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, (j : ℝ) ≤ logScale D / 32 →
      ∀ y ∈ Set.Icc ae af,
        ‖iteratedDeriv r (fun y' : ℝ => conductorDisplacement f D j y') y‖ +
          ‖iteratedDeriv r (fun y' : ℝ => cutoffScaleRatio f D a₀ y') y‖ ≤ C := by
  set M := |kappaZero f| + |Real.log ae| + |Real.log af| + |Real.log a₀| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨Real.exp (9 * M + 2), fun r => ?_⟩
  -- the two functions in closed form
  have hK : ∀ D : ℝ, 0 < D → 0 < Real.sqrt (level f : ℝ) * D / (2 * Real.pi) := fun D hD => by
    have := sqrt_level_pos f; positivity
  have hdfun : ∀ D : ℝ, ∀ j : ℕ, (fun y' : ℝ => conductorDisplacement f D j y') =
      fun z => modelShift D j * Real.log
          ((Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * z) - j := by
    intro D j; funext z
    unfold conductorDisplacement logConductor conductorScale
    rw [show Real.sqrt (level f : ℝ) * D * z / (2 * Real.pi) =
      (Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * z by ring]
  have hgfun : ∀ D : ℝ, (fun y' : ℝ => cutoffScaleRatio f D a₀ y') =
      fun z => lowerLogScale f D a₀ *
        (Real.log ((Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * z))⁻¹ := by
    intro D; funext z
    unfold cutoffScaleRatio logConductor conductorScale
    rw [div_eq_mul_inv, show Real.sqrt (level f : ℝ) * D * z / (2 * Real.pi) =
      (Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * z by ring]
  have hlogeq : ∀ D y : ℝ, Real.log ((Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * y) =
      logConductor f D y := by
    intro D y
    unfold logConductor conductorScale
    rw [show Real.sqrt (level f : ℝ) * D * y / (2 * Real.pi) =
      (Real.sqrt (level f : ℝ) * D / (2 * Real.pi)) * y by ring]
  -- the slope `s = j / L` lies in `[0, 1/32]`
  have hs : ∀ D : ℝ, 0 < logScale D → ∀ j : ℕ, (j : ℝ) ≤ logScale D / 32 →
      0 ≤ modelShift D j ∧ modelShift D j ≤ 1 / 32 := by
    intro D hL j hj
    unfold modelShift
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hL]; linarith
  rcases r with _ | n
  · refine ⟨M + 2, fun D hD j hj y hy => ?_⟩
    obtain ⟨_, hg2, -, -, -, hcl, hL⟩ := core_bounds f hae ha₀ D hD y hy
    have hg1 : 0 ≤ cutoffScaleRatio f D a₀ y := by
      have := (core_bounds f hae ha₀ D hD y hy).1; linarith
    obtain ⟨hs0, hs1⟩ := hs D hL j hj
    simp only [iteratedDeriv_zero, Real.norm_eq_abs]
    have hd : conductorDisplacement f D j y =
        modelShift D j * (logConductor f D y - logScale D) := by
      unfold conductorDisplacement
      have : modelShift D j * logScale D = j := by
        unfold modelShift; field_simp
      linear_combination this
    rw [hd, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hg1]
    have : modelShift D j * |logConductor f D y - logScale D| ≤ 1 / 32 * M :=
      mul_le_mul hs1 hcl (abs_nonneg _) (by norm_num)
    linarith
  · obtain ⟨c, hc⟩ := iteratedDeriv_log_mul_formula n
    obtain ⟨P, hP⟩ := iteratedDeriv_inv_log_formula (n + 1)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (P.continuous.continuousOn (s := Set.Icc (-1) 1))
    refine ⟨|c| * (ae ^ (n + 1))⁻¹ + 5 / 4 * |B| * (ae ^ (n + 1))⁻¹,
      fun D hD j hj y hy => ?_⟩
    obtain ⟨hg1, hg2, hc1, -, -, -, hL⟩ := core_bounds f hae ha₀ D hD y hy
    have hDpos : 0 < D := (Real.exp_pos _).trans_le hD
    have hyp : 0 < y := hae.trans_le hy.1
    obtain ⟨hs0, hs1⟩ := hs D hL j hj
    have hpow : (y ^ (n + 1))⁻¹ ≤ (ae ^ (n + 1))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hae.le hy.1 _)
    have hpow0 : 0 ≤ (y ^ (n + 1))⁻¹ := by positivity
    rw [hdfun, hgfun, hc _ _ _ (hK D hDpos) y hyp,
      hP _ _ (hK D hDpos) y hyp (by rw [hlogeq]; linarith), hlogeq]
    have hγ : lowerLogScale f D a₀ * (logConductor f D y)⁻¹ = cutoffScaleRatio f D a₀ y := by
      unfold cutoffScaleRatio; rw [div_eq_mul_inv]
    have hψ : (logConductor f D y)⁻¹ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h0 : 0 < (logConductor f D y)⁻¹ := by positivity
      have h1 : (logConductor f D y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      exact ⟨by linarith, h1⟩
    have hPB := hB _ hψ
    rw [Real.norm_eq_abs] at hPB
    have e2 : lowerLogScale f D a₀ * Polynomial.eval (logConductor f D y)⁻¹ P *
        (logConductor f D y)⁻¹ * (y ^ (n + 1))⁻¹ =
        cutoffScaleRatio f D a₀ y * Polynomial.eval (logConductor f D y)⁻¹ P *
          (y ^ (n + 1))⁻¹ := by
      rw [← hγ]; ring
    rw [e2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hs0, abs_of_nonneg hpow0, abs_of_nonneg (by linarith : (0 : ℝ) ≤
        cutoffScaleRatio f D a₀ y)]
    have t1 : modelShift D j * |c| * (y ^ (n + 1))⁻¹ ≤ |c| * (ae ^ (n + 1))⁻¹ := by
      have : modelShift D j * |c| ≤ |c| := by
        nlinarith [abs_nonneg c]
      calc modelShift D j * |c| * (y ^ (n + 1))⁻¹ ≤ |c| * (y ^ (n + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right this hpow0
        _ ≤ |c| * (ae ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
    have t2 : cutoffScaleRatio f D a₀ y * |Polynomial.eval (logConductor f D y)⁻¹ P| *
        (y ^ (n + 1))⁻¹ ≤ 5 / 4 * |B| * (ae ^ (n + 1))⁻¹ := by
      have hPB' : |Polynomial.eval (logConductor f D y)⁻¹ P| ≤ |B| := hPB.trans (le_abs_self B)
      have := mul_le_mul hg2 hPB' (abs_nonneg _) (by norm_num)
      exact mul_le_mul this hpow hpow0 (by positivity)
    linarith

/-- **Root bound.** For `|u| ≤ 1/2`, `|𝒞_ker(u)| ≤ |u|`, where
`𝒞_ker(u) = (1 + u)^{1/2} - 1` with the principal complex square root. -/
theorem rootCorrection_norm_le {u : ℂ} : ‖rootCorrection u‖ ≤ ‖u‖ := by
  unfold rootCorrection
  set w : ℂ := Complex.cpow (1 + u) (1 / 2 : ℂ) with hw
  have hsq : w ^ 2 = 1 + u := by
    rw [hw]
    simp [one_div]
  have hre : 0 ≤ w.re := by
    by_cases h0 : (1 + u) = 0
    · rw [hw, h0]; simp
    · rw [hw, show Complex.cpow (1 + u) (1 / 2 : ℂ) = (1 + u) ^ (1 / 2 : ℂ) from rfl,
        Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · have := Complex.neg_pi_lt_arg (1 + u)
        simp [Complex.log_im]
        nlinarith
      · have := Complex.arg_le_pi (1 + u)
        simp [Complex.log_im]
        nlinarith
  have hfac : (w - 1) * (w + 1) = u := by linear_combination hsq
  have hn : 1 ≤ ‖w + 1‖ := by
    calc (1 : ℝ) ≤ (w + 1).re := by simp; linarith
      _ ≤ |(w + 1).re| := le_abs_self _
      _ ≤ ‖w + 1‖ := Complex.abs_re_le_norm _
  have : ‖w - 1‖ * ‖w + 1‖ = ‖u‖ := by rw [← norm_mul, hfac]
  nlinarith [norm_nonneg (w - 1)]

end AnalyticRankExpDecay

end
