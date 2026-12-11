module

public import AnalyticRankExpDecay.Shimura.Defs
public import AnalyticRankExpDecay.Shimura.Unfolding.Strip

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.NewForms.Gamma1
import AnalyticRankExpDecay.NewForms.Hecke
import Aesop.Main
import Mathlib.Tactic.TypeStar

/-!
# The unfolded Shimura integral over the vertical strip

For a newform `g` of weight `k` and `Re s > 2`, the unfolded integrand
`ψ(z) = g(z) conj(θ(z)) y^k y^s` (`unfoldedIntegrand`) is integrable over the strip `{0 < Re z ≤ 1}`
against `dx dy / y²`, and

`∫_{strip} ψ dμ = 2 Γ(s+k-1) (4π)^{-(s+k-1)} ∑_{m ≥ 1} λ(m²) m^{-(2s+k-1)}`.

Expanding `θ = ∑_{m ∈ ℤ} e(m² z)` gives `ψ = ∑_m ψ_m`; each `ψ_m` is integrable with
`∫ ‖ψ_m‖ ≪ (1 + 2m²)^{-(k/2 + σ - 1)}` (from `|g(z)| y^{k/2} ≪ e^{-πy}`), so the sum and the
integral commute. The `x`-integral `∫_0^1 g(x+iy) e(-m²x) dx = a(m²) e^{-2πm²y}` picks out a
`q`-expansion coefficient, the `y`-integral is a Gamma integral, and `a(n) = λ(n) n^{(k-1)/2}`
since the coefficients are real.

## Main results

* `AnalyticRankExpDecay.Shimura.hasSum_thetaS`, `AnalyticRankExpDecay.Shimura.continuous_thetaS`,
  `AnalyticRankExpDecay.Shimura.thetaS_vadd`: the series of `θ`, its continuity and its period `1`.
* `exists_norm_newform_le`: `|g(z)| y^{k/2} ≪ e^{-πy}`.
* `coeffA_sq`: `a(n²) = λ(n²) n^{k-1}`.
* `integrableOn_unfoldedIntegrand`, `integral_unfoldedIntegrand`: the strip integral above.
-/

@[expose] public section

open Complex MeasureTheory Set Filter

open UpperHalfPlane hiding I

open scoped MatrixGroups Real Topology ComplexConjugate

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Unfolding

/-- The unfolded integrand `g(z) conj(θ(z)) y^k y^s`. -/
def unfoldedIntegrand (g : HolomorphicNewform) (s : ℂ) (z : ℍ) : ℂ :=
  g.f z * conj (thetaS z) * ((z.im ^ g.k : ℝ) : ℂ) * ((z.im : ℝ) : ℂ) ^ s

/-- The `m`-th piece `g(z) conj(e(m² z)) y^k y^s` of `unfoldedIntegrand`. -/
def psiTerm (g : HolomorphicNewform) (s : ℂ) (m : ℤ) (z : ℍ) : ℂ :=
  g.f z * conj (cexp (2 * π * I * (m : ℂ) ^ 2 * z)) * ((z.im ^ g.k : ℝ) : ℂ) *
    ((z.im : ℝ) : ℂ) ^ s

/-- The vertical strip `{0 < Re z ≤ 1}`. -/
abbrev strip : Set ℍ := {z : ℍ | z.re ∈ Set.Ioc (0 : ℝ) 1}

/-- The series `θ(z) = ∑_{n ∈ ℤ} e(n² z)`. -/
theorem _root_.AnalyticRankExpDecay.Shimura.hasSum_thetaS (z : ℍ) :
    HasSum (fun n : ℤ => cexp (2 * π * I * (n : ℂ) ^ 2 * z)) (thetaS z) := by
  have hτ : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  have h := hasSum_jacobiTheta₂_term 0 hτ
  rw [← jacobiTheta_eq_jacobiTheta₂] at h
  change HasSum _ (jacobiTheta (2 * (z : ℂ)))
  convert h using 1
  funext n
  simp only [jacobiTheta₂_term, mul_zero, zero_add]
  ring_nf

theorem hasSum_psiTerm (g : HolomorphicNewform) (s : ℂ) (z : ℍ) :
    HasSum (fun m => psiTerm g s m z) (unfoldedIntegrand g s z) := by
  have h := ((hasSum_thetaS z).map (starRingEnd ℂ) Complex.continuous_conj).mul_left (g.f z)
  exact (h.mul_right _).mul_right _

theorem _root_.AnalyticRankExpDecay.Shimura.continuous_thetaS : Continuous thetaS := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hτ : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  change ContinuousAt (fun w : ℍ => jacobiTheta (2 * (w : ℂ))) z
  exact ContinuousAt.comp (g := jacobiTheta) (f := fun w : ℍ => 2 * (w : ℂ))
    (differentiableAt_jacobiTheta hτ).continuousAt
    (continuous_const.mul UpperHalfPlane.continuous_coe).continuousAt

theorem continuous_im_cpow (s : ℂ) : Continuous fun z : ℍ => ((z.im : ℝ) : ℂ) ^ s :=
  (continuous_ofReal.comp UpperHalfPlane.continuous_im).cpow continuous_const
    fun z => Complex.ofReal_mem_slitPlane.mpr z.im_pos

theorem continuous_newform (g : HolomorphicNewform) : Continuous (g.f : ℍ → ℂ) :=
  (ModularFormClass.holo g.f).continuous

theorem continuous_unfoldedIntegrand (g : HolomorphicNewform) (s : ℂ) : Continuous
    (unfoldedIntegrand g s) := by
  unfold unfoldedIntegrand
  refine (((continuous_newform g).mul (Complex.continuous_conj.comp continuous_thetaS)).mul
    ?_).mul (continuous_im_cpow s)
  exact continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)

theorem continuous_psiTerm (g : HolomorphicNewform) (s : ℂ) (m : ℤ) :
    Continuous (psiTerm g s m) := by
  unfold psiTerm
  refine (((continuous_newform g).mul (Complex.continuous_conj.comp ?_)).mul ?_).mul
    (continuous_im_cpow s)
  · exact Complex.continuous_exp.comp (continuous_const.mul UpperHalfPlane.continuous_coe)
  · exact continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)

theorem newform_vadd (g : HolomorphicNewform) (n : ℤ) (z : ℍ) :
    g.f ((n : ℝ) +ᵥ z) = g.f z := by
  have hmem : ModularGroup.T ^ n ∈ CongruenceSubgroup.Gamma0 g.q :=
    zpow_mem (gammaInfty_le_gamma0 g.q (Subgroup.mem_zpowers _)) n
  rw [← UpperHalfPlane.modular_T_zpow_smul, SlashInvariantForm.slash_action_eqn_SL'' g.f hmem]
  have hden : UpperHalfPlane.denom (ModularGroup.T ^ n : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.coe_T_zpow]
  rw [hden, one_zpow, one_mul]

/-- `θ` is `1`-periodic. -/
theorem _root_.AnalyticRankExpDecay.Shimura.thetaS_vadd (n : ℤ) (z : ℍ) :
    thetaS ((n : ℝ) +ᵥ z) = thetaS z := by
  unfold thetaS
  rw [UpperHalfPlane.coe_vadd, mul_add]
  have hper : Function.Periodic jacobiTheta 2 := fun τ => by
    rw [add_comm]; exact jacobiTheta_two_add τ
  have h := (hper.int_mul n) (2 * (z : ℂ))
  convert h using 2
  push_cast
  ring

/-- `unfoldedIntegrand` is `1`-periodic. -/
theorem unfoldedIntegrand_vadd (g : HolomorphicNewform) (s : ℂ) (n : ℤ) (z : ℍ) :
    unfoldedIntegrand g s ((n : ℝ) +ᵥ z) = unfoldedIntegrand g s z := by
  unfold unfoldedIntegrand
  rw [newform_vadd, thetaS_vadd, UpperHalfPlane.vadd_im]

/-! ### Bounds -/

/-- `|g(z)| y^{k/2} ≪ e^{-π y}`. -/
theorem exists_norm_newform_le (g : HolomorphicNewform) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, ‖g.f z‖ * z.im ^ (g.k / 2) ≤ M * Real.exp (-π * z.im) := by
  set j := g.k / 2 with hj
  have hk : g.k = 2 * j := (Nat.two_mul_div_two_of_even g.even_k).symm
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound g.f
  have hO := CuspFormClass.exp_decay_atImInfty g.f one_pos (one_mem_strictPeriods_Gamma0 g.q)
  obtain ⟨C1, hC1⟩ := hO.bound
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC1
  set A' := max A 1 with hA'
  refine ⟨|C1| * (j.factorial / π ^ j) + |C0| * Real.exp (π * A'), by positivity, fun z => ?_⟩
  have hy := z.im_pos
  have hyj : 0 < z.im ^ j := pow_pos hy j
  have hrp : z.im ^ ((((g.k : ℤ) : ℝ)) / 2) = z.im ^ j := by
    rw [show (((g.k : ℤ) : ℝ)) / 2 = (j : ℝ) by rw [hk]; push_cast; ring, Real.rpow_natCast]
  rcases le_or_gt A z.im with hAz | hAz
  · have h1 := hA z hAz
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), div_one] at h1
    have hfac : z.im ^ j * Real.exp (-π * z.im) ≤ j.factorial / π ^ j := by
      have := Real.pow_div_factorial_le_exp (π * z.im) (mul_pos Real.pi_pos hy).le j
      rw [mul_pow, div_le_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]
      calc z.im ^ j * Real.exp (-π * z.im) * π ^ j
          = (π ^ j * z.im ^ j) * Real.exp (-(π * z.im)) := by ring_nf
        _ ≤ Real.exp (π * z.im) * j.factorial * Real.exp (-(π * z.im)) := by gcongr
        _ = j.factorial := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
    calc ‖g.f z‖ * z.im ^ j ≤ |C1| * Real.exp (-2 * π * z.im) * z.im ^ j := by
          gcongr; exact h1.trans (by gcongr; exact le_abs_self _)
      _ = |C1| * (z.im ^ j * Real.exp (-π * z.im)) * Real.exp (-π * z.im) := by
          have : Real.exp (-2 * π * z.im) = Real.exp (-π * z.im) * Real.exp (-π * z.im) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
      _ ≤ |C1| * (j.factorial / π ^ j) * Real.exp (-π * z.im) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ |C0| * Real.exp (π * A') * Real.exp (-π * z.im) := by positivity
          nlinarith
  · have h1 := hC0 z
    rw [hrp, le_div_iff₀ hyj] at h1
    have h3 : 1 ≤ Real.exp (π * A') * Real.exp (-π * z.im) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      have : z.im ≤ A' := hAz.le.trans (le_max_left A 1)
      nlinarith [Real.pi_pos]
    calc ‖g.f z‖ * z.im ^ j ≤ |C0| := h1.trans (le_abs_self _)
      _ ≤ |C0| * (Real.exp (π * A') * Real.exp (-π * z.im)) :=
          le_mul_of_one_le_right (abs_nonneg _) h3
      _ ≤ _ := by
          have : 0 ≤ |C1| * (j.factorial / π ^ j) * Real.exp (-π * z.im) := by positivity
          nlinarith

/-- An integrability criterion for a series of integrable functions. -/
theorem integrable_tsum_of_summable_integral_norm {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [Countable ι] {F : ι → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ)
    (hmeas : AEStronglyMeasurable (fun a => ∑' i, F i a) μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
        lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
        lintegral_tsum fun i => (hF_int i).aestronglyMeasurable.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)]
    _ = ENNReal.ofReal (∑' i, ∫ a, ‖F i a‖ ∂μ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _)
          hF_sum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem norm_psiTerm (g : HolomorphicNewform) (s : ℂ) (m : ℤ) (z : ℍ) :
    ‖psiTerm g s m z‖ =
      ‖g.f z‖ * Real.exp (-(2 * π * (m : ℝ) ^ 2 * z.im)) * z.im ^ g.k * z.im ^ s.re := by
  have hy := z.im_pos
  unfold psiTerm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  congr 3
  have : 2 * (π : ℂ) * I * (m : ℂ) ^ 2 * (z : ℂ) = ((2 * π * (m : ℝ) ^ 2 : ℝ) : ℂ) * (I * z) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring_nf

/-- The exponent `a = k/2 + σ - 1` of the dominating function. -/
def domExp (g : HolomorphicNewform) (s : ℂ) : ℝ := ((g.k / 2 : ℕ) : ℝ) + s.re - 1

/-- The rate `π (1 + 2 m²)` of the dominating function. -/
def domRate (m : ℤ) : ℝ := π * (1 + 2 * (m : ℝ) ^ 2)

theorem domRate_pos (m : ℤ) : 0 < domRate m := by unfold domRate; positivity

theorem domExp_pos (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) : 2 < domExp g s := by
  unfold domExp
  have : 1 ≤ g.k / 2 := by have := g.two_le_k; omega
  have : (1 : ℝ) ≤ ((g.k / 2 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- The pointwise bound in strip coordinates. -/
theorem norm_stripFn_psiTerm_le (g : HolomorphicNewform) (s : ℂ) {M : ℝ}
    (hM : ∀ z : ℍ, ‖g.f z‖ * z.im ^ (g.k / 2) ≤ M * Real.exp (-π * z.im)) (m : ℤ)
    {x y : ℝ} (hy : 0 < y) :
    ‖stripFn (psiTerm g s m) (x, y)‖ ≤
      M * (y ^ (domExp g s - 1) * Real.exp (-(domRate m * y))) := by
  set j := g.k / 2 with hj
  have hk : g.k = j + j := (Nat.two_mul_div_two_of_even g.even_k).symm.trans (two_mul j)
  rw [stripFn_of_pos _ hy, norm_smul, norm_psiTerm, Real.norm_of_nonneg (by positivity)]
  set z : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩
  have hz : z.im = y := by simp [z]
  rw [hz]
  have hMz := hM z
  rw [hz] at hMz
  have e1 : y ^ (domExp g s - 1) = y ^ j * y ^ s.re / y ^ 2 := by
    rw [show domExp g s - 1 = ((j : ℝ) + s.re) - 2 by unfold domExp; ring,
      Real.rpow_sub hy, Real.rpow_add hy, Real.rpow_natCast, Real.rpow_two]
  have e2 : Real.exp (-(domRate m * y)) =
      Real.exp (-π * y) * Real.exp (-(2 * π * (m : ℝ) ^ 2 * y)) := by
    rw [← Real.exp_add]; unfold domRate; ring_nf
  have hyk : y ^ g.k = y ^ j * y ^ j := by rw [hk, pow_add]
  rw [e1, e2, hyk]
  have hy2 : (0 : ℝ) < y ^ 2 := by positivity
  calc y⁻¹ ^ 2 * (‖g.f z‖ * Real.exp (-(2 * π * (m : ℝ) ^ 2 * y)) * (y ^ j * y ^ j) * y ^ s.re)
      = (‖g.f z‖ * y ^ j) * (y ^ j * y ^ s.re / y ^ 2 *
          Real.exp (-(2 * π * (m : ℝ) ^ 2 * y))) := by
        field_simp
    _ ≤ (M * Real.exp (-π * y)) * (y ^ j * y ^ s.re / y ^ 2 *
          Real.exp (-(2 * π * (m : ℝ) ^ 2 * y))) := by gcongr
    _ = _ := by ring

theorem integrableOn_dom (M : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun p : ℝ × ℝ => M * (p.2 ^ (a - 1) * Real.exp (-(r * p.2))))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
  have h := (integrableOn_const (μ := (volume : Measure ℝ)) (s := Set.Ioc (0 : ℝ) 1) (C := M)
    measure_Ioc_lt_top.ne).mul_prod (integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa [mul_assoc] using h

theorem integral_dom (M : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), M * (p.2 ^ (a - 1) * Real.exp (-(r * p.2))) =
      M * ((1 / r) ^ a * Real.Gamma a) := by
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun _ : ℝ => M)
    (fun y : ℝ => y ^ (a - 1) * Real.exp (-(r * y))), Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  simp

theorem integrableOn_stripFn_psiTerm (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) (m : ℤ) :
    IntegrableOn (stripFn (psiTerm g s m)) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨M, -, hM⟩ := exists_norm_newform_le g
  refine (integrableOn_dom M (a := domExp g s) (by linarith [domExp_pos g hs])
    (domRate_pos m)).mono' (aestronglyMeasurable_stripFn (continuous_psiTerm g s m)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  exact norm_stripFn_psiTerm_le g s hM m (x := p.1) hp.2

theorem integrableOn_psiTerm (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) (m : ℤ) :
    IntegrableOn (psiTerm g s m) strip volume :=
  (integrableOn_verticalStrip_iff _).mpr (integrableOn_stripFn_psiTerm g hs m)

theorem integral_norm_psiTerm_le (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) {M : ℝ}
    (hM : ∀ z : ℍ, ‖g.f z‖ * z.im ^ (g.k / 2) ≤ M * Real.exp (-π * z.im)) (m : ℤ) :
    ∫ z in strip, ‖psiTerm g s m z‖ ≤
      M * ((1 / domRate m) ^ domExp g s * Real.Gamma (domExp g s)) := by
  have ha : 0 < domExp g s := by linarith [domExp_pos g hs]
  rw [setIntegral_verticalStrip_eq, ← integral_dom M ha (domRate_pos m)]
  refine integral_mono_of_nonneg ?_ (integrableOn_dom M ha (domRate_pos m)) ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [Pi.zero_apply]
    split_ifs <;> positivity
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have hp2 : 0 < p.2 := hp.2
    have h := norm_stripFn_psiTerm_le g s hM m (x := p.1) hp2
    rw [stripFn_of_pos _ hp2, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    simp only [hp2, ↓reduceDIte, smul_eq_mul]
    exact h

theorem summable_integral_norm_psiTerm (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) :
    Summable fun m : ℤ => ∫ z in strip, ‖psiTerm g s m z‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_newform_le g
  have ha := domExp_pos g hs
  have hsum : Summable fun m : ℤ => M * Real.Gamma (domExp g s) * (1 / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _
  refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
    (f := fun m : ℤ => M * ((1 / domRate m) ^ domExp g s * Real.Gamma (domExp g s))) ?_
    (hsum.of_norm_bounded_eventually ?_)
  · exact fun m => integral_norm_psiTerm_le g hs hM m
  · filter_upwards [eventually_cofinite_ne 0] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ m ^ 2 := by nlinarith [Int.one_le_abs hm, sq_abs m]
      exact_mod_cast this
    have hr := domRate_pos m
    have hG : 0 < Real.Gamma (domExp g s) := Real.Gamma_pos_of_pos (by linarith)
    have hb1 : 1 / domRate m ≤ 1 := by
      rw [div_le_one hr]; unfold domRate; nlinarith [Real.pi_gt_three]
    have hb2 : 1 / domRate m ≤ 1 / (m : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); unfold domRate; nlinarith [Real.pi_gt_three]
    have hpow : (1 / domRate m) ^ domExp g s ≤ 1 / domRate m := by
      simpa using
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hb1 (by linarith : 1 ≤ domExp g s)
    rw [Real.norm_of_nonneg (by positivity)]
    calc M * ((1 / domRate m) ^ domExp g s * Real.Gamma (domExp g s))
        ≤ M * ((1 / (m : ℝ) ^ 2) * Real.Gamma (domExp g s)) := by gcongr; exact hpow.trans hb2
      _ = _ := by ring

/-! ### The integral of each piece -/

/-- The `q`-expansion coefficient `a(n)` of `g`. -/
def coeffA (g : HolomorphicNewform) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (g.f : ℍ → ℂ)).coeff n

/-- The Mellin integrand `y^{s+k-2} e^{-4πny}`. -/
def mellinIntegrand (g : HolomorphicNewform) (s : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ (s + g.k - 1 - 1) * cexp (-(((4 * π * n : ℝ) : ℂ) * (y : ℂ)))

/-- `∫_0^∞ y^{s+k-2} e^{-4πny} dy`. -/
def mellinJ (g : HolomorphicNewform) (s : ℂ) (n : ℕ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), mellinIntegrand g s n y

theorem natAbs_sq_cast (m : ℤ) : (((m.natAbs ^ 2 : ℕ)) : ℂ) = (m : ℂ) ^ 2 := by
  have h : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  calc (((m.natAbs ^ 2 : ℕ)) : ℂ) = ((((m.natAbs ^ 2 : ℕ)) : ℤ) : ℂ) := (Int.cast_natCast _).symm
    _ = ((m ^ 2 : ℤ) : ℂ) := by rw [h]
    _ = (m : ℂ) ^ 2 := by push_cast; rfl

theorem conj_exp_eq (x y : ℝ) (m : ℤ) :
    conj (cexp (2 * π * I * (m : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I))) =
      cexp (-(((4 * π * (m.natAbs ^ 2 : ℕ) : ℝ) : ℂ) * (y : ℂ))) *
        (1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ (m.natAbs ^ 2)) := by
  rw [← Complex.exp_conj, Function.Periodic.qParam, ← Complex.exp_nat_mul, one_div,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  have h := natAbs_sq_cast m
  push_cast at h ⊢
  rw [h]
  simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem real_mul_cpow_eq (g : HolomorphicNewform) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (((y⁻¹ ^ 2 : ℝ)) : ℂ) * ((y ^ g.k : ℝ) : ℂ) * (y : ℂ) ^ s = (y : ℂ) ^ (s + g.k - 1 - 1) := by
  have hk := g.two_le_k
  have he : s + (g.k : ℂ) - 1 - 1 = s + ((g.k - 2 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [he, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_natCast]
  have hr : y⁻¹ ^ 2 * y ^ g.k = y ^ (g.k - 2) := by
    conv_lhs => rw [show g.k = (g.k - 2) + 2 by omega, pow_add]
    field_simp
  rw [← Complex.ofReal_mul, hr]
  push_cast
  ring

theorem stripFn_psiTerm_eq (g : HolomorphicNewform) (s : ℂ) (m : ℤ) {x y : ℝ} (hy : 0 < y) :
    stripFn (psiTerm g s m) (x, y) =
      mellinIntegrand g s (m.natAbs ^ 2) y *
        (1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ (m.natAbs ^ 2) *
          g.f ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := by
  rw [stripFn_of_pos _ hy, Complex.real_smul]
  unfold psiTerm mellinIntegrand
  have hz : (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ).im = y := by simp
  rw [hz]
  change _ * (_ * conj (cexp (2 * π * I * (m : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I))) * _ * _) = _
  rw [conj_exp_eq, ← real_mul_cpow_eq g s hy]
  ring

theorem integral_stripFn_psiTerm_x (g : HolomorphicNewform) (s : ℂ) (m : ℤ) {y : ℝ}
    (hy : 0 < y) :
    ∫ x in Set.Ioc (0 : ℝ) 1, stripFn (psiTerm g s m) (x, y) =
      mellinIntegrand g s (m.natAbs ^ 2) y * coeffA g (m.natAbs ^ 2) := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    (fun x _ => stripFn_psiTerm_eq g s m (x := x) hy), MeasureTheory.integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have hq := ModularFormClass.qExpansion_coeff_eq_intervalIntegral g.f one_pos
    (one_mem_strictPeriods_Gamma0 g.q) (m.natAbs ^ 2) hy
  simp only [Complex.ofReal_one, div_one, one_mul] at hq
  rw [coeffA, hq]

theorem integral_psiTerm (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) (m : ℤ) :
    ∫ z in strip, psiTerm g s m z = mellinJ g s (m.natAbs ^ 2) * coeffA g (m.natAbs ^ 2) := by
  rw [setIntegral_verticalStrip_eq]
  change ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), stripFn (psiTerm g s m) p = _
  rw [setIntegral_strip_prod_swap _ (integrableOn_stripFn_psiTerm g hs m),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun y hy => integral_stripFn_psiTerm_x g s m (Set.mem_Ioi.mp hy)),
    MeasureTheory.integral_mul_const, mellinJ]

theorem mellinJ_eq (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) {n : ℕ} (hn : 0 < n) :
    mellinJ g s n = (1 / ((4 * π * n : ℝ) : ℂ)) ^ (s + g.k - 1) * Complex.Gamma (s + g.k - 1) := by
  have ha : 0 < (s + (g.k : ℂ) - 1).re := by
    have := g.two_le_k
    have : (2 : ℝ) ≤ g.k := by exact_mod_cast this
    simp; linarith
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi ha (by positivity)

/-! ### Summing the pieces -/

theorem integrableOn_unfoldedIntegrand (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (unfoldedIntegrand g s) strip volume := by
  have hfun : unfoldedIntegrand g s = fun z => ∑' m, psiTerm g s m z :=
    funext fun z => (hasSum_psiTerm g s z).tsum_eq.symm
  have h := integrable_tsum_of_summable_integral_norm (μ := volume.restrict strip)
    (integrableOn_psiTerm g hs) (summable_integral_norm_psiTerm g hs)
    (by rw [← hfun]; exact (continuous_unfoldedIntegrand g s).aestronglyMeasurable)
  rw [← hfun] at h
  exact h

theorem coeffA_zero (g : HolomorphicNewform) : coeffA g 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero g.f one_pos (one_mem_strictPeriods_Gamma0 g.q)

/-- `a(n²) = λ(n²) n^{k-1}`. -/
theorem coeffA_sq (g : HolomorphicNewform) {n : ℕ} (hn : 0 < n) :
    coeffA g (n ^ 2) = heckeEigenC g (n ^ 2) * (n : ℂ) ^ ((g.k : ℂ) - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have him : (coeffA g (n ^ 2)).im = 0 := AnalyticRankExpDecay.im_qExpansion_coeff_eq_zero g (n ^ 2)
  have hc : coeffA g (n ^ 2) = ((coeffA g (n ^ 2)).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hlam : normalizedHeckeCoeff g (n ^ 2) =
      (coeffA g (n ^ 2)).re * (n : ℝ) ^ (-((g.k : ℝ) - 1)) := by
    rw [normalizedHeckeCoeff, ite_eq_right (by positivity), coeffA, weight]
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hn0.le]
    congr 1
    push_cast
    ring
  have hpow : (n : ℂ) ^ ((g.k : ℂ) - 1) = (((n : ℝ) ^ ((g.k : ℝ) - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hn0.le]; push_cast; rfl
  rw [heckeEigenC, hlam, hpow, ← Complex.ofReal_mul, mul_assoc, ← Real.rpow_add hn0, neg_add_cancel,
    Real.rpow_zero, mul_one, ← hc]

theorem one_div_cpow_eq (n : ℕ) (A : ℂ) :
    (1 / ((4 * π * ((n ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)) ^ A =
      (4 * (π : ℂ)) ^ (-A) * (n : ℂ) ^ (-(2 * A)) := by
  have h4 : (0 : ℝ) ≤ (4 * π)⁻¹ := by positivity
  have hn : (0 : ℝ) ≤ (((n ^ 2 : ℕ) : ℝ))⁻¹ := by positivity
  have he : (1 / ((4 * π * ((n ^ 2 : ℕ) : ℝ) : ℝ) : ℂ)) =
      ((((4 * π)⁻¹ : ℝ)) : ℂ) * (((((n ^ 2 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [one_div, mul_inv]
  rw [he, Complex.mul_cpow_ofReal_nonneg h4 hn, Complex.ofReal_inv, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.inv_cpow_ofReal_nonneg (by positivity),
    ← Complex.cpow_neg, ← Complex.cpow_neg]
  congr 1
  · push_cast; rfl
  · rw [show (((n ^ 2 : ℕ) : ℝ) : ℂ) = (n : ℂ) ^ 2 by push_cast; rfl,
      show -(2 * A) = ((2 : ℕ) : ℂ) * (-A) by push_cast; ring, Complex.natCast_cpow_natCast_mul]

/-- **The strip integral.** -/
theorem integral_unfoldedIntegrand (g : HolomorphicNewform) {s : ℂ} (hs : 2 < s.re) :
    ∫ z in strip, unfoldedIntegrand g s z =
      2 * Complex.Gamma (s + g.k - 1) * (4 * (π : ℂ)) ^ (-(s + g.k - 1)) *
        LSeries (fun m => heckeEigenC g (m ^ 2)) (2 * s + g.k - 1) := by
  have hfun : unfoldedIntegrand g s = fun z => ∑' m, psiTerm g s m z :=
    funext fun z => (hasSum_psiTerm g s z).tsum_eq.symm
  have hsumm := hasSum_integral_of_summable_integral_norm (μ := volume.restrict strip)
    (integrableOn_psiTerm g hs) (summable_integral_norm_psiTerm g hs)
  rw [← hfun] at hsumm
  simp_rw [integral_psiTerm g hs] at hsumm
  have h2 := hsumm.nat_add_neg
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, coeffA_zero, mul_zero, add_zero] at h2
  set K : ℂ := 2 * Complex.Gamma (s + g.k - 1) * (4 * (π : ℂ)) ^ (-(s + g.k - 1)) with hK
  have hterm : ∀ n : ℕ, mellinJ g s (n ^ 2) * coeffA g (n ^ 2) +
      mellinJ g s (n ^ 2) * coeffA g (n ^ 2) =
      K * LSeries.term (fun m => heckeEigenC g (m ^ 2)) (2 * s + g.k - 1) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeffA_zero]
    rw [LSeries.term_of_ne_zero hn.ne', mellinJ_eq g hs (by positivity), coeffA_sq g hn,
      one_div_cpow_eq, hK]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsplit : (n : ℂ) ^ (-(2 * (s + g.k - 1))) * (n : ℂ) ^ ((g.k : ℂ) - 1) =
        ((n : ℂ) ^ (2 * s + g.k - 1))⁻¹ := by
      rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_neg]
      congr 1; ring
    rw [div_eq_mul_inv, ← hsplit]
    ring
  simp_rw [hterm] at h2
  rw [← h2.tsum_eq, tsum_mul_left, LSeries]


end AnalyticRankExpDecay.Shimura.Unfolding

end

end
