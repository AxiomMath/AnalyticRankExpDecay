module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.Primitive.OrderOne
import Mathlib.Tactic.Lemma

/-!
# Strip decay of the primitive central completion

For a newform `h` the Hecke integral `∫ h(i eᵘ) e^{su} du` is rotated into the sector
`|arg| < π/2`: writing it with the kernel `rotatedHeckeKernel h w = h(i e^w)`, Cauchy's theorem
moves the line of integration to `Im w = φ` for every `|φ| < π/2`, which gives decay
`e^{-θ|Im s|}` on the line `Re s = k/2 + 3/4` for all `θ < π/2`. Combined with the functional
equation and order-one growth of the completed twisted `L`-function `Λ*_{g,Δ}`, the
Phragmén–Lindelöf principle on the strip `|Re z| ≤ 3/4` yields the decay
`|Λ*_{g,Δ}(σ + it)| ≤ C e^{-θ|t|}`. The file also contains the contour shift between two
vertical lines for functions decaying like `(1 + |Im z|)⁻³` in a strip, and the comparison of the
logarithmic conductor with `log D`.

## Main results

* `logConductor_sub_logScale_le`: `|c_f(D, y) - log D|` is bounded uniformly on `I^ext`.
* `exists_norm_rotatedHeckeKernel_mul_exp_le`: decay of the rotated kernel in the sector.
* `verticalIntegral_eq_of_strip_bound`: the vertical integral is independent of the line in a
  strip where the integrand is holomorphic and `O((1 + |Im z|)⁻³)`.
* `norm_heckeIntegral_le_exp`: exponential decay of the Hecke integral in `Im s`.
* `primitiveCentralCompletion_eq_heckeIntegral`: `Λ*_{g,Δ}` as a Hecke integral.
* `primitiveCentralCompletion_strip_decay`: `|Λ*_{g,Δ}(σ + it)| ≤ C e^{-θ|t|}`
  for `|σ| ≤ 3/4`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the vertical-strip bounds that
  allow the contour shift).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Finset Set MeasureTheory UpperHalfPlane

open scoped ContDiff Topology Interval

/-- Uniform logarithmic scale comparison. For `I^ext = [a_e, a_f]` with `a_e > 0` there are a
threshold `D₀` and a constant `C` (depending on `f, a_e, a_f`) such that for `D ≥ D₀` and every
`y ∈ I^ext`, `|c_f(D, y) - L| ≤ C`, where `L = log D`. -/
theorem logConductor_sub_logScale_le (f : HolomorphicNewform) {ae af : ℝ} (hae : 0 < ae) :
    ∃ D₀ C : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ y ∈ Set.Icc ae af,
      |logConductor f D y - logScale D| ≤ C := by
  let hfun : ℝ → ℝ := fun y => Real.log (Real.sqrt (level f : ℝ) * y / (2 * Real.pi))
  have hcont : ContinuousOn hfun (Set.Icc ae af) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have harg : ContinuousAt (fun z : ℝ => Real.sqrt (level f : ℝ) * z / (2 * Real.pi)) y := by
      exact ((continuous_const.mul continuous_id).div continuous_const
        (fun _ => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)).continuousAt
    refine (Real.continuousAt_log ?_).comp harg
    have hpos : 0 < Real.sqrt (level f : ℝ) * y / (2 * Real.pi) := by
      have hq : 0 < Real.sqrt (level f : ℝ) := by
        rw [Real.sqrt_pos]
        exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) f.one_le_q)
      exact div_pos (mul_pos hq (lt_of_lt_of_le hae hy.1))
          (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    exact ne_of_gt hpos
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc ae af)).exists_bound_of_continuousOn hcont
  refine ⟨1, max B 0, ?_⟩
  intro D hD y hy
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hy0 : 0 < y := lt_of_lt_of_le hae hy.1
  have hpos : 0 < Real.sqrt (level f : ℝ) * D * y / (2 * Real.pi) := by
    have hq : 0 < Real.sqrt (level f : ℝ) := by
      rw [Real.sqrt_pos]
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) f.one_le_q)
    exact div_pos (mul_pos (mul_pos hq hD0) hy0) (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  have hpos2 : 0 < Real.sqrt (level f : ℝ) * y / (2 * Real.pi) := by
    have hq : 0 < Real.sqrt (level f : ℝ) := by
      rw [Real.sqrt_pos]
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) f.one_le_q)
    exact div_pos (mul_pos hq hy0) (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  have hmain : Real.log (conductorScale f D y) - Real.log D = hfun y := by
    unfold conductorScale hfun
    rw [show Real.sqrt (level f : ℝ) * D * y / (2 * Real.pi) =
        (Real.sqrt (level f : ℝ) * y / (2 * Real.pi)) * D by ring]
    rw [Real.log_mul (ne_of_gt hpos2) (ne_of_gt hD0)]
    ring
  rw [logConductor, logScale, hmain]
  exact (hB y hy).trans (le_max_left B 0)

/-! ### The rotated Hecke kernel -/

/-- Hecke's bound for a newform. -/
private lemma newform_norm_le_div_im_rpow (h : HolomorphicNewform) :
    ∃ B, ∀ τ : ℍ, ‖(h.f : ℍ → ℂ) τ‖ ≤ B / τ.im ^ ((h.k : ℤ) / 2 : ℝ) := by
  have : NeZero h.q := ⟨by have := h.one_le_q; omega⟩
  exact CuspFormClass.exists_bound h.f

/-- Exponential decay at `i∞`. -/
private lemma newform_norm_le_exp_of_le_im (h : HolomorphicNewform) :
    ∃ C A : ℝ, ∀ τ : ℍ, A ≤ τ.im → ‖(h.f : ℍ → ℂ) τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  have hO := CuspFormClass.exp_decay_atImInfty (h := (1 : ℝ)) h.f one_pos
    (one_mem_strictPeriods_Gamma0 h.q)
  obtain ⟨C, hC⟩ := hO.bound
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC
  obtain ⟨A, hA⟩ := hC
  refine ⟨C, A, fun τ hτ => ?_⟩
  have := hA τ.im hτ τ rfl
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using this

private lemma newform_differentiableOn_comp_ofComplex (h : HolomorphicNewform) :
    DifferentiableOn ℂ ((h.f : ℍ → ℂ) ∘ ↑ofComplex) {z | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.1 (ModularFormClass.holo h.f)

/-- `Im(i e^w) = e^{Re w} cos(Im w)`. -/
private lemma im_I_mul_exp (w : ℂ) :
    (Complex.I * Complex.exp w).im = Real.exp w.re * Real.cos w.im := by
  simp [Complex.exp_re]

/-- The kernel `w ↦ h(i e^w)` (junk outside the strip `|Im w| < π/2`). -/
noncomputable def rotatedHeckeKernel (h : HolomorphicNewform) (w : ℂ) : ℂ :=
  ((h.f : ℍ → ℂ) ∘ ↑ofComplex) (Complex.I * Complex.exp w)

lemma rotatedHeckeKernel_differentiableAt (h : HolomorphicNewform) {w : ℂ}
    (hw : |w.im| < Real.pi / 2) : DifferentiableAt ℂ (rotatedHeckeKernel h) w := by
  have hpos : 0 < (Complex.I * Complex.exp w).im := by
    rw [im_I_mul_exp]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [neg_abs_le w.im]
    · linarith [le_abs_self w.im]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : DifferentiableAt ℂ ((h.f : ℍ → ℂ) ∘ ↑ofComplex) (Complex.I * Complex.exp w) :=
    (newform_differentiableOn_comp_ofComplex h).differentiableAt (hopen.mem_nhds hpos)
  exact h1.comp w ((differentiableAt_const _).mul Complex.differentiableAt_exp)

lemma rotatedHeckeKernel_ofReal (h : HolomorphicNewform) (u : ℝ) :
    rotatedHeckeKernel h (u : ℂ) = (h.f : ℍ → ℂ) (impExp u) := by
  unfold rotatedHeckeKernel impExp
  have hpos : 0 < (Complex.I * Complex.exp (u : ℂ)).im := by
    rw [im_I_mul_exp]; simp [Real.exp_pos]
  simp only [Function.comp_apply]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  congr 1
  ext
  simp [← Complex.ofReal_exp]

/-- The kernel bound: `|h(i e^{u+iy})| e^{(k/2+3/4)u} ≤ M e^{-(3/4)|u|}` for `|y| ≤ φ₀ < π/2`. -/
lemma exists_norm_rotatedHeckeKernel_mul_exp_le (h : HolomorphicNewform) {φ₀ : ℝ} (hφ0 : 0 ≤ φ₀)
    (hφ : φ₀ < Real.pi / 2) :
    ∃ M, 0 ≤ M ∧ ∀ u y : ℝ, |y| ≤ φ₀ →
      ‖rotatedHeckeKernel h ((u : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp
          (((h.k : ℝ) / 2 + 3 / 4) * u) ≤
        M * Real.exp (-(3 / 4) * |u|) := by
  obtain ⟨B, hB⟩ := newform_norm_le_div_im_rpow h
  obtain ⟨C, A, hCA⟩ := newform_norm_le_exp_of_le_im h
  set κ : ℝ := (h.k : ℝ) / 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set c₀ : ℝ := Real.cos φ₀ with hc₀
  have hc₀pos : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hB0 : 0 ≤ B := by
    have := hB UpperHalfPlane.I
    have hpos : 0 < (UpperHalfPlane.I).im ^ ((h.k : ℤ) / 2 : ℝ) := by
      apply Real.rpow_pos_of_pos; simp
    have := (norm_nonneg _).trans this
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hpos))
  set U₀ : ℝ := max 0 (Real.log ((|A| + 1) / c₀)) with hU₀
  set n : ℕ := h.k + 2 with hn
  set C' : ℝ := max C 0
  set M : ℝ := B * (c₀ ^ κ)⁻¹ * Real.exp (2 * (3 / 4) * U₀) +
    C' * (n.factorial : ℝ) / (2 * Real.pi * c₀) ^ n with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, hM0, fun u y hy => ?_⟩
  set w : ℂ := (u : ℂ) + (y : ℂ) * Complex.I with hw
  have hwre : w.re = u := by simp [hw]
  have hwim : w.im = y := by simp [hw]
  have hcy : c₀ ≤ Real.cos y := by
    rw [← Real.cos_abs y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) hy
  set Y : ℝ := (Complex.I * Complex.exp w).im with hYdef
  have hY : Y = Real.exp u * Real.cos y := by rw [hYdef, im_I_mul_exp, hwre, hwim]
  have hYlow : Real.exp u * c₀ ≤ Y := by
    rw [hY]; exact mul_le_mul_of_nonneg_left hcy (Real.exp_pos u).le
  have hYpos : 0 < Y := lt_of_lt_of_le (mul_pos (Real.exp_pos u) hc₀pos) hYlow
  set τ : ℍ := ⟨Complex.I * Complex.exp w, hYpos⟩ with hτ
  have hK : rotatedHeckeKernel h w = (h.f : ℍ → ℂ) τ := by
    unfold rotatedHeckeKernel
    simp only [Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hYpos]
  have hτim : τ.im = Y := rfl
  rw [hK]
  have hexpk : ((h.k : ℤ) / 2 : ℝ) = κ := by simp [hκ]
  -- the Hecke-bound branch
  have hheck : ‖(h.f : ℍ → ℂ) τ‖ * Real.exp ((κ + 3 / 4) * u) ≤
      B * (c₀ ^ κ)⁻¹ * Real.exp ((3 / 4) * u) := by
    have h1 := hB τ
    rw [hexpk, hτim] at h1
    have hYk : (Real.exp u * c₀) ^ κ ≤ Y ^ κ :=
      Real.rpow_le_rpow (by positivity) hYlow hκ0
    have hsplit : (Real.exp u * c₀) ^ κ = Real.exp (κ * u) * c₀ ^ κ := by
      rw [Real.mul_rpow (Real.exp_pos u).le hc₀pos.le, ← Real.exp_mul, mul_comm u κ]
    have h2 : ‖(h.f : ℍ → ℂ) τ‖ ≤ B / (Real.exp (κ * u) * c₀ ^ κ) := by
      refine h1.trans ?_
      rw [← hsplit]
      exact div_le_div_of_nonneg_left hB0 (by positivity) hYk
    calc ‖(h.f : ℍ → ℂ) τ‖ * Real.exp ((κ + 3 / 4) * u)
        ≤ B / (Real.exp (κ * u) * c₀ ^ κ) * Real.exp ((κ + 3 / 4) * u) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = B * (c₀ ^ κ)⁻¹ * Real.exp ((3 / 4) * u) := by
          rw [show (κ + 3 / 4) * u = κ * u + (3 / 4) * u by ring, Real.exp_add]
          field_simp
  rcases le_or_gt u U₀ with hu | hu
  · -- `u ≤ U₀`
    refine hheck.trans ?_
    have hU0 : 0 ≤ U₀ := le_max_left _ _
    have hexp : Real.exp ((3 / 4) * u) ≤ Real.exp (2 * (3 / 4) * U₀) * Real.exp
        (-(3 / 4) * |u|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rcases le_total 0 u with h0 | h0
      · rw [abs_of_nonneg h0]; nlinarith
      · rw [abs_of_nonpos h0]; nlinarith
    calc B * (c₀ ^ κ)⁻¹ * Real.exp ((3 / 4) * u)
        ≤ B * (c₀ ^ κ)⁻¹ * (Real.exp (2 * (3 / 4) * U₀) * Real.exp (-(3 / 4) * |u|)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = B * (c₀ ^ κ)⁻¹ * Real.exp (2 * (3 / 4) * U₀) * Real.exp (-(3 / 4) * |u|) := by ring
      _ ≤ M * Real.exp (-(3 / 4) * |u|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 0 ≤ C' * (n.factorial : ℝ) / (2 * Real.pi * c₀) ^ n := by positivity
          simp only [hM]; linarith
  · -- `u > U₀`: exponential decay
    have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
    have hAY : A ≤ Y := by
      have h1 : Real.log ((|A| + 1) / c₀) < u := lt_of_le_of_lt (le_max_right _ _) hu
      have h2 : (|A| + 1) / c₀ < Real.exp u := by
        rw [← Real.exp_log (by positivity : 0 < (|A| + 1) / c₀)]
        exact Real.exp_lt_exp.2 h1
      have h3 : |A| + 1 < Real.exp u * c₀ := by rwa [div_lt_iff₀ hc₀pos] at h2
      linarith [le_abs_self A]
    have h1 := hCA τ (by rw [hτim]; exact hAY)
    rw [hτim] at h1
    set x : ℝ := 2 * Real.pi * c₀ * Real.exp u with hx
    have hx0 : 0 < x := by positivity
    have hexpx : Real.exp (-2 * Real.pi * Y) ≤ Real.exp (-x) := by
      apply Real.exp_le_exp.2
      have : x ≤ 2 * Real.pi * Y := by
        rw [hx]
        have := mul_le_mul_of_nonneg_left hYlow (by positivity : (0:ℝ) ≤ 2 * Real.pi)
        nlinarith
      linarith
    have hfact : Real.exp (-x) ≤ (n.factorial : ℝ) / x ^ n := by
      have := Real.pow_div_factorial_le_exp (x := x) hx0.le n
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at this
      calc (Real.exp x)⁻¹ * x ^ n ≤ (Real.exp x)⁻¹ * (Real.exp x * n.factorial) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = n.factorial := by field_simp
    have hxn : x ^ n = (2 * Real.pi * c₀) ^ n * Real.exp (n * u) := by
      rw [hx, mul_pow, ← Real.exp_nat_mul]
    have hbig : ‖(h.f : ℍ → ℂ) τ‖ ≤ C' * ((n.factorial : ℝ) / ((2 * Real.pi * c₀) ^ n *
        Real.exp (n * u))) := by
      rw [← hxn]
      calc ‖(h.f : ℍ → ℂ) τ‖ ≤ C * Real.exp (-2 * Real.pi * Y) := h1
        _ ≤ C' * Real.exp (-2 * Real.pi * Y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ C' * ((n.factorial : ℝ) / x ^ n) :=
          mul_le_mul_of_nonneg_left (hexpx.trans hfact) (le_max_right _ _)
    have hexp2 : Real.exp ((κ + 3 / 4) * u) / Real.exp (n * u) ≤ Real.exp (-(3 / 4) * |u|) := by
      rw [← Real.exp_sub, abs_of_pos hu0]
      apply Real.exp_le_exp.2
      have : κ + 3 / 2 ≤ (n : ℝ) := by
        simp only [hn, hκ]; push_cast; linarith [(Nat.cast_nonneg h.k : (0:ℝ) ≤ h.k)]
      nlinarith
    calc ‖(h.f : ℍ → ℂ) τ‖ * Real.exp ((κ + 3 / 4) * u)
        ≤ C' * ((n.factorial : ℝ) / ((2 * Real.pi * c₀) ^ n * Real.exp (n * u))) *
            Real.exp ((κ + 3 / 4) * u) :=
          mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
      _ = C' * (n.factorial : ℝ) / (2 * Real.pi * c₀) ^ n *
            (Real.exp ((κ + 3 / 4) * u) / Real.exp (n * u)) := by
          field_simp
      _ ≤ C' * (n.factorial : ℝ) / (2 * Real.pi * c₀) ^ n * Real.exp (-(3 / 4) * |u|) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ ≤ M * Real.exp (-(3 / 4) * |u|) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 0 ≤ B * (c₀ ^ κ)⁻¹ * Real.exp (2 * (3 / 4) * U₀) := by positivity
          simp only [hM]; linarith

/-! ### Shifting vertical lines of integration -/

private lemma norm_horizontalIntegral_le_of_strip_bound {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ c ∈ Set.Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) (v : ℝ) :
    ‖∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)‖ ≤
      C * ((1 + |v|) ^ (3 : ℕ))⁻¹ * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro c hc
  rw [Set.uIoc_of_le hab] at hc
  exact hb c ⟨hc.1.le, hc.2⟩ v

private lemma tendsto_horizontalIntegral_zero_of_strip_bound {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ c ∈ Set.Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) :
    Tendsto (fun v : ℝ => ∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => 1 + v) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have ht : Tendsto (fun v : ℝ => ((1 + v) ^ (3 : ℕ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp h1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using (ht.const_mul C).mul_const |b - a|)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  simpa only [abs_of_nonneg hv] using norm_horizontalIntegral_le_of_strip_bound hab hb v

private lemma verticalIntegral_eq_of_strip_bound {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ F z)
    (hb : ∀ c ∈ Set.Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) :
    verticalIntegral a F = verticalIntegral b F := by
  have hc (c : ℝ) (hc : c ∈ Set.Icc a b) :
      Continuous (fun v : ℝ => F ((c : ℂ) + v * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (hd _ (by simpa using hc)).continuousAt.comp
      (f := fun v : ℝ => (c : ℂ) + v * Complex.I) (by fun_prop)
  have hi (c : ℝ) (hcc : c ∈ Set.Icc a b) :
      Integrable (fun v : ℝ => F ((c : ℂ) + v * Complex.I)) := by
    apply (Fourier.integrable_inv_one_add_abs_pow_three.const_mul C).mono'
      (hc c hcc).aestronglyMeasurable
    filter_upwards with v
    exact hb c hcc v
  have htop := tendsto_horizontalIntegral_zero_of_strip_bound hab hb
  have hbot : Tendsto (fun v : ℝ => ∫ c : ℝ in a..b, F ((c : ℂ) + (-v) * Complex.I))
      atTop (𝓝 0) := by
    have hb' : ∀ c ∈ Set.Icc a b, ∀ v : ℝ,
        ‖F (starRingEnd ℂ ((c : ℂ) + v * Complex.I))‖ ≤
          C * ((1 + |v|) ^ (3 : ℕ))⁻¹ := by
      intro c hcc v
      simpa using hb c hcc (-v)
    simpa using tendsto_horizontalIntegral_zero_of_strip_bound
        (F := fun z => F (starRingEnd ℂ z)) hab hb'
  have ha := intervalIntegral_tendsto_integral (hi a ⟨le_rfl, hab⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hbb := intervalIntegral_tendsto_integral (hi b ⟨hab, le_rfl⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hrect (v : ℝ) :
      (∫ c : ℝ in a..b, F ((c : ℂ) + (-v) * Complex.I)) -
      (∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)) +
      Complex.I * (∫ y : ℝ in -v..v, F ((b : ℂ) + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in -v..v, F ((a : ℂ) + y * Complex.I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((a : ℂ) + (-v) * Complex.I) ((b : ℂ) + v * Complex.I) (by
        intro z hz
        apply (hd z _).differentiableWithinAt
        have hh := hz.1
        simpa [Set.uIcc_of_le hab] using hh)
    simpa [smul_eq_mul] using h
  have he := tendsto_nhds_unique
    (((hbot.sub htop).add (hbb.const_mul Complex.I)).sub (ha.const_mul Complex.I))
    (tendsto_const_nhds.congr (fun v => (hrect v).symm))
  simp only [sub_self, zero_add, sub_eq_zero] at he
  have he' := mul_left_cancel₀ Complex.I_ne_zero he
  unfold verticalIntegral
  rw [he']

/-- `e^{-(3/4)|v|} ≤ 64 (1+|v|)^{-3}`. -/
lemma exp_neg_abs_le_inv_one_add_abs_pow_three (v : ℝ) :
    Real.exp (-(3 / 4) * |v|) ≤ 64 * ((1 + |v|) ^ 3)⁻¹ := by
  set x : ℝ := (3 / 4) * (1 + |v|)
  have hx : 0 ≤ x := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := x) hx 3
  have h3 : Real.exp (3 / 4) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (3 / 4) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  have hex : Real.exp x = Real.exp (3 / 4) * Real.exp ((3 / 4) * |v|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < (1 + |v|) ^ 3 := by positivity
  rw [show -(3 / 4 : ℝ) * |v| = -((3 / 4) * |v|) by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  have hE := Real.exp_pos ((3 / 4) * |v|)
  rw [inv_mul_eq_div, div_le_iff₀ hE]
  have : (1 + |v|) ^ 3 = (64 / 27) * x ^ 3 := by simp only [x]; ring
  rw [this]
  nlinarith [Real.exp_pos (3 / 4 : ℝ)]

/-- The rotated contour: for `Re s = k/2 + 3/4` and `|φ| < π/2`,
`∫ h(i e^u) e^{su} du = ∫ h(i e^{u+iφ}) e^{s(u+iφ)} du`. -/
private lemma heckeIntegral_rotate (h : HolomorphicNewform) {s : ℂ}
    (hs : s.re = (h.k : ℝ) / 2 + 3 / 4)
    {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    ∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) * Complex.exp (s * u) =
      ∫ u : ℝ, rotatedHeckeKernel h ((u : ℂ) + (φ : ℂ) * Complex.I) *
        Complex.exp (s * ((u : ℂ) + (φ : ℂ) * Complex.I)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_rotatedHeckeKernel_mul_exp_le h (abs_nonneg φ) hφ
  set F : ℂ → ℂ := fun w => rotatedHeckeKernel h (-Complex.I * w) * Complex.exp
      (s * (-Complex.I * w)) with hF
  have hd : ∀ z : ℂ, |z.re| ≤ |φ| → DifferentiableAt ℂ F z := by
    intro z hz
    have him : |(-Complex.I * z).im| < Real.pi / 2 := by
      have : (-Complex.I * z).im = -z.re := by simp
      rw [this, abs_neg]; linarith
    have h1 : DifferentiableAt ℂ (fun w => rotatedHeckeKernel h (-Complex.I * w)) z :=
      (rotatedHeckeKernel_differentiableAt h him).comp z
          ((differentiableAt_const _).mul differentiableAt_id)
    exact h1.mul (by fun_prop)
  have hbd : ∀ c : ℝ, |c| ≤ |φ| → ∀ v : ℝ, ‖F ((c : ℂ) + v * Complex.I)‖ ≤
      (64 * M * Real.exp (|s.im| * |φ|)) * ((1 + |v|) ^ (3 : ℕ))⁻¹ := by
    intro c hc v
    have hw : -Complex.I * ((c : ℂ) + v * Complex.I) = (v : ℂ) + ((-c : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    simp only [hF, hw]
    rw [norm_mul, Complex.norm_exp]
    have hre : (s * ((v : ℂ) + ((-c : ℝ) : ℂ) * Complex.I)).re = s.re * v + s.im * c := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_add, hs]
    have hk := hM v (-c) (by rw [abs_neg]; exact hc)
    have hc2 : Real.exp (s.im * c) ≤ Real.exp (|s.im| * |φ|) := by
      apply Real.exp_le_exp.2
      calc s.im * c ≤ |s.im * c| := le_abs_self _
        _ = |s.im| * |c| := abs_mul _ _
        _ ≤ |s.im| * |φ| := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    have hcub := exp_neg_abs_le_inv_one_add_abs_pow_three v
    calc ‖rotatedHeckeKernel h ((v : ℂ) + ((-c : ℝ) : ℂ) * Complex.I)‖ *
          (Real.exp (((h.k : ℝ) / 2 + 3 / 4) * v) * Real.exp (s.im * c))
        = (‖rotatedHeckeKernel h ((v : ℂ) + ((-c : ℝ) : ℂ) * Complex.I)‖ *
            Real.exp (((h.k : ℝ) / 2 + 3 / 4) * v)) * Real.exp (s.im * c) := by ring
      _ ≤ (M * Real.exp (-(3 / 4) * |v|)) * Real.exp (|s.im| * |φ|) :=
          mul_le_mul hk hc2 (Real.exp_pos _).le (by positivity)
      _ ≤ (M * (64 * ((1 + |v|) ^ 3)⁻¹)) * Real.exp (|s.im| * |φ|) := by gcongr
      _ = (64 * M * Real.exp (|s.im| * |φ|)) * ((1 + |v|) ^ (3 : ℕ))⁻¹ := by ring
  have hshift : verticalIntegral 0 F = verticalIntegral (-φ) F := by
    rcases le_total 0 φ with h0 | h0
    · symm
      apply verticalIntegral_eq_of_strip_bound (by linarith)
      · intro z hz; apply hd; rw [abs_le, abs_of_nonneg h0]; constructor <;> linarith [hz.1, hz.2]
      · intro c hc v; apply hbd; rw [abs_le, abs_of_nonneg h0]; constructor <;> linarith [hc.1,
          hc.2]
    · apply verticalIntegral_eq_of_strip_bound (by linarith)
      · intro z hz; apply hd; rw [abs_le, abs_of_nonpos h0]; constructor <;> linarith [hz.1, hz.2]
      · intro c hc v; apply hbd; rw [abs_le, abs_of_nonpos h0]; constructor <;> linarith [hc.1,
          hc.2]
  unfold verticalIntegral at hshift
  have h2 := mul_left_cancel₀ (by simp) hshift
  have e1 : ∀ v : ℝ, F (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) = rotatedHeckeKernel h (v : ℂ) *
      Complex.exp (s * v) := by
    intro v
    simp only [hF]
    have : -Complex.I * (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) = (v : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this]
  have e2 : ∀ v : ℝ, F (((-φ : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
      rotatedHeckeKernel h ((v : ℂ) + (φ : ℂ) * Complex.I) * Complex.exp
          (s * ((v : ℂ) + (φ : ℂ) * Complex.I)) := by
    intro v
    simp only [hF]
    have : -Complex.I * (((-φ : ℝ) : ℂ) + (v : ℂ) * Complex.I) = (v : ℂ) + (φ : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this]
  simp only [e1, e2] at h2
  exact h2

/-- The Hecke integral on `Re s = k/2 + 3/4` decays like `e^{-θ|Im s|}` for `0 ≤ θ < π/2`. -/
lemma norm_heckeIntegral_le_exp (h : HolomorphicNewform) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.pi / 2) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = (h.k : ℝ) / 2 + 3 / 4 →
      ‖∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) * Complex.exp (s * u)‖ ≤ C * Real.exp
          (-θ * |s.im|) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_rotatedHeckeKernel_mul_exp_le h hθ0 hθ
  set J : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 3)⁻¹
  refine ⟨64 * M * J, fun s hsre => ?_⟩
  set t := s.im
  set φ : ℝ := if 0 ≤ t then θ else -θ with hφdef
  have hφabs : |φ| = θ := by
    simp only [hφdef]; split_ifs <;> simp [abs_of_nonneg hθ0]
  have htφ : -(t * φ) = -θ * |t| := by
    simp only [hφdef]
    split_ifs with ht
    · rw [abs_of_nonneg ht]; ring
    · rw [abs_of_neg (not_le.1 ht)]; ring
  have hφlt : |φ| < Real.pi / 2 := by rw [hφabs]; exact hθ
  rw [heckeIntegral_rotate h hsre hφlt]
  have hint : ‖∫ u : ℝ, rotatedHeckeKernel h ((u : ℂ) + (φ : ℂ) * Complex.I) *
      Complex.exp (s * ((u : ℂ) + (φ : ℂ) * Complex.I))‖ ≤
      ∫ u : ℝ, (64 * M * Real.exp (-θ * |t|)) * ((1 + |u|) ^ 3)⁻¹ := by
    apply MeasureTheory.norm_integral_le_of_norm_le
      (Fourier.integrable_inv_one_add_abs_pow_three.const_mul _)
    filter_upwards with u
    rw [norm_mul, Complex.norm_exp]
    have hre : (s * ((u : ℂ) + (φ : ℂ) * Complex.I)).re = s.re * u - s.im * φ := by
      simp [Complex.mul_re]
    rw [hre, hsre, sub_eq_add_neg, Real.exp_add, htφ]
    have hk' := hM u φ (le_of_eq hφabs)
    have hcub := exp_neg_abs_le_inv_one_add_abs_pow_three u
    calc ‖rotatedHeckeKernel h ((u : ℂ) + (φ : ℂ) * Complex.I)‖ *
          (Real.exp (((h.k : ℝ) / 2 + 3 / 4) * u) * Real.exp (-θ * |t|))
        = (‖rotatedHeckeKernel h ((u : ℂ) + (φ : ℂ) * Complex.I)‖ *
            Real.exp (((h.k : ℝ) / 2 + 3 / 4) * u)) * Real.exp (-θ * |t|) := by ring
      _ ≤ (M * Real.exp (-(3 / 4) * |u|)) * Real.exp (-θ * |t|) :=
          mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le
      _ ≤ (M * (64 * ((1 + |u|) ^ 3)⁻¹)) * Real.exp (-θ * |t|) := by gcongr
      _ = (64 * M * Real.exp (-θ * |t|)) * ((1 + |u|) ^ 3)⁻¹ := by ring
  rw [MeasureTheory.integral_const_mul] at hint
  calc _ ≤ 64 * M * Real.exp (-θ * |t|) * J := hint
    _ = 64 * M * J * Real.exp (-θ * |t|) := by ring

/-- `Λ*_{g,Δ}(z) = c q^{z/2} ∫ h(i e^u) e^{(k/2+z)u} du` in terms of the kernel
`rotatedHeckeKernel`. -/
lemma primitiveCentralCompletion_eq_heckeIntegral (g : HolomorphicNewform) (Δ : ℤ) (z : ℂ) :
    primitiveCentralCompletion g Δ z =
      (((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)) *
        ((level (primitiveTwist g Δ) : ℕ) : ℂ) ^ (z / 2) *
        ∫ u : ℝ, rotatedHeckeKernel (primitiveTwist g Δ) (u : ℂ) * Complex.exp
            (((weight g : ℂ) / 2 + z) * u) := by
  unfold primitiveCentralCompletion
  simp only []
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [rotatedHeckeKernel_ofReal]

/-- The edge bound on `Re z = 3/4`: `|Λ*(3/4 + it)| ≤ C e^{-θ|t|}` for `0 ≤ θ < π/2`. -/
private lemma norm_primitiveCentralCompletion_edge_le (g : HolomorphicNewform) (Δ : ℤ) {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hθ : θ < Real.pi / 2) :
    ∃ C : ℝ, ∀ t : ℝ,
      ‖primitiveCentralCompletion g Δ ((3 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.exp (-θ * |t|) := by
  set h := primitiveTwist g Δ with hh
  have hk : h.k = g.k := k_primitiveTwist g Δ
  obtain ⟨C₀, hC₀⟩ := norm_heckeIntegral_le_exp h hθ0 hθ
  set c : ℂ := ((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)
  have hq : 0 < level h := by have := h.one_le_q; simp [level]; omega
  refine ⟨‖c‖ * (level h : ℝ) ^ (3 / 8 : ℝ) * C₀, fun t => ?_⟩
  set z : ℂ := (3 / 4 : ℂ) + (t : ℂ) * Complex.I
  set s : ℂ := (weight g : ℂ) / 2 + z with hsdef
  have hsre : s.re = (h.k : ℝ) / 2 + 3 / 4 := by
    simp [hsdef, z, weight, hk]
  have hsim : s.im = t := by simp [hsdef, z]
  rw [primitiveCentralCompletion_eq_heckeIntegral, norm_mul, norm_mul]
  have hqn : ‖((level h : ℕ) : ℂ) ^ (z / 2)‖ = (level h : ℝ) ^ (3 / 8 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hq]
    congr 1
    simp [z]; norm_num
  rw [hqn]
  have := hC₀ s hsre
  rw [hsim] at this
  calc ‖c‖ * (level h : ℝ) ^ (3 / 8 : ℝ) * ‖∫ u : ℝ, rotatedHeckeKernel h (u : ℂ) *
      Complex.exp (s * u)‖
      ≤ ‖c‖ * (level h : ℝ) ^ (3 / 8 : ℝ) * (C₀ * Real.exp (-θ * |t|)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- Phragmén–Lindelöf on the strip `|Re z| ≤ 3/4` for `Λ*(z) e^{-iεθz}`. -/
private lemma primitiveCentralCompletion_strip_bounded
    (g : HolomorphicNewform) {Δ : ℤ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) (ε : ℝ)
        (hε : |ε| = 1) :
    ∃ C : ℝ, ∀ z : ℂ, -(3 / 4) ≤ z.re → z.re ≤ 3 / 4 →
      ‖primitiveCentralCompletion g Δ z * Complex.exp (-(ε * θ : ℝ) * Complex.I * z)‖ ≤ C := by
  set L := primitiveCentralCompletion g Δ with hLdef
  obtain ⟨C₁, hC₁⟩ := norm_primitiveCentralCompletion_edge_le g Δ hθ0 hθ
  have hFE := primitiveCentralCompletion_eq_primitiveRootNumber_mul g Δ
  set ρ := primitiveRootNumber g Δ
  set F : ℂ → ℂ := fun z => L z * Complex.exp (-(ε * θ : ℝ) * Complex.I * z) with hF
  have hFn : ∀ z : ℂ, ‖F z‖ = ‖L z‖ * Real.exp (ε * θ * z.im) := by
    intro z
    simp only [hF, norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have hεθ : ∀ y : ℝ, Real.exp (-θ * |y|) * Real.exp (ε * θ * y) ≤ 1 := by
    intro y
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have : ε * y ≤ |y| := by
      calc ε * y ≤ |ε * y| := le_abs_self _
        _ = |y| := by rw [abs_mul, hε, one_mul]
    nlinarith
  refine ⟨max C₁ (‖ρ‖ * C₁), fun z hz1 hz2 => ?_⟩
  have hdiff : Differentiable ℂ F :=
    (differentiable_primitiveCentralCompletion g Δ).mul (by fun_prop)
  obtain ⟨_, hord⟩ := entireOrderAtMostOne_primitiveCentralCompletion g Δ
  obtain ⟨K, hK⟩ := hord 1 one_pos
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have := hK 0
    have : K * Real.exp (K * ‖(0 : ℂ)‖ ^ (1 + 1 : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) (Real.exp_pos _)
    linarith [norm_nonneg (L 0)]
  have hedge_r : ∀ w : ℂ, w.re = 3 / 4 → ‖F w‖ ≤ max C₁ (‖ρ‖ * C₁) := by
    intro w hw
    have hw' : w = (3 / 4 : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hFn]
    have := hC₁ w.im
    rw [← hw'] at this
    have hC₁0 : 0 ≤ C₁ := by
      rcases le_or_gt 0 C₁ with h' | h'
      · exact h'
      · nlinarith [Real.exp_pos (-θ * |w.im|), norm_nonneg (L w)]
    calc ‖L w‖ * Real.exp (ε * θ * w.im)
        ≤ C₁ * Real.exp (-θ * |w.im|) * Real.exp (ε * θ * w.im) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = C₁ * (Real.exp (-θ * |w.im|) * Real.exp (ε * θ * w.im)) := by ring
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (hεθ _) hC₁0
      _ ≤ max C₁ (‖ρ‖ * C₁) := by rw [mul_one]; exact le_max_left _ _
  have hedge_l : ∀ w : ℂ, w.re = -(3 / 4) → ‖F w‖ ≤ max C₁ (‖ρ‖ * C₁) := by
    intro w hw
    have hw' : -w = (3 / 4 : ℂ) + ((-w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hFn, show L w = ρ * L (-w) from hFE w]
    have := hC₁ (-w.im)
    rw [← hw', abs_neg] at this
    have hC₁0 : 0 ≤ C₁ := by
      rcases le_or_gt 0 C₁ with h' | h'
      · exact h'
      · nlinarith [Real.exp_pos (-θ * |w.im|), norm_nonneg (L (-w))]
    rw [norm_mul]
    calc ‖ρ‖ * ‖L (-w)‖ * Real.exp (ε * θ * w.im)
        ≤ ‖ρ‖ * (C₁ * Real.exp (-θ * |w.im|)) * Real.exp (ε * θ * w.im) := by gcongr
      _ = ‖ρ‖ * C₁ * (Real.exp (-θ * |w.im|) * Real.exp (ε * θ * w.im)) := by ring
      _ ≤ ‖ρ‖ * C₁ * 1 := mul_le_mul_of_nonneg_left (hεθ _) (by positivity)
      _ ≤ max C₁ (‖ρ‖ * C₁) := by rw [mul_one]; exact le_max_right _ _
  -- the growth condition
  have hgrowth : ∃ c < Real.pi / (3 / 4 - -(3 / 4)), ∃ B,
      F =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-(3 / 4)) (3 / 4))]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, ?_, 6 * K + θ, ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith [Real.pi_gt_three]
    · apply Asymptotics.IsBigO.of_bound K
      rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun w hw => ?_
      have hwre : |w.re| ≤ 3 / 4 := abs_le.2 ⟨hw.1.le, hw.2.le⟩
      rw [hFn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hn : ‖w‖ ≤ 1 + |w.im| := by
        calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
          _ ≤ 1 + |w.im| := by linarith
      have hL := hK w
      have hsq : ‖w‖ ^ (1 + 1 : ℝ) ≤ (1 + |w.im|) ^ 2 := by
        rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hexp2 : (1 + |w.im|) ^ 2 ≤ 6 * Real.exp |w.im| := by
        have h1 := Real.pow_div_factorial_le_exp (x := 1 + |w.im|) (by positivity) 2
        have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hfac, div_le_iff₀ (by norm_num)] at h1
        have : Real.exp (1 + |w.im|) = Real.exp 1 * Real.exp |w.im| := Real.exp_add _ _
        have he := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos |w.im|]
      have hlin : ε * θ * w.im ≤ θ * Real.exp |w.im| := by
        have h1 : ε * θ * w.im ≤ θ * |w.im| := by
          have : ε * w.im ≤ |w.im| := by
            calc ε * w.im ≤ |ε * w.im| := le_abs_self _
              _ = |w.im| := by rw [abs_mul, hε, one_mul]
          nlinarith
        have h2 : |w.im| ≤ Real.exp |w.im| := by
          linarith [Real.add_one_le_exp |w.im|]
        nlinarith
      calc ‖L w‖ * Real.exp (ε * θ * w.im)
          ≤ K * Real.exp (K * ‖w‖ ^ (1 + 1 : ℝ)) * Real.exp (ε * θ * w.im) :=
            mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
        _ = K * Real.exp (K * ‖w‖ ^ (1 + 1 : ℝ) + ε * θ * w.im) := by
            rw [Real.exp_add]; ring
        _ ≤ K * Real.exp ((6 * K + θ) * Real.exp (1 * |w.im|)) := by
            apply mul_le_mul_of_nonneg_left _ hK0
            apply Real.exp_le_exp.2
            rw [one_mul]
            have : K * ‖w‖ ^ (1 + 1 : ℝ) ≤ K * (6 * Real.exp |w.im|) :=
              mul_le_mul_of_nonneg_left (hsq.trans hexp2) hK0
            nlinarith
  change ‖F z‖ ≤ _
  exact PhragmenLindelof.vertical_strip (f := F) hdiff.diffContOnCl hgrowth hedge_l hedge_r
    hz1 hz2

/-- **Strip decay of the completed function.** For `Δ` fundamental and `0 < θ < π/2` there is
`C` (depending on `f, Δ, θ`) with `|Λ*_{f,Δ}(σ + it)| ≤ C e^{-θ|t|}` for all `|σ| ≤ 3/4` and real
`t`. -/
theorem primitiveCentralCompletion_strip_decay (f : HolomorphicNewform)
    {Δ : ℤ} {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ C : ℝ, ∀ σ t : ℝ, |σ| ≤ 3 / 4 →
      ‖primitiveCentralCompletion f Δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.exp (-θ * |t|) := by
  obtain ⟨Cp, hCp⟩ := primitiveCentralCompletion_strip_bounded f hθ0.le hθ 1 (by simp)
  obtain ⟨Cm, hCm⟩ := primitiveCentralCompletion_strip_bounded f hθ0.le hθ (-1) (by simp)
  refine ⟨max Cp Cm, fun σ t hσ => ?_⟩
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have h1 : -(3 / 4) ≤ z.re := by rw [hzre]; linarith [neg_abs_le σ]
  have h2 : z.re ≤ 3 / 4 := by rw [hzre]; linarith [le_abs_self σ]
  have hn : ∀ ε : ℝ, ‖Complex.exp (-(ε * θ : ℝ) * Complex.I * z)‖ = Real.exp (ε * θ * t) := by
    intro ε
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, z]
  rcases le_total 0 t with ht | ht
  · have := hCp z h1 h2
    rw [norm_mul, hn] at this
    rw [abs_of_nonneg ht]
    have hE : Real.exp (-θ * t) * Real.exp (1 * θ * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖primitiveCentralCompletion f Δ z‖
        = ‖primitiveCentralCompletion f Δ z‖ * Real.exp (1 * θ * t) * Real.exp (-θ * t) := by
          rw [mul_assoc, mul_comm (Real.exp (1 * θ * t)), hE, mul_one]
      _ ≤ Cp * Real.exp (-θ * t) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ max Cp Cm * Real.exp (-θ * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have := hCm z h1 h2
    rw [norm_mul, hn] at this
    rw [abs_of_nonpos ht]
    have hE : Real.exp (-θ * -t) * Real.exp (-1 * θ * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖primitiveCentralCompletion f Δ z‖
        = ‖primitiveCentralCompletion f Δ z‖ * Real.exp (-1 * θ * t) * Real.exp (-θ * -t) := by
          rw [mul_assoc, mul_comm (Real.exp (-1 * θ * t)), hE, mul_one]
      _ ≤ Cm * Real.exp (-θ * -t) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ max Cp Cm * Real.exp (-θ * -t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end AnalyticRankExpDecay
