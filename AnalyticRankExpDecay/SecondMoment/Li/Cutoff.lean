module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.MellinInversion

import AnalyticRankExpDecay.Analysis.Mellin.Decay

/-!
# The Li cutoff and the Mellin transforms of compactly supported smooth functions

The fixed dyadic cutoff `G = liCutoff` of Li's second moment, in the product
form `G(x) = r(4x - 3) (1 - r(2x - 3))` with `r = Real.smoothTransition`, equals
`r(4x - 3) - r(2x - 3)`; hence `0 ≤ G ≤ 1`, `G` vanishes off `[3/4, 2]`, `G(x) + G(x/2) = 1` on
`[1, 3]`, and `G` is `C^∞`. The companion cutoff `V = liCompanionCutoff` satisfies `0 ≤ V ≤ 3`
and `V = 1` on the support of `G`, so `G V = G`.

For a smooth `f : ℝ → ℂ` vanishing off `[α, β] ⊂ (0, ∞)` the Mellin transform converges and is
entire, and the Mellin derivation `θ f (x) = x f'(x)` satisfies `𝔐(θ f)(s) = -s 𝔐f(s)`. Iterating
it gives `‖𝔐f(s)‖ ≤ C (1 + |Im s|)^{-n}` uniformly for `Re s` in a compact interval, so `𝔐f` is
integrable on every vertical line and Mellin inversion holds in the `verticalIntegral`
normalization. These results are then specialized to `G`. Finally, `G(x) + G(x/2) = 1` on
`[1, 3]` telescopes to the dyadic partition of unity `∑_{j ≥ 0} G(x / 2^j) = 1` for `x ≥ 1`, which
lets a series `∑_n f(n)` be split into dyadic blocks.

## Main results

* `liCutoff_eq_sub`, `liCutoff_nonneg`, `liCutoff_le_one`, `liCutoff_eq_zero_of_le`,
  `liCutoff_eq_zero_of_ge`, `liCutoff_add_half`, `liCutoff_contDiff`: the basic properties of `G`.
* `liCompanionCutoff_eq_one`, `liCutoff_mul_companion`: `V = 1` on `[3/4, 2]` and `G V = G`.
* `liCutoff_dyadic_hasSum`: `∑_{j ≥ 0} G(x / 2^j) = 1` for `x ≥ 1`; `liCutoff_dyadic_tsum`
  splits a summable series into dyadic blocks.
* `mellin_mellinTheta_iterate`: `𝔐(θ^[n] f)(s) = (-s)^n 𝔐f(s)`.
* `mellin_decay_of_vanish`: `‖𝔐f(s)‖ ≤ C (1 + |Im s|)^{-n}` on vertical strips.
* `mellin_inversion_of_vanish`: Mellin inversion on every vertical line.
* `liCutoff_mellin_differentiable`, `liCutoff_mellin_decay`, `liCutoff_mellin_inversion`: the
  same for `G`; `liCutoffMellin_decay` and `liCutoffMellin_inversion`: the decay bound
  `C (1 + |τ|)^{-4}` and Mellin inversion on the strip `0 ≤ σ ≤ 3`.
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics

open scoped Topology ContDiff

namespace AnalyticRankExpDecay

/-! ### The Li cutoff -/

/-- The product form of the cutoff agrees with the difference form. -/
theorem liCutoff_eq_sub (x : ℝ) :
    liCutoff x = Real.smoothTransition (4 * x - 3) - Real.smoothTransition (2 * x - 3) := by
  dsimp only [liCutoff]
  by_cases hx : 2 * x - 3 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hx]
    ring
  · rw [Real.smoothTransition.one_of_one_le (x := 4 * x - 3) (by linarith)]
    ring

theorem liCutoff_nonneg (x : ℝ) : 0 ≤ liCutoff x := by
  dsimp only [liCutoff]
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))

theorem liCutoff_le_one (x : ℝ) : liCutoff x ≤ 1 := by
  rw [liCutoff_eq_sub]
  linarith [Real.smoothTransition.le_one (4 * x - 3), Real.smoothTransition.nonneg (2 * x - 3)]

theorem liCutoff_eq_zero_of_le {x : ℝ} (hx : x ≤ 3 / 4) : liCutoff x = 0 := by
  rw [liCutoff_eq_sub, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem liCutoff_eq_zero_of_ge {x : ℝ} (hx : 2 ≤ x) : liCutoff x = 0 := by
  rw [liCutoff_eq_sub, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem liCutoff_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (3 / 4 : ℝ) 2) : liCutoff x = 0 := by
  rcases le_or_gt x (3 / 4) with h | h
  · exact liCutoff_eq_zero_of_le h
  · exact liCutoff_eq_zero_of_ge (le_of_not_gt fun h' => hx ⟨h.le, h'.le⟩)

/-- `G(x) + G(x/2) = 1` on `[1, 3]`. -/
theorem liCutoff_add_half {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 3) :
    liCutoff x + liCutoff (x / 2) = 1 := by
  rw [liCutoff_eq_sub, liCutoff_eq_sub]
  have h1 : 4 * (x / 2) - 3 = 2 * x - 3 := by ring
  have h2 : 2 * (x / 2) - 3 = x - 3 := by ring
  rw [h1, h2, Real.smoothTransition.one_of_one_le (x := 4 * x - 3) (by linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (x := x - 3) (by linarith [hx.2])]
  ring

theorem liCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n liCutoff := by
  have h : liCutoff = fun x =>
      Real.smoothTransition (4 * x - 3) - Real.smoothTransition (2 * x - 3) :=
    funext liCutoff_eq_sub
  have hr : ∀ c : ℝ, ContDiff ℝ n (fun x : ℝ => Real.smoothTransition (c * x - 3)) := fun c =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  rw [h]
  exact (hr 4).sub (hr 2)

theorem liCutoff_continuous : Continuous liCutoff :=
  (liCutoff_contDiff (n := 0)).continuous

/-- The complexified cutoff is `C^∞`. -/
theorem liCutoff_complex_contDiff : ContDiff ℝ ∞ (fun x : ℝ => (liCutoff x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp liCutoff_contDiff

/-! ### The companion cutoff -/

theorem liCompanionCutoff_nonneg (x : ℝ) : 0 ≤ liCompanionCutoff x :=
  add_nonneg (add_nonneg (liCutoff_nonneg _) (liCutoff_nonneg _)) (liCutoff_nonneg _)

theorem liCompanionCutoff_le_three (x : ℝ) : liCompanionCutoff x ≤ 3 := by
  unfold liCompanionCutoff
  linarith [liCutoff_le_one (2 * x), liCutoff_le_one x, liCutoff_le_one (x / 2)]

/-- `V = 1` on the support `[3/4, 2]` of `G`. -/
theorem liCompanionCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) 2) :
    liCompanionCutoff x = 1 := by
  unfold liCompanionCutoff
  by_cases hx1 : x ≤ 1
  · have hpart := liCutoff_add_half (x := 2 * x) ⟨by linarith [hx.1], by linarith⟩
    have hhalf : liCutoff (x / 2) = 0 := liCutoff_eq_zero_of_le (by linarith)
    have he : 2 * x / 2 = x := by ring
    rw [he] at hpart
    rw [hhalf, add_zero, hpart]
  · have hz : liCutoff (2 * x) = 0 := liCutoff_eq_zero_of_ge (by linarith)
    rw [hz, zero_add]
    exact liCutoff_add_half ⟨by linarith, by linarith [hx.2]⟩

/-- `G = G · V` everywhere. -/
theorem liCutoff_mul_companion (x : ℝ) : liCutoff x * liCompanionCutoff x = liCutoff x := by
  by_cases hx : x ∈ Icc (3 / 4 : ℝ) 2
  · rw [liCompanionCutoff_eq_one hx, mul_one]
  · rw [liCutoff_eq_zero_of_notMem hx, zero_mul]

/-! ### Mellin transforms of smooth functions with compact support in `(0, ∞)` -/

section CompactMellin

variable {f : ℝ → ℂ} {α β : ℝ}

/-- A function vanishing off `[α, β]` has vanishing derivative off `[α, β]`. -/
theorem deriv_eq_zero_of_vanish (hz : ∀ x ∉ Icc α β, f x = 0) {x : ℝ} (hx : x ∉ Icc α β) :
    deriv f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using hz y hy
  rw [h.deriv_eq]
  simp

/-- A continuous function vanishing off `[α, β]` is bounded. -/
theorem exists_norm_le_of_eq_zero_of_not_mem (hf : Continuous f) (hz : ∀ x ∉ Icc α β, f x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc α β
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [hz x hx, norm_zero]
    exact le_max_right _ _

/-- The Mellin transform of a function vanishing off `[α, β] ⊂ (0, ∞)` is an integral over
`[α, β]`. -/
theorem mellin_eq_intervalIntegral_of_vanish (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (s : ℂ) :
    mellin f s = ∫ x in α..β, (x : ℂ) ^ (s - 1) * f x := by
  rw [mellin, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Icc α β) (t := Ioi 0) measurableSet_Ioi
      (fun x hx => lt_of_lt_of_le hα hx.1) (fun x hx => by simp [hz x hx.2])]
  simp only [smul_eq_mul]

private theorem hasDerivAt_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hx)).hasDerivAt.comp_ofReal

private theorem continuousOn_ofReal_cpow (c : ℂ) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hx =>
    (hasDerivAt_ofReal_cpow_of_pos hx c).continuousAt

/-- Integration by parts: `𝔐(x f'(x))(s) = -s 𝔐f(s)` for `f` of class `C¹` vanishing off
`[α, β] ⊂ (0, ∞)`. -/
theorem mellin_mul_deriv_of_vanish (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hα : 0 < α) (hab : α ≤ β) (hz : ∀ x ∉ Icc α β, f x = 0) (s : ℂ) :
    mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s := by
  have hα2 : 0 < α / 2 := by positivity
  have hab2 : α / 2 ≤ 2 * β := by linarith
  have hsub : Icc α β ⊆ Icc (α / 2) (2 * β) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz2 : ∀ x ∉ Icc (α / 2) (2 * β), f x = 0 := fun x hx => hz x (fun h => hx (hsub h))
  have hzd : ∀ x ∉ Icc (α / 2) (2 * β), (x : ℂ) * deriv f x = 0 := fun x hx => by
    rw [deriv_eq_zero_of_vanish hz2 hx, mul_zero]
  rw [mellin_eq_intervalIntegral_of_vanish hα2 hab2 hzd,
    mellin_eq_intervalIntegral_of_vanish hα2 hab2 hz2]
  have hpos : ∀ x ∈ uIcc (α / 2) (2 * β), 0 < x := fun x hx => by
    rw [uIcc_of_le hab2] at hx
    linarith [hx.1]
  have hsubI : uIcc (α / 2) (2 * β) ⊆ Ioi 0 := fun x hx => hpos x hx
  have hderiv : ∀ x ∈ uIcc (α / 2) (2 * β), HasDerivAt (fun y : ℝ => (y : ℂ) ^ s * f y)
      (s * (x : ℂ) ^ (s - 1) * f x + (x : ℂ) ^ s * deriv f x) x := fun x hx =>
    (hasDerivAt_ofReal_cpow_of_pos (hpos x hx) s).mul (hd x).hasDerivAt
  have hc1 : ContinuousOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1) * f x) (uIcc (α / 2) (2 * β)) :=
    (continuousOn_const.mul ((continuousOn_ofReal_cpow (s - 1)).mono hsubI)).mul
      hd.continuous.continuousOn
  have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s * deriv f x) (uIcc (α / 2) (2 * β)) :=
    ((continuousOn_ofReal_cpow s).mono hsubI).mul hc.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc1.add hc2).intervalIntegrable)
  have hb1 : f (2 * β) = 0 := hz _ (fun h => by linarith [h.2, hα.trans_le hab])
  have hb0 : f (α / 2) = 0 := hz _ (fun h => by linarith [h.1])
  rw [hb1, hb0, mul_zero, mul_zero, sub_zero,
    intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable] at hFTC
  have he1 : (∫ x in α / 2..2 * β, s * (x : ℂ) ^ (s - 1) * f x) =
      s * ∫ x in α / 2..2 * β, (x : ℂ) ^ (s - 1) * f x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  have he2 : (∫ x in α / 2..2 * β, (x : ℂ) ^ (s - 1) * ((x : ℂ) * deriv f x)) =
      ∫ x in α / 2..2 * β, (x : ℂ) ^ s * deriv f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x hx).ne'
    simp only
    rw [← mul_assoc, Complex.cpow_sub _ _ hx0, Complex.cpow_one, div_mul_cancel₀ _ hx0]
  rw [he2]
  rw [he1] at hFTC
  linear_combination hFTC

/-- The Mellin derivation `θ f (x) = x f'(x)`. -/
noncomputable def mellinTheta (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * deriv f x

theorem mellinTheta_contDiff (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mellinTheta f) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact h1.mul (contDiff_infty_iff_deriv.1 hf).2

theorem mellinTheta_vanish (hz : ∀ x ∉ Icc α β, f x = 0) :
    ∀ x ∉ Icc α β, mellinTheta f x = 0 := fun x hx => by
  simp only [mellinTheta, deriv_eq_zero_of_vanish hz hx, mul_zero]

theorem mellinTheta_iterate_spec (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∉ Icc α β, f x = 0) (n : ℕ) :
    ContDiff ℝ ∞ (mellinTheta^[n] f) ∧ ∀ x ∉ Icc α β, (mellinTheta^[n] f) x = 0 := by
  induction n with
  | zero => exact ⟨hf, hz⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨mellinTheta_contDiff ih.1, mellinTheta_vanish ih.2⟩

theorem mellin_mellinTheta (hf : ContDiff ℝ ∞ f) (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (s : ℂ) :
    mellin (mellinTheta f) s = -s * mellin f s := by
  have h := contDiff_infty_iff_deriv.1 hf
  exact mellin_mul_deriv_of_vanish h.1 h.2.continuous hα hab hz s

theorem mellin_mellinTheta_iterate (hf : ContDiff ℝ ∞ f) (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (n : ℕ) (s : ℂ) :
    mellin (mellinTheta^[n] f) s = (-s) ^ n * mellin f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := mellinTheta_iterate_spec hf hz n
    rw [Function.iterate_succ_apply', mellin_mellinTheta h1 hα hab h2, ih, pow_succ]
    ring

/-- The trivial bound for the Mellin transform of a function vanishing off `[α, β]`. -/
theorem norm_mellin_le_of_vanish (hα : 0 < α) (hab : α ≤ β) (hz : ∀ x ∉ Icc α β, f x = 0)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (s : ℂ) :
    ‖mellin f s‖ ≤
      M * Real.exp (|s.re - 1| * (|Real.log α| + |Real.log β|)) * (β - α) := by
  rw [mellin_eq_intervalIntegral_of_vanish hα hab hz]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β)
    (C := M * Real.exp (|s.re - 1| * (|Real.log α| + |Real.log β|)))
    (f := fun x : ℝ => (x : ℂ) ^ (s - 1) * f x) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      have hx0 : 0 < x := hα.trans hx.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, mul_comm]
      apply mul_le_mul (hM x) _ (by positivity) ((norm_nonneg _).trans (hM x))
      rw [Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.2
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre]
      have h1 : Real.log α ≤ Real.log x := Real.log_le_log hα hx.1.le
      have h2 : Real.log x ≤ Real.log β := Real.log_le_log hx0 hx.2
      have hlog : |Real.log x| ≤ |Real.log α| + |Real.log β| :=
        abs_le.2 ⟨by linarith [neg_abs_le (Real.log α), abs_nonneg (Real.log β)],
          by linarith [le_abs_self (Real.log β), abs_nonneg (Real.log α)]⟩
      calc Real.log x * (s.re - 1) ≤ |Real.log x * (s.re - 1)| := le_abs_self _
        _ = |s.re - 1| * |Real.log x| := by rw [abs_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (abs_nonneg _))
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at h

private theorem one_add_pow_le_two_pow_mul (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    (1 + y) ^ n ≤ 2 ^ n * (1 + y ^ n) := by
  rcases le_total y 1 with h | h
  · calc (1 + y) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + y ^ n) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hy n])
  · calc (1 + y) ^ n ≤ (2 * y) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * y ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + y ^ n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Rapid vertical decay**, uniform on vertical strips: for `f` smooth and vanishing off
`[α, β] ⊂ (0, ∞)`, every `n` and every compact range `[a, b]` of real parts,
`‖𝔐f(s)‖ ≤ C (1 + |Im s|)^{-n}`. -/
theorem mellin_decay_of_vanish (hf : ContDiff ℝ ∞ f) (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖mellin f s‖ ≤ C / (1 + |s.im|) ^ n := by
  obtain ⟨M₀, hM₀, hb₀⟩ := exists_norm_le_of_eq_zero_of_not_mem hf.continuous hz
  obtain ⟨h1, h2⟩ := mellinTheta_iterate_spec hf hz n
  obtain ⟨Mₙ, hMₙ, hbₙ⟩ := exists_norm_le_of_eq_zero_of_not_mem h1.continuous h2
  set L := |Real.log α| + |Real.log β| with hL
  set E := Real.exp ((|a - 1| + |b - 1|) * L) with hE
  have hβα : 0 ≤ β - α := sub_nonneg.2 hab
  refine ⟨2 ^ n * ((M₀ + Mₙ) * E * (β - α)), by positivity, ?_⟩
  intro s hs
  have hexp : Real.exp (|s.re - 1| * L) ≤ E := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_le]
    constructor
    · linarith [hs.1, neg_abs_le (a - 1), abs_nonneg (b - 1)]
    · linarith [hs.2, le_abs_self (b - 1), abs_nonneg (a - 1)]
  have h0 : ‖mellin f s‖ ≤ M₀ * E * (β - α) :=
    (norm_mellin_le_of_vanish hα hab hz hb₀ s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hM₀) hβα)
  have hn : ‖s‖ ^ n * ‖mellin f s‖ ≤ Mₙ * E * (β - α) := by
    have h := norm_mellin_le_of_vanish hα hab h2 hbₙ s
    rw [mellin_mellinTheta_iterate hf hα hab hz, norm_mul, norm_pow, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hMₙ) hβα)
  have hτ : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc (1 + |s.im|) ^ n * ‖mellin f s‖ ≤ (2 ^ n * (1 + ‖s‖ ^ n)) * ‖mellin f s‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
          (one_add_pow_le_two_pow_mul _ (norm_nonneg _) n)
    _ = 2 ^ n * (‖mellin f s‖ + ‖s‖ ^ n * ‖mellin f s‖) := by ring
    _ ≤ 2 ^ n * (M₀ * E * (β - α) + Mₙ * E * (β - α)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add h0 hn
    _ = 2 ^ n * ((M₀ + Mₙ) * E * (β - α)) := by ring

theorem mellinConvergent_of_vanish (hf : Continuous f) (hα : 0 < α)
    (hz : ∀ x ∉ Icc α β, f x = 0) (s : ℂ) : MellinConvergent f s := by
  apply mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hf.locallyIntegrable.locallyIntegrableOn _) _ (by linarith) _ (by linarith)
  · apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop β] with x hx
    simp [hz x (fun h => (not_le.2 hx) h.2)]
  · apply IsBigO.of_bound 0
    have h : ∀ᶠ x : ℝ in 𝓝[>] 0, x < α := nhdsWithin_le_nhds (eventually_lt_nhds hα)
    filter_upwards [h] with x hx
    simp [hz x (fun h => (not_le.2 hx) h.1)]

/-- The Mellin transform of a continuous function vanishing off `[α, β] ⊂ (0, ∞)` is entire. -/
theorem mellin_differentiable_of_vanish (hf : Continuous f) (hα : 0 < α)
    (hz : ∀ x ∉ Icc α β, f x = 0) : Differentiable ℂ (mellin f) := by
  intro s
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hf.locallyIntegrable.locallyIntegrableOn _) _ (by linarith) _ (by linarith)
  · apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop β] with x hx
    simp [hz x (fun h => (not_le.2 hx) h.2)]
  · apply IsBigO.of_bound 0
    have h : ∀ᶠ x : ℝ in 𝓝[>] 0, x < α := nhdsWithin_le_nhds (eventually_lt_nhds hα)
    filter_upwards [h] with x hx
    simp [hz x (fun h => (not_le.2 hx) h.1)]

/-- `(1 + |y|)^{-n}` is integrable on `ℝ` for `n ≥ 2`. -/
theorem integrable_inv_one_add_abs_pow {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun y : ℝ => ((1 + |y|) ^ n)⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := n)
    (by simp only [Module.finrank_self, Nat.cast_one]; exact_mod_cast (show 1 < n by omega))
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem mellin_verticalIntegrable_of_vanish (hf : ContDiff ℝ ∞ f) (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin f) σ := by
  obtain ⟨C, hC, hb⟩ := mellin_decay_of_vanish hf hα hab hz σ σ 2
  have hcont : Continuous (fun y : ℝ => mellin f ((σ : ℂ) + y * Complex.I)) :=
    (mellin_differentiable_of_vanish hf.continuous hα hz).continuous.comp (by fun_prop)
  refine ((integrable_inv_one_add_abs_pow le_rfl).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h := hb ((σ : ℂ) + y * Complex.I) (by simp)
  simpa [div_eq_mul_inv] using h

/-- **Mellin inversion** in the `verticalIntegral` normalization. -/
theorem mellin_inversion_of_vanish (hf : ContDiff ℝ ∞ f) (hα : 0 < α) (hab : α ≤ β)
    (hz : ∀ x ∉ Icc α β, f x = 0) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    verticalIntegral c (fun z => mellinTransform f z * (x : ℂ) ^ (-z)) = f x := by
  rw [← mellinInv_mellin_eq c f hx (mellinConvergent_of_vanish hf.continuous hα hz _)
    (mellin_verticalIntegrable_of_vanish hf hα hab hz c) hf.continuous.continuousAt]
  rw [mellinInv, verticalIntegral, Complex.real_smul]
  congr 1
  · push_cast
    ring
  · apply integral_congr_ae
    filter_upwards with y
    rw [mellinTransform_eq_mellin, smul_eq_mul, mul_comm]

end CompactMellin

/-! ### The Mellin transforms of `G` and `V` -/

theorem liCutoff_complex_vanish :
    ∀ x ∉ Icc (3 / 4 : ℝ) 2, (fun y : ℝ => (liCutoff y : ℂ)) x = 0 := fun x hx => by
  simp [liCutoff_eq_zero_of_notMem hx]

/-- `𝔐G` is entire. -/
theorem liCutoff_mellin_differentiable :
    Differentiable ℂ (mellinTransform (fun x : ℝ => (liCutoff x : ℂ))) := by
  rw [show mellinTransform _ = mellin _ from funext (mellinTransform_eq_mellin _)]
  exact mellin_differentiable_of_vanish liCutoff_complex_contDiff.continuous (by norm_num)
    liCutoff_complex_vanish

/-- **Rapid decay of `𝔐G`**, uniform for `Re s` in a compact interval. -/
theorem liCutoff_mellin_decay (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc a b →
      ‖mellinTransform (fun x : ℝ => (liCutoff x : ℂ)) s‖ ≤ C / (1 + |s.im|) ^ n := by
  simp only [mellinTransform_eq_mellin]
  exact mellin_decay_of_vanish liCutoff_complex_contDiff (by norm_num) (by norm_num)
    liCutoff_complex_vanish a b n

/-- `𝔐G` on vertical lines, in the `c + y i` form. -/
theorem liCutoff_mellin_vertical_decay (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc a b, ∀ y : ℝ,
      ‖mellinTransform (fun x : ℝ => (liCutoff x : ℂ)) ((c : ℂ) + y * Complex.I)‖ ≤
        C / (1 + |y|) ^ n := by
  obtain ⟨C, hC, hb⟩ := liCutoff_mellin_decay a b n
  exact ⟨C, hC, fun c hc y => by simpa using hb ((c : ℂ) + y * Complex.I) (by simpa using hc)⟩

theorem liCutoff_mellin_verticalIntegrable (c : ℝ) :
    Complex.VerticalIntegrable (mellinTransform (fun x : ℝ => (liCutoff x : ℂ))) c := by
  rw [show mellinTransform _ = mellin _ from funext (mellinTransform_eq_mellin _)]
  exact mellin_verticalIntegrable_of_vanish liCutoff_complex_contDiff (by norm_num) (by norm_num)
    liCutoff_complex_vanish c

/-- **Mellin inversion for `G`**: `𝒱_c(𝔐G(z) x^{-z}) = G(x)` for `x > 0` and every `c`. -/
theorem liCutoff_mellin_inversion (c : ℝ) {x : ℝ} (hx : 0 < x) :
    verticalIntegral c (fun z => mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) z *
      (x : ℂ) ^ (-z)) = (liCutoff x : ℂ) :=
  mellin_inversion_of_vanish liCutoff_complex_contDiff (by norm_num) (by norm_num)
    liCutoff_complex_vanish c hx

/-! ### The bounds on the strip `0 ≤ σ ≤ 3` -/

/-- **Decay of the Mellin transform of the Li cutoff** on the strip `0 ≤ σ ≤ 3`. -/
theorem liCutoffMellin_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc (0 : ℝ) 3, ∀ τ : ℝ,
    ‖mellinTransform (fun x => (liCutoff x : ℂ)) ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      C * ((1 + |τ|) ^ 4)⁻¹ := by
  obtain ⟨C, hC, h⟩ := liCutoff_mellin_vertical_decay 0 3 4
  exact ⟨C, hC, fun σ hσ τ => (h σ hσ τ).trans_eq (div_eq_mul_inv _ _)⟩

/-- **Mellin inversion for the Li cutoff** on the lines `0 ≤ c ≤ 3`. -/
theorem liCutoffMellin_inversion {c : ℝ} {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
      mellinTransform (fun x => (liCutoff x : ℂ)) ((c : ℂ) + (y : ℂ) * Complex.I) =
      (liCutoff x : ℂ) := by
  rw [← liCutoff_mellin_inversion c hx, verticalIntegral]
  congr 2 with y
  ring

/-! ### The dyadic partition of unity -/

private theorem liCutoff_dyadic_partial_sum : ∀ M : ℕ, ∀ x : ℝ, 1 ≤ x →
    x ≤ (3 : ℝ) * (2 : ℝ) ^ M →
    (∑ j ∈ Finset.range (M + 2), liCutoff (x / (2 : ℝ) ^ j)) = 1 := by
  intro M
  induction M with
  | zero =>
      intro x hx hxb
      norm_num at hxb
      simpa [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, div_one] using
        (liCutoff_add_half ⟨hx, hxb⟩)
  | succ M ih =>
      intro x hx hxb
      by_cases h₁ : x ≤ (3 : ℝ) * (2 : ℝ) ^ M
      · rw [show M + 1 + 2 = M + 2 + 1 by omega, Finset.sum_range_succ, ih x hx h₁]
        have hterm : x / (2 : ℝ) ^ (M + 2) ≤ 3 / 4 := by
          have hpos : 0 < (2 : ℝ) ^ (M + 2) := by positivity
          rw [div_le_iff₀ hpos, pow_add]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
        rw [liCutoff_eq_zero_of_le hterm]
        norm_num
      · have hgt : (3 : ℝ) * (2 : ℝ) ^ M < x := lt_of_not_ge h₁
        have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
        have hx2 : 2 ≤ x := by nlinarith [hgt, h2M]
        have hx2' : 1 ≤ x / 2 := by linarith
        have hb2 : x / 2 ≤ (3 : ℝ) * (2 : ℝ) ^ M := by
          rw [pow_succ] at hxb
          linarith
        calc
          (∑ j ∈ Finset.range (M + 1 + 2), liCutoff (x / (2 : ℝ) ^ j))
              = liCutoff x + ∑ i ∈ Finset.range (M + 2), liCutoff (x / (2 : ℝ) ^ (i + 1)) := by
                rw [show M + 1 + 2 = (M + 2) + 1 by omega, Finset.sum_range_succ']
                simp only [pow_zero, div_one]
                ring
          _ = liCutoff x + ∑ i ∈ Finset.range (M + 2), liCutoff ((x / 2) / (2 : ℝ) ^ i) := by
                congr 1
                apply Finset.sum_congr rfl
                intro i _
                congr 1
                rw [pow_succ, div_div, mul_comm]
          _ = 1 := by
                rw [liCutoff_eq_zero_of_ge hx2, ih (x / 2) hx2' hb2]
                norm_num

/-- **Dyadic partition of unity**: `∑_{j ≥ 0} G(x/2^j) = 1` for `x ≥ 1`. -/
theorem liCutoff_dyadic_hasSum {x : ℝ} (hx : 1 ≤ x) :
    HasSum (fun j : ℕ => liCutoff (x / (2 : ℝ) ^ j)) 1 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have hxJ : x ≤ (3 : ℝ) * (2 : ℝ) ^ J := by
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]
  have hz : ∀ j ∉ Finset.range (J + 2), liCutoff (x / (2 : ℝ) ^ j) = 0 := (fun j hj => by
      apply liCutoff_eq_zero_of_le
      have hj' : J + 2 ≤ j := by simpa using hj
      have hpos : 0 < (2 : ℝ) ^ j := by positivity
      rw [div_le_iff₀ hpos]
      have : (2 : ℝ) ^ (J + 2) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj'
      rw [pow_add] at this
      nlinarith)
  have h : HasSum (fun j : ℕ => liCutoff (x / (2 : ℝ) ^ j))
      (∑ j ∈ Finset.range (J + 2), liCutoff (x / (2 : ℝ) ^ j)) := hasSum_sum_of_ne_finset_zero hz
  rwa [liCutoff_dyadic_partial_sum J x hx hxJ] at h

/-- `j ↦ G(x/2^j)` is finitely supported, hence summable, for every real `x`. -/
theorem liCutoff_dyadic_summable (x : ℝ) : Summable (fun j : ℕ => liCutoff (x / (2 : ℝ) ^ j)) := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  apply summable_of_ne_finset_zero (s := Finset.range (J + 1))
  intro j hj
  apply liCutoff_eq_zero_of_le
  have hj' : J + 1 ≤ j := by simpa using hj
  have hpos : 0 < (2 : ℝ) ^ j := by positivity
  rw [div_le_iff₀ hpos]
  have : (2 : ℝ) ^ (J + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj'
  rw [pow_succ] at this
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]

theorem liCutoff_dyadic_norm_tsum (f : ℕ → ℂ) (hf0 : f 0 = 0) (n : ℕ) :
    (∑' j : ℕ, ‖f n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ)‖) = ‖f n‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg _),
    tsum_mul_left]
  by_cases hn : n = 0
  · simp [hn, hf0]
  · rw [(liCutoff_dyadic_hasSum (by exact_mod_cast (show 1 ≤ n by omega))).tsum_eq, mul_one]

/-- The dyadic double family `f(n) G(n/2^j)` is summable when `f` is. -/
theorem liCutoff_dyadic_double_summable {f : ℕ → ℂ} (hf : Summable f) (hf0 : f 0 = 0) :
    Summable (fun p : ℕ × ℕ => f p.1 * (liCutoff ((p.1 : ℝ) / (2 : ℝ) ^ p.2) : ℂ)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro n
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (liCutoff_nonneg _)] using (liCutoff_dyadic_summable (n : ℝ)).mul_left ‖f n‖
  · simpa only [liCutoff_dyadic_norm_tsum f hf0] using hf.norm

/-- The dyadic partition of unity at a single term: `∑_j f(n) G(n/2^j) = f(n)` when
`f(0) = 0`. -/
theorem liCutoff_dyadic_complex_tsum (f : ℕ → ℂ) (hf0 : f 0 = 0) (n : ℕ) :
    (∑' j : ℕ, f n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ)) = f n := by
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  by_cases hn : n = 0
  · simp [hn, hf0]
  · rw [(liCutoff_dyadic_hasSum (by exact_mod_cast (show 1 ≤ n by omega))).tsum_eq]
    simp

/-- **Dyadic decomposition**: `∑_n f(n) = ∑_j ∑_n f(n) G(n/2^j)` for summable `f` with
`f(0) = 0`. -/
theorem liCutoff_dyadic_tsum {f : ℕ → ℂ} (hf : Summable f) (hf0 : f 0 = 0) :
    (∑' n : ℕ, f n) = ∑' j : ℕ, ∑' n : ℕ, f n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) := by
  have hs := liCutoff_dyadic_double_summable hf hf0
  rw [hs.tsum_comm]
  simp only [liCutoff_dyadic_complex_tsum f hf0]

theorem liCutoff_dyadic_norm_summable {f : ℕ → ℂ} (hf : Summable f) (hf0 : f 0 = 0) :
    Summable (fun j : ℕ => ‖∑' n : ℕ, f n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ)‖) := by
  have hs := (liCutoff_dyadic_double_summable hf hf0).norm
  have hsw := hs.comp_injective Prod.swap_injective
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsw.prod
  exact norm_tsum_le_tsum_norm (hsw.prod_factor j)

end AnalyticRankExpDecay
