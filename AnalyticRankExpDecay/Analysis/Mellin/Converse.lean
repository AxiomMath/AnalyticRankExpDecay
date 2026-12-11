/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.MellinInversion

/-!
# A functional equation of the Mellin transform gives a functional equation of the function

Let `φ` be a function on `(0, ∞)` whose Mellin transform on the line `Re s = σ` extends to an
entire function `Λ` of finite order, decaying like `(1 + t²)⁻¹` on that line and satisfying
`Λ(k - s) = ε Λ(s)` with `ε = ±1` and `k < 2σ`. Then `φ(1/y) = ε y^k φ(y)` for every `y > 0`
(Hecke's argument: Mellin inversion, and a shift of the line of integration from `Re s = σ` to
`Re s = k - σ` justified by the Phragmén–Lindelöf principle).

## Main results

* `norm_mul_le_of_strip`: the Phragmén–Lindelöf bound `‖(s - a + 1) Λ(s)‖ ≤ C` in a
  vertical strip `a ≤ Re s ≤ b`, for an entire `Λ` of finite order decaying on both edges.
* `mellinInv_eq_of_strip`: under the same hypotheses the inverse Mellin transforms of
  `Λ` along the lines `Re s = a` and `Re s = b` agree.
* `eq_of_mellin_functional_equation`: the functional equation `φ(1/y) = ε y^k φ(y)`.
-/

@[expose] public section

noncomputable section

open Complex Set Filter MeasureTheory Topology

open scoped Real

namespace AnalyticRankExpDecay.Mellin

/-- A real power is bounded by a multiple of any exponential `exp (c b)`, `c > 0`, for `b ≥ 1`. -/
theorem exists_rpow_le_mul_exp (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, ∀ b : ℝ, 1 ≤ b → b ^ p ≤ D * Real.exp (c * b) := by
  set n := ⌈p⌉₊
  refine ⟨n.factorial / c ^ n, fun b hb => ?_⟩
  have hcn : 0 < c ^ n := pow_pos hc n
  calc b ^ p ≤ b ^ ((n : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil p)
    _ = b ^ n := Real.rpow_natCast b n
    _ = (n.factorial / c ^ n) * ((c * b) ^ n / n.factorial) := by
      rw [mul_pow]; field_simp
    _ ≤ (n.factorial / c ^ n) * Real.exp (c * b) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (c * b) (by positivity) n)
        (by positivity)

/-- An entire function of finite order, multiplied by `s - a + 1`, is bounded by
`B₁ exp (B exp (c |Im s|))` on a vertical strip `|Re s| ≤ K`, for any `c > 0`. -/
theorem exists_norm_mul_le_exp_exp {Λ : ℂ → ℂ} {B₁ B₂ K c a : ℝ} (hc : 0 < c) (ha : |a| ≤ K)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (horder : ∀ s : ℂ, ‖Λ s‖ ≤ B₁ * Real.exp (‖s‖ ^ B₂)) :
    ∃ B : ℝ, ∀ s : ℂ, |s.re| ≤ K →
      ‖(s - a + 1) * Λ s‖ ≤ B₁ * Real.exp (B * Real.exp (c * |s.im|)) := by
  obtain ⟨D, hD⟩ := exists_rpow_le_mul_exp B₂ hc
  have hK : 0 ≤ K := (abs_nonneg a).trans ha
  refine ⟨(2 / c + D) * Real.exp (c * (1 + K)), fun s hs => ?_⟩
  set b := 1 + K + |s.im| with hb_def
  have hb1 : 1 ≤ b := by have := abs_nonneg s.im; linarith
  have hsb : ‖s‖ ≤ b := by
    have := Complex.norm_le_abs_re_add_abs_im s; linarith
  have hlin : ‖s - a + 1‖ ≤ 2 * b := by
    have h1 : ‖s - a + 1‖ ≤ ‖s‖ + ‖(a : ℂ)‖ + ‖(1 : ℂ)‖ := by
      calc ‖s - a + 1‖ ≤ ‖s - a‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖s‖ + ‖(a : ℂ)‖ + ‖(1 : ℂ)‖ := by gcongr; exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, norm_one] at h1
    linarith [abs_nonneg s.im]
  have hexp_b : Real.exp (c * b) = Real.exp (c * (1 + K)) * Real.exp (c * |s.im|) := by
    rw [← Real.exp_add, hb_def]; ring_nf
  have h2b : 2 * b ≤ 2 / c * Real.exp (c * b) := by
    have := Real.add_one_le_exp (c * b)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
  have hpow : ‖s‖ ^ B₂ ≤ D * Real.exp (c * b) :=
    (Real.rpow_le_rpow (norm_nonneg s) hsb hB₂.le).trans (hD b hb1)
  calc ‖(s - a + 1) * Λ s‖ = ‖s - a + 1‖ * ‖Λ s‖ := norm_mul _ _
    _ ≤ (2 * b) * (B₁ * Real.exp (‖s‖ ^ B₂)) :=
      mul_le_mul hlin (horder s) (norm_nonneg _) (by positivity)
    _ ≤ Real.exp (2 * b) * (B₁ * Real.exp (‖s‖ ^ B₂)) := by
      gcongr; have := Real.add_one_le_exp (2 * b); linarith
    _ = B₁ * Real.exp (2 * b + ‖s‖ ^ B₂) := by rw [Real.exp_add]; ring
    _ ≤ B₁ * Real.exp ((2 / c + D) * Real.exp (c * (1 + K)) * Real.exp (c * |s.im|)) := by
      gcongr
      rw [mul_assoc, ← hexp_b]; linarith

/-- An elementary bound: `(A + |t|) (1 + t²)⁻¹ ≤ A + 1` for `A ≥ 0`. -/
theorem add_abs_mul_div_le {A M t : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    (A + |t|) * (M / (1 + t ^ 2)) ≤ (A + 1) * M := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  rw [mul_div_assoc', div_le_iff₀ h1]
  have : |t| ≤ 1 + t ^ 2 := by
    have := sq_abs t; nlinarith [abs_nonneg t]
  have : A + |t| ≤ (A + 1) * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  nlinarith

/-- **Phragmén–Lindelöf bound in a strip.** An entire function `Λ` of finite order with
`‖Λ(c + it)‖ ≤ M / (1 + t²)` on the two edges `c = a, b` of the strip `a ≤ Re s ≤ b` satisfies
`‖(s - a + 1) Λ(s)‖ ≤ (b - a + 2) M` in the closed strip. -/
theorem norm_mul_le_of_strip {Λ : ℂ → ℂ} {a b M B₁ B₂ : ℝ} (hab : a < b)
    (hΛ : Differentiable ℂ Λ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (horder : ∀ s : ℂ, ‖Λ s‖ ≤ B₁ * Real.exp (‖s‖ ^ B₂))
    (ha : ∀ t : ℝ, ‖Λ (a + t * I)‖ ≤ M / (1 + t ^ 2))
    (hb : ∀ t : ℝ, ‖Λ (b + t * I)‖ ≤ M / (1 + t ^ 2)) (s : ℂ) (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖(s - a + 1) * Λ s‖ ≤ (b - a + 2) * M := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (ha 0)
  have hc : 0 < π / (2 * (b - a)) := by have := Real.pi_pos; positivity
  obtain ⟨B, hB⟩ := exists_norm_mul_le_exp_exp (K := |a| + |b|) hc (le_add_of_nonneg_right
    (abs_nonneg b)) hB₁ hB₂ horder
  have hedge : ∀ z : ℂ, (z.re = a ∨ z.re = b) → ‖(z - a + 1) * Λ z‖ ≤ (b - a + 2) * M := by
    intro z hz
    have hz' : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm
    have hΛz : ‖Λ z‖ ≤ M / (1 + z.im ^ 2) := by
      rcases hz with hz | hz
      · have := ha z.im; rwa [← hz, ← hz'] at this
      · have := hb z.im; rwa [← hz, ← hz'] at this
    have hlin : ‖z - a + 1‖ ≤ (b - a + 1) + |z.im| := by
      have h : z - a + 1 = ((z.re - a + 1 : ℝ) : ℂ) + z.im * I := by
        conv_lhs => rw [hz']
        push_cast; ring
      rw [h]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by rcases hz with hz | hz <;> linarith)]
      rcases hz with hz | hz <;> linarith
    calc ‖(z - a + 1) * Λ z‖ = ‖z - a + 1‖ * ‖Λ z‖ := norm_mul _ _
      _ ≤ ((b - a + 1) + |z.im|) * (M / (1 + z.im ^ 2)) :=
        mul_le_mul hlin hΛz (norm_nonneg _) (by linarith [abs_nonneg z.im])
      _ ≤ (b - a + 1 + 1) * M := add_abs_mul_div_le (by linarith) hM
      _ = (b - a + 2) * M := by ring
  refine PhragmenLindelof.vertical_strip (f := fun s => (s - a + 1) * Λ s)
    ((by fun_prop : Differentiable ℂ fun s => (s - a + 1) * Λ s).diffContOnCl)
    ⟨π / (2 * (b - a)), ?_, B, ?_⟩ (fun z hz => hedge z (Or.inl hz))
    (fun z hz => hedge z (Or.inr hz)) hsa hsb
  · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by linarith) (by linarith)]; linarith
  · refine Asymptotics.IsBigO.of_bound B₁ ?_
    refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun z hz => ?_)
    have hz' : |z.re| ≤ |a| + |b| := by
      obtain ⟨h1, h2⟩ := hz
      rw [abs_le]
      constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hB z hz'

/-- For `y > 0` and `a ≤ x ≤ b`, `y ^ (-x) ≤ y ^ (-a) + y ^ (-b)`. -/
theorem rpow_neg_le_add {y a b x : ℝ} (hy : 0 < y) (hxa : a ≤ x) (hxb : x ≤ b) :
    y ^ (-x) ≤ y ^ (-a) + y ^ (-b) := by
  have h1 := Real.rpow_nonneg hy.le (-a)
  have h2 := Real.rpow_nonneg hy.le (-b)
  rcases le_total 1 y with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hxa); linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hy h (neg_le_neg hxb); linarith

/-- A function decaying like `(1 + t²)⁻¹` on the line `Re s = c` is integrable on it. -/
theorem integrable_of_norm_le_div {Λ : ℂ → ℂ} {c M : ℝ} (hΛ : Continuous Λ)
    (hc : ∀ t : ℝ, ‖Λ (c + t * I)‖ ≤ M / (1 + t ^ 2)) :
    Integrable fun t : ℝ => Λ (c + t * I) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
    (by fun_prop : Continuous fun t : ℝ => Λ (c + t * I)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  simpa [div_eq_mul_inv] using hc t

/-- The integrand `y ^ (-s) Λ(s)` of the inverse Mellin transform is integrable on a line on which
`Λ` decays like `(1 + t²)⁻¹`. -/
theorem integrable_cpow_mul_of_norm_le_div {Λ : ℂ → ℂ} {c M y : ℝ} (hΛ : Continuous Λ)
    (hy : 0 < y) (hc : ∀ t : ℝ, ‖Λ (c + t * I)‖ ≤ M / (1 + t ^ 2)) :
    Integrable fun t : ℝ => (y : ℂ) ^ (-((c : ℂ) + t * I)) * Λ (c + t * I) := by
  have hcont : Continuous fun t : ℝ => (y : ℂ) ^ (-((c : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy.ne'))
  refine Integrable.mono' ((integrable_of_norm_le_div hΛ hc).norm.const_mul (y ^ (-c)))
    (hcont.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

/-- The integral of `y ^ (-s) Λ(s)` over a horizontal segment `a ≤ Re s ≤ b`, `Im s = T`, is
`O(1 / |T|)` when `(s - a + 1) Λ(s)` is bounded on the strip. -/
theorem norm_integral_horizontal_le {Λ : ℂ → ℂ} {a b C y T : ℝ} (hab : a ≤ b) (hy : 0 < y)
    (hC : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(s - a + 1) * Λ s‖ ≤ C) (hT : T ≠ 0) :
    ‖∫ x in a..b, (y : ℂ) ^ (-((x : ℂ) + T * I)) * Λ (x + T * I)‖ ≤
      (y ^ (-a) + y ^ (-b)) * (C / |T|) * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Set.uIoc_of_le hab] at hx
  set s : ℂ := (x : ℂ) + T * I
  have hsre : s.re = x := by simp [s]
  have hTpos : 0 < |T| := abs_pos.2 hT
  have hΛ : ‖Λ s‖ ≤ C / |T| := by
    have h1 := hC s (by rw [hsre]; exact hx.1.le) (by rw [hsre]; exact hx.2)
    have h2 : |T| ≤ ‖s - a + 1‖ := by
      have := Complex.abs_im_le_norm (s - a + 1)
      simpa [s] using this
    rw [norm_mul] at h1
    rw [le_div_iff₀ hTpos]
    nlinarith [norm_nonneg (Λ s)]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : (-s).re = -x := by simp [s]
  rw [hre]
  exact mul_le_mul (rpow_neg_le_add hy hx.1.le hx.2) hΛ (norm_nonneg _) (by positivity)

/-- The horizontal segment integrals tend to `0` as the height tends to `±∞`. -/
theorem tendsto_integral_horizontal {Λ : ℂ → ℂ} {a b C y : ℝ} (hab : a ≤ b) (hy : 0 < y)
    (hC : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(s - a + 1) * Λ s‖ ≤ C) {u : ℝ → ℝ}
    (hu : Tendsto (fun T => |u T|) atTop atTop) :
    Tendsto (fun T => ∫ x in a..b, (y : ℂ) ^ (-((x : ℂ) + u T * I)) * Λ (x + u T * I))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun T => (y ^ (-a) + y ^ (-b)) * (C / |u T|) * |b - a|) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := C)).div_atTop hu
    simpa using (this.const_mul (y ^ (-a) + y ^ (-b))).mul_const |b - a|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu.eventually_gt_atTop 0] with T hT
  exact norm_integral_horizontal_le hab hy hC (abs_pos.1 hT)

/-- **Contour shift.** For an entire function `Λ` of finite order decaying like `(1 + t²)⁻¹` on the
edges of the strip `a ≤ Re s ≤ b`, the integrals of `y ^ (-s) Λ(s)` along the two edges agree. -/
theorem integral_cpow_mul_eq_of_strip {Λ : ℂ → ℂ} {a b M B₁ B₂ y : ℝ} (hab : a < b)
    (hΛ : Differentiable ℂ Λ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (horder : ∀ s : ℂ, ‖Λ s‖ ≤ B₁ * Real.exp (‖s‖ ^ B₂))
    (ha : ∀ t : ℝ, ‖Λ (a + t * I)‖ ≤ M / (1 + t ^ 2))
    (hb : ∀ t : ℝ, ‖Λ (b + t * I)‖ ≤ M / (1 + t ^ 2)) (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-((a : ℂ) + t * I)) * Λ (a + t * I) =
      ∫ t : ℝ, (y : ℂ) ^ (-((b : ℂ) + t * I)) * Λ (b + t * I) := by
  set g : ℂ → ℂ := fun s => (y : ℂ) ^ (-s) * Λ s with hg_def
  have hg : Differentiable ℂ g := fun s =>
    (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hy.ne'))).mul (hΛ s)
  have hC := norm_mul_le_of_strip hab hΛ hB₁ hB₂ horder ha hb
  have hrect : ∀ T : ℝ, (∫ x in a..b, g (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in a..b, g (x + T * I)) +
      I • (∫ t in -T..T, g (b + t * I)) - I • (∫ t in -T..T, g (a + t * I)) = 0 := fun T =>
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨a, -T⟩ ⟨b, T⟩ hg.differentiableOn
  have hF : ∀ T : ℝ, (∫ t in -T..T, g (b + t * I)) - (∫ t in -T..T, g (a + t * I)) =
      I * ((∫ x in a..b, g (x + ((-T : ℝ) : ℂ) * I)) - (∫ x in a..b, g (x + T * I))) := by
    intro T
    have h := hrect T
    simp only [smul_eq_mul] at h
    linear_combination (-I) * h +
      ((∫ t in -T..T, g (b + t * I)) - (∫ t in -T..T, g (a + t * I))) * I_sq
  have hlim₁ : Tendsto (fun T : ℝ => (∫ t in -T..T, g (b + t * I)) - (∫ t in -T..T, g (a + t * I)))
      atTop (𝓝 ((∫ t : ℝ, g (b + t * I)) - ∫ t : ℝ, g (a + t * I))) :=
    (intervalIntegral_tendsto_integral (integrable_cpow_mul_of_norm_le_div hΛ.continuous hy hb)
      tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral (integrable_cpow_mul_of_norm_le_div hΛ.continuous hy ha)
        tendsto_neg_atTop_atBot tendsto_id)
  have hlim₂ : Tendsto (fun T : ℝ => (∫ t in -T..T, g (b + t * I)) - (∫ t in -T..T, g (a + t * I)))
      atTop (𝓝 (I * (0 - 0))) := by
    simp_rw [hF]
    refine (Tendsto.sub ?_ ?_).const_mul I
    · exact tendsto_integral_horizontal hab.le hy hC (u := fun T => -T)
        (by simpa using tendsto_abs_atTop_atTop)
    · exact tendsto_integral_horizontal hab.le hy hC (u := id) tendsto_abs_atTop_atTop
  have := tendsto_nhds_unique hlim₁ hlim₂
  rw [sub_self, mul_zero, sub_eq_zero] at this
  exact this.symm

/-- **Contour shift for the inverse Mellin transform.** -/
theorem mellinInv_eq_of_strip {Λ : ℂ → ℂ} {a b M B₁ B₂ y : ℝ} (hab : a < b)
    (hΛ : Differentiable ℂ Λ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (horder : ∀ s : ℂ, ‖Λ s‖ ≤ B₁ * Real.exp (‖s‖ ^ B₂))
    (ha : ∀ t : ℝ, ‖Λ (a + t * I)‖ ≤ M / (1 + t ^ 2))
    (hb : ∀ t : ℝ, ‖Λ (b + t * I)‖ ≤ M / (1 + t ^ 2)) (hy : 0 < y) :
    mellinInv a Λ y = mellinInv b Λ y := by
  simp only [mellinInv, smul_eq_mul]
  rw [integral_cpow_mul_eq_of_strip hab hΛ hB₁ hB₂ horder ha hb hy]

/-- **Reflection of the inverse Mellin transform** under `Λ(k - s) = ε Λ(s)`:
the transform along `Re s = k - σ` at `y` is `ε y^{-k}` times the transform along `Re s = σ`
at `1 / y`. -/
theorem mellinInv_sub_eq_of_functional_equation {Λ : ℂ → ℂ} {σ k y : ℝ} {ε : ℂ} (hy : 0 < y)
    (hFE : ∀ s : ℂ, Λ (k - s) = ε * Λ s) :
    mellinInv (k - σ) Λ y = ε * (y : ℂ) ^ (-(k : ℂ)) * mellinInv σ Λ y⁻¹ := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hy0' : ((y⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hy).ne'
  have hpt : ∀ t : ℝ, (y : ℂ) ^ (-(((k - σ : ℝ) : ℂ) + t * I)) * Λ ((k - σ : ℝ) + t * I) =
      ε * (y : ℂ) ^ (-(k : ℂ)) * (((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + ((-t : ℝ) : ℂ) * I)) *
        Λ (σ + ((-t : ℝ) : ℂ) * I)) := by
    intro t
    have hs : (((k - σ : ℝ) : ℂ) + t * I) = (k : ℂ) - ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      push_cast; ring
    have hcpow : (y : ℂ) ^ (-(((k - σ : ℝ) : ℂ) + t * I)) =
        (y : ℂ) ^ (-(k : ℂ)) * ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      rw [cpow_def_of_ne_zero hy0, cpow_def_of_ne_zero hy0, cpow_def_of_ne_zero hy0',
        ← Complex.ofReal_log hy.le, ← Complex.ofReal_log (inv_nonneg.2 hy.le), Real.log_inv,
        ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hcpow, hs, hFE]
    ring
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_neg_eq_self (fun t : ℝ => ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
      Λ (σ + (t : ℂ) * I))]
  ring

/-- **Mellin inversion on a line on which the Mellin transform is `Λ`.** -/
theorem eq_mellinInv_of_mellin_eq {φ : ℝ → ℂ} {Λ : ℂ → ℂ} {σ M x : ℝ}
    (hφ : ContinuousOn φ (Ioi 0)) (hconv : MellinConvergent φ (σ : ℂ)) (hΛ : Continuous Λ)
    (hΛφ : ∀ t : ℝ, Λ (σ + t * I) = mellin φ (σ + t * I))
    (hdecay : ∀ t : ℝ, ‖Λ (σ + t * I)‖ ≤ M / (1 + t ^ 2)) (hx : 0 < x) :
    φ x = mellinInv σ Λ x := by
  have hfun : (fun t : ℝ => mellin φ (σ + t * I)) = fun t : ℝ => Λ (σ + t * I) :=
    funext fun t => (hΛφ t).symm
  have hVI : VerticalIntegrable (mellin φ) σ := by
    unfold VerticalIntegrable
    rw [hfun]
    exact integrable_of_norm_le_div hΛ hdecay
  rw [← mellinInv_mellin_eq σ φ hx hconv hVI (hφ.continuousAt (Ioi_mem_nhds hx))]
  simp only [mellinInv, hΛφ]

/-- **Hecke's argument.** If the Mellin transform of `φ` on the line `Re s = σ` extends to an
entire function `Λ` of finite order, decaying like `(1 + t²)⁻¹` on that line, with
`Λ(k - s) = ε Λ(s)` for `ε = ±1` and `k < 2σ`, then `φ(1/y) = ε y^k φ(y)` for `y > 0`. -/
theorem eq_of_mellin_functional_equation {φ : ℝ → ℂ} {Λ : ℂ → ℂ} {σ k : ℝ} {ε : ℂ}
    (hφ : ContinuousOn φ (Ioi 0)) (hconv : MellinConvergent φ (σ : ℂ))
    (hΛ : Differentiable ℂ Λ)
    (hΛφ : ∀ t : ℝ, Λ (σ + t * I) = mellin φ (σ + t * I))
    (horder : ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧ ∀ s : ℂ, ‖Λ s‖ ≤ B₁ * Real.exp (‖s‖ ^ B₂))
    (hdecay : ∃ M : ℝ, ∀ t : ℝ, ‖Λ (σ + t * I)‖ ≤ M / (1 + t ^ 2))
    (hε : ε = 1 ∨ ε = -1) (hFE : ∀ s : ℂ, Λ (k - s) = ε * Λ s) (hσ : k < 2 * σ) :
    ∀ y : ℝ, 0 < y → φ y⁻¹ = ε * (y : ℂ) ^ (k : ℂ) * φ y := by
  intro y hy
  obtain ⟨B₁, B₂, hB₁, hB₂, horder⟩ := horder
  obtain ⟨M, hM⟩ := hdecay
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hM' : ∀ t : ℝ, ‖Λ ((k - σ : ℝ) + t * I)‖ ≤ M / (1 + t ^ 2) := by
    intro t
    have hs : (((k - σ : ℝ) : ℂ) + t * I) = (k : ℂ) - ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hs, hFE, norm_mul, hε1, one_mul]
    simpa using hM (-t)
  have hinv : ∀ x : ℝ, 0 < x → φ x = mellinInv σ Λ x := fun x hx =>
    eq_mellinInv_of_mellin_eq hφ hconv hΛ.continuous hΛφ hM hx
  have hshift : mellinInv (k - σ) Λ y = mellinInv σ Λ y :=
    mellinInv_eq_of_strip (by linarith) hΛ hB₁ hB₂ horder hM' hM hy
  have key : φ y = ε * (y : ℂ) ^ (-(k : ℂ)) * φ y⁻¹ := by
    rw [hinv y hy, ← hshift, mellinInv_sub_eq_of_functional_equation hy hFE,
      ← hinv y⁻¹ (inv_pos.2 hy)]
  have hyk : (y : ℂ) ^ (k : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; simp [hy.ne']
  rw [key, cpow_neg]
  rcases hε with rfl | rfl <;> field_simp


end AnalyticRankExpDecay.Mellin

end

end
