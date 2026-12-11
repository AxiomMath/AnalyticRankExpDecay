/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import Mathlib.Tactic.Lemma

/-!
# The Gamma function on vertical strips

On every vertical strip `a ≤ re z ≤ b` and for `|im z| ≥ 1`, the Gamma function satisfies the
two-sided bound `‖Γ(z)‖ ≍ |im z| ^ (re z - 1/2) exp (-π |im z| / 2)`, with constants depending only
on `a` and `b`: the uniform form of Stirling's formula on vertical strips, off the real axis. The
proof starts on the base strip `1/2 ≤ re z ≤ 3/2`, where `Γ(s) cos(πs/2)` is controlled by the
reflection formula on the lines `re s = 1/2` and `re s = 3/2` and by the Hadamard three-lines
theorem in between (after multiplication by a Gaussian factor), and widens the strip one unit at a
time with `Γ(z + 1) = z Γ(z)`.

## Main results

* `Complex.exists_norm_Gamma_le_vertical`: the upper bound for `|im z| ≥ 1`.
* `Complex.exists_le_norm_Gamma_vertical`: the lower bound for `|im z| ≥ 1`.
* `Complex.exists_norm_inv_Gamma_le_strip`: `‖Γ(z)⁻¹‖ ≤ C (1 + |im z|) ^ c exp (π |im z| / 2)` on
  the whole strip.
* `Complex.exists_norm_Gamma_le_strip`: `‖Γ(z)‖ ≤ C (1 + |im z|) ^ (re z - 1/2) exp (-π |im z| / 2)`
  on the whole strip, when `0 < a`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University Press,
  Cambridge, 1927, §12.33.
* NIST Digital Library of Mathematical Functions, https://dlmf.nist.gov, §5.11(ii).
-/

@[expose] public noncomputable section

open scoped Real

namespace Complex

/-- `‖cos z‖ ≤ exp |im z|`. -/
private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  have h : cos z = (cexp (z * I) + cexp (-z * I)) / 2 := by
    rw [Complex.cos]
  rw [h, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have h1 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simp; linarith [neg_abs_le z.im])
  have h2 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]; exact Real.exp_le_exp.2 (by simpa using le_abs_self z.im)
  have := norm_add_le (cexp (z * I)) (cexp (-z * I))
  linarith

/-- `(1 + |u|) ^ k exp (-u ^ 2) ≤ 16` for `k ≤ 4`. -/
private lemma one_add_abs_rpow_mul_exp_neg_sq_le_sixteen {k : ℝ} (hk4 : k ≤ 4) (u : ℝ) :
    (1 + |u|) ^ k * Real.exp (-u ^ 2) ≤ 16 := by
  have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have h1 : (1 + |u|) ^ k ≤ (1 + |u|) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1u (by norm_num; linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (sq_nonneg u)
  have hx := abs_nonneg u
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h2 : (1 + |u|) ^ (4 : ℕ) ≤ 16 * Real.exp (u ^ 2) := by
    rw [hsq] at hq ⊢
    nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|u| ^ 2 - 1), sq_nonneg |u|,
      mul_nonneg hx (sq_nonneg (|u| - 1))]
  have h3 : Real.exp (u ^ 2) * Real.exp (-u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  calc (1 + |u|) ^ k * Real.exp (-u ^ 2) ≤ (16 * Real.exp (u ^ 2)) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) h4.le
    _ = 16 := by rw [mul_assoc, h3, mul_one]

/-- `‖exp ((s - iT) ^ 2)‖ = exp ((re s) ^ 2) exp (-(im s - T) ^ 2)`. -/
private lemma norm_cexp_sub_mul_I_sq (s : ℂ) (T : ℝ) :
    ‖cexp ((s - T * I) ^ 2)‖ = Real.exp (s.re ^ 2) * Real.exp (-(s.im - T) ^ 2) := by
  rw [norm_exp, ← Real.exp_add]
  congr 1
  simp [sq]
  ring

/-- A bound `‖x‖ ≤ A (1 + |im w|) ^ k` with `0 ≤ k ≤ 4` and `|re w| ≤ 2` gives
`‖x exp ((w - iT) ^ 2)‖ ≤ 16 e ^ 4 A (1 + |T|) ^ k`. -/
private lemma norm_mul_cexp_sub_mul_I_sq_le {x w : ℂ} {A k T : ℝ} (hA : 0 ≤ A) (hk0 : 0 ≤ k)
    (hk4 : k ≤ 4) (hre : |w.re| ≤ 2) (hx : ‖x‖ ≤ A * (1 + |w.im|) ^ k) :
    ‖x * cexp ((w - T * I) ^ 2)‖ ≤ 16 * Real.exp 4 * A * (1 + |T|) ^ k := by
  rw [norm_mul, norm_cexp_sub_mul_I_sq]
  have he : Real.exp (w.re ^ 2) ≤ Real.exp 4 := Real.exp_le_exp.2 (by
    have := sq_abs w.re
    nlinarith [abs_nonneg w.re])
  have hsp : (1 + |w.im|) ^ k ≤ (1 + |T|) ^ k * (1 + |w.im - T|) ^ k := by
    rw [← Real.mul_rpow (by linarith [abs_nonneg T]) (by linarith [abs_nonneg (w.im - T)])]
    refine Real.rpow_le_rpow (by linarith [abs_nonneg w.im]) ?_ hk0
    have := abs_sub_abs_le_abs_sub w.im T
    nlinarith [abs_nonneg T, abs_nonneg (w.im - T)]
  have hg := one_add_abs_rpow_mul_exp_neg_sq_le_sixteen hk4 (w.im - T)
  have hE := Real.exp_pos (-(w.im - T) ^ 2)
  have hT : 0 ≤ (1 + |T|) ^ k := Real.rpow_nonneg (by linarith [abs_nonneg T]) _
  calc ‖x‖ * (Real.exp (w.re ^ 2) * Real.exp (-(w.im - T) ^ 2))
      ≤ A * ((1 + |T|) ^ k * (1 + |w.im - T|) ^ k) *
          (Real.exp 4 * Real.exp (-(w.im - T) ^ 2)) := by
        gcongr
        exact hx.trans (mul_le_mul_of_nonneg_left hsp hA)
    _ = Real.exp 4 * A * (1 + |T|) ^ k *
          ((1 + |w.im - T|) ^ k * Real.exp (-(w.im - T) ^ 2)) := by ring
    _ ≤ Real.exp 4 * A * (1 + |T|) ^ k * 16 := by gcongr
    _ = 16 * Real.exp 4 * A * (1 + |T|) ^ k := by ring

/-- On the line `re s = 1/2`, `(‖Γ(s)‖ ‖cos (π s / 2)‖) ^ 2 = π / 2`, and
`‖sin (π s / 2)‖ = ‖cos (π s / 2)‖`. -/
private lemma norm_Gamma_mul_norm_cos_sq_of_re_eq_half (t : ℝ) :
    (‖Gamma (1 / 2 + t * I)‖ * ‖cos (π * (1 / 2 + t * I) / 2)‖) ^ 2 = π / 2 ∧
      ‖sin (π * (1 / 2 + t * I) / 2)‖ = ‖cos (π * (1 / 2 + t * I) / 2)‖ := by
  set s : ℂ := 1 / 2 + t * I
  have hconj : (starRingEnd ℂ) s = 1 - s := by
    apply Complex.ext <;> norm_num [s]
  have hcs : (starRingEnd ℂ) (cos (π * s / 2)) = sin (π * s / 2) := by
    rw [← cos_conj, map_div₀, map_mul, conj_ofReal, hconj, map_ofNat]
    rw [show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring, cos_pi_div_two_sub]
  have hGs : (starRingEnd ℂ) (Gamma s) = Gamma (1 - s) := by rw [← Gamma_conj, hconj]
  have hsin : sin (π * s) ≠ 0 := by
    have : (π : ℂ) * s = (π * t : ℝ) * I + π / 2 := by simp only [s]; push_cast; ring
    rw [this, sin_add_pi_div_two, cos_mul_I, ← ofReal_cosh]
    exact ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have hsn : ‖sin (π * s / 2)‖ = ‖cos (π * s / 2)‖ := by
    rw [← hcs, norm_conj]
  refine ⟨?_, hsn⟩
  have key : (Gamma s * (starRingEnd ℂ) (Gamma s)) *
      (cos (π * s / 2) * (starRingEnd ℂ) (cos (π * s / 2))) = π / 2 := by
    rw [hGs, hcs, Gamma_mul_Gamma_one_sub]
    have h2 : sin (π * s) = 2 * sin (π * s / 2) * cos (π * s / 2) := by
      rw [← sin_two_mul]; ring_nf
    rw [h2] at hsin ⊢
    have h' : sin (π * s / 2) * cos (π * s / 2) ≠ 0 := by
      intro h; apply hsin; rw [mul_assoc, h, mul_zero]
    field_simp
    exact div_self h'
  rw [mul_conj, mul_conj] at key
  have hre := congrArg re key
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, div_ofNat_re] at hre
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, hre]

/-- On the line `re s = 1/2`, `‖Γ(s) cos (π s / 2)‖ ≤ 2`. -/
private lemma norm_Gamma_mul_cos_le_of_re_eq_half {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Gamma s * cos (π * s / 2)‖ ≤ 2 := by
  have h := (norm_Gamma_mul_norm_cos_sq_of_re_eq_half s.im).1
  have hs' : (1 / 2 + s.im * I : ℂ) = s := by apply Complex.ext <;> simp [hs]
  rw [hs'] at h
  rw [norm_mul]
  have hpi := Real.pi_lt_d2
  have h0 : 0 ≤ ‖Gamma s‖ * ‖cos (π * s / 2)‖ := by positivity
  nlinarith

/-- On the line `re s = 3/2`, `‖Γ(s) cos (π s / 2)‖ ≤ 2 (1 + |im s|)`. -/
private lemma norm_Gamma_mul_cos_le_of_re_eq_three_halves {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Gamma s * cos (π * s / 2)‖ ≤ 2 * (1 + |s.im|) := by
  set s₀ : ℂ := 1 / 2 + s.im * I
  have hs' : s = s₀ + 1 := by
    apply Complex.ext <;> norm_num [s₀, hs]
  have hs₀ : s₀ ≠ 0 := by
    intro h; have := congrArg re h; simp [s₀] at this
  obtain ⟨h1, h2⟩ := norm_Gamma_mul_norm_cos_sq_of_re_eq_half s.im
  change (‖Gamma s₀‖ * ‖cos (π * s₀ / 2)‖) ^ 2 = π / 2 at h1
  change ‖sin (π * s₀ / 2)‖ = ‖cos (π * s₀ / 2)‖ at h2
  have him : (s₀ + 1).im = s.im := by simp [s₀]
  have hpi := Real.pi_lt_d2
  have h0 : 0 ≤ ‖Gamma s₀‖ * ‖cos (π * s₀ / 2)‖ := by positivity
  have hb : ‖Gamma s₀‖ * ‖cos (π * s₀ / 2)‖ ≤ 2 := by nlinarith
  have hn : ‖s₀‖ ≤ 1 + |s.im| := by
    have := norm_le_abs_re_add_abs_im s₀
    simp only [s₀, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero, add_im, div_ofNat_im, one_im, zero_div, mul_im,
      zero_add] at this
    norm_num at this
    linarith
  rw [hs', Gamma_add_one _ hs₀, show (π : ℂ) * (s₀ + 1) / 2 = π * s₀ / 2 + π / 2 by ring,
    cos_add_pi_div_two, norm_mul, norm_mul, norm_neg, h2, him]
  have := norm_nonneg s₀
  nlinarith

/-- **`Γ(s) cos (π s / 2)` in the strip `1/2 ≤ re s ≤ 3/2`**:
`‖Γ(s) cos (π s / 2)‖ ≤ C (1 + |im s|) ^ (re s - 1/2)`. -/
private theorem exists_norm_Gamma_mul_cos_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 3 / 2 →
      ‖Gamma s * cos (π * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦ (Real.differentiableAt_Gamma fun m h ↦ by
      have : (0 : ℝ) < x := by linarith [hx.1]
      linarith [m.cast_nonneg (α := ℝ)]).continuousAt.continuousWithinAt
  set E : ℝ := Real.exp 4
  refine ⟨32 * E, by positivity, fun s hs1 hs2 ↦ ?_⟩
  set T : ℝ := s.im
  set f : ℂ → ℂ := fun w ↦ Gamma w * cos (π * w / 2) * cexp ((w - T * I) ^ 2)
  have hcl : closure (HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) ⊆
      HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_re)
  have hd : DiffContOnCl ℂ f (HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    have hw' := hcl hw
    simp only [HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hw'
    have hG : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma _ fun m h ↦ by
      have := congrArg re h
      simp at this
      linarith [m.cast_nonneg (α := ℝ)]
    exact ((hG.mul ((differentiableAt_const _).mul differentiableAt_id |>.div_const 2).ccos).mul
      (((differentiableAt_id.sub_const _).pow 2).cexp)).differentiableWithinAt
  have hB : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2)) := by
    refine ⟨|M| * Real.exp (9 / 4) * Real.exp (2 * |T| + 1), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hw
    have hG : ‖Gamma w‖ ≤ |M| := by
      refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
      have := hM w.re ⟨hw.1, hw.2⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self M))
    have hc : ‖cos (π * w / 2)‖ ≤ Real.exp (2 * |w.im|) := by
      refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
      have : (π * w / 2 : ℂ).im = π / 2 * w.im := by simp; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      have := Real.pi_lt_four
      nlinarith [abs_nonneg w.im]
    have he : Real.exp (w.re ^ 2) ≤ Real.exp (9 / 4) := Real.exp_le_exp.2 (by nlinarith)
    have hx : Real.exp (2 * |w.im|) * Real.exp (-(w.im - T) ^ 2) ≤ Real.exp (2 * |T| + 1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : |w.im| ≤ |T| + |w.im - T| := by
        have := abs_sub_abs_le_abs_sub w.im T; linarith
      have h2 := sq_abs (w.im - T)
      nlinarith [sq_nonneg (|w.im - T| - 1)]
    simp only [Function.comp, f, norm_mul, norm_cexp_sub_mul_I_sq]
    calc ‖Gamma w‖ * ‖cos (π * w / 2)‖ * (Real.exp (w.re ^ 2) * Real.exp (-(w.im - T) ^ 2))
        ≤ |M| * Real.exp (2 * |w.im|) * (Real.exp (9 / 4) * Real.exp (-(w.im - T) ^ 2)) := by
          gcongr
      _ = |M| * Real.exp (9 / 4) * (Real.exp (2 * |w.im|) * Real.exp (-(w.im - T) ^ 2)) := by
          ring
      _ ≤ |M| * Real.exp (9 / 4) * Real.exp (2 * |T| + 1) := by gcongr
  have hleft : ∀ w ∈ re ⁻¹' {1 / 2}, ‖f w‖ ≤ 32 * E := by
    intro w hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    have := norm_mul_cexp_sub_mul_I_sq_le (T := T) (k := 0) (A := 2) (by norm_num) le_rfl
      (by norm_num) (by rw [hw]; norm_num)
      (by rw [Real.rpow_zero, mul_one]; exact norm_Gamma_mul_cos_le_of_re_eq_half hw)
    rw [Real.rpow_zero, mul_one] at this
    simp only [f]; linarith
  have hright : ∀ w ∈ re ⁻¹' {3 / 2}, ‖f w‖ ≤ 32 * E * (1 + |T|) := by
    intro w hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    have := norm_mul_cexp_sub_mul_I_sq_le (T := T) (k := 1) (A := 2) (by norm_num) zero_le_one
      (by norm_num) (by rw [hw]; norm_num)
      (by rw [Real.rpow_one]; exact norm_Gamma_mul_cos_le_of_re_eq_three_halves hw)
    rw [Real.rpow_one] at this
    simp only [f]; linarith
  have hmem : s ∈ HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) := ⟨hs1, hs2⟩
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (by norm_num) hmem hd
    hB hleft hright
  have hθ : (s.re - 1 / 2) / (3 / 2 - 1 / 2) = s.re - 1 / 2 := by norm_num
  rw [hθ, Real.mul_rpow (x := 32 * E) (y := 1 + |T|) (by positivity) (by positivity), ← mul_assoc,
    ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one] at key
  have hfs : ‖Gamma s * cos (π * s / 2)‖ ≤ ‖f s‖ := by
    simp only [f, norm_mul, norm_cexp_sub_mul_I_sq, T, sub_self]
    have h1 : 1 ≤ Real.exp (s.re ^ 2) * Real.exp (-0 ^ 2) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        Real.exp_zero, mul_one]
      exact Real.one_le_exp (sq_nonneg _)
    exact le_mul_of_one_le_right (by positivity) h1
  exact hfs.trans key

/-- `‖cos z‖ ^ 2 = cos (re z) ^ 2 + sinh (im z) ^ 2`. -/
private lemma sq_norm_cos_eq_aux (z : ℂ) :
    ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  conv_lhs => rw [← re_add_im z]
  rw [cos_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos,
    ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, sub_eq_add_neg,
    ← neg_mul, ← ofReal_neg, Complex.sq_norm, normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  linear_combination (Real.cos z.re ^ 2) * h2 + Real.sinh z.im ^ 2 * h1

/-- `‖sin z‖ ^ 2 = sin (re z) ^ 2 + sinh (im z) ^ 2`. -/
private lemma sq_norm_sin_eq_aux (z : ℂ) :
    ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  conv_lhs => rw [← re_add_im z]
  rw [sin_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos,
    ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, Complex.sq_norm,
    normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  linear_combination (Real.sin z.re ^ 2) * h2 + Real.sinh z.im ^ 2 * h1

/-- `|sinh (im z)| ≤ ‖cos z‖`. -/
theorem abs_sinh_im_le_norm_cos (z : ℂ) : |Real.sinh z.im| ≤ ‖cos z‖ := by
  have h := sq_norm_cos_eq_aux z
  have h2 := sq_abs (Real.sinh z.im)
  nlinarith [sq_nonneg (Real.cos z.re), abs_nonneg (Real.sinh z.im), norm_nonneg (cos z)]

/-- `|sinh (im z)| ≤ ‖sin z‖`. -/
theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖sin z‖ := by
  have h := sq_norm_sin_eq_aux z
  have h2 := sq_abs (Real.sinh z.im)
  nlinarith [sq_nonneg (Real.sin z.re), abs_nonneg (Real.sinh z.im), norm_nonneg (sin z)]

/-- `exp y / 4 ≤ sinh y` for `1/2 ≤ y`. -/
theorem _root_.Real.exp_div_four_le_sinh {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.exp y / 4 ≤ Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : 2 ≤ Real.exp (2 * y) := by
    have := Real.add_one_le_exp (2 * y); linarith
  have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos y
  have hq := Real.exp_pos (-y)
  nlinarith

/-- For `1 ≤ T` and `|e| ≤ K`, `T ^ e ≤ 2 ^ K (1 + T) ^ e`. -/
theorem _root_.Real.rpow_le_two_rpow_mul_one_add_rpow {T e K : ℝ} (hT : 1 ≤ T) (he : |e| ≤ K) :
    T ^ e ≤ 2 ^ K * (1 + T) ^ e := by
  have hK : 0 ≤ K := (abs_nonneg e).trans he
  rcases le_or_gt 0 e with he0 | he0
  · calc T ^ e ≤ (1 + T) ^ e := Real.rpow_le_rpow (by linarith) (by linarith) he0
      _ ≤ 2 ^ K * (1 + T) ^ e :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hK)
  · have h1 : (2 : ℝ) ^ e * T ^ e ≤ (1 + T) ^ e := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he0.le
    have h2 : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have h3 : (2 : ℝ) ^ (-e) ≤ 2 ^ K :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ((neg_le_abs e).trans he)
    calc T ^ e = 2 ^ (-e) * (2 ^ e * T ^ e) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ (-e) * (1 + T) ^ e := by gcongr
      _ ≤ 2 ^ K * (1 + T) ^ e := by gcongr

/-- The upper bound on the base strip `1/2 ≤ re z ≤ 3/2`. -/
private lemma exists_norm_Gamma_le_base : ∃ C > 0, ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
    1 ≤ |z.im| → ‖Gamma z‖ ≤ C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_norm_Gamma_mul_cos_le
  refine ⟨8 * C₀ + 1, by positivity, fun z h1 h2 ht ↦ ?_⟩
  have hb := h z h1 h2
  rw [norm_mul] at hb
  set t := |z.im| with ht_def
  have ht0 : 0 < t := by linarith
  have hcos : Real.exp (π / 2 * t) / 4 ≤ ‖cos (π * z / 2)‖ := by
    have him : (π * z / 2 : ℂ).im = π / 2 * z.im := by simp; ring
    have := abs_sinh_im_le_norm_cos (π * z / 2)
    rw [him, Real.abs_sinh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at this
    refine le_trans (Real.exp_div_four_le_sinh ?_) this
    nlinarith [Real.pi_gt_three]
  have he0 : 0 ≤ z.re - 1 / 2 := by linarith
  have he1 : z.re - 1 / 2 ≤ 1 := by linarith
  have hpow : (1 + t) ^ (z.re - 1 / 2) ≤ 2 * t ^ (z.re - 1 / 2) := by
    calc (1 + t) ^ (z.re - 1 / 2) ≤ (2 * t) ^ (z.re - 1 / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) he0
      _ = 2 ^ (z.re - 1 / 2) * t ^ (z.re - 1 / 2) := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 2 * t ^ (z.re - 1 / 2) := by
        gcongr
        calc (2 : ℝ) ^ (z.re - 1 / 2) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 2 := Real.rpow_one 2
  have hE : Real.exp (-(π / 2) * t) * Real.exp (π / 2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  set G := ‖Gamma z‖
  set P := t ^ (z.re - 1 / 2)
  set E := Real.exp (-(π / 2) * t)
  set X := Real.exp (π / 2 * t)
  have hG : 0 ≤ G := norm_nonneg _
  have hP : 0 ≤ P := by positivity
  have hEpos : 0 < E := Real.exp_pos _
  have h3 : G * (X / 4) ≤ 2 * C₀ * P := by
    calc G * (X / 4) ≤ G * ‖cos (π * z / 2)‖ := by gcongr
      _ ≤ C₀ * (1 + t) ^ (z.re - 1 / 2) := hb
      _ ≤ C₀ * (2 * P) := by gcongr
      _ = 2 * C₀ * P := by ring
  have h4 : G ≤ 8 * C₀ * P * E := by
    have := mul_le_mul_of_nonneg_right h3 hEpos.le
    nlinarith
  calc G ≤ 8 * C₀ * P * E := h4
    _ ≤ (8 * C₀ + 1) * P * E := by gcongr; linarith

/-- The upper bound `‖Γ(z)‖ ≤ C |im z| ^ (re z - 1/2) exp (-π |im z| / 2)` holds on the strip
`a ≤ re z ≤ b`, for `1 ≤ |im z|`. -/
private def GammaUpperOn (a b : ℝ) : Prop :=
  ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
    ‖Gamma z‖ ≤ C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|)

/-- Widening a strip of width at least one by one to the right. -/
private lemma GammaUpperOn.step_up {a b : ℝ} (h : GammaUpperOn a b) (hab : a + 1 ≤ b) :
    GammaUpperOn a (b + 1) := by
  obtain ⟨C, hC, h⟩ := h
  have hK : 1 ≤ |a| + |b| + 1 := by linarith [abs_nonneg a, abs_nonneg b]
  refine ⟨(|a| + |b| + 1) * C, by positivity, fun z h1 h2 ht ↦ ?_⟩
  have ht0 : 0 < |z.im| := by linarith
  by_cases hzb : z.re ≤ b
  · calc ‖Gamma z‖ ≤ C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) :=
          h z h1 hzb ht
      _ ≤ (|a| + |b| + 1) * C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) := by
          gcongr; exact le_mul_of_one_le_left hC.le hK
  · replace hzb := not_le.1 hzb
    have hw0 : z - 1 ≠ 0 := by
      intro h0
      have := congrArg im h0
      simp only [sub_im, one_im, sub_zero, zero_im] at this
      rw [this, abs_zero] at ht; linarith
    have hG : Gamma z = (z - 1) * Gamma (z - 1) := by
      have := Gamma_add_one (z - 1) hw0; rwa [sub_add_cancel] at this
    have hwre : (z - 1).re = z.re - 1 := by simp
    have hwim : (z - 1).im = z.im := by simp
    have hbound := h (z - 1) (by rw [hwre]; linarith) (by rw [hwre]; linarith)
      (by rw [hwim]; exact ht)
    rw [hwre, hwim] at hbound
    have hnw : ‖z - 1‖ ≤ (|a| + |b| + 1) * |z.im| := by
      have h5 := norm_le_abs_re_add_abs_im (z - 1)
      rw [hwre, hwim] at h5
      have h6 : |z.re - 1| ≤ |a| + |b| :=
        abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b],
          by linarith [le_abs_self b, abs_nonneg a]⟩
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hrp : |z.im| ^ (z.re - 1 / 2) = |z.im| ^ (z.re - 1 - 1 / 2) * |z.im| := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    rw [hG, norm_mul, hrp]
    calc ‖z - 1‖ * ‖Gamma (z - 1)‖
        ≤ ((|a| + |b| + 1) * |z.im|) *
            (C * |z.im| ^ (z.re - 1 - 1 / 2) * Real.exp (-(π / 2) * |z.im|)) :=
          mul_le_mul hnw hbound (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Widening a strip of width at least one by one to the left. -/
private lemma GammaUpperOn.step_down {a b : ℝ} (h : GammaUpperOn a b) (hab : a + 1 ≤ b) :
    GammaUpperOn (a - 1) b := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun z h1 h2 ht ↦ ?_⟩
  have ht0 : 0 < |z.im| := by linarith
  by_cases hza : a ≤ z.re
  · exact h z hza h2 ht
  · replace hza := not_le.1 hza
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, zero_im, abs_zero] at ht; linarith
    have hb := h (z + 1) (by simp; linarith) (by simp; linarith) (by simpa using ht)
    rw [Gamma_add_one z hz0, norm_mul, add_re, one_re, add_im, one_im, add_zero,
      show z.re + 1 - 1 / 2 = (z.re - 1 / 2) + 1 by ring, Real.rpow_add_one ht0.ne'] at hb
    have h1 : |z.im| * ‖Gamma z‖ ≤
        |z.im| * (C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|)) := by
      calc |z.im| * ‖Gamma z‖ ≤ ‖z‖ * ‖Gamma z‖ := by gcongr; exact abs_im_le_norm z
        _ ≤ C * (|z.im| ^ (z.re - 1 / 2) * |z.im|) * Real.exp (-(π / 2) * |z.im|) := hb
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 ht0

/-- Shrinking the strip. -/
private lemma GammaUpperOn.mono {a b a' b' : ℝ} (h : GammaUpperOn a' b') (ha : a' ≤ a)
    (hb : b ≤ b') : GammaUpperOn a b := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z h1 h2 ht ↦ h z (ha.trans h1) (h2.trans hb) ht⟩

/-- The upper bound on the strips `1/2 - n ≤ re z ≤ 3/2 + n`. -/
private lemma gammaUpperOn_nat (n : ℕ) : GammaUpperOn (1 / 2 - n) (3 / 2 + n) := by
  induction n with
  | zero => simpa [GammaUpperOn] using exists_norm_Gamma_le_base
  | succ n ih =>
    have := (ih.step_up (by linarith)).step_down (by linarith)
    convert this using 1 <;> push_cast <;> ring

/-- **Upper bound for `Γ` on vertical strips**: for `a ≤ re z ≤ b` and `1 ≤ |im z|`,
`‖Γ(z)‖ ≤ C |im z| ^ (re z - 1/2) exp (-π |im z| / 2)`. -/
theorem exists_norm_Gamma_le_vertical (a b : ℝ) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖Gamma z‖ ≤ C * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|a| + |b| + 1)
  exact (gammaUpperOn_nat n).mono (by linarith [neg_abs_le a, abs_nonneg b])
    (by linarith [le_abs_self b, abs_nonneg a])

/-- **Lower bound for `Γ` on vertical strips**: for `a ≤ re z ≤ b` and `1 ≤ |im z|`,
`c |im z| ^ (re z - 1/2) exp (-π |im z| / 2) ≤ ‖Γ(z)‖`. -/
theorem exists_le_norm_Gamma_vertical (a b : ℝ) :
    ∃ c > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      c * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) ≤ ‖Gamma z‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_Gamma_le_vertical (1 - b) (1 - a)
  refine ⟨π / C, by positivity, fun z h1 h2 ht ↦ ?_⟩
  have ht0 : 0 < |z.im| := by linarith
  have hb := h (1 - z) (by simp; linarith) (by simp; linarith) (by simpa using ht)
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at hb
  have him : (π * z : ℂ).im = π * z.im := by simp
  have hsin : ‖sin (π * z)‖ ≤ Real.exp (π * |z.im|) := by
    rw [← cos_sub_pi_div_two]
    refine (norm_cos_le_exp_abs_im _).trans_eq ?_
    congr 1
    rw [sub_im, him, div_ofNat_im, ofReal_im, zero_div, sub_zero, abs_mul,
      abs_of_pos Real.pi_pos]
  have hsin0 : 0 < ‖sin (π * z)‖ := by
    refine lt_of_lt_of_le ?_ (abs_sinh_im_le_norm_sin (π * z))
    rw [abs_pos, Ne, Real.sinh_eq_zero, him]
    have : z.im ≠ 0 := by intro h0; rw [h0, abs_zero] at ht; linarith
    exact mul_ne_zero Real.pi_ne_zero this
  have hprod : π / Real.exp (π * |z.im|) ≤ ‖Gamma z‖ * ‖Gamma (1 - z)‖ := by
    rw [← norm_mul, Gamma_mul_Gamma_one_sub, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hsin0 hsin
  set G := ‖Gamma z‖
  set P := |z.im| ^ (z.re - 1 / 2)
  set Q := |z.im| ^ (1 - z.re - 1 / 2)
  set E := Real.exp (-(π / 2) * |z.im|)
  have hPQ : P * Q = 1 := by
    rw [← Real.rpow_add ht0, show z.re - 1 / 2 + (1 - z.re - 1 / 2) = 0 by ring,
      Real.rpow_zero]
  have hE : 0 < E := Real.exp_pos _
  have hP : 0 ≤ P := by positivity
  have hX : π / Real.exp (π * |z.im|) = π * E * E := by
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h3 : π * E * E ≤ G * (C * Q * E) := by
    rw [← hX]; exact hprod.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have h4 : π * E ≤ G * C * Q := by
    have : (π * E) * E ≤ (G * C * Q) * E := by linarith [h3]
    exact le_of_mul_le_mul_right this hE
  have h5 : π * E * P ≤ G * C := by
    calc π * E * P ≤ G * C * Q * P := mul_le_mul_of_nonneg_right h4 hP
      _ = G * C * (P * Q) := by ring
      _ = G * C := by rw [hPQ, mul_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith [h5]

/-- **`1/Γ` on vertical strips**: `‖Γ(z)⁻¹‖ ≤ C (1 + |im z|) ^ c exp (π |im z| / 2)` for
`a ≤ re z ≤ b`, with constants depending only on `a` and `b`. -/
theorem exists_norm_inv_Gamma_le_strip (a b : ℝ) :
    ∃ C c : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Gamma z)⁻¹‖ ≤ C * (1 + |z.im|) ^ c * Real.exp ((π / 2) * |z.im|) := by
  obtain ⟨c, hc, hlow⟩ := exists_le_norm_Gamma_vertical a b
  have hK : IsCompact ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) ''
      (Set.Icc a b ×ˢ Set.Icc (-1) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ (Gamma z)⁻¹)
    differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨c⁻¹ + |M|, |a| + 1, fun z h1 h2 ↦ ?_⟩
  have hX1 : 1 ≤ Real.exp ((π / 2) * |z.im|) := Real.one_le_exp (by positivity)
  have hY1 : 1 ≤ (1 + |z.im|) ^ (|a| + 1) :=
    Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by positivity)
  rcases le_or_gt 1 |z.im| with ht | ht
  · have ht0 : 0 < |z.im| := by linarith
    have hl := hlow z h1 h2 ht
    have hGpos : 0 < c * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) := by
      positivity
    have hp1 : |z.im| ^ (-(z.re - 1 / 2)) ≤ |z.im| ^ (|a| + 1) :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith [neg_abs_le a])
    have hp2 : |z.im| ^ (|a| + 1) ≤ (1 + |z.im|) ^ (|a| + 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by positivity)
    have hc' : c⁻¹ ≤ c⁻¹ + |M| := le_add_of_nonneg_right (abs_nonneg M)
    rw [norm_inv]
    calc ‖Gamma z‖⁻¹ ≤ (c * |z.im| ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|))⁻¹ :=
          inv_anti₀ hGpos hl
      _ = c⁻¹ * |z.im| ^ (-(z.re - 1 / 2)) * Real.exp (-(-(π / 2) * |z.im|)) := by
          rw [Real.rpow_neg (abs_nonneg _), Real.exp_neg, mul_inv, mul_inv]
      _ ≤ (c⁻¹ + |M|) * (1 + |z.im|) ^ (|a| + 1) * Real.exp ((π / 2) * |z.im|) := by
          rw [neg_mul, neg_neg]
          gcongr
          exact hp1.trans hp2
  · have hz : z ∈ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Set.Icc a b ×ˢ Set.Icc (-1) 1) :=
      ⟨(z.re, z.im), ⟨⟨h1, h2⟩, (abs_le.1 ht.le)⟩, re_add_im z⟩
    have hMz := hM z hz
    calc ‖(Gamma z)⁻¹‖ ≤ |M| := hMz.trans (le_abs_self M)
      _ ≤ |M| * (1 + |z.im|) ^ (|a| + 1) * Real.exp ((π / 2) * |z.im|) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (abs_nonneg M) (one_le_mul_of_one_le_of_one_le hY1 hX1)
      _ ≤ (c⁻¹ + |M|) * (1 + |z.im|) ^ (|a| + 1) * Real.exp ((π / 2) * |z.im|) := by
          gcongr
          exact le_add_of_nonneg_left (inv_pos.2 hc).le

/-- **Upper bound for `Γ` on a vertical strip in the right half-plane**: for `0 < a`,
`‖Γ(z)‖ ≤ C (1 + |im z|) ^ (re z - 1/2) exp (-π |im z| / 2)` for `a ≤ re z ≤ b`, with `C`
depending only on `a` and `b`. -/
theorem exists_norm_Gamma_le_strip {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖Gamma z‖ ≤ C * (1 + |z.im|) ^ (z.re - 1 / 2) * Real.exp (-(π / 2) * |z.im|) := by
  obtain ⟨C₁, hC₁, hup⟩ := exists_norm_Gamma_le_vertical a b
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦ (Real.differentiableAt_Gamma fun m h ↦ by
      have : (0 : ℝ) < x := by linarith [hx.1]
      linarith [m.cast_nonneg (α := ℝ)]).continuousAt.continuousWithinAt
  set K := |a| + |b| + 1
  have hK : 0 ≤ K := by positivity
  refine ⟨2 ^ K * (C₁ + |M| * Real.exp (π / 2)), by positivity, fun z h1 h2 ↦ ?_⟩
  have he : |z.re - 1 / 2| ≤ K :=
    abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
  set Y := (1 + |z.im|) ^ (z.re - 1 / 2)
  set E := Real.exp (-(π / 2) * |z.im|)
  have hY : 0 ≤ Y := by positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hextra : 0 ≤ 2 ^ K * (|M| * Real.exp (π / 2)) * Y * E := by positivity
  rcases le_or_gt 1 |z.im| with ht | ht
  · have hb := hup z h1 h2 ht
    have hrp := Real.rpow_le_two_rpow_mul_one_add_rpow ht he
    have : ‖Gamma z‖ ≤ C₁ * (2 ^ K * Y) * E :=
      hb.trans (by gcongr)
    nlinarith
  · have hG : ‖Gamma z‖ ≤ |M| := by
      refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
      have := hM z.re ⟨h1, h2⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self M))
    have hYl : (2 : ℝ) ^ (-K) ≤ Y := by
      rcases le_or_gt 0 (z.re - 1 / 2) with he0 | he0
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)).trans
          (Real.one_le_rpow (by linarith [abs_nonneg z.im]) he0)
      · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [neg_abs_le (z.re - 1 / 2)])).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he0.le)
    have hEl : Real.exp (-(π / 2)) ≤ E :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, abs_nonneg z.im])
    have h2K : (2 : ℝ) ^ K * 2 ^ (-K) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    have hEE : Real.exp (π / 2) * Real.exp (-(π / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖Gamma z‖ ≤ |M| := hG
      _ = |M| * (2 ^ K * 2 ^ (-K)) * (Real.exp (π / 2) * Real.exp (-(π / 2))) := by
          rw [h2K, hEE]; ring
      _ = 2 ^ K * (|M| * Real.exp (π / 2)) * (2 ^ (-K) * Real.exp (-(π / 2))) := by ring
      _ ≤ 2 ^ K * (|M| * Real.exp (π / 2)) * (Y * E) := by gcongr
      _ ≤ 2 ^ K * (C₁ + |M| * Real.exp (π / 2)) * Y * E := by
          have : 0 ≤ 2 ^ K * C₁ * Y * E := by positivity
          nlinarith


end Complex

end
