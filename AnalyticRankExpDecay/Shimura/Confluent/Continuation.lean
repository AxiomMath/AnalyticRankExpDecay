module

public import AnalyticRankExpDecay.Shimura.Confluent.Kernel
public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.Shimura.Confluent.Formula

/-!
# The continuation of the non-constant confluent integrals

For `ξ ≠ 0`, `conflExt n ξ y s` is the entire function of `s`

`e^{iπn/4} 2π e^{-2π|ξ|y} Γ(s)⁻¹ kerExt (2π|ξ|) (2y) (n/2) 0 s` for `ξ > 0`, and
`e^{iπn/4} 2π e^{-2π|ξ|y} Γ(s+n/2)⁻¹ kerExt (2π|ξ|) (2y) 0 (n/2) s` for `ξ < 0`.

By the convolution formula of `Confluent/Formula.lean` it agrees with `confl n ξ y s` for
`Re s > 2`. The strip bound of `kerExt` (`Confluent/Kernel.lean`), with its polynomial dependence
on `a = 2π|ξ|` and `b = 2y`, gives a bound with the exponential decay `e^{-π|ξ|y}`.

## Main results

* `conflExt_eq`: `conflExt n ξ y s = confl n ξ y s` for `Re s > 2`.
* `differentiable_conflExt`, `continuousOn_conflExt`: `conflExt` is entire in `s` and continuous
  in `y > 0`.
* `exists_norm_conflExt_le`:
  `‖conflExt n ξ y s‖ ≤ B e^{|s|^A} (|ξ| + |ξ|⁻¹)^A (y + y⁻¹)^A e^{-π|ξ|y}` on `|Re s| ≤ T`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter

open scoped Topology

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Confluent

/-- The entire continuation of `confl n ξ y` for `ξ ≠ 0` (and `0` at `ξ = 0`). -/
def conflExt (n : ℤ) (ξ y : ℝ) (s : ℂ) : ℂ :=
  if ξ = 0 then 0 else
    cexp ((n / 2 : ℂ) * (Real.pi / 2 * I)) * (2 * Real.pi) *
      cexp (-((y : ℂ) * ((2 * Real.pi * |ξ| : ℝ) : ℂ))) *
      (if 0 < ξ then (Gamma s)⁻¹ * kerExt (2 * Real.pi * |ξ|) (2 * y) (n / 2) 0 s
        else (Gamma (s + n / 2))⁻¹ * kerExt (2 * Real.pi * |ξ|) (2 * y) 0 (n / 2) s)

theorem conflExt_eq {n : ℤ} (hn : 1 ≤ n) {ξ y : ℝ} (hξ : ξ ≠ 0) (hy : 0 < y) {s : ℂ}
    (hs : 2 < s.re) : conflExt n ξ y s = confl n ξ y s := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 1 < s.re := by linarith
  have hβre : (s + n / 2 : ℂ).re = s.re + n / 2 := by simp
  have hβ : 1 < (s + n / 2 : ℂ).re := by rw [hβre]; linarith
  have ha : 0 < 2 * Real.pi * |ξ| := by positivity
  have hb : (0 : ℝ) < 2 * y := by linarith
  rw [confl, seed_fourier_formula hα hβ hy ξ]
  simp only [conflExt, hξ, ↓reduceIte]
  have hc : (s + n / 2 - s) = (n / 2 : ℂ) := by ring
  rw [hc]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte]
    set a := 2 * Real.pi * |ξ| with ha_def
    have habs : |ξ| = -ξ := abs_of_neg hneg
    have hconv : ∫ t : ℝ, gammaKernel y (s + n / 2) t * gammaKernel y s (t + 2 * Real.pi * ξ) =
        ∫ t : ℝ, gammaKernel y s t * gammaKernel y (s + n / 2) (t + a) := by
      rw [← integral_add_right_eq_self
          (fun t => gammaKernel y (s + n / 2) t * gammaKernel y s (t + 2 * Real.pi * ξ))
        a]
      congr 1; funext t
      have : t + a + 2 * Real.pi * ξ = t := by rw [ha_def, habs]; ring
      simp only [this]; ring
    rw [hconv, integral_gammaKernel_mul_gammaKernel_add s (s + n / 2) ha.le,
      kerExt_eq_kerG ha hb (by simp; linarith)]
    simp only [kerG, add_zero]
    ring
  · simp only [hpos, ↓reduceIte]
    have habs : |ξ| = ξ := abs_of_pos hpos
    have hconv : 2 * Real.pi * ξ = 2 * Real.pi * |ξ| := by rw [habs]
    rw [hconv, integral_gammaKernel_mul_gammaKernel_add (s + n / 2) s ha.le,
      kerExt_eq_kerG ha hb (by rw [hβre] at hβ; simp; linarith)]
    simp only [kerG, add_zero]
    ring

theorem differentiable_conflExt (n : ℤ) {ξ y : ℝ} (hξ : ξ ≠ 0) (hy : 0 < y) :
    Differentiable ℂ (conflExt n ξ y) := by
  have ha : 0 < 2 * Real.pi * |ξ| := by
    have := abs_pos.mpr hξ; positivity
  have hb : (0 : ℝ) < 2 * y := by linarith
  have h : conflExt n ξ y = fun s => cexp ((n / 2 : ℂ) * (Real.pi / 2 * I)) * (2 * Real.pi) *
      cexp (-((y : ℂ) * ((2 * Real.pi * |ξ| : ℝ) : ℂ))) *
      (if 0 < ξ then (Gamma s)⁻¹ * kerExt (2 * Real.pi * |ξ|) (2 * y) (n / 2) 0 s
        else (Gamma (s + n / 2))⁻¹ * kerExt (2 * Real.pi * |ξ|) (2 * y) 0 (n / 2) s) := by
    funext s; simp only [conflExt, hξ, ↓reduceIte]
  rw [h]
  refine Differentiable.const_mul ?_ _
  split_ifs
  · exact differentiable_one_div_Gamma.mul (differentiable_kerExt ha hb _ _)
  · exact (differentiable_one_div_Gamma.comp (differentiable_id.add_const _)).mul
      (differentiable_kerExt ha hb _ _)

theorem continuousOn_conflExt (n : ℤ) {ξ : ℝ} (hξ : ξ ≠ 0) (s : ℂ) :
    ContinuousOn (fun y => conflExt n ξ y s) (Ioi 0) := by
  have ha : 0 < 2 * Real.pi * |ξ| := by
    have := abs_pos.mpr hξ; positivity
  have hmaps : MapsTo (fun y : ℝ => 2 * y) (Ioi 0) (Ioi 0) := fun y hy => by
    simp only [mem_Ioi] at hy ⊢; linarith
  simp only [conflExt, hξ, ↓reduceIte]
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
  split_ifs
  · exact continuousOn_const.mul ((continuousOn_kerExt_b ha _ _ s).comp
      (continuous_const.mul continuous_id).continuousOn hmaps)
  · exact continuousOn_const.mul ((continuousOn_kerExt_b ha _ _ s).comp
      (continuous_const.mul continuous_id).continuousOn hmaps)

/-! ### The bound -/

theorem one_le_abs_add_inv {ξ : ℝ} (hξ : ξ ≠ 0) : 1 ≤ |ξ| + |ξ|⁻¹ := by
  have h0 : 0 < |ξ| := abs_pos.mpr hξ
  rcases le_total 1 |ξ| with h | h
  · linarith [inv_pos.mpr h0]
  · have : 1 ≤ |ξ|⁻¹ := (one_le_inv₀ h0).mpr h
    linarith

theorem one_add_a_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    1 + 2 * Real.pi * |ξ| + (2 * Real.pi * |ξ|)⁻¹ ≤ 9 * (|ξ| + |ξ|⁻¹) := by
  have h0 : 0 < |ξ| := abs_pos.mpr hξ
  have h1 := one_le_abs_add_inv hξ
  have hpi := Real.pi_le_four
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv : (2 * Real.pi * |ξ|)⁻¹ ≤ |ξ|⁻¹ := by
    rw [mul_inv]
    have : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
    have := inv_pos.mpr h0
    nlinarith
  have hxi : 2 * Real.pi * |ξ| ≤ 8 * |ξ| := by nlinarith
  have := inv_pos.mpr h0
  linarith

theorem one_add_b_le {y : ℝ} (hy : 0 < y) : 1 + 2 * y + (2 * y)⁻¹ ≤ 4 * (y + y⁻¹) := by
  have h1 : 1 ≤ y + y⁻¹ := one_le_abs_add_inv hy.ne' |>.trans_eq (by rw [abs_of_pos hy])
  have hinv : (2 * y)⁻¹ ≤ y⁻¹ := by
    rw [mul_inv]; have := inv_pos.mpr hy; nlinarith
  have := inv_pos.mpr hy
  linarith

theorem sq_le_cube {C : ℝ} (hC : 0 ≤ C) {r : ℝ} (hr : 0 ≤ r) :
    C * (1 + r) ^ 2 ≤ C * (4 * C + 2) ^ 2 + r ^ 3 := by
  rcases le_total r (4 * C + 1) with h | h
  · have : (1 + r) ^ 2 ≤ (4 * C + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [pow_nonneg hr 3]
  · have h1 : 1 ≤ r := by linarith
    have : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have h2 : C * (1 + r) ^ 2 ≤ C * (4 * r ^ 2) := mul_le_mul_of_nonneg_left this hC
    have h3 : C * (4 * r ^ 2) ≤ r ^ 3 := by nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg (4 * C + 2)]

theorem cube_le_pow {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 3 ≤ N) : r ^ 3 ≤ 1 + r ^ N := by
  rcases le_total r 1 with h | h
  · have : r ^ 3 ≤ 1 := pow_le_one₀ hr h
    linarith [pow_nonneg hr N]
  · linarith [pow_le_pow_right₀ h hN]

theorem norm_cexp_n (n : ℤ) : ‖cexp ((n / 2 : ℂ) * (Real.pi / 2 * I))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem combine_le {g k Kᵢ Cᵢ Rᵢ Lᵢ K C₀ R L D A B x : ℝ}
    (hg : g ≤ Real.exp (22 * (1 + D) ^ 2 * x)) (hk : k ≤ Kᵢ * Real.exp (Cᵢ * x) * A ^ Rᵢ * B ^ Lᵢ)
    (hk0 : 0 ≤ k) (hKi : Kᵢ ≤ K) (hKi0 : 0 ≤ Kᵢ) (hCi : Cᵢ ≤ C₀) (hRi : Rᵢ ≤ R) (hLi : Lᵢ ≤ L)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hx : 0 ≤ x) :
    g * k ≤ K * Real.exp ((C₀ + 22 * (1 + D) ^ 2) * x) * A ^ R * B ^ L := by
  have h1 : Kᵢ * Real.exp (Cᵢ * x) * A ^ Rᵢ * B ^ Lᵢ ≤ K * Real.exp (C₀ * x) * A ^ R * B ^ L := by
    have hA' : A ^ Rᵢ ≤ A ^ R := Real.rpow_le_rpow_of_exponent_le hA hRi
    have hB' : B ^ Lᵢ ≤ B ^ L := Real.rpow_le_rpow_of_exponent_le hB hLi
    have he : Real.exp (Cᵢ * x) ≤ Real.exp (C₀ * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCi hx)
    have h0A : 0 ≤ A ^ Rᵢ := Real.rpow_nonneg (by linarith) _
    have h0B : 0 ≤ B ^ Lᵢ := Real.rpow_nonneg (by linarith) _
    have hK0 : 0 ≤ K := hKi0.trans hKi
    have h0AR : 0 ≤ A ^ R := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ K * Real.exp (C₀ * x) * A ^ R :=
      mul_nonneg (mul_nonneg hK0 (Real.exp_pos _).le) h0AR
    have : 0 ≤ K * Real.exp (C₀ * x) := mul_nonneg hK0 (Real.exp_pos _).le
    gcongr
  calc g * k ≤ Real.exp (22 * (1 + D) ^ 2 * x) * (K * Real.exp (C₀ * x) * A ^ R * B ^ L) :=
        mul_le_mul hg (hk.trans h1) hk0 (Real.exp_pos _).le
    _ = _ := by
        have : Real.exp ((C₀ + 22 * (1 + D) ^ 2) * x) =
            Real.exp (22 * (1 + D) ^ 2 * x) * Real.exp (C₀ * x) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]; ring

theorem exists_norm_conflExt_le (n : ℤ) (T : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
      ‖conflExt n ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
        Real.exp (-(Real.pi * |ξ| * y)) := by
  obtain ⟨K₁, C₁, R₁, L₁, hK₁, hC₁, hR₁, hL₁, h₁⟩ :=
    exists_norm_kerExt_le (n / 2 : ℂ) 0 (abs_nonneg T)
  obtain ⟨K₂, C₂, R₂, L₂, hK₂, hC₂, hR₂, hL₂, h₂⟩ :=
    exists_norm_kerExt_le 0 (n / 2 : ℂ) (abs_nonneg T)
  set D : ℝ := ‖(n / 2 : ℂ)‖
  set K := max K₁ K₂
  set C := max C₁ C₂ + 22 * (1 + D) ^ 2
  set R := max R₁ R₂
  set L := max L₁ L₂
  have hK : 0 ≤ K := le_max_of_le_left hK₁
  have hD : 0 ≤ D := norm_nonneg _
  have hC : 0 ≤ C := add_nonneg (le_max_of_le_left hC₁) (by positivity)
  have hR : 0 ≤ R := le_max_of_le_left hR₁
  have hL : 0 ≤ L := le_max_of_le_left hL₁
  set N : ℕ := ⌈max R L⌉₊ + 3
  have hN3 : 3 ≤ N := by omega
  have hRN : R ≤ N := by
    have := Nat.le_ceil (max R L); push_cast [N]; linarith [le_max_left R L]
  have hLN : L ≤ N := by
    have := Nat.le_ceil (max R L); push_cast [N]; linarith [le_max_right R L]
  set K₀ := C * (4 * C + 2) ^ 2
  refine ⟨N, 2 * Real.pi * K * Real.exp (K₀ + 1) * 9 ^ R * 4 ^ L, Nat.cast_nonneg N, ?_⟩
  intro ξ y s hξ hy hs
  have hsT : |s.re| ≤ |T| := hs.trans (le_abs_self T)
  have ha : 0 < 2 * Real.pi * |ξ| := by have := abs_pos.mpr hξ; positivity
  have hb : (0 : ℝ) < 2 * y := by linarith
  set a := 2 * Real.pi * |ξ|
  set X := |ξ| + |ξ|⁻¹
  set Y := y + y⁻¹
  have hX : 1 ≤ X := one_le_abs_add_inv hξ
  have hY : 1 ≤ Y := one_le_abs_add_inv hy.ne' |>.trans_eq (by rw [abs_of_pos hy])
  have hA1 : 1 ≤ 1 + a + a⁻¹ := by linarith [inv_pos.mpr ha]
  have hB1 : 1 ≤ 1 + 2 * y + (2 * y)⁻¹ := by linarith [inv_pos.mpr hb]
  set r := ‖s‖
  -- the bound before conversion
  have hpre : ‖conflExt n ξ y s‖ ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi * |ξ| * y)) *
      (K * Real.exp (C * (1 + r) ^ 2) * (1 + a + a⁻¹) ^ R * (1 + 2 * y + (2 * y)⁻¹) ^ L) := by
    simp only [conflExt, hξ, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_mul, norm_cexp_n, one_mul]
    have he : ‖cexp (-((y : ℂ) * ((2 * Real.pi * |ξ| : ℝ) : ℂ)))‖ =
        Real.exp (-(2 * Real.pi * |ξ| * y)) := by
      rw [Complex.norm_exp]; congr 1; simp; ring
    have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [he, h2pi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hx0 : 0 ≤ (1 + r) ^ 2 := by positivity
    split_ifs with hpos
    · rw [norm_mul]
      refine combine_le (D := D) ?_ (h₁ a (2 * y) ha hb s hsT) (norm_nonneg _) (le_max_left _ _)
        hK₁ (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hA1 hB1 hx0
      exact norm_inv_Gamma_le_of_norm_le (norm_nonneg s) (norm_nonneg _) (le_add_of_nonneg_right hD)
    · rw [norm_mul]
      refine combine_le (D := D) ?_ (h₂ a (2 * y) ha hb s hsT) (norm_nonneg _) (le_max_right _ _)
        hK₂ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hA1 hB1 hx0
      exact norm_inv_Gamma_le_of_norm_le (norm_nonneg s) (norm_nonneg _) (norm_add_le _ _)
  refine hpre.trans ?_
  have hr0 : 0 ≤ r := norm_nonneg s
  have hexp : Real.exp (C * (1 + r) ^ 2) ≤ Real.exp (K₀ + 1) * Real.exp (r ^ N) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := sq_le_cube hC hr0
    have := cube_le_pow hr0 hN3
    linarith
  have hXa : (1 + a + a⁻¹) ^ R ≤ 9 ^ R * X ^ (N : ℝ) := by
    calc (1 + a + a⁻¹) ^ R ≤ (9 * X) ^ R :=
          Real.rpow_le_rpow (by linarith) (one_add_a_le hξ) hR
      _ = 9 ^ R * X ^ R := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 9 ^ R * X ^ (N : ℝ) := by
          gcongr
  have hYb : (1 + 2 * y + (2 * y)⁻¹) ^ L ≤ 4 ^ L * Y ^ (N : ℝ) := by
    calc (1 + 2 * y + (2 * y)⁻¹) ^ L ≤ (4 * Y) ^ L :=
          Real.rpow_le_rpow (by linarith) (one_add_b_le hy) hL
      _ = 4 ^ L * Y ^ L := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 4 ^ L * Y ^ (N : ℝ) := by
          gcongr
  have hdec : Real.exp (-(2 * Real.pi * |ξ| * y)) ≤ Real.exp (-(Real.pi * |ξ| * y)) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ Real.pi * |ξ| * y := by positivity
    linarith
  rw [Real.rpow_natCast]
  calc 2 * Real.pi * Real.exp (-(2 * Real.pi * |ξ| * y)) *
        (K * Real.exp (C * (1 + r) ^ 2) * (1 + a + a⁻¹) ^ R * (1 + 2 * y + (2 * y)⁻¹) ^ L)
      ≤ 2 * Real.pi * Real.exp (-(Real.pi * |ξ| * y)) *
        (K * (Real.exp (K₀ + 1) * Real.exp (r ^ N)) * (9 ^ R * X ^ (N : ℝ)) *
          (4 ^ L * Y ^ (N : ℝ))) := by
        have h1 : 0 ≤ (1 + a + a⁻¹) ^ R := Real.rpow_nonneg (by linarith) _
        have h2 : 0 ≤ (1 + 2 * y + (2 * y)⁻¹) ^ L := Real.rpow_nonneg (by linarith) _
        gcongr
    _ = _ := by ring


end AnalyticRankExpDecay.Shimura.Confluent

end

end
