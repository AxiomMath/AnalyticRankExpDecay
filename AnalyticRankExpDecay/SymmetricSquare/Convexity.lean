module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.PhragmenLindelof
import AnalyticRankExpDecay.Twists.Convexity

/-!
# Gamma normalizers for the degree-three convexity bound of `L(s, sym² g)`

This file provides the analytic tools for the Phragmén–Lindelöf proof of the convexity bound
`|L(σ+it, sym² g)| ≪_η (1+|t|)^{3(1-σ)/2+η}` for `0 ≤ σ ≤ 1`: the normalizer
`R(s) = Γ((s+5)/2)/Γ((2b+5-s)/2) · Γ((s+5)/4)/Γ((2b+5-s)/4)` and the bounds on it.

On `Re s = b` the normalizer has modulus one; on `Re s = -δ` (with `b = 1 + δ`) it compensates
the gamma factors of the functional equation; inside the strip `‖R(s)⁻¹‖` grows polynomially, and
for `L` of finite order `‖L(s) R(s)‖ ≤ exp(B e^{|Im s|})`, which is the growth that
`PhragmenLindelof.vertical_strip` allows on a strip of width `< π`. The convexity bound itself is
`RamanujanPetersson.exists_norm_symmetricSquareL_le` in
`AnalyticRankExpDecay.LocalParameters.FormParameterSystem`; the same estimates give the convexity bound of
`AnalyticRankExpDecay.Shimura.Convexity`.

## Main results

* `AnalyticRankExpDecay.symSqNormalizer`: the gamma normalizer `R`, holomorphic on `Re s < 2b + 5`
  (`AnalyticRankExpDecay.symSqNormalizer_differentiableOn`).
* `AnalyticRankExpDecay.norm_symSqNormalizer_right`, `AnalyticRankExpDecay.norm_symSqNormalizer_left`,
  `AnalyticRankExpDecay.norm_symSqNormalizer_inv_le`: the bounds on the two edges and inside the strip.
* `AnalyticRankExpDecay.norm_mul_symSqNormalizer_le_exp`: the double-exponential growth of `L · R` inside the
  strip.
-/

@[expose] public section

open Filter Topology Set Polynomial

namespace AnalyticRankExpDecay

open AnalyticRankExpDecay.Stirling AnalyticRankExpDecay.PhragmenLindelof

/-! ### Gamma factors -/

/-- `(2b+5-s)/2 = conj((s+5)/2) + (b - Re s)`. -/
theorem shift2_eq_conj_add (b : ℝ) (s : ℂ) :
    (((2 * b + 5 : ℝ) : ℂ) - s) / 2 = starRingEnd ℂ ((s + 5) / 2) + ((b - s.re : ℝ) : ℂ) := by
  rw [map_div₀, map_add, map_ofNat, map_ofNat]
  apply Complex.ext <;> simp; ring

/-- `(2b+5-s)/4 = conj((s+5)/4) + (b - Re s)/2`. -/
theorem shift4_eq_conj_add (b : ℝ) (s : ℂ) :
    (((2 * b + 5 : ℝ) : ℂ) - s) / 4 =
      starRingEnd ℂ ((s + 5) / 4) + (((b - s.re) / 2 : ℝ) : ℂ) := by
  rw [map_div₀, map_add, map_ofNat, map_ofNat]
  apply Complex.ext <;> simp; ring

/-! ### The normalizer -/

/-- The normalizer `R(s) = Γ((s+5)/2)/Γ((2b+5-s)/2) · Γ((s+5)/4)/Γ((2b+5-s)/4)`. -/
noncomputable def symSqNormalizer (b : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((s + 5) / 2) * (Complex.Gamma ((((2 * b + 5 : ℝ) : ℂ) - s) / 2))⁻¹ *
    (Complex.Gamma ((s + 5) / 4) * (Complex.Gamma ((((2 * b + 5 : ℝ) : ℂ) - s) / 4))⁻¹)

private theorem differentiableAt_Gamma_div {c : ℂ} (hc : c = 2 ∨ c = 4) {s : ℂ}
    (hs : -5 < s.re) : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((s + 5) / c)) s := by
  have hre : 0 < ((s + 5) / c).re := by rcases hc with rfl | rfl <;> simp <;> linarith
  refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp s
    ((differentiableAt_id.add_const _).div_const _)
  have := congrArg Complex.re hm
  rw [this] at hre
  simp at hre
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private theorem differentiable_invGamma_shift (b : ℝ) (c : ℂ) :
    Differentiable ℂ (fun s : ℂ => (Complex.Gamma ((((2 * b + 5 : ℝ) : ℂ) - s) / c))⁻¹) := by
  have h := Complex.differentiable_one_div_Gamma.comp
    (((differentiable_const (((2 * b + 5 : ℝ) : ℂ))).sub differentiable_id).div_const c)
  simpa [Function.comp_def, one_div] using h

theorem symSqNormalizer_differentiableOn (b : ℝ) :
    DifferentiableOn ℂ (symSqNormalizer b) {s : ℂ | -5 < s.re} := by
  intro s hs
  have hs' : -5 < s.re := hs
  unfold symSqNormalizer
  exact ((((differentiableAt_Gamma_div (Or.inl rfl) hs').mul
    (differentiable_invGamma_shift b 2 s)).mul ((differentiableAt_Gamma_div (Or.inr rfl) hs').mul
      (differentiable_invGamma_shift b 4 s)))).differentiableWithinAt

/-- On `Re s = b` the normalizer has modulus one. -/
theorem norm_symSqNormalizer_right (b : ℝ) (hb : 0 < b) {s : ℂ} (hs : s.re = b) :
    ‖symSqNormalizer b s‖ = 1 := by
  have h2 : (((2 * b + 5 : ℝ) : ℂ) - s) / 2 = starRingEnd ℂ ((s + 5) / 2) := by
    rw [shift2_eq_conj_add, hs, sub_self, Complex.ofReal_zero, add_zero]
  have h4 : (((2 * b + 5 : ℝ) : ℂ) - s) / 4 = starRingEnd ℂ ((s + 5) / 4) := by
    rw [shift4_eq_conj_add, hs, sub_self, zero_div, Complex.ofReal_zero, add_zero]
  have hG2 : Complex.Gamma ((s + 5) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hs]; linarith)
  have hG4 : Complex.Gamma ((s + 5) / 4) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hs]; linarith)
  unfold symSqNormalizer
  rw [h2, h4, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_Gamma_conj, norm_Gamma_conj,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hG2), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hG4),
    one_mul]

/-- On `Re s = -δ`, with `b = 1 + δ`: `‖R(s)‖ ‖(s+5)/2‖^{1+2δ} ‖(s+5)/4‖^{(1+2δ)/2} ≤ e²⁰`. -/
theorem norm_symSqNormalizer_left {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {s : ℂ} (hs : s.re = -δ) :
    ‖symSqNormalizer (1 + δ) s‖ * ‖(s + 5) / 2‖ ^ (1 + 2 * δ) *
      ‖(s + 5) / 4‖ ^ ((1 + 2 * δ) / 2) ≤ Real.exp 20 := by
  have h2 := shift2_eq_conj_add (1 + δ) s
  have h4 := shift4_eq_conj_add (1 + δ) s
  rw [hs, show (1 + δ - -δ : ℝ) = 1 + 2 * δ by ring] at h2
  rw [hs, show ((1 + δ - -δ) / 2 : ℝ) = (1 + 2 * δ) / 2 by ring] at h4
  have hz2 : 1 ≤ (starRingEnd ℂ ((s + 5) / 2)).re := by rw [Complex.conj_re]; simp [hs]; linarith
  have hz4 : 1 ≤ (starRingEnd ℂ ((s + 5) / 4)).re := by rw [Complex.conj_re]; simp [hs]; linarith
  have I2 := norm_Gamma_mul_rpow_le_add hz2 (θ := 1 + 2 * δ) (by linarith)
  have I4 := norm_Gamma_mul_rpow_le_add hz4 (θ := (1 + 2 * δ) / 2) (by linarith)
  rw [← h2, norm_Gamma_conj, Complex.norm_conj] at I2
  rw [← h4, norm_Gamma_conj, Complex.norm_conj] at I4
  set W2 := ‖Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2)‖
  set W4 := ‖Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4)‖
  have hW2 : 0 < W2 := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [hs]; linarith))
  have hW4 : 0 < W4 := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [hs]; linarith))
  have q2 : ‖Complex.Gamma ((s + 5) / 2)‖ * W2⁻¹ * ‖(s + 5) / 2‖ ^ (1 + 2 * δ) ≤ Real.exp 10 := by
    rw [mul_comm _ W2⁻¹, mul_assoc, inv_mul_le_iff₀ hW2]; linarith
  have q4 : ‖Complex.Gamma ((s + 5) / 4)‖ * W4⁻¹ * ‖(s + 5) / 4‖ ^ ((1 + 2 * δ) / 2) ≤
      Real.exp 10 := by
    rw [mul_comm _ W4⁻¹, mul_assoc, inv_mul_le_iff₀ hW4]; linarith
  have he : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
  unfold symSqNormalizer
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, he]
  calc ‖Complex.Gamma ((s + 5) / 2)‖ * W2⁻¹ * (‖Complex.Gamma ((s + 5) / 4)‖ * W4⁻¹) *
        ‖(s + 5) / 2‖ ^ (1 + 2 * δ) * ‖(s + 5) / 4‖ ^ ((1 + 2 * δ) / 2)
      = (‖Complex.Gamma ((s + 5) / 2)‖ * W2⁻¹ * ‖(s + 5) / 2‖ ^ (1 + 2 * δ)) *
        (‖Complex.Gamma ((s + 5) / 4)‖ * W4⁻¹ * ‖(s + 5) / 4‖ ^ ((1 + 2 * δ) / 2)) := by ring
    _ ≤ Real.exp 10 * Real.exp 10 := by
        apply mul_le_mul q2 q4 (by positivity) (by positivity)

/-- `‖R(s)⁻¹‖ ≤ 2 e²⁰ ‖(s+5)/2‖^{b - σ} ‖(s+5)/4‖^{(b-σ)/2}` on `-δ ≤ σ ≤ b = 1 + δ`. -/
theorem norm_symSqNormalizer_inv_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {s : ℂ}
    (h1 : -δ ≤ s.re) (h2 : s.re ≤ 1 + δ) :
    ‖(symSqNormalizer (1 + δ) s)⁻¹‖ ≤ 2 * Real.exp 20 * ‖(s + 5) / 2‖ ^ (1 + δ - s.re) *
      ‖(s + 5) / 4‖ ^ ((1 + δ - s.re) / 2) := by
  have e2 := shift2_eq_conj_add (1 + δ) s
  have e4 := shift4_eq_conj_add (1 + δ) s
  have hz2 : 1 ≤ (starRingEnd ℂ ((s + 5) / 2)).re := by rw [Complex.conj_re]; simp; linarith
  have hz4 : 1 ≤ (starRingEnd ℂ ((s + 5) / 4)).re := by rw [Complex.conj_re]; simp; linarith
  have I2 := norm_Gamma_add_le hz2 1 (θ := 1 + δ - s.re) (by linarith) (by push_cast; linarith)
  have I4 := norm_Gamma_add_le hz4 0 (θ := (1 + δ - s.re) / 2) (by linarith)
    (by push_cast; linarith)
  rw [← e2, norm_Gamma_conj, Complex.norm_conj] at I2
  rw [← e4, norm_Gamma_conj, Complex.norm_conj] at I4
  have hf1 : ((0 + 1).factorial : ℝ) = 1 := by norm_num
  have hf2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hf2] at I2
  rw [hf1] at I4
  have hG2 : 0 < ‖Complex.Gamma ((s + 5) / 2)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hG4 : 0 < ‖Complex.Gamma ((s + 5) / 4)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have he : Real.exp 20 = Real.exp 10 * Real.exp 10 := by rw [← Real.exp_add]; norm_num
  unfold symSqNormalizer
  rw [norm_inv, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, he]
  set W2 := ‖Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2)‖
  set W4 := ‖Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4)‖
  set G2 := ‖Complex.Gamma ((s + 5) / 2)‖
  set G4 := ‖Complex.Gamma ((s + 5) / 4)‖
  have hW2 : 0 < W2 := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hW4 : 0 < W4 := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hinv : (G2 * W2⁻¹ * (G4 * W4⁻¹))⁻¹ = (W2 / G2) * (W4 / G4) := by
    field_simp
  rw [hinv]
  have q2 : W2 / G2 ≤ 2 * Real.exp 10 * ‖(s + 5) / 2‖ ^ (1 + δ - s.re) := by
    rw [div_le_iff₀ hG2]; linarith
  have q4 : W4 / G4 ≤ 1 * Real.exp 10 * ‖(s + 5) / 4‖ ^ ((1 + δ - s.re) / 2) := by
    rw [div_le_iff₀ hG4]; linarith
  calc W2 / G2 * (W4 / G4)
      ≤ (2 * Real.exp 10 * ‖(s + 5) / 2‖ ^ (1 + δ - s.re)) *
        (1 * Real.exp 10 * ‖(s + 5) / 4‖ ^ ((1 + δ - s.re) / 2)) :=
        mul_le_mul q2 q4 (by positivity) (by positivity)
    _ = _ := by ring

/-! ### Growth inside the strip -/

/-- Growth of `F = L · R` inside the strip: `‖F(s)‖ ≤ exp(B e^{|Im s|})` for `|Im s| ≥ 1`. -/
theorem norm_mul_symSqNormalizer_le_exp {L : ℂ → ℂ} {A B0 : ℝ}
    (hGr : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖L s‖ ≤ B0 * Real.exp (‖s‖ ^ A))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ∃ Bc : ℝ, ∀ s : ℂ, -δ < s.re → s.re < 1 + δ → 1 ≤ |s.im| →
      ‖L s * symSqNormalizer (1 + δ) s‖ ≤
        Real.exp (Bc * Real.exp |s.im|) := by
  obtain ⟨C0, hC0, hCg⟩ := exists_norm_inv_Gamma_le_strip 10
  have hcont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 4) := by
    intro x hx
    refine (Real.differentiableAt_Gamma (fun m => ?_)).continuousAt.continuousWithinAt
    intro hm; have := hx.1; rw [hm] at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  obtain ⟨G, hG⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  set m : ℕ := ⌈A⌉₊ with hm
  set K : ℝ := |B0| * |G| ^ 2 * C0 ^ 2 + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ |B0| * |G| ^ 2 * C0 ^ 2 := by positivity
    rw [hK]; linarith
  refine ⟨Real.log K + (m.factorial : ℝ) * Real.exp 2 + Real.pi, fun s h1 h2 ht => ?_⟩
  set t := s.im
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have het : 1 ≤ Real.exp |t| := Real.one_le_exp ht0
  -- the `L` factor
  have hL := hGr s (by linarith) (by linarith)
  have hns : ‖s‖ ≤ 2 + |t| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    have : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hns1 : 1 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have hpow : ‖s‖ ^ A ≤ (m.factorial : ℝ) * Real.exp 2 * Real.exp |t| := by
    have h1' : ‖s‖ ^ A ≤ (2 + |t|) ^ (m : ℝ) := by
      rcases le_or_gt 0 A with hA | hA
      · calc ‖s‖ ^ A ≤ (2 + |t|) ^ A := Real.rpow_le_rpow (norm_nonneg _) hns hA
          _ ≤ (2 + |t|) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
      · calc ‖s‖ ^ A ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hns1 hA.le
          _ ≤ (2 + |t|) ^ (m : ℝ) := Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)
    rw [Real.rpow_natCast] at h1'
    have h2' := Real.pow_div_factorial_le_exp (x := 2 + |t|) (by linarith) m
    rw [div_le_iff₀ (by positivity)] at h2'
    rw [Real.exp_add] at h2'
    linarith
  -- the normalizer
  have hGb : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 4 → ‖Complex.Gamma w‖ ≤ |G| := by
    intro w hw1 hw4
    refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
    have := hG w.re ⟨hw1, hw4⟩
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_abs_self G)
  have hR : ‖symSqNormalizer (1 + δ) s‖ ≤ |G| ^ 2 * C0 ^ 2 * Real.exp (Real.pi * |t|) := by
    unfold symSqNormalizer
    rw [norm_mul, norm_mul, norm_mul]
    have g1 := hGb ((s + 5) / 2) (by simp; linarith) (by simp; linarith)
    have g2 := hGb ((s + 5) / 4) (by simp; linarith) (by simp; linarith)
    have i1 := hCg ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2) (by simp; linarith) (by simp; linarith)
    have i2 := hCg ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4) (by simp; linarith) (by simp; linarith)
    have him1 : |((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2).im| = |t| / 2 := by simp [t, abs_div]
    have him2 : |((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4).im| = |t| / 4 := by simp [t, abs_div]
    rw [him1] at i1
    rw [him2] at i2
    have he : Real.exp (Real.pi * (|t| / 2)) * Real.exp (Real.pi * (|t| / 4)) ≤
        Real.exp (Real.pi * |t|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
    calc ‖Complex.Gamma ((s + 5) / 2)‖ *
          ‖(Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2))⁻¹‖ *
          (‖Complex.Gamma ((s + 5) / 4)‖ *
            ‖(Complex.Gamma ((((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4))⁻¹‖)
        ≤ |G| * (C0 * Real.exp (Real.pi * (|t| / 2))) *
          (|G| * (C0 * Real.exp (Real.pi * (|t| / 4)))) := by gcongr
      _ = |G| ^ 2 * C0 ^ 2 * (Real.exp (Real.pi * (|t| / 2)) * Real.exp (Real.pi * (|t| / 4))) := by
          ring
      _ ≤ |G| ^ 2 * C0 ^ 2 * Real.exp (Real.pi * |t|) := by gcongr
  have hLn : ‖L s‖ ≤ |B0| * Real.exp (‖s‖ ^ A) :=
    hL.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [norm_mul]
  calc ‖L s‖ * ‖symSqNormalizer (1 + δ) s‖
      ≤ (|B0| * Real.exp (‖s‖ ^ A)) * (|G| ^ 2 * C0 ^ 2 * Real.exp (Real.pi * |t|)) :=
        mul_le_mul hLn hR (norm_nonneg _) (by positivity)
    _ = (|B0| * |G| ^ 2 * C0 ^ 2) * Real.exp (‖s‖ ^ A + Real.pi * |t|) := by
        rw [Real.exp_add]; ring
    _ ≤ K * Real.exp (‖s‖ ^ A + Real.pi * |t|) := by
        gcongr; rw [hK]; linarith
    _ = Real.exp (Real.log K + (‖s‖ ^ A + Real.pi * |t|)) := by
        rw [Real.exp_add (Real.log K), Real.exp_log (by linarith)]
    _ ≤ Real.exp ((Real.log K + (m.factorial : ℝ) * Real.exp 2 + Real.pi) * Real.exp |t|) := by
        apply Real.exp_le_exp.mpr
        have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
        have hte : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
        nlinarith [Real.pi_pos, hpow]

end AnalyticRankExpDecay

end
