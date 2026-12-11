module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.AbsMax

/-!
# Polynomial growth just to the right of `Re s = 1`

Let `F` be entire. Suppose `‖F(σ + it)‖ ≤ C (1 + |t|)^A` for `1 - 4r ≤ σ ≤ 1` (a convexity bound),
and `‖F(σ + it)‖ ≤ C (σ - 1)^(-k)` for `1 < σ ≤ 1 + 4r` (an Euler-product bound, singular at
`σ = 1`). Then `‖F(σ + it)‖ ≪ (1 + |t|)^A` uniformly for `1 ≤ σ ≤ 1 + r`.

The proof uses the maximum modulus principle on the disc of radius `R = 2r` around
`s₀ = σ₀ + it₀`, applied to `G = F · q^m` with `m = ⌈k⌉₊` and
`q(z) = (z - s₀)² + 2(σ₀ - 1)(z - s₀) + R²`. On the circle `|z - s₀| = R` we have
`|q(z)| = 2R |Re z - 1|`, which cancels the singularity `(Re z - 1)^(-k)`, and `q(s₀) = R²`.

## Main results

* `exists_norm_le_of_rightOfOne`: the bound `‖F(σ + it)‖ ≪ (1 + |t|)^A` for `1 ≤ σ ≤ 1 + r`.
* `exists_norm_le_of_rightOfOne_strip`: the same bound on the whole strip `1 - 4r ≤ σ ≤ 1 + r`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace Zeta

open Complex Metric

/-- On the circle `‖z - s₀‖ = R` the quadratic `(z - s₀)² + 2(Re s₀ - 1)(z - s₀) + R²` has norm
`2R |Re z - 1|`. -/
theorem norm_quadratic_eq_of_mem_sphere {s₀ z : ℂ} {R : ℝ}
    (hz : z ∈ sphere s₀ R) :
    ‖(z - s₀) ^ 2 + 2 * ((s₀.re - 1 : ℝ) : ℂ) * (z - s₀) + (R : ℂ) ^ 2‖ = 2 * R * |z.re - 1| := by
  rw [mem_sphere, dist_eq_norm] at hz
  set w := z - s₀ with hw
  have hconj : (R : ℂ) ^ 2 = w * (starRingEnd ℂ) w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast; ring
  have hre : w.re + (s₀.re - 1) = z.re - 1 := by
    rw [hw, Complex.sub_re]; ring
  have key : w ^ 2 + 2 * ((s₀.re - 1 : ℝ) : ℂ) * w + (R : ℂ) ^ 2
      = w * (2 * ((z.re - 1 : ℝ) : ℂ)) := by
    rw [hconj, ← hre]
    have h2 : w + (starRingEnd ℂ) w = 2 * (w.re : ℂ) := by rw [Complex.add_conj]; push_cast; ring
    push_cast
    linear_combination w * h2
  rw [key, norm_mul, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [norm_ofNat]
  ring

/-- **Growth just to the right of `Re s = 1`.** An entire function with a polynomial bound
`C (1 + |t|)^A` on `1 - 4r ≤ σ ≤ 1` and a bound `C (σ - 1)^(-k)` on `1 < σ ≤ 1 + 4r` satisfies a
polynomial bound `C' (1 + |t|)^A` on `1 ≤ σ ≤ 1 + r`. -/
theorem exists_norm_le_of_rightOfOne {F : ℂ → ℂ} (hF : Differentiable ℂ F) {r C A k : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 8) (hA : 0 ≤ A)
    (h₁ : ∀ σ t : ℝ, 1 - 4 * r ≤ σ → σ ≤ 1 → ‖F (σ + t * I)‖ ≤ C * (1 + |t|) ^ A)
    (h₂ : ∀ σ t : ℝ, 1 < σ → σ ≤ 1 + 4 * r → ‖F (σ + t * I)‖ ≤ C * (σ - 1) ^ (-k)) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 1 + r → ‖F (σ + t * I)‖ ≤ C' * (1 + |t|) ^ A := by
  have hC : 0 ≤ C := by
    have h := h₁ 1 0 (by linarith) le_rfl
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set R : ℝ := 2 * r with hRdef
  have hR : 0 < R := by positivity
  set m : ℕ := ⌈k⌉₊ with hm
  have hmk : k ≤ (m : ℝ) := Nat.le_ceil k
  refine ⟨C * 2 ^ A * (2 * R) ^ m / (R ^ 2) ^ m, by positivity, ?_⟩
  intro σ₀ t₀ hσ₀ hσ₀'
  set s₀ : ℂ := σ₀ + t₀ * I with hs₀
  have hs₀re : s₀.re = σ₀ := by simp [hs₀]
  have hs₀im : s₀.im = t₀ := by simp [hs₀]
  set q : ℂ → ℂ := fun z => (z - s₀) ^ 2 + 2 * ((s₀.re - 1 : ℝ) : ℂ) * (z - s₀) + (R : ℂ) ^ 2
    with hq
  set G : ℂ → ℂ := fun z => F z * q z ^ m with hG
  have hGd : Differentiable ℂ G := by
    have hqd : Differentiable ℂ q := by fun_prop
    exact hF.mul (hqd.pow m)
  set M : ℝ := C * 2 ^ A * (1 + |t₀|) ^ A * (2 * R) ^ m with hM
  have hbound : ∀ z ∈ sphere s₀ R, ‖G z‖ ≤ M := by
    intro z hz
    have hqz : ‖q z‖ = 2 * R * |z.re - 1| := norm_quadratic_eq_of_mem_sphere hz
    have hzs : ‖z - s₀‖ = R := by rwa [mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - σ₀| ≤ R := by
      rw [← hs₀re, ← Complex.sub_re, ← hzs]; exact Complex.abs_re_le_norm _
    have him : |z.im - t₀| ≤ R := by
      rw [← hs₀im, ← Complex.sub_im, ← hzs]; exact Complex.abs_im_le_norm _
    have hzeq' : F z = F ((z.re : ℂ) + (z.im : ℂ) * I) := by rw [Complex.re_add_im]
    rw [abs_le] at hre him
    have hGz : ‖G z‖ = ‖F z‖ * (2 * R * |z.re - 1|) ^ m := by
      simp only [hG, norm_mul, norm_pow, hqz]
    have h2A : (1 : ℝ) ≤ 2 ^ A := Real.one_le_rpow (by norm_num) hA
    have htA : (1 : ℝ) ≤ (1 + |t₀|) ^ A :=
      Real.one_le_rpow (by linarith [abs_nonneg t₀]) hA
    rcases lt_or_ge 1 z.re with h1 | h1
    · -- the singular side
      have hFz : ‖F z‖ ≤ C * (z.re - 1) ^ (-k) := by
        rw [hzeq'] at ⊢; exact h₂ _ _ h1 (by linarith)
      have hpos : 0 < z.re - 1 := by linarith
      have hle1 : z.re - 1 ≤ 1 := by linarith
      rw [hGz, abs_of_pos hpos, mul_pow]
      have hcancel : (z.re - 1) ^ (-k) * (z.re - 1) ^ m ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
        exact Real.rpow_le_one hpos.le hle1 (by linarith)
      calc ‖F z‖ * ((2 * R) ^ m * (z.re - 1) ^ m)
          ≤ C * (z.re - 1) ^ (-k) * ((2 * R) ^ m * (z.re - 1) ^ m) := by gcongr
        _ = C * (2 * R) ^ m * ((z.re - 1) ^ (-k) * (z.re - 1) ^ m) := by ring
        _ ≤ C * (2 * R) ^ m * 1 := by gcongr
        _ ≤ C * (2 * R) ^ m * (2 ^ A * (1 + |t₀|) ^ A) := by
          gcongr; nlinarith
        _ = M := by rw [hM]; ring
    · -- the convexity side
      have hFz : ‖F z‖ ≤ C * (1 + |z.im|) ^ A := by
        rw [hzeq']; exact h₁ _ _ (by linarith) h1
      have hti : 1 + |z.im| ≤ 2 * (1 + |t₀|) := by
        have : |z.im| ≤ |t₀| + R :=
          calc |z.im| = |t₀ + (z.im - t₀)| := by ring_nf
            _ ≤ |t₀| + |z.im - t₀| := abs_add_le _ _
            _ ≤ |t₀| + R := by gcongr; exact abs_le.mpr him
        linarith [abs_nonneg t₀]
      have hpow : (1 + |z.im|) ^ A ≤ 2 ^ A * (1 + |t₀|) ^ A := by
        rw [← Real.mul_rpow (by norm_num) (by linarith [abs_nonneg t₀])]
        exact Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) hti hA
      have habs : |z.re - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      rw [hGz, mul_pow]
      calc ‖F z‖ * ((2 * R) ^ m * |z.re - 1| ^ m)
          ≤ (C * (2 ^ A * (1 + |t₀|) ^ A)) * ((2 * R) ^ m * 1) := by
            gcongr
            · exact hFz.trans (by gcongr)
            · exact pow_le_one₀ (abs_nonneg _) habs
        _ = M := by rw [hM]; ring
  have hmax : ‖G s₀‖ ≤ M := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball s₀ R) isBounded_ball
      hGd.diffContOnCl ?_ ?_
    · rwa [frontier_ball s₀ hR.ne']
    · rw [closure_ball s₀ hR.ne']; exact mem_closedBall_self hR.le
  have hGs₀ : ‖G s₀‖ = ‖F s₀‖ * (R ^ 2) ^ m := by
    simp [hG, hq, norm_pow, Complex.norm_real, abs_of_pos hR]
  rw [hGs₀] at hmax
  have hR2 : 0 < (R ^ 2) ^ m := by positivity
  have htA : (1 : ℝ) ≤ (1 + |t₀|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg t₀]) hA
  rw [← le_div_iff₀ hR2] at hmax
  calc ‖F s₀‖ ≤ M / (R ^ 2) ^ m := hmax
    _ = C * 2 ^ A * (2 * R) ^ m / (R ^ 2) ^ m * (1 + |t₀|) ^ A := by rw [hM]; ring

/-- The bound of `exists_norm_le_of_rightOfOne` on the whole strip `1 - 4r ≤ σ ≤ 1 + r`,
combining it with the convexity bound on `1 - 4r ≤ σ ≤ 1`. -/
theorem exists_norm_le_of_rightOfOne_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F) {r C A k : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 8) (hA : 0 ≤ A)
    (h₁ : ∀ σ t : ℝ, 1 - 4 * r ≤ σ → σ ≤ 1 → ‖F (σ + t * I)‖ ≤ C * (1 + |t|) ^ A)
    (h₂ : ∀ σ t : ℝ, 1 < σ → σ ≤ 1 + 4 * r → ‖F (σ + t * I)‖ ≤ C * (σ - 1) ^ (-k)) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ σ t : ℝ, 1 - 4 * r ≤ σ → σ ≤ 1 + r → ‖F (σ + t * I)‖ ≤ C' * (1 + |t|) ^ A := by
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_le_of_rightOfOne hF hr hr' hA h₁ h₂
  refine ⟨max C C', le_max_of_le_right hC'0, fun σ t hσ hσ' => ?_⟩
  have hpos : 0 ≤ (1 + |t|) ^ A := Real.rpow_nonneg (by linarith [abs_nonneg t]) A
  rcases le_or_gt σ 1 with h | h
  · exact (h₁ σ t hσ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
  · exact (hC' σ t h.le hσ').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)


end Zeta


end AnalyticRankExpDecay

end
