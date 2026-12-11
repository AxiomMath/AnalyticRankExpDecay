module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import AnalyticRankExpDecay.SymmetricSquare.Convexity

/-!
# Degree-three convexity from a bound on one left line

If `F` is entire, bounded on every half-plane `Re s ≥ σ₀ > 1`, of finite order in
`-1 ≤ Re s ≤ 2`, and `|F(-δ + it)| ≤ C_δ (1 + |t|)^{3/2 + 3δ}` for small `δ > 0`, then
`|F(σ + it)| ≪_η (1 + |t|)^{3(1-σ)/2 + η}` on `0 ≤ σ ≤ 1`.

This is the Phragmén–Lindelöf argument of the convexity bound for a degree-three `L`-function,
with the functional equation used only through the bound on the left line. After normalizing by
the Gamma factor `symSqNormalizer`, the interpolated exponent on `[-δ, 1 + δ]` is
`(3/2 + 3δ)(1 + δ - σ)/(1 + 2δ) = (3/2)(1 + δ - σ)`; take `δ = min(2η/3, 1/4)`.

## Main results

* `exists_norm_le_of_left_bound`: the convexity bound above.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura

open Filter Topology Set AnalyticRankExpDecay

/-- On `Re s = -δ`, the normalized function `F · symSqNormalizer (1 + δ)` is bounded, given the
left-line bound `‖F(-δ + it)‖ ≤ C (1 + |t|)^{3/2 + 3δ}`. -/
private theorem left_edge_bound {F : ℂ → ℂ} {δ C : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hC : ∀ t : ℝ, ‖F (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 / 2 + 3 * δ))
    {s : ℂ} (hs : s.re = -δ) :
    ‖F s * symSqNormalizer (1 + δ) s‖ ≤ max C 0 * 128 * Real.exp 20 := by
  set t := s.im with ht
  have hse : s = -(δ : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs, ht]
  have hFs : ‖F s‖ ≤ max C 0 * (1 + |t|) ^ (3 / 2 + 3 * δ) := by
    rw [hse]
    exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hRb := norm_symSqNormalizer_left hδ0 hδ hs
  set Y1 := ‖(s + 5) / 2‖ with hY1
  set Y2 := ‖(s + 5) / 4‖ with hY2
  have hs5 : 1 + |t| ≤ 2 * ‖s + 5‖ := by
    have h1 := Complex.abs_re_le_norm (s + 5)
    have h2 := Complex.abs_im_le_norm (s + 5)
    have hr : (s + 5).re = 5 - δ := by simp [hs]; ring
    have hi : (s + 5).im = t := by simp [ht]
    rw [hr, abs_of_pos (by linarith)] at h1
    rw [hi] at h2
    linarith
  have hT0 : 0 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hY1b : 1 + |t| ≤ 4 * Y1 := by
    rw [hY1, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]; linarith
  have hY2b : 1 + |t| ≤ 8 * Y2 := by
    rw [hY2, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]; linarith
  have hY1p : 0 ≤ Y1 := norm_nonneg _
  have hY2p : 0 ≤ Y2 := norm_nonneg _
  have hsplit : (1 + |t|) ^ (3 / 2 + 3 * δ) =
      (1 + |t|) ^ (1 + 2 * δ) * (1 + |t|) ^ ((1 + 2 * δ) / 2) := by
    rw [← Real.rpow_add' hT0 (by linarith)]; ring_nf
  have hP1 : (1 + |t|) ^ (1 + 2 * δ) ≤ 16 * Y1 ^ (1 + 2 * δ) := by
    calc (1 + |t|) ^ (1 + 2 * δ) ≤ (4 * Y1) ^ (1 + 2 * δ) :=
          Real.rpow_le_rpow hT0 hY1b (by linarith)
      _ = 4 ^ (1 + 2 * δ) * Y1 ^ (1 + 2 * δ) := Real.mul_rpow (by norm_num) hY1p
      _ ≤ 16 * Y1 ^ (1 + 2 * δ) := by
          gcongr
          calc (4 : ℝ) ^ (1 + 2 * δ) ≤ 4 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 16 := by norm_num
  have hP2 : (1 + |t|) ^ ((1 + 2 * δ) / 2) ≤ 8 * Y2 ^ ((1 + 2 * δ) / 2) := by
    calc (1 + |t|) ^ ((1 + 2 * δ) / 2) ≤ (8 * Y2) ^ ((1 + 2 * δ) / 2) :=
          Real.rpow_le_rpow hT0 hY2b (by linarith)
      _ = 8 ^ ((1 + 2 * δ) / 2) * Y2 ^ ((1 + 2 * δ) / 2) := Real.mul_rpow (by norm_num) hY2p
      _ ≤ 8 * Y2 ^ ((1 + 2 * δ) / 2) := by
          gcongr
          calc (8 : ℝ) ^ ((1 + 2 * δ) / 2) ≤ 8 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 8 := by norm_num
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  rw [norm_mul]
  calc ‖F s‖ * ‖symSqNormalizer (1 + δ) s‖
      ≤ (max C 0 * ((16 * Y1 ^ (1 + 2 * δ)) * (8 * Y2 ^ ((1 + 2 * δ) / 2)))) *
          ‖symSqNormalizer (1 + δ) s‖ := by
        gcongr
        refine hFs.trans ?_
        rw [hsplit]
        gcongr
    _ = max C 0 * 128 *
          (‖symSqNormalizer (1 + δ) s‖ * Y1 ^ (1 + 2 * δ) * Y2 ^ ((1 + 2 * δ) / 2)) := by ring
    _ ≤ max C 0 * 128 * Real.exp 20 := by gcongr

theorem exists_norm_le_of_left_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hRight : ∀ σ₀ : ℝ, 1 < σ₀ → ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖F s‖ ≤ D)
    (hLeft : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, ∀ t : ℝ,
      ‖F (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 / 2 + 3 * δ))
    (hGr : ∃ A B : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ B * Real.exp (‖s‖ ^ A)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η) := by
  intro η hη
  obtain ⟨A, B0, hgr⟩ := hGr
  set δ : ℝ := min (2 * η / 3) (1 / 4) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ : δ ≤ 1 / 4 := min_le_right _ _
  have hδη : δ ≤ 2 * η / 3 := min_le_left _ _
  obtain ⟨D, hD0, hD⟩ := hRight (1 + δ) (by linarith)
  obtain ⟨CL, hCL⟩ := hLeft δ hδ0 hδ
  obtain ⟨Bc, hBc⟩ := norm_mul_symSqNormalizer_le_exp hgr hδ0 hδ
  set Cm : ℝ := max (max CL 0 * 128 * Real.exp 20) D with hCm
  set G : ℂ → ℂ := fun s => F s * symSqNormalizer (1 + δ) s with hG
  -- the two edges
  have hleft : ∀ s : ℂ, s.re = -δ → ‖G s‖ ≤ Cm := fun s hs =>
    (left_edge_bound hδ0 hδ hCL hs).trans (le_max_left _ _)
  have hright : ∀ s : ℂ, s.re = 1 + δ → ‖G s‖ ≤ Cm := by
    intro s hs
    change ‖F s * symSqNormalizer (1 + δ) s‖ ≤ Cm
    rw [norm_mul, norm_symSqNormalizer_right (1 + δ) (by linarith) hs, mul_one]
    exact (hD s hs.ge).trans (le_max_right _ _)
  -- Phragmén–Lindelöf
  have hGd : DifferentiableOn ℂ G {s : ℂ | -5 < s.re} :=
    hF.differentiableOn.mul (symSqNormalizer_differentiableOn (1 + δ))
  have hclos : closure (Complex.re ⁻¹' Ioo (-δ) (1 + δ)) ⊆ {s : ℂ | -5 < s.re} := by
    rw [Complex.closure_preimage_re, closure_Ioo (by linarith)]
    intro z hz; simp only [mem_preimage, mem_Icc] at hz; simp only [mem_ofPred_eq]; linarith [hz.1]
  have hPL : ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ → ‖G s‖ ≤ Cm := by
    intro s h1 h2
    refine PhragmenLindelof.vertical_strip (hGd.mono hclos).diffContOnCl ⟨1, ?_, Bc, ?_⟩
      hleft hright h1 h2
    · rw [lt_div_iff₀ (by linarith)]; linarith [Real.pi_gt_three]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      have him : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop, 1 ≤ |z.im| :=
        tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))
      have hstrip : ∀ᶠ z : ℂ in 𝓟 (Complex.re ⁻¹' Ioo (-δ) (1 + δ)),
          z ∈ Complex.re ⁻¹' Ioo (-δ) (1 + δ) := eventually_principal.2 fun z hz => hz
      filter_upwards [him.filter_mono inf_le_left, hstrip.filter_mono inf_le_right] with z hz1 hz2
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, one_mul]
      exact hBc z hz2.1 hz2.2 hz1
  -- back to `F`
  have hCm0 : 0 ≤ Cm := le_trans hD0 (le_max_right _ _)
  refine ⟨Cm * (2 * Real.exp 20) * 27, fun σ t h0 h1 => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hRne : symSqNormalizer (1 + δ) s ≠ 0 := by
    unfold symSqNormalizer
    have a1 := Complex.Gamma_ne_zero_of_re_pos (s := (s + 5) / 2) (by simp [hsre]; linarith)
    have a2 := Complex.Gamma_ne_zero_of_re_pos (s := (s + 5) / 4) (by simp [hsre]; linarith)
    have a3 := Complex.Gamma_ne_zero_of_re_pos
      (s := (((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 2) (by simp [hsre]; linarith)
    have a4 := Complex.Gamma_ne_zero_of_re_pos
      (s := (((2 * (1 + δ) + 5 : ℝ) : ℂ) - s) / 4) (by simp [hsre]; linarith)
    exact mul_ne_zero (mul_ne_zero a1 (inv_ne_zero a3)) (mul_ne_zero a2 (inv_ne_zero a4))
  have hFG : F s = G s * (symSqNormalizer (1 + δ) s)⁻¹ := by
    simp only [hG]; field_simp
  have hGs := hPL s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
  have hRi := norm_symSqNormalizer_inv_le hδ0 hδ (s := s) (by rw [hsre]; linarith)
    (by rw [hsre]; linarith)
  rw [hsre] at hRi
  set θ : ℝ := 1 + δ - σ with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  set M : ℝ := 3 * (1 + |t|) with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg t]
  have hs5 : ‖s + 5‖ ≤ 6 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (s + 5)).trans ?_
    have hr : (s + 5).re = σ + 5 := by simp [hsre]
    have hi : (s + 5).im = t := by simp [hsim]
    rw [hr, hi, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg t]
  have hY1 : ‖(s + 5) / 2‖ ≤ M := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num), hM]; linarith
  have hY2 : ‖(s + 5) / 4‖ ≤ M := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num), hM]; linarith
  have hprod : ‖(s + 5) / 2‖ ^ θ * ‖(s + 5) / 4‖ ^ (θ / 2) ≤ 27 * (1 + |t|) ^ (3 * θ / 2) := by
    calc ‖(s + 5) / 2‖ ^ θ * ‖(s + 5) / 4‖ ^ (θ / 2) ≤ M ^ θ * M ^ (θ / 2) := by
          gcongr
      _ = M ^ (3 * θ / 2) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ = 3 ^ (3 * θ / 2) * (1 + |t|) ^ (3 * θ / 2) := by
          rw [hM, Real.mul_rpow (by norm_num) (by linarith [abs_nonneg t])]
      _ ≤ 27 * (1 + |t|) ^ (3 * θ / 2) := by
          gcongr
          calc (3 : ℝ) ^ (3 * θ / 2) ≤ 3 ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hθ]; linarith)
            _ = 27 := by norm_num
  have hexp : (1 + |t|) ^ (3 * θ / 2) ≤ (1 + |t|) ^ (3 * (1 - σ) / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by rw [hθ]; linarith)
  rw [hFG, norm_mul]
  calc ‖G s‖ * ‖(symSqNormalizer (1 + δ) s)⁻¹‖
      ≤ Cm * (2 * Real.exp 20 * ‖(s + 5) / 2‖ ^ θ * ‖(s + 5) / 4‖ ^ (θ / 2)) :=
        mul_le_mul hGs hRi (norm_nonneg _) hCm0
    _ = Cm * (2 * Real.exp 20) * (‖(s + 5) / 2‖ ^ θ * ‖(s + 5) / 4‖ ^ (θ / 2)) := by ring
    _ ≤ Cm * (2 * Real.exp 20) * (27 * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)) := by
        exact mul_le_mul_of_nonneg_left
          (hprod.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))) (by positivity)
    _ = Cm * (2 * Real.exp 20) * 27 * (1 + |t|) ^ (3 * (1 - σ) / 2 + η) := by ring


end AnalyticRankExpDecay.Shimura

end

end
