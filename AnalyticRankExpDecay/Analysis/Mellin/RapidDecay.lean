module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.MellinTransform

/-!
# Rapid decay of Mellin transforms of rapidly decreasing smooth functions

For a smooth real function `f` whose derivatives all decay faster than any power on `(0, ∞)` (for
instance a Schwartz function such as the Li majorant `F_Li`), and `0 < σ < 1`, the Mellin integral
`∫_0^∞ f(x) x^{z-1} dx` decays faster than any power of `1 + |Im z|` on the line `Re z = σ`.

The proof integrates by parts `n` times: for `Re w > 0`,
`w ∫_0^∞ f^{(m)}(x) x^{w-1} dx = -∫_0^∞ f^{(m+1)}(x) x^w dx`, so
`|𝔐f(z)| ∏_{j<n} |z + j| = |∫_0^∞ f^{(n)}(x) x^{z+n-1} dx| ≤ ∫_0^∞ |f^{(n)}(x)| x^{σ+n-1} dx`, and
`1 + |Im z| ≤ (1 + 1/σ) |z + j|`.

## Main results

* `mul_integral_iteratedDeriv_eq`: one integration by parts.
* `norm_integral_mul_prod_eq`: `n` integrations by parts on the line `Re z = σ`.
* `norm_mellinIntegral_le`: the rapid decay of the Mellin integral on the line `Re z = σ`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace Mellin

open MeasureTheory Filter Set Asymptotics Topology

variable {f : ℝ → ℝ}

/-- The Mellin integrand of `f^{(m)}` is integrable on `(0, ∞)` for `0 < Re w < m + 2`. -/
theorem integrableOn_iteratedDeriv_mul_cpow (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdec : ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ k * |iteratedDeriv n f x| ≤ C)
    (m : ℕ) {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < m + 2) :
    IntegrableOn (fun x : ℝ => ((iteratedDeriv m f x : ℝ) : ℂ) * (x : ℂ) ^ (w - 1)) (Ioi 0) := by
  have hcont : Continuous (iteratedDeriv m f) :=
    hf.continuous_iteratedDeriv m (by exact_mod_cast le_top)
  have hc : Continuous (fun x => ((iteratedDeriv m f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hcont
  have hconv : MellinConvergent (fun x => ((iteratedDeriv m f x : ℝ) : ℂ)) w := by
    apply mellinConvergent_of_isBigO_rpow (a := (m : ℝ) + 2) (b := 0)
      (hc.locallyIntegrable.locallyIntegrableOn _)
    · obtain ⟨C, hC⟩ := hdec m (m + 2)
      apply IsBigO.of_bound C
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hxp : 0 < x ^ (m + 2) := pow_pos hx _
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg hx.le]
      have hcast : x ^ ((m : ℝ) + 2) = x ^ (m + 2) := by
        rw [← Real.rpow_natCast]; push_cast; ring_nf
      rw [hcast, ← div_eq_mul_inv, le_div_iff₀ hxp, mul_comm]
      exact hC x hx
    · exact hw1
    · obtain ⟨C, hC⟩ := hdec m 0
      apply IsBigO.of_bound C
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := hC x hx
      simp only [pow_zero, one_mul] at this
      simpa [Complex.norm_real, Real.norm_eq_abs] using this
    · simpa using hw0
  simpa [MellinConvergent, mul_comm, smul_eq_mul] using hconv

/-- One integration by parts: for `0 < Re w < m + 1`,
`w ∫ f^{(m)} x^{w-1} = -∫ f^{(m+1)} x^{w}` on `(0, ∞)`. -/
theorem mul_integral_iteratedDeriv_eq (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdec : ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ k * |iteratedDeriv n f x| ≤ C)
    (m : ℕ) {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < m + 1) :
    w * ∫ x : ℝ in Ioi 0, ((iteratedDeriv m f x : ℝ) : ℂ) * (x : ℂ) ^ (w - 1) =
      -∫ x : ℝ in Ioi 0, ((iteratedDeriv (m + 1) f x : ℝ) : ℂ) * (x : ℂ) ^ w := by
  have hw : w ≠ 0 := by
    intro h; rw [h] at hw0; simp at hw0
  have hdiff : Differentiable ℝ (iteratedDeriv m f) :=
    hf.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y => ((iteratedDeriv m f y : ℝ) : ℂ))
      (((iteratedDeriv (m + 1) f x : ℝ) : ℂ)) x := by
    intro x _
    have := (hdiff x).hasDerivAt
    rw [iteratedDeriv_succ]
    exact this.ofReal_comp
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => (y : ℂ) ^ w / w)
      ((x : ℂ) ^ (w - 1)) x := by
    intro x hx
    have h1 := (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hw).div_const w
    convert h1 using 1
    field_simp
  have hint1 := integrableOn_iteratedDeriv_mul_cpow hf hdec m hw0 (by linarith)
  have hint2 : IntegrableOn (fun x : ℝ => ((iteratedDeriv (m + 1) f x : ℝ) : ℂ) * ((x : ℂ) ^ w / w))
      (Ioi 0) := by
    have := (integrableOn_iteratedDeriv_mul_cpow hf hdec (m + 1) (w := w + 1)
      (by simp; linarith) (by simp; linarith)).div_const w
    refine IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]
    ring
  obtain ⟨C₀, hC₀⟩ := hdec m 0
  obtain ⟨C₂, hC₂⟩ := hdec m (m + 2)
  have hnorm : ∀ x : ℝ, 0 < x → ‖((iteratedDeriv m f x : ℝ) : ℂ) * ((x : ℂ) ^ w / w)‖ =
      |iteratedDeriv m f x| * x ^ w.re / ‖w‖ := by
    intro x hx
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    ring
  have h0 : Tendsto (fun x : ℝ => ((iteratedDeriv m f x : ℝ) : ℂ) * ((x : ℂ) ^ w / w))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => C₀ * x ^ w.re / ‖w‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => x ^ w.re) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 w.re (Or.inr hw0.le)).tendsto
        rw [Real.zero_rpow (ne_of_gt hw0)] at h
        exact h.mono_left nhdsWithin_le_nhds
      simpa using (this.const_mul C₀).div_const ‖w‖
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [hnorm x hx]
    have := hC₀ x hx
    simp only [pow_zero, one_mul] at this
    have hxr : 0 ≤ x ^ w.re := Real.rpow_nonneg hx'.le _
    gcongr
  have hinf : Tendsto (fun x : ℝ => ((iteratedDeriv m f x : ℝ) : ℂ) * ((x : ℂ) ^ w / w))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => C₂ * x ^ (-((m : ℝ) + 2 - w.re)) / ‖w‖) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := (m : ℝ) + 2 - w.re) (by linarith)
      simpa using (this.const_mul C₂).div_const ‖w‖
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hnorm x hx]
    have hb := hC₂ x hx
    have hxp : 0 < x ^ (m + 2) := pow_pos hx _
    have hcast : x ^ ((m : ℝ) + 2) = x ^ (m + 2) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    have hsplit : x ^ (-((m : ℝ) + 2 - w.re)) = x ^ w.re / x ^ (m + 2) := by
      rw [show -((m : ℝ) + 2 - w.re) = w.re - ((m : ℝ) + 2) by ring,
        Real.rpow_sub hx, hcast]
    rw [hsplit]
    have hxr : 0 ≤ x ^ w.re := Real.rpow_nonneg hx.le _
    have key : |iteratedDeriv m f x| * x ^ w.re ≤ C₂ * (x ^ w.re / x ^ (m + 2)) := by
      rw [mul_div_assoc', le_div_iff₀ hxp]
      calc |iteratedDeriv m f x| * x ^ w.re * x ^ (m + 2)
          = x ^ w.re * (x ^ (m + 2) * |iteratedDeriv m f x|) := by ring
        _ ≤ x ^ w.re * C₂ := by gcongr
        _ = C₂ * x ^ w.re := by ring
    exact div_le_div_of_nonneg_right key (norm_nonneg _)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint1 hint2 h0 hinf
  rw [hibp]
  have : (∫ x : ℝ in Ioi 0, ((iteratedDeriv (m + 1) f x : ℝ) : ℂ) * ((x : ℂ) ^ w / w)) =
      (∫ x : ℝ in Ioi 0, ((iteratedDeriv (m + 1) f x : ℝ) : ℂ) * (x : ℂ) ^ w) / w := by
    rw [← integral_div]
    congr 1; ext x; ring
  rw [this]
  field_simp
  ring

/-- Iterating the integration by parts: on `Re z = σ ∈ (0,1)`,
`‖∫ f x^{z-1}‖ ∏_{j<n} ‖z+j‖ = ‖∫ f^{(n)} x^{z+n-1}‖`. -/
theorem norm_integral_mul_prod_eq (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdec : ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ k * |iteratedDeriv n f x| ≤ C)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (n : ℕ) :
    ‖∫ x : ℝ in Ioi 0, (f x : ℂ) * (x : ℂ) ^ (z - 1)‖ * ∏ j ∈ Finset.range n, ‖z + j‖ =
      ‖∫ x : ℝ in Ioi 0, ((iteratedDeriv n f x : ℝ) : ℂ) * (x : ℂ) ^ (z + n - 1)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have key := mul_integral_iteratedDeriv_eq hf hdec n (w := z + n)
      (by rw [Complex.add_re, Complex.natCast_re]; positivity)
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
    have e1 : (z + ((n + 1 : ℕ) : ℂ) - 1) = z + n := by push_cast; ring
    rw [e1, ← norm_neg
      (∫ x : ℝ in Ioi 0, ((iteratedDeriv (n + 1) f x : ℝ) : ℂ) * (x : ℂ) ^ (z + n)),
      ← key, norm_mul, mul_comm]

/-- **Rapid decay of the Mellin integral on a vertical line.** If `f` is smooth and all its
derivatives decay faster than any power on `(0, ∞)`, then for `0 < σ < 1` and every `n` there
is `C ≥ 0` with `‖∫_0^∞ f(x) x^{z-1} dx‖ ≤ C / (1 + |Im z|)^n` on `Re z = σ`. -/
theorem norm_mellinIntegral_le (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdec : ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ k * |iteratedDeriv n f x| ≤ C)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = σ →
      ‖∫ x : ℝ in Ioi 0, (f x : ℂ) * (x : ℂ) ^ (z - 1)‖ ≤ C / (1 + |z.im|) ^ n := by
  set B : ℝ := ∫ x : ℝ in Ioi 0, |iteratedDeriv n f x| * x ^ (σ + n - 1) with hB
  have hB0 : 0 ≤ B := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hx) _)
  refine ⟨(1 + 1 / σ) ^ n * B, by positivity, ?_⟩
  intro z hz
  have hz0 : 0 < z.re := hz ▸ hσ0
  have hz1 : z.re < 1 := hz ▸ hσ1
  have hJ : ‖∫ x : ℝ in Ioi 0, ((iteratedDeriv n f x : ℝ) : ℂ) * (x : ℂ) ^ (z + n - 1)‖ ≤ B := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [hB]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 2
    simp [hz]
  have hprod := norm_integral_mul_prod_eq hf hdec hz0 hz1 n
  have hfac : ∀ j ∈ Finset.range n, 1 + |z.im| ≤ (1 + 1 / σ) * ‖z + j‖ := by
    intro j _
    have h1 : σ ≤ ‖z + j‖ := by
      have := Complex.abs_re_le_norm (z + j)
      have hre : (z + j).re = σ + j := by simp [hz]
      rw [hre] at this
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      calc σ ≤ |σ + j| := by rw [abs_of_nonneg (by positivity)]; linarith
        _ ≤ _ := this
    have h2 : |z.im| ≤ ‖z + j‖ := by
      have := Complex.abs_im_le_norm (z + j)
      simpa using this
    have h3 : 1 ≤ ‖z + j‖ / σ := by rw [le_div_iff₀ hσ0]; linarith
    calc 1 + |z.im| ≤ ‖z + j‖ / σ + ‖z + j‖ := by linarith
      _ = (1 + 1 / σ) * ‖z + j‖ := by field_simp; ring
  have hpow : (1 + |z.im|) ^ n ≤ (1 + 1 / σ) ^ n * ∏ j ∈ Finset.range n, ‖z + j‖ := by
    calc (1 + |z.im|) ^ n = ∏ _j ∈ Finset.range n, (1 + |z.im|) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range n, ((1 + 1 / σ) * ‖z + j‖) := by
          gcongr with j hj
          exact hfac j hj
      _ = (1 + 1 / σ) ^ n * ∏ j ∈ Finset.range n, ‖z + j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hpos : 0 < (1 + |z.im|) ^ n := by positivity
  rw [le_div_iff₀ hpos]
  calc ‖∫ x : ℝ in Ioi 0, (f x : ℂ) * (x : ℂ) ^ (z - 1)‖ * (1 + |z.im|) ^ n
      ≤ ‖∫ x : ℝ in Ioi 0, (f x : ℂ) * (x : ℂ) ^ (z - 1)‖ *
          ((1 + 1 / σ) ^ n * ∏ j ∈ Finset.range n, ‖z + j‖) := by gcongr
    _ = (1 + 1 / σ) ^ n * (‖∫ x : ℝ in Ioi 0, (f x : ℂ) * (x : ℂ) ^ (z - 1)‖ *
          ∏ j ∈ Finset.range n, ‖z + j‖) := by ring
    _ ≤ (1 + 1 / σ) ^ n * B := by rw [hprod]; gcongr


end Mellin


end AnalyticRankExpDecay

end
