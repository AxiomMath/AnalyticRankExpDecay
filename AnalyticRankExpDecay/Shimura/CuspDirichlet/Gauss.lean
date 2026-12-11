module

public import AnalyticRankExpDecay.Shimura.Defs

import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

import AnalyticRankExpDecay.Shimura.Theta

/-!
# Shimura's multiplier as a Gauss sum

For `4 ∣ c`, `c > 0` and `gcd(c, r) = 1`,

`(c/r) ε_r⁻¹ · e^{πi/4} · ∑_{y mod c} e(-r y²/c) = √(2c)`.

Let `γ ∈ Γ₀(4)` have bottom row `(c, r)` and put `z_t = (-r + it)/c` (`cuspPoint`), so
`c z_t + r = it`. By the transformation law of `θ`, `θ(γ z_t) = (c/r) ε_r⁻¹ (it)^{1/2} θ(z_t)`. As
`t → 0⁺`, `Im(γ z_t) = 1/(ct) → ∞`, so the left side tends to `1`. On the right, grouping
`n = y + mc` and applying the Jacobi functional equation to each class gives
`(2ct)^{1/2} θ(z_t) = ∑_y e(-r y²/c) θ₂(y/c, i/(2ct))`, which tends to `∑_y e(-r y²/c)`.

## Main results

* `thetaS_cuspPoint`: `θ(z_t) = (2tc)^{-1/2} ∑_y e(-r y²/c) θ₂(y/c, i/(2tc))`.
* `tendsto_thetaS_cuspPoint`: `(2ct)^{1/2} θ(z_t) → ∑_y e(-r y²/c)` as `t → 0⁺`.
* `multJ_mul_gaussSum`: the Gauss sum formula above.
-/

@[expose] public section

open Complex Real Filter Topology

open scoped UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- The point `z_t = (-r + it)/c` of `ℍ`. -/
def cuspPoint (c : ℕ) (r : ℤ) (t : ℝ) (hc : 0 < c) (ht : 0 < t) : ℍ :=
  ⟨(-(r : ℂ) + (t : ℂ) * I) / c, by
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    simp only [div_natCast_im, add_im, neg_im, intCast_im, neg_zero, mul_im, ofReal_re, I_im,
      mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add]
    exact div_pos ht hc'⟩

theorem coe_cuspPoint (c : ℕ) (r : ℤ) (t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ((cuspPoint c r t hc ht : ℍ) : ℂ) = (-(r : ℂ) + (t : ℂ) * I) / c := rfl

/-- `(it)^{1/2} = t^{1/2} e^{πi/4}` for `t > 0`. -/
theorem ofReal_mul_I_cpow_half {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) * I) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (π * I / 4) := by
  rw [mul_cpow (by rw [arg_ofReal_of_nonneg ht.le, arg_I]; constructor <;> linarith [Real.pi_pos])]
  congr 1
  · rw [ofReal_cpow ht.le]; push_cast; rfl
  · rw [cpow_def, ite_eq_right I_ne_zero, log_I]
    congr 1
    ring

/-- One residue class of the theta series at `z_t`. -/
theorem hasSum_class (c : ℕ) (hc : 0 < c) (r : ℤ) {t : ℝ} (ht : 0 < t) (y : ℕ) :
    HasSum (fun m : ℤ => cexp (π * I * ((m * c + y : ℤ) : ℂ) ^ 2 *
        (2 * ((-(r : ℂ) + (t : ℂ) * I) / c))))
      (cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
        (1 / ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ)))) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set τ : ℂ := 2 * I * t * c with hτ
  set z : ℂ := 2 * I * t * y with hz
  have hτim : 0 < τ.im := by
    simp only [hτ, mul_im, mul_re, re_ofNat, I_re, im_ofNat, I_im, ofReal_re, ofReal_im,
      natCast_re, natCast_im]
    have : (0 : ℝ) < c := by exact_mod_cast hc
    nlinarith
  have hterm : ∀ m : ℤ, cexp (π * I * ((m * c + y : ℤ) : ℂ) ^ 2 *
        (2 * ((-(r : ℂ) + (t : ℂ) * I) / c))) =
      cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
        cexp (-2 * π * t * (y : ℂ) ^ 2 / c) * jacobiTheta₂_term m z τ := by
    intro m
    rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
    have hK : π * I * ((m * c + y : ℤ) : ℂ) ^ 2 * (2 * ((-(r : ℂ) + (t : ℂ) * I) / c)) =
        2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c + -2 * π * t * (y : ℂ) ^ 2 / c +
          (2 * π * I * m * z + π * I * m ^ 2 * τ) +
          ((-(r * (m ^ 2 * c + 2 * m * y)) : ℤ) : ℂ) * (2 * π * I) := by
      simp only [hz, hτ]
      push_cast
      field_simp
      ring_nf
      rw [I_sq]
      ring
    rw [hK, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hfe := jacobiTheta₂_functional_equation z τ
  have h1 : -I * τ = ((2 * t * c : ℝ) : ℂ) := by
    simp only [hτ]; push_cast; ring_nf; simp [I_sq]
  have h2 : z / τ = (y : ℂ) / c := by
    simp only [hz, hτ]; field_simp
  have h3 : -1 / τ = I / ((2 * t * c : ℝ) : ℂ) := by
    simp only [hτ]; push_cast; field_simp; ring_nf; simp [I_sq]
  have h4 : -π * I * z ^ 2 / τ = 2 * π * t * (y : ℂ) ^ 2 / c := by
    simp only [hz, hτ]; field_simp; ring_nf; simp [I_sq]
  rw [h1, h2, h3, h4] at hfe
  have hs := (hasSum_jacobiTheta₂_term z hτim).mul_left
    (cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) * cexp (-2 * π * t * (y : ℂ) ^ 2 / c))
  convert hs using 1
  · funext m; rw [hterm m]
  · rw [hfe]
    have : cexp (-2 * π * t * (y : ℂ) ^ 2 / c) * cexp (2 * π * t * (y : ℂ) ^ 2 / c) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    linear_combination (-(cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c)) *
      (1 / ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ))) * this

/-- **The theta series at `z_t`**, exactly:
`θ(z_t) = (2tc)^{-1/2} ∑_y e(-r y²/c) θ₂(y/c, i/(2tc))`. -/
theorem thetaS_cuspPoint (c : ℕ) (hc : 0 < c) (r : ℤ) {t : ℝ} (ht : 0 < t) :
    thetaS (cuspPoint c r t hc ht) = ∑ y ∈ Finset.range c,
      cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
        (1 / ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ))) := by
  have : NeZero c := ⟨hc.ne'⟩
  set w : ℂ := 2 * ((-(r : ℂ) + (t : ℂ) * I) / c) with hw
  have hwim : 0 < w.im := by
    have := (cuspPoint c r t hc ht).im_pos
    rw [UpperHalfPlane.im, coe_cuspPoint] at this
    simp only [hw, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
    linarith
  have hS : HasSum (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * w))
      (thetaS (cuspPoint c r t hc ht)) := by
    have := hasSum_jacobiTheta₂_term 0 hwim
    simp only [jacobiTheta₂_term, mul_zero, zero_add] at this
    rw [thetaS, coe_cuspPoint, jacobiTheta_eq_jacobiTheta₂]
    exact this
  have hS2 := (Int.divModEquiv c).symm.hasSum_iff.mpr hS
  have hS3 := (Equiv.prodComm (Fin c) ℤ).hasSum_iff.mpr hS2
  have hfib := hS3.prod_fiberwise (fun y : Fin c => by
    have := hasSum_class c hc r ht (y : ℕ)
    convert this using 2 with m
    simp [Function.comp, Int.divModEquiv, hw])
  rw [← Fin.sum_univ_eq_sum_range (fun y => cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
        (1 / ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ))))]
  exact hfib.unique (hasSum_fintype _)

/-- `θ₂(x, i/(2tc)) → 1` as `t → 0⁺`, for real `x`. -/
theorem tendsto_jacobiTheta₂_cuspPoint (c : ℕ) (hc : 0 < c) (x : ℝ) :
    Tendsto (fun t : ℝ => jacobiTheta₂ (x : ℂ) (I / ((2 * t * c : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have him : Tendsto (fun t : ℝ => (1 / (2 * t * c) : ℝ)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun t : ℝ => 2 * c * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun t : ℝ => 2 * c * t) (𝓝 0) (𝓝 (2 * c * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos (by positivity) ht
    have := tendsto_inv_nhdsGT_zero.comp h1
    refine this.congr (fun t => ?_)
    simp only [Function.comp, one_div]
    ring_nf
  have hθ : Tendsto (fun t : ℝ => jacobiTheta (I * ((1 / (2 * t * c) : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 1) := by
    refine TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp (tendsto_comap_iff.mpr ?_)
    refine him.congr (fun t => ?_)
    simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hθ
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hθ
  refine (TauCeti.norm_jacobiTheta₂_sub_one_le (by simp)).trans (le_of_eq ?_)
  have : (I / ((2 * t * c : ℝ) : ℂ)).im = 1 / (2 * t * c) := by rw [div_ofReal_im, I_im]
  rw [this]

/-- `(2ct)^{1/2} θ(z_t) → ∑_y e(-r y²/c)` as `t → 0⁺`. -/
theorem tendsto_thetaS_cuspPoint (c : ℕ) (hc : 0 < c) (r : ℤ) :
    Tendsto (fun t : ℝ => ∑ y ∈ Finset.range c,
        cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
          jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 (∑ y ∈ Finset.range c, cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c))) := by
  refine tendsto_finsetSum _ (fun y _ => ?_)
  have := (tendsto_jacobiTheta₂_cuspPoint c hc ((y : ℝ) / c)).const_mul
    (cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c))
  rw [mul_one] at this
  refine this.congr (fun t => ?_)
  push_cast
  rfl

/-- **Shimura's multiplier as a Gauss sum**: for `4 ∣ c`, `c > 0`, `gcd(c, r) = 1`,
`(c/r) ε_r⁻¹ e^{πi/4} ∑_{y mod c} e(-r y²/c) = √(2c)`. -/
theorem multJ_mul_gaussSum {c : ℕ} (hc : 4 ∣ c) (hc0 : 0 < c) {r : ℤ}
    (hcr : IsCoprime (c : ℤ) r) :
    multJ c r * cexp (π * I / 4) *
      ∑ y ∈ Finset.range c, cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) =
        ((√(2 * c) : ℝ) : ℂ) := by
  obtain ⟨u, v, huv⟩ := hcr
  let γ : SL(2, ℤ) := ⟨!![v, -u; (c : ℤ), r], by
    rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    have : (γ 1 0 : ℤ) = c := rfl
    rw [this]
    exact_mod_cast (ZMod.natCast_eq_zero_iff c 4).mpr hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
  set G := ∑ y ∈ Finset.range c, cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c)
  set S : ℝ → ℂ := fun t => ∑ y ∈ Finset.range c,
    cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
      jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ))
  -- the identity for each `t > 0`
  have hid : ∀ t : ℝ, (ht : 0 < t) →
      thetaS (γ • cuspPoint c r t hc0 ht) =
        multJ c r * cexp (π * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ * S t := by
    intro t ht
    rw [thetaS_smul hγ, thetaS_cuspPoint c hc0 r ht]
    have hden : ((γ 1 0 : ℤ) : ℂ) * ((cuspPoint c r t hc0 ht : ℍ) : ℂ) + ((γ 1 1 : ℤ) : ℂ) =
        (t : ℂ) * I := by
      have h10 : (γ 1 0 : ℤ) = c := rfl
      have h11 : (γ 1 1 : ℤ) = r := rfl
      rw [h10, h11, coe_cuspPoint]
      have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      push_cast
      field_simp
      ring
    have hJ : shimuraJ γ (cuspPoint c r t hc0 ht) = multJ c r * ((t : ℂ) * I) ^ (1 / 2 : ℂ) := by
      rw [shimuraJ, pairJ, ← hden]
      rfl
    rw [hJ, ofReal_mul_I_cpow_half ht]
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h2 : ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (1 / ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        ((√(2 * c) : ℝ) : ℂ)⁻¹ := by
      have hr : ((2 * t * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((2 * t * c) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [ofReal_cpow (by positivity)]; push_cast; rfl
      rw [hr, ← ofReal_one, ← ofReal_div, ← ofReal_mul, ← ofReal_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have h1 : t ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      have h3 : (c : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      field_simp
    linear_combination (multJ c r * cexp (π * I / 4) *
      (cexp (2 * π * I * (-(r : ℂ)) * (y : ℂ) ^ 2 / c) *
        jacobiTheta₂ ((y : ℂ) / c) (I / ((2 * t * c : ℝ) : ℂ)))) * h2
  -- the left side tends to `1`
  have hL : Tendsto (fun t : ℝ => if ht : 0 < t then thetaS (γ • cuspPoint c r t hc0 ht) else 0)
      (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ => (2 / c : ℝ) * t⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    let τ : ℝ → ℂ := fun t => if ht : 0 < t then 2 * ((γ • cuspPoint c r t hc0 ht : ℍ) : ℂ) else 0
    have hτ : Tendsto τ (𝓝[>] 0) (comap im atTop) := by
      rw [tendsto_comap_iff]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [τ, Function.comp, dite_eq_left ht']
      have hden : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (cuspPoint c r t hc0 ht' : ℂ) =
          (t : ℂ) * I := by
        rw [ModularGroup.denom_apply, coe_cuspPoint]
        have h10 : (γ 1 0 : ℤ) = c := rfl
        have h11 : (γ 1 1 : ℤ) = r := rfl
        rw [h10, h11]
        have : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
        push_cast
        field_simp
        ring
      have him := ModularGroup.im_smul_eq_div_normSq γ (cuspPoint c r t hc0 ht')
      rw [hden] at him
      have hz : (cuspPoint c r t hc0 ht').im = t / c := by
        rw [UpperHalfPlane.im, coe_cuspPoint]
        simp
      rw [hz] at him
      have hns : Complex.normSq ((t : ℂ) * I) = t ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]; ring
      rw [hns] at him
      rw [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
      change (2 / c : ℝ) * t⁻¹ = 2 * (γ • cuspPoint c r t hc0 ht').im
      rw [him]
      field_simp
    refine (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp hτ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [τ, Function.comp, dite_eq_left ht']
    rfl
  have hR : Tendsto (fun t : ℝ => if ht : 0 < t then thetaS (γ • cuspPoint c r t hc0 ht) else 0)
      (𝓝[>] 0) (𝓝 (multJ c r * cexp (π * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹ * G)) := by
    have := (tendsto_thetaS_cuspPoint c hc0 r).const_mul
      (multJ c r * cexp (π * I / 4) * ((√(2 * c) : ℝ) : ℂ)⁻¹)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dite_eq_left (show 0 < t from ht), hid t ht]
  have heq := tendsto_nhds_unique hR hL
  have hs : ((√(2 * c) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  field_simp at heq
  linear_combination heq


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
