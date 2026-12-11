module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

import AnalyticRankExpDecay.ModularForms.HalfIntegral.ThetaCocycle
import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import Mathlib.Tactic.Lemma

/-!
# Shimura's theta multiplier and `θ ∈ M_{1/2}(Γ₀(4))`

The facts about `θ(z) = ∑ e(n² z)` and Shimura's automorphy factor
`j(γ, z) = (c/d) ε_d⁻¹ (cz + d)^{1/2}` used by the unfolding and the bounds of Shimura's
integral. The cocycle relation and the transformation law are `shimuraJ_cocycle` and
`jacobiTheta_two_mul_slash` of `AnalyticRankExpDecay.ModularForms.HalfIntegral`, whose factor `shimuraJ` is
the one used here. The bound at the cusps needs no cusp-by-cusp analysis:
`F₀(w) = |ϑ(w)| (Im w)^{1/4}` is invariant under `w ↦ w + 2` and `w ↦ -1/w`, so its sum over the
three cosets of the theta group in `SL₂(ℤ)` is `SL₂(ℤ)`-invariant and `O((Im w)^{1/4})` on
`Im w ≥ 1/4`, and `2(στ) = σ'τ'` with `σ' ∈ SL₂(ℤ)` and `τ' ∈ {2τ, τ/2, (τ+1)/2}`.

## Main results

* `shimuraJ_mul`: the cocycle relation of `j` on `Γ₀(4)`.
* `thetaS_smul`: `θ(γz) = j(γ, z) θ(z)` for `γ ∈ Γ₀(4)`.
* `norm_shimuraJ`, `shimuraJ_pow_of_even`, `pairJ_neg`: `|j(γ, z)| = |cz + d|^{1/2}`,
  `j(γ, z)^{2k} = (cz + d)^k` for even `k`, and `j(-c, -d; z) = j(c, d; z)`.
* `exists_norm_thetaS_smul_le`: `|θ(στ)| Im(στ)^{1/4} ≤ C (Im τ)^{1/4}` for `σ ∈ SL₂(ℤ)`, `τ ∈ 𝒟`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. (2) 97 (1973), 440–481, §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Graduate Texts in
  Mathematics 97, Springer, New York, 1993, Ch. IV, §1.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups Real

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### Comparison with `AnalyticRankExpDecay.HalfIntegral.shimuraJ` -/

private lemma shimuraEps_eq_halfIntegral (d : ℤ) :
    shimuraEps d = AnalyticRankExpDecay.HalfIntegral.shimuraEps d := rfl

private lemma shimuraJ_eq_halfIntegral (γ : SL(2, ℤ)) (z : ℍ) :
    shimuraJ γ z = AnalyticRankExpDecay.HalfIntegral.shimuraJ γ z := by
  rw [AnalyticRankExpDecay.HalfIntegral.shimuraJ_def, ModularGroup.denom_apply,
    ← shimuraEps_eq_halfIntegral]
  rfl

/-- The cocycle relation of Shimura's factor on `Γ₀(4)`. -/
theorem shimuraJ_mul {x y : SL(2, ℤ)} (hx : x ∈ CongruenceSubgroup.Gamma0 4)
    (hy : y ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    shimuraJ (x * y) z = shimuraJ x (y • z) * shimuraJ y z := by
  simp only [shimuraJ_eq_halfIntegral]
  exact AnalyticRankExpDecay.HalfIntegral.shimuraJ_cocycle hx hy z

/-- **`θ` is modular of weight `1/2` on `Γ₀(4)`**: `θ(γz) = j(γ, z) θ(z)`. -/
theorem thetaS_smul {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    thetaS (γ • z) = shimuraJ γ z * thetaS z := by
  rw [shimuraJ_eq_halfIntegral]
  exact AnalyticRankExpDecay.HalfIntegral.jacobiTheta_two_mul_slash hγ z

/-- `|j(γ, z)| = |cz + d|^{1/2}` on `Γ₀(4)`. -/
theorem norm_shimuraJ {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    ‖shimuraJ γ z‖ = ‖((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)‖ ^ (1 / 2 : ℝ) := by
  rw [shimuraJ_eq_halfIntegral,
    AnalyticRankExpDecay.HalfIntegral.norm_shimuraJ_of_mem_gamma0 hγ,
    ModularGroup.denom_apply]

private lemma shimuraEps_pow_four {d : ℤ} (hd : Odd d) : shimuraEps d ^ 4 = 1 := by
  have h : d % 4 = 1 ∨ d % 4 = 3 := by rw [Int.odd_iff] at hd; omega
  rcases h with h | h
  · simp [shimuraEps, h]
  · simp [shimuraEps, h]

/-- `j(γ, z)^{2k} = (cz + d)^k` for even `k` (since `(c/d)² = 1`, `ε_d⁴ = 1`). -/
theorem shimuraJ_pow_of_even {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ)
    {k : ℕ} (hk : Even k) :
    shimuraJ γ z ^ (2 * k) = (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have hodd := AnalyticRankExpDecay.HalfIntegral.odd_apply_one_one_of_mem_gamma0 hγ
  have hsq : ((((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
      ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
    rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  have h4 := shimuraEps_pow_four hodd
  have hk2 := HalfIntegral.kroneckerSym_sq_eq_one_of_sl γ
  have hε : shimuraEps (γ 1 1) ≠ 0 := by
    intro h; rw [h] at h4; norm_num at h4
  have hj2 : shimuraJ γ z ^ 2 = (shimuraEps (γ 1 1))⁻¹ ^ 2 *
      (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
    simp only [shimuraJ, pairJ, multJ]
    rw [mul_pow, mul_pow, hk2, hsq, one_mul]
  rw [pow_mul, hj2, mul_pow, ← pow_mul, show 2 * (m + m) = 4 * m by ring, pow_mul, inv_pow, h4,
    inv_one, one_pow, one_mul]

/-- The factor of a bottom row does not depend on its sign: `j(-c, -d; z) = j(c, d; z)` for
`4 ∣ c`, `gcd(c, d) = 1` (equivalently `j(-γ, z) = j(γ, z)`, from the cocycle and
`j(-1, z) = 1`). -/
theorem pairJ_neg {c d : ℤ} (hc : 4 ∣ c) (hcd : IsCoprime c d) (z : ℍ) :
    pairJ (-c) (-d) z = pairJ c d z := by
  obtain ⟨u, v, huv⟩ := hcd
  let γ : SL(2, ℤ) := ⟨!![v, -u; c, d], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 4).mpr hc
  have hm1 : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem]; simp
  have h1 : pairJ c d z = shimuraJ γ z := rfl
  have h2 : pairJ (-c) (-d) z = shimuraJ (-1 * γ) z := by
    rw [neg_one_mul]; rfl
  rw [h1, h2, shimuraJ_mul hm1 hγ, shimuraJ_eq_halfIntegral (-1),
    AnalyticRankExpDecay.HalfIntegral.shimuraJ_neg_one, one_mul]

/-! ### Uniform bound at the cusps

`F₀(w) = |ϑ(w)| (Im w)^{1/4}` (`ϑ = jacobiTheta`) is invariant under `w ↦ w + 2` and `w ↦ -1/w`,
so `H(w) = F₀(w) + F₀(w + 1) + F₀(1 - 1/w)` (a sum over the cosets of the theta group) is
`SL₂(ℤ)`-invariant. `H` is `O((Im w)^{1/4})` on `Im w ≥ 1/4` (the third term through the theta
functional equation). For `σ ∈ SL₂(ℤ)` and `τ ∈ 𝒟`, `2 (στ) = σ' τ'` with `σ' ∈ SL₂(ℤ)` and
`τ' ∈ {2τ, τ/2, (τ+1)/2}`, so `|θ(στ)| Im(στ)^{1/4} = 2^{-1/4} F₀(2στ) ≤ 2^{-1/4} H(τ')`. -/

private def F0 (w : ℂ) : ℝ := ‖jacobiTheta w‖ * w.im ^ (1 / 4 : ℝ)

private def H0 (w : ℂ) : ℝ := F0 w + F0 (w + 1) + F0 (1 - 1 / w)

private lemma F0_add_two (w : ℂ) : F0 (w + 2) = F0 w := by
  simp only [F0, add_comm w 2, jacobiTheta_two_add]
  simp

private lemma im_neg_one_div (w : ℂ) : (-1 / w).im = w.im / ‖w‖ ^ 2 := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]

private lemma F0_neg_one_div {w : ℂ} (hw : 0 < w.im) : F0 (-1 / w) = F0 w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hS := jacobiTheta_S_smul ⟨w, hw⟩
  have hc : ((ModularGroup.S • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = -1 / w := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, inv_neg]
  rw [hc] at hS
  simp only [F0, hS, norm_mul, im_neg_one_div]
  have hcp : ‖(-Complex.I * (w : ℂ)) ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero (by simpa using hw0)]
    simp
  change ‖(-Complex.I * w) ^ (1 / 2 : ℂ)‖ * ‖jacobiTheta w‖ * (w.im / ‖w‖ ^ 2) ^ (1 / 4 : ℝ) = _
  rw [hcp, Real.div_rpow hw.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hn.le]
  have : ‖w‖ ^ ((2 : ℕ) * (1 / 4 : ℝ)) = ‖w‖ ^ (1 / 2 : ℝ) := by norm_num
  rw [this]
  field_simp

private lemma im_one_sub_one_div (w : ℂ) : (1 - 1 / w).im = w.im / ‖w‖ ^ 2 := by
  rw [sub_eq_add_neg, add_im, one_im, zero_add, ← neg_div, im_neg_one_div]

private lemma H0_add_one {w : ℂ} (hw : 0 < w.im) : H0 (w + 1) = H0 w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hu : 0 < (1 - 1 / (w + 1)).im := by
    rw [im_one_sub_one_div]; have : 0 < ‖w + 1‖ := norm_pos_iff.mpr hw1
    simp only [add_im, one_im, add_zero]; positivity
  have h3 : F0 (1 - 1 / (w + 1)) = F0 (1 - 1 / w) := by
    rw [← F0_neg_one_div hu, ← F0_add_two]
    congr 1
    have e1 : 1 - 1 / (w + 1) = w / (w + 1) := by field_simp; ring
    rw [e1, show -1 / (w / (w + 1)) = -(w + 1) / w by field_simp]
    field_simp
    ring
  simp only [H0]
  rw [show w + 1 + 1 = w + 2 by ring, F0_add_two, h3]
  ring

private lemma H0_neg_one_div {w : ℂ} (hw : 0 < w.im) : H0 (-1 / w) = H0 w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  simp only [H0]
  rw [F0_neg_one_div hw, show -1 / w + 1 = 1 - 1 / w by ring,
    show 1 - 1 / (-1 / w) = w + 1 by field_simp; ring]
  ring

private lemma H0_smul (γ : SL(2, ℤ)) (τ : ℍ) : H0 ((γ • τ : ℍ) : ℂ) = H0 (τ : ℂ) := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hmem using Subgroup.closure_induction generalizing τ with
  | mem g hg =>
    rcases hg with rfl | rfl
    · have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
        rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, inv_neg]
      rw [hc, H0_neg_one_div τ.im_pos]
    · rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm,
        H0_add_one τ.im_pos]
  | one => simp
  | mul a b _ _ ha hb => rw [mul_smul, ha, hb]
  | inv a _ ha => rw [← ha (a⁻¹ • τ), smul_inv_smul]

/-- Termwise comparison of theta series. -/
private lemma norm_jacobiTheta₂_le {z τ z' τ' : ℂ} (hτ' : 0 < τ'.im)
    (h : ∀ n : ℤ, ‖jacobiTheta₂_term n z τ‖ ≤ ‖jacobiTheta₂_term n z' τ'‖) :
    ‖jacobiTheta₂ z τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n z' τ'‖ := by
  have hs : Summable fun n : ℤ => ‖jacobiTheta₂_term n z' τ'‖ :=
    summable_norm_iff.mpr (hasSum_jacobiTheta₂_term z' hτ').summable
  exact tsum_of_norm_bounded hs.hasSum h

private lemma jacobiTheta_one_add (u : ℂ) : jacobiTheta (1 + u) = jacobiTheta₂ (1 / 2) u := by
  rw [jacobiTheta_eq_jacobiTheta₂]
  simp only [jacobiTheta₂]
  congr 1
  funext n
  simp only [jacobiTheta₂_term]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : ((n : ℂ) ^ 2) = n + 2 * m := by
    have : (n : ℂ) * (n - 1) = m + m := by exact_mod_cast hm
    linear_combination this
  rw [show 2 * π * Complex.I * n * 0 + π * Complex.I * n ^ 2 * (1 + u) =
      (2 * π * Complex.I * n * (1 / 2) + π * Complex.I * n ^ 2 * u) + m * (2 * π * Complex.I) by
    rw [hm']; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_jacobiTheta_one_sub_one_div {w : ℂ} (hw : 0 < w.im) :
    ‖jacobiTheta (1 - 1 / w)‖ * (1 - 1 / w).im ^ (1 / 4 : ℝ) ≤
      ‖jacobiTheta₂ (-w / 2) w‖ * w.im ^ (1 / 4 : ℝ) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (-1 / w)
  rw [show (1 / 2 : ℂ) / (-1 / w) = -w / 2 by field_simp, show -1 / (-1 / w) = w by field_simp,
    show -(π : ℂ) * Complex.I * (1 / 2) ^ 2 / (-1 / w) = π * Complex.I * w / 4 by field_simp; ring,
    show -Complex.I * (-1 / w) = Complex.I / w by ring] at hfe
  rw [im_one_sub_one_div, sub_eq_add_neg, ← neg_div, jacobiTheta_one_add, hfe]
  have hcp : ‖(Complex.I / w) ^ (1 / 2 : ℂ)‖ = (‖w‖ ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Complex.norm_cpow_of_ne_zero (by simpa using hw0)]
    simp [Real.inv_rpow hn.le]
  have hexp : ‖Complex.exp (π * Complex.I * w / 4)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (π * Complex.I * w / 4).re = -(π * w.im) / 4 := by simp [mul_re]
    rw [this]; have := Real.pi_pos; nlinarith
  rw [norm_mul, norm_mul, norm_div, norm_one, hcp, Real.div_rpow hw.le (by positivity),
    ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hn.le]
  have h12 : ‖w‖ ^ ((2 : ℕ) * (1 / 4 : ℝ)) = ‖w‖ ^ (1 / 2 : ℝ) := by norm_num
  rw [h12]
  have hp : 0 < ‖w‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
  have hy : 0 ≤ w.im ^ (1 / 4 : ℝ) := Real.rpow_nonneg hw.le _
  have hθ := norm_nonneg (jacobiTheta₂ (-w / 2) w)
  calc 1 / (‖w‖ ^ (1 / 2 : ℝ))⁻¹ * ‖Complex.exp (π * Complex.I * w / 4)‖ *
        ‖jacobiTheta₂ (-w / 2) w‖ * (w.im ^ (1 / 4 : ℝ) / ‖w‖ ^ (1 / 2 : ℝ))
      = ‖Complex.exp (π * Complex.I * w / 4)‖ *
          (‖jacobiTheta₂ (-w / 2) w‖ * w.im ^ (1 / 4 : ℝ)) := by
        field_simp
    _ ≤ 1 * (‖jacobiTheta₂ (-w / 2) w‖ * w.im ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := one_mul _

private lemma exists_H0_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, 1 / 4 ≤ w.im → H0 w ≤ K * w.im ^ (1 / 4 : ℝ) := by
  set c : ℂ := Complex.I * (1 / 4 : ℝ) with hc
  have hcim : c.im = 1 / 4 := by simp [hc]
  have hcpos : 0 < c.im := by rw [hcim]; norm_num
  set K0 : ℝ := ∑' n : ℤ, ‖jacobiTheta₂_term n 0 c‖
  set K1 : ℝ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-c / 2) c‖
  have hK0 : 0 ≤ K0 := tsum_nonneg fun _ => norm_nonneg _
  have hK1 : 0 ≤ K1 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨2 * K0 + K1, by positivity, fun w hw => ?_⟩
  have hwpos : 0 < w.im := lt_of_lt_of_le (by norm_num) hw
  have hy : 0 ≤ w.im ^ (1 / 4 : ℝ) := Real.rpow_nonneg hwpos.le _
  have hsq (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hb0 (τ : ℂ) (hτ : τ.im = w.im) : ‖jacobiTheta τ‖ ≤ K0 := by
    rw [jacobiTheta_eq_jacobiTheta₂]
    refine norm_jacobiTheta₂_le hcpos fun n => ?_
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, hτ, hcim, Real.exp_le_exp]
    simp only [Complex.zero_im, mul_zero, sub_zero]
    have := Real.pi_pos
    nlinarith [mul_nonneg (mul_nonneg this.le (hsq n)) (sub_nonneg.mpr hw)]
  have h1 : F0 w ≤ K0 * w.im ^ (1 / 4 : ℝ) := by
    simp only [F0]; gcongr; exact hb0 w rfl
  have h2 : F0 (w + 1) ≤ K0 * w.im ^ (1 / 4 : ℝ) := by
    simp only [F0, add_im, one_im, add_zero]; gcongr; exact hb0 (w + 1) (by simp)
  have h3 : F0 (1 - 1 / w) ≤ K1 * w.im ^ (1 / 4 : ℝ) := by
    refine (norm_jacobiTheta_one_sub_one_div hwpos).trans ?_
    gcongr
    refine norm_jacobiTheta₂_le hcpos fun n => ?_
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
    have hz1 : (-w / 2).im = -w.im / 2 := by simp [neg_div]
    have hz2 : (-c / 2).im = -c.im / 2 := by simp [neg_div]
    rw [hz1, hz2, hcim]
    apply Real.exp_le_exp.mpr
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
      have : (0 : ℤ) ≤ n ^ 2 - n := by nlinarith
      exact_mod_cast this
    have := Real.pi_pos
    nlinarith [mul_nonneg (mul_nonneg this.le hnn) (sub_nonneg.mpr hw)]
  simp only [H0]
  linarith

/-- `2 (σ τ) = σ' τ'` with `τ' ∈ {2τ, τ/2, (τ+1)/2}`. -/
private lemma exists_two_mul_smul (σ : SL(2, ℤ)) (τ : ℍ) :
    ∃ σ' : SL(2, ℤ), ∃ τ' : ℍ, τ.im / 2 ≤ τ'.im ∧ τ'.im ≤ 2 * τ.im ∧
      ((σ' • τ' : ℍ) : ℂ) = 2 * ((σ • τ : ℍ) : ℂ) := by
  have hdet := sl_det_eq_one σ
  have hden : ((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((σ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero σ τ
    rwa [ModularGroup.denom_apply] at this
  have hτ := τ.im_pos
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  set a := σ 0 0; set b := σ 0 1; set c := σ 1 0; set d := σ 1 1
  rcases Int.even_or_odd c with ⟨c', hc'⟩ | hc
  · -- `c` even: `σ' = (a, 2b; c/2, d)`, `τ' = 2τ`
    let σ' : SL(2, ℤ) := ⟨!![a, 2 * b; c', d], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet + b * hc'⟩
    let τ' : ℍ := ⟨2 * (τ : ℂ), by simpa using hτ⟩
    refine ⟨σ', τ', ?_, ?_, ?_⟩
    · change τ.im / 2 ≤ (2 * (τ : ℂ)).im; simp; linarith
    · change (2 * (τ : ℂ)).im ≤ 2 * τ.im; simp
    · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
      change ((a : ℂ) * (2 * τ) + ((2 * b : ℤ) : ℂ)) / ((c' : ℂ) * (2 * τ) + (d : ℂ)) = _
      have hc'' : (c : ℂ) = c' + c' := by exact_mod_cast hc'
      rw [hc''] at hden ⊢
      rw [show (c' : ℂ) * (2 * τ) + d = (c' + c') * τ + d by ring]
      field_simp
      push_cast; ring
  · rcases Int.even_or_odd d with ⟨d', hd'⟩ | hd
    · -- `d` even: `σ' = (2a, b; c, d/2)`, `τ' = τ/2`
      let σ' : SL(2, ℤ) := ⟨!![2 * a, b; c, d'], by
        rw [Matrix.det_fin_two_of]; linear_combination hdet - a * hd'⟩
      let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using hτ⟩
      refine ⟨σ', τ', ?_, ?_, ?_⟩
      · change τ.im / 2 ≤ ((τ : ℂ) / 2).im; simp
      · change ((τ : ℂ) / 2).im ≤ 2 * τ.im; simp; linarith
      · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
        change (((2 * a : ℤ) : ℂ) * (τ / 2) + (b : ℂ)) / ((c : ℂ) * (τ / 2) + (d' : ℂ)) = _
        have hd'' : (d : ℂ) = d' + d' := by exact_mod_cast hd'
        rw [hd''] at hden ⊢
        have : (c : ℂ) * (τ / 2) + d' ≠ 0 := by
          intro h; apply hden; linear_combination 2 * h
        field_simp
        push_cast; ring
    · -- `c, d` odd: `σ' = (2a, b - a; c, (d - c)/2)`, `τ' = (τ + 1)/2`
      obtain ⟨e, he⟩ : Even (d - c) := Odd.sub_odd hd hc
      let σ' : SL(2, ℤ) := ⟨!![2 * a, b - a; c, e], by
        rw [Matrix.det_fin_two_of]; linear_combination hdet - a * he⟩
      let τ' : ℍ := ⟨((τ : ℂ) + 1) / 2, by simpa using hτ⟩
      refine ⟨σ', τ', ?_, ?_, ?_⟩
      · change τ.im / 2 ≤ (((τ : ℂ) + 1) / 2).im; simp
      · change (((τ : ℂ) + 1) / 2).im ≤ 2 * τ.im; simp; linarith
      · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
        change (((2 * a : ℤ) : ℂ) * ((τ + 1) / 2) + ((b - a : ℤ) : ℂ)) /
          ((c : ℂ) * ((τ + 1) / 2) + (e : ℂ)) = _
        have he'' : (d : ℂ) = c + e + e := by
          have : d = c + e + e := by linarith
          exact_mod_cast this
        rw [he''] at hden ⊢
        have : (c : ℂ) * ((τ + 1) / 2) + e ≠ 0 := by
          intro h; apply hden; linear_combination 2 * h
        field_simp
        push_cast; ring

/-- **`θ` at the cusps**: `|θ(στ)| Im(στ)^{1/4} ≤ C (Im τ)^{1/4}` for `σ ∈ SL₂(ℤ)`, `τ ∈ 𝒟`. -/
theorem exists_norm_thetaS_smul_le :
    ∃ C : ℝ, ∀ σ : SL(2, ℤ), ∀ τ ∈ ModularGroup.fd,
      ‖thetaS (σ • τ)‖ * (σ • τ).im ^ (1 / 4 : ℝ) ≤ C * τ.im ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_H0_bound
  refine ⟨K, fun σ τ hτ => ?_⟩
  have hτim : 1 / 2 ≤ τ.im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have := τ.im_pos
    nlinarith
  obtain ⟨σ', τ', hlo, hhi, heq⟩ := exists_two_mul_smul σ τ
  set w : ℂ := 2 * ((σ • τ : ℍ) : ℂ) with hw
  have hwim : w.im = 2 * (σ • τ).im := by simp [hw]
  have hpos := (σ • τ).im_pos
  have hF : F0 w ≤ H0 w := by
    have hw1 : 0 < w.im := by rw [hwim]; positivity
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
    have a1 : 0 ≤ F0 (w + 1) := by
      simp only [F0]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by simp; linarith) _)
    have a2 : 0 ≤ F0 (1 - 1 / w) := by
      simp only [F0]
      refine mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ?_ _)
      rw [im_one_sub_one_div]; positivity
    simp only [H0]; linarith
  have hH : H0 w = H0 (τ' : ℂ) := by rw [← heq, H0_smul]
  have hτ'im : 1 / 4 ≤ τ'.im := by linarith
  have hbound := hK τ' hτ'im
  have h2 : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) := by positivity
  have hFw : F0 w = 2 ^ (1 / 4 : ℝ) * (‖thetaS (σ • τ)‖ * (σ • τ).im ^ (1 / 4 : ℝ)) := by
    simp only [F0, thetaS, hwim, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le]
    ring
  have hmono : K * τ'.im ^ (1 / 4 : ℝ) ≤ K * (2 ^ (1 / 4 : ℝ) * τ.im ^ (1 / 4 : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num) τ.im_pos.le]
    gcongr
  have := hF.trans (hH ▸ hbound |>.trans hmono)
  rw [hFw] at this
  nlinarith


end AnalyticRankExpDecay.Shimura

end

end
