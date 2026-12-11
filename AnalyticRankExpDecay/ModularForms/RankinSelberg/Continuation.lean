/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/ModularForms/RankinSelbergContinuation.lean`.
-/

module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.LatticeThetaTransform
import Aesop.Main
import Mathlib.Tactic.Lemma

/-!
# The analytic continuation of the Rankin–Selberg transform

The modular inversion `θ(1/t; w) = t θ(t; w)` of the lattice theta function makes each
coset-integrated transform `scaledLatticeThetaIntegral f M` of
`RankinSelberg/LatticeThetaTransform.lean` into a `WeakFEPair` (`thetaWeakFEPair`), whose Mellin
transform `Λ` is meromorphic with simple poles at `0` and `1`. The Möbius combination over the
divisors `d ∣ N` of these transforms (`completedRankinSelberg`), divided by the archimedean factor
`rankinSelbergArchFactor k s = (4π)^{-(s+k-1)} Γ(s+k-1) π^{-s} Γ(s)`, is the Rankin–Selberg
function `rankinSelbergContinuation f`, holomorphic on `Re s > 0` away from `s = 1`.

## Main results

* `thetaWeakFEPair`: the scaled theta transform as a `WeakFEPair`, with its data
  (`thetaWeakFEPair_f`, `_f₀`, `_g₀`, `_k`, `_ε`).
* `completedRankinSelberg`, `rankinSelbergArchFactor`, `rankinSelbergContinuation`.
* `rankinSelbergArchFactor_ne_zero`, `differentiableAt_rankinSelbergContinuation`: the
  continuation is holomorphic on `{Re s > 0} \ {1}`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I, II*, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
-/

public section

noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane

open Matrix.SpecialLinearGroup ModularForm

open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace AnalyticRankExpDecay.ThetaRankinSelberg

/-! ### The theta transforms as weak functional-equation pairs -/

lemma scaledLatticeThetaIntegral_inv {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    scaledLatticeThetaIntegral f M (1 / t) =
      ((1 : ℂ) * ↑(t ^ (1 : ℝ))) • scaledLatticeThetaIntegral f M t := by
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht
  simp only [scaledLatticeThetaIntegral, hM, ht_inv, ht, ↓reduceDIte, ↓reduceIte,
    Real.rpow_one, one_mul, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
  have hinv := Real.latticeTheta_inv ht (posScaleH M hM ((q.out)⁻¹ • τ))
  rw [one_div, hinv]
  ring

private lemma exp_neg_mul_sqrt_isBigO_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun t : ℝ ↦ Real.exp (-c * Real.sqrt t)) =O[atTop] fun t : ℝ ↦ t ^ r := by
  by_cases hr : 0 ≤ r
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r),
      one_mul]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])).trans
      (Real.one_le_rpow ht hr)
  · push Not at hr
    let m : ℕ := Nat.ceil (-2 * r)
    have hm_ge : -2 * r ≤ (m : ℝ) := Nat.le_ceil (-2 * r)
    refine IsBigO.of_bound ((Nat.factorial m : ℝ) / c ^ m) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hpow_fac := Real.pow_div_factorial_le_exp (c * Real.sqrt t) (by positivity) m
    have hpos_den : 0 < c ^ m * (Real.sqrt t) ^ m := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) /
        (Nat.factorial m : ℝ) ≤ 1 := by
      calc (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) / (Nat.factorial m : ℝ)
          = (c * Real.sqrt t) ^ m / (Nat.factorial m : ℝ) * Real.exp (-c * Real.sqrt t) := by
            rw [mul_pow, div_mul_eq_mul_div]
        _ ≤ Real.exp (c * Real.sqrt t) * Real.exp (-c * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right hpow_fac (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show c * Real.sqrt t + -c * Real.sqrt t = 0 by ring,
              Real.exp_zero]
    have h2 : Real.exp (-c * Real.sqrt t) ≤
        ((Nat.factorial m : ℝ) / c ^ m) * ((Real.sqrt t) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ hpos_den]
      have hmul := (div_le_iff₀ hfac_pos).mp h1
      linarith
    have hpow_t : ((Real.sqrt t) ^ m)⁻¹ ≤ t ^ r := by
      have heq : ((Real.sqrt t) ^ m)⁻¹ = t ^ (-(m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
          ← Real.rpow_neg ht0.le]
        congr 1
        ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r)]
    exact h2.trans (mul_le_mul_of_nonneg_left hpow_t (by positivity))

private lemma coset_theta_sub_one_exp_sqrt_bound {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (δ : SL(2, ℤ)) {M : ℕ} (hM : 0 < M) :
    ∃ (D c : ℝ), 0 ≤ D ∧ 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      |(∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
            Real.latticeTheta t (posScaleH M hM (δ • τ))) -
        (∫ τ in ModularGroup.fd,
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k)| ≤
        D * Real.exp (-c * Real.sqrt t) := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := exists_petersson_self_exp_decay_on_fd f δ
  obtain ⟨K, hK1, hK⟩ := exists_im_smul_scale_le_mul_im δ hM
  obtain ⟨Cψ, hCψ, hψ_bound⟩ := Real.exists_riemannPsi_le_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
  let c₁ : ℝ := 2 * Real.sqrt (a * Real.pi / (2 * K))
  let c : ℝ := min c₁ (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  let C₁ : ℝ := 2 * Cψ + 2 * Real.jacobiTheta₃ 1 * Real.exp (Real.pi / 2)
  have hC₁_pos : 0 < C₁ := by
    have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    positivity
  let C₂ : ℝ := 2 * Real.jacobiTheta₃ 1 * Cψ * (2 + 2 / Real.pi)
  have hC₂_nn : 0 ≤ C₂ := by
    have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    positivity
  let D₀ : ℝ := Cf * (C₁ * (1 + 2 * K / a) + C₂)
  let volFd : ℝ := (volume : Measure ℍ).real ModularGroup.fd
  refine ⟨volFd * D₀, c, by positivity, hc, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hint_pet := integrableOn_petersson_self_fd f δ
  have hint_θ := integrableOn_coset_theta_fd f δ hM ht0
  rw [← MeasureTheory.integral_sub hint_θ hint_pet]
  have hpt_nn : ∀ τ ∈ ModularGroup.fd,
      0 ≤ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k := fun τ _ ↦ by
    have h1 := Real.one_le_latticeTheta ht0 (posScaleH M hM (δ • τ))
    have hf_nn : 0 ≤ Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k :=
      mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k)
    nlinarith
  have hpt_hi : ∀ τ ∈ ModularGroup.fd,
      Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k ≤
      D₀ * Real.exp (-c * Real.sqrt t) := fun τ hτ ↦ by
    let w : ℍ := posScaleH M hM (δ • τ)
    obtain ⟨γ, hγfd⟩ := ModularGroup.exists_smul_mem_fd w
    let w' : ℍ := γ • w
    have hw'_lo : (1 / 2 : ℝ) ≤ w'.im := one_half_le_im_of_mem_fd hγfd
    have hw'_hi : w'.im ≤ K * τ.im := hK τ hτ γ
    have hθ_eq : Real.latticeTheta t w = Real.latticeTheta t w' :=
      (Real.latticeTheta_smul t γ w).symm
    have hsub := latticeTheta_sub_one_le_of_mem_fd ht0 (w := w')
    have hterm1 : 2 * Real.riemannPsi (t / w'.im) ≤
        C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) := by
      have hexp_mono : Real.exp (-Real.pi * (t / w'.im)) ≤
          Real.exp (-Real.pi * t / (K * τ.im)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : t / (K * τ.im) ≤ t / w'.im :=
          div_le_div_of_nonneg_left ht0.le w'.im_pos hw'_hi
        have hmul := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
        linarith [show -Real.pi * (t / w'.im) = -(Real.pi * (t / w'.im)) by ring,
          show -Real.pi * t / (K * τ.im) = -(Real.pi * (t / (K * τ.im))) by ring]
      by_cases hcase : 1 / 2 ≤ t / w'.im
      · have hψ1 := hψ_bound (t / w'.im) hcase
        have hC₁_ge : 2 * Cψ ≤ C₁ * (1 + K * τ.im) := by
          have hθ3 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
          have hKy : 0 ≤ K * τ.im := mul_nonneg (zero_le_one.trans hK1) τ.im_pos.le
          dsimp only [C₁]
          nlinarith [Real.exp_pos (Real.pi / 2), mul_nonneg hC₁_pos.le hKy]
        calc 2 * Real.riemannPsi (t / w'.im)
            ≤ (2 * Cψ) * Real.exp (-Real.pi * (t / w'.im)) := by linarith
          _ ≤ (C₁ * (1 + K * τ.im)) * Real.exp (-Real.pi * t / (K * τ.im)) :=
              mul_le_mul hC₁_ge hexp_mono (Real.exp_pos _).le (by positivity)
      · push Not at hcase
        have hu_pos : 0 < t / w'.im := div_pos ht0 w'.im_pos
        have h2psi_le : 2 * Real.riemannPsi (t / w'.im) ≤ Real.jacobiTheta₃ (t / w'.im) := by
          linarith [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu_pos]
        have hθ3_le := jacobiTheta₃_le_mul_one_add_sqrt_inv hu_pos
        rw [one_div_div] at hθ3_le
        have hsqrt_le : 1 + Real.sqrt (w'.im / t) ≤ 2 * (1 + K * τ.im) := by
          have h1 : w'.im / t ≤ w'.im := div_le_self w'.im_pos.le ht
          have h2 : Real.sqrt (w'.im / t) ≤ 1 + w'.im / t := by
            nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht0.le),
              sq_nonneg (Real.sqrt (w'.im / t) - 1)]
          linarith
        have hexp_ge1 : 1 ≤ Real.exp (Real.pi / 2) * Real.exp (-Real.pi * t / (K * τ.im)) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have hlt : t / (K * τ.im) < 1 / 2 :=
            (div_le_div_of_nonneg_left ht0.le w'.im_pos hw'_hi).trans_lt hcase
          rw [show Real.pi / 2 + -Real.pi * t / (K * τ.im) =
            Real.pi * (1 / 2 - t / (K * τ.im)) by ring]
          exact mul_nonneg Real.pi_pos.le (by linarith)
        have hθ3_nn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
        calc 2 * Real.riemannPsi (t / w'.im)
            ≤ Real.jacobiTheta₃ 1 * (2 * (1 + K * τ.im)) :=
              (h2psi_le.trans hθ3_le).trans (mul_le_mul_of_nonneg_left hsqrt_le hθ3_nn)
          _ ≤ (Real.jacobiTheta₃ 1 * (2 * (1 + K * τ.im))) *
                (Real.exp (Real.pi / 2) * Real.exp (-Real.pi * t / (K * τ.im))) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
          _ = (2 * Real.jacobiTheta₃ 1 * Real.exp (Real.pi / 2)) * (1 + K * τ.im) *
                Real.exp (-Real.pi * t / (K * τ.im)) := by ring
          _ ≤ C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_)
                (Real.exp_pos _).le
              · dsimp only [C₁]
                linarith
              · have : 0 ≤ K * τ.im := mul_nonneg (zero_le_one.trans hK1) τ.im_pos.le
                linarith
    have hterm2 : 2 * Real.jacobiTheta₃ (t / w'.im) * Real.riemannPsi (t * w'.im) ≤
        C₂ * Real.exp (-c * Real.sqrt t) := by
      have hψ2 := hψ_bound (t * w'.im) (by nlinarith)
      have hθ3_le := jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht0 w'.im_pos)
      rw [one_div_div] at hθ3_le
      have hsqrt_w' : 1 + Real.sqrt (w'.im / t) ≤ 2 + w'.im := by
        have h1 : w'.im / t ≤ w'.im := div_le_self w'.im_pos.le ht
        have h2 : Real.sqrt (w'.im / t) ≤ 1 + w'.im / t := by
          nlinarith [Real.sq_sqrt (div_nonneg w'.im_pos.le ht0.le),
            sq_nonneg (Real.sqrt (w'.im / t) - 1)]
        linarith
      have hexp_split : Real.exp (-Real.pi * (t * w'.im)) ≤
          Real.exp (-Real.pi * w'.im / 2) * Real.exp (-c * Real.sqrt t) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hsqrt_le_t : Real.sqrt t ≤ t := by
          nlinarith [Real.sq_sqrt ht0.le, Real.one_le_sqrt.mpr ht]
        have hc_half : c ≤ 1 / 2 := min_le_right _ _
        have hcsqrt : c * Real.sqrt t ≤ t / 2 := by nlinarith [Real.sqrt_nonneg t]
        have hprod1 : Real.pi * (t - 1 / 2) * (1 / 2) ≤ Real.pi * (t - 1 / 2) * w'.im :=
          mul_le_mul_of_nonneg_left hw'_lo (mul_nonneg Real.pi_pos.le (by linarith))
        have hprod2 : (2 : ℝ) * (t - 1 / 2) * (1 / 2) ≤ Real.pi * (t - 1 / 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpi2 (by linarith)) (by positivity)
        linarith
      have hw'_lin : (2 + w'.im) * Real.exp (-Real.pi * w'.im / 2) ≤ 2 + 2 / Real.pi := by
        have h1 : Real.exp (-Real.pi * w'.im / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, w'.im_pos])
        have h2 : w'.im * Real.exp (-Real.pi * w'.im / 2) ≤ 2 / Real.pi := by
          have hexp_pos_arg : Real.pi * w'.im / 2 ≤ Real.exp (Real.pi * w'.im / 2) := by
            linarith [Real.add_one_le_exp (Real.pi * w'.im / 2)]
          rw [show -Real.pi * w'.im / 2 = -(Real.pi * w'.im / 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          calc w'.im = (2 / Real.pi) * (Real.pi * w'.im / 2) := by field_simp [Real.pi_ne_zero]
            _ ≤ (2 / Real.pi) * Real.exp (Real.pi * w'.im / 2) :=
                mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
        nlinarith
      have hθ3_nn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
      calc 2 * Real.jacobiTheta₃ (t / w'.im) * Real.riemannPsi (t * w'.im)
          ≤ 2 * (Real.jacobiTheta₃ 1 * (2 + w'.im)) * (Cψ * Real.exp (-Real.pi * (t * w'.im))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (hθ3_le.trans (mul_le_mul_of_nonneg_left hsqrt_w' hθ3_nn)) zero_le_two)
              hψ2 (Real.riemannPsi_nonneg _) (by positivity)
        _ ≤ 2 * (Real.jacobiTheta₃ 1 * (2 + w'.im)) *
              (Cψ * (Real.exp (-Real.pi * w'.im / 2) * Real.exp (-c * Real.sqrt t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hCψ.le)
              (by positivity)
        _ = (2 * Real.jacobiTheta₃ 1 * Cψ) *
              ((2 + w'.im) * Real.exp (-Real.pi * w'.im / 2)) * Real.exp (-c * Real.sqrt t) := by
            ring
        _ ≤ C₂ * Real.exp (-c * Real.sqrt t) := by
            dsimp only [C₂]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw'_lin (by positivity)) (Real.exp_pos _).le
    have hamgm : -(a / 2) * τ.im - Real.pi * t / (K * τ.im) ≤ -c * Real.sqrt t := by
      let u₁ : ℝ := Real.sqrt ((a / 2) * τ.im)
      let u₂ : ℝ := Real.sqrt (Real.pi * t / (K * τ.im))
      have hu₁2 : u₁ ^ 2 = (a / 2) * τ.im := Real.sq_sqrt (by positivity)
      have hu₂2 : u₂ ^ 2 = Real.pi * t / (K * τ.im) := Real.sq_sqrt (by positivity)
      have hprod : u₁ * u₂ = Real.sqrt (a * Real.pi / (2 * K)) * Real.sqrt t := by
        rw [← Real.sqrt_mul (by positivity),
          show ((a / 2) * τ.im) * (Real.pi * t / (K * τ.im)) =
            (a * Real.pi / (2 * K)) * t by field_simp [τ.im_ne_zero],
          Real.sqrt_mul (by positivity)]
      have hsq : 2 * (u₁ * u₂) ≤ u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
      have hc_le : c * Real.sqrt t ≤ c₁ * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg t)
      dsimp only [c₁] at hc_le
      linarith
    have hlin_y : (1 + K * τ.im) * Real.exp (-(a / 2) * τ.im) ≤ 1 + 2 * K / a := by
      have h1 : Real.exp (-(a / 2) * τ.im) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
      have h2 : (K * τ.im) * Real.exp (-(a / 2) * τ.im) ≤ 2 * K / a := by
        have hexp_pos_arg : (a / 2) * τ.im ≤ Real.exp ((a / 2) * τ.im) := by
          linarith [Real.add_one_le_exp ((a / 2) * τ.im)]
        rw [show -(a / 2) * τ.im = -((a / 2) * τ.im) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        calc K * τ.im = (2 * K / a) * ((a / 2) * τ.im) := by field_simp [ha.ne']
          _ ≤ (2 * K / a) * Real.exp ((a / 2) * τ.im) :=
              mul_le_mul_of_nonneg_left hexp_pos_arg (by positivity)
      nlinarith
    have hpet_le1 : Real.exp (-a * τ.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
    have hθ_sub_nn : 0 ≤ Real.latticeTheta t w' - 1 := by
      linarith [Real.one_le_latticeTheta ht0 w']
    calc Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k * Real.latticeTheta t w -
          Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k
        = (Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) * (Real.latticeTheta t w' - 1) := by
          rw [hθ_eq]
          ring
      _ ≤ (Cf * Real.exp (-a * τ.im)) *
            (C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) +
              C₂ * Real.exp (-c * Real.sqrt t)) :=
          mul_le_mul (hf_dec τ hτ) (hsub.trans (add_le_add hterm1 hterm2)) hθ_sub_nn
            (by positivity)
      _ = Cf * C₁ * ((1 + K * τ.im) * Real.exp (-(a / 2) * τ.im)) *
            Real.exp (-(a / 2) * τ.im - Real.pi * t / (K * τ.im)) +
          Cf * Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t)) := by
          have hexp_split2 : Real.exp (-a * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) =
              Real.exp (-(a / 2) * τ.im) *
                Real.exp (-(a / 2) * τ.im - Real.pi * t / (K * τ.im)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc (Cf * Real.exp (-a * τ.im)) *
                (C₁ * (1 + K * τ.im) * Real.exp (-Real.pi * t / (K * τ.im)) +
                  C₂ * Real.exp (-c * Real.sqrt t))
              = Cf * C₁ * (1 + K * τ.im) *
                  (Real.exp (-a * τ.im) * Real.exp (-Real.pi * t / (K * τ.im))) +
                Cf * Real.exp (-a * τ.im) * (C₂ * Real.exp (-c * Real.sqrt t)) := by ring
            _ = _ := by
                rw [hexp_split2]
                ring
      _ ≤ Cf * C₁ * (1 + 2 * K / a) * Real.exp (-c * Real.sqrt t) +
            Cf * 1 * (C₂ * Real.exp (-c * Real.sqrt t)) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hlin_y (by positivity))
              (Real.exp_le_exp.mpr hamgm) (Real.exp_pos _).le (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpet_le1 hCf.le)
              (by positivity))
      _ = D₀ * Real.exp (-c * Real.sqrt t) := by
          dsimp only [D₀]
          ring
  have hint_nn : 0 ≤ ∫ τ in ModularGroup.fd,
      (Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM (δ • τ)) -
        Complex.normSq ((⇑f ∣[k] δ) τ) * τ.im ^ k) :=
    setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet hpt_nn
  rw [abs_of_nonneg hint_nn]
  calc ∫ τ in ModularGroup.fd, _
      ≤ ∫ _ in ModularGroup.fd, D₀ * Real.exp (-c * Real.sqrt t) :=
        setIntegral_mono_on (hint_θ.sub hint_pet)
          (integrableOn_const ModularGroup.volume_fd_lt_top.ne)
          ModularGroup.isClosed_fd.measurableSet hpt_hi
    _ = (volFd * D₀) * Real.exp (-c * Real.sqrt t) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        dsimp only [volFd]
        ring

lemma scaledLatticeThetaIntegral_sub_isBigO_rpow {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) (r : ℝ) :
    (fun t : ℝ ↦ scaledLatticeThetaIntegral f M t - gamma0PeterssonSelf f) =O[atTop]
      fun t : ℝ ↦ t ^ r := by
  let term : SL(2, ℤ) ⧸ (Gamma0 N).withCenter → ℝ → ℝ := fun q t ↦
    (∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k *
          Real.latticeTheta t (posScaleH M hM ((q.out)⁻¹ • τ))) -
      (∫ τ in ModularGroup.fd,
        Complex.normSq ((⇑f ∣[k] (q.out)⁻¹) τ) * τ.im ^ k)
  have hsum_bigO : (∑ q ∈ Finset.univ, term q) =O[atTop] fun t : ℝ ↦ t ^ r := by
    refine Asymptotics.IsBigO.sum fun q _ ↦ ?_
    obtain ⟨D, c, _, hc, hbound⟩ := coset_theta_sub_one_exp_sqrt_bound f (q.out)⁻¹ hM
    refine (IsBigO.of_bound D ?_).trans (exp_neg_mul_sqrt_isBigO_rpow hc r)
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbound t ht
  refine (Complex.isBigO_ofReal_left.mpr hsum_bigO).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Finset.sum_apply, term, scaledLatticeThetaIntegral, gamma0PeterssonSelf,
    hM, ht, ↓reduceDIte, ↓reduceIte, ← Complex.ofReal_sub, Finset.sum_sub_distrib]

/-- The weight-$1$ Mellin `WeakFEPair` attached to `scaledLatticeThetaIntegral f M` ($M > 0$),
with constant terms `f₀ = g₀ = gamma0PeterssonSelf f` and root number `ε = 1`. -/
def thetaWeakFEPair {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) : WeakFEPair ℂ where
  f := scaledLatticeThetaIntegral f M
  g := scaledLatticeThetaIntegral f M
  k := 1
  ε := 1
  f₀ := gamma0PeterssonSelf f
  g₀ := gamma0PeterssonSelf f
  hf_int := (continuousOn_scaledLatticeThetaIntegral f hM).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_scaledLatticeThetaIntegral f hM).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq _ hx := scaledLatticeThetaIntegral_inv f hM hx
  hf_top := scaledLatticeThetaIntegral_sub_isBigO_rpow f hM
  hg_top := scaledLatticeThetaIntegral_sub_isBigO_rpow f hM

/-- Left component function of `ThetaRankinSelberg.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_f {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).f = scaledLatticeThetaIntegral f M := by
  unfold thetaWeakFEPair
  rfl

/-- Constant term of `ThetaRankinSelberg.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_f₀ {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).f₀ = gamma0PeterssonSelf f := by
  unfold thetaWeakFEPair
  rfl

/-- Functional-equation weight of `ThetaRankinSelberg.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_k {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).k = 1 := by
  unfold thetaWeakFEPair
  rfl

/-- Right constant term of `ThetaRankinSelberg.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_g₀ {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).g₀ = gamma0PeterssonSelf f := by
  unfold thetaWeakFEPair
  rfl

/-- Root number of `ThetaRankinSelberg.thetaWeakFEPair`. -/
@[simp]
theorem thetaWeakFEPair_ε {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (M : ℕ) (hM : 0 < M) :
    (thetaWeakFEPair f M hM).ε = 1 := by
  unfold thetaWeakFEPair
  rfl

/-! ### The Möbius combination and the continuation -/

private lemma div_pos_of_mem_divisors {N : ℕ} [NeZero N] {d : ℕ} (hd : d ∈ N.divisors) :
    0 < N / d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)

/-- The completed Möbius-filtered Rankin–Selberg function
$\widetilde{\Lambda}_f(s) = \frac{1}{2} N^{-s} \sum_{d \mid N} \mu(d)\,d^{-s}\,P_{N/d}.\Lambda(s)$,
holomorphic on $\mathbb{C} \setminus \{0, 1\}$. -/
def completedRankinSelberg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) *
    ∑ d ∈ N.divisors.attach,
      (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
        (thetaWeakFEPair f (N / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ s

/-- Definitional unfolding of `ThetaRankinSelberg.completedRankinSelberg`. -/
theorem completedRankinSelberg_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    completedRankinSelberg f s =
      (2 : ℂ)⁻¹ * (N : ℂ) ^ (-s) *
        ∑ d ∈ N.divisors.attach,
          (ArithmeticFunction.moebius d.1 : ℂ) * (d.1 : ℂ) ^ (-s) *
            (thetaWeakFEPair f (N / d.1)
              (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
                (Nat.pos_of_mem_divisors d.2))).Λ s := by
  unfold completedRankinSelberg
  rfl

/-- The archimedean Gamma factor
$\gamma_k(s) = \pi^{-s} \Gamma(s) (4 \pi)^{-(s + k - 1)} \Gamma(s + k - 1)$ of the weight-$k$
Rankin–Selberg integral. -/
def rankinSelbergArchFactor (k : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
    (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) * Complex.Gamma (s + (k : ℂ) - 1)

/-- Definitional unfolding of `ThetaRankinSelberg.rankinSelbergArchFactor`. -/
theorem rankinSelbergArchFactor_def (k : ℕ) (s : ℂ) :
    rankinSelbergArchFactor k s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) * Complex.Gamma (s + (k : ℂ) - 1) := by
  unfold rankinSelbergArchFactor
  rfl

/-- Meromorphic continuation $R_f(s) = \widetilde{\Lambda}_f(s) / \gamma_k(s)$ of the diagonal
Rankin–Selberg $L$-function across $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus \{1\}$. -/
def rankinSelbergContinuation {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) : ℂ :=
  completedRankinSelberg f s / rankinSelbergArchFactor k s

/-- Definitional unfolding of `ThetaRankinSelberg.rankinSelbergContinuation`. -/
theorem rankinSelbergContinuation_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (s : ℂ) :
    rankinSelbergContinuation f s = completedRankinSelberg f s / rankinSelbergArchFactor k s := by
  unfold rankinSelbergContinuation
  rfl

private lemma differentiableAt_nat_cpow_neg {m : ℕ} (hm : 0 < m) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (m : ℂ) ^ (-z)) s := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfn : (fun z : ℂ ↦ (m : ℂ) ^ (-z)) = fun z : ℂ ↦ Complex.exp (Complex.log m * (-z)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hm_ne (-z)
  rw [hfn]
  exact ((differentiableAt_const _).mul differentiableAt_id.neg).cexp

private lemma differentiableAt_pos_ofReal_cpow_neg {c : ℝ} (hc : 0 < c)
    {g : ℂ → ℂ} {s : ℂ} (hg : DifferentiableAt ℂ g s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (-g z)) s := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hfn : (fun z : ℂ ↦ (c : ℂ) ^ (-g z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log c * (-g z)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hc_ne (-g z)
  rw [hfn]
  exact ((differentiableAt_const _).mul hg.neg).cexp

/-- For $1 \le k$ and $0 < \mathrm{Re}(s)$, `rankinSelbergArchFactor k s` is nonzero. -/
theorem rankinSelbergArchFactor_ne_zero {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    rankinSelbergArchFactor k s ≠ 0 := by
  have hπ : (Real.pi : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have h4π : (4 * Real.pi : ℂ) ^ (-(s + (k : ℂ) - 1)) ≠ 0 := by
    have h4 : (4 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    rw [Complex.cpow_def_of_ne_zero h4]
    exact Complex.exp_ne_zero _
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hsk_pos : 0 < (s + (k : ℂ) - 1).re := by
    simp only [sub_re, add_re, natCast_re, one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk
    linarith
  have hGsk : Complex.Gamma (s + (k : ℂ) - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsk_pos
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hπ hGs) h4π) hGsk

/-- For $1 \le k$ and $0 < \mathrm{Re}(s)$, `rankinSelbergArchFactor k` is complex-differentiable
at $s$. -/
theorem differentiableAt_rankinSelbergArchFactor {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (rankinSelbergArchFactor k) s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z)) s :=
    differentiableAt_pos_ofReal_cpow_neg Real.pi_pos differentiableAt_id
  have h2 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s fun m hm ↦ by
      have hm_re := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hm_re
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (4 * Real.pi : ℂ) ^ (-(z + (k : ℂ) - 1))) s := by
    have hcast : (fun z : ℂ ↦ (4 * Real.pi : ℂ) ^ (-(z + (k : ℂ) - 1))) =
        fun z : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (-(z + (k : ℂ) - 1)) := by
      push_cast
      rfl
    rw [hcast]
    exact differentiableAt_pos_ofReal_cpow_neg (by positivity)
      ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
  have hsk_pos : 0 < (s + (k : ℂ) - 1).re := by
    simp only [sub_re, add_re, natCast_re, one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk
    linarith
  have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + (k : ℂ) - 1)) s :=
    (Complex.differentiableAt_Gamma (s + (k : ℂ) - 1) fun m hm ↦ by
      have hm_re := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hm_re
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
      ((differentiableAt_id.add_const (k : ℂ)).sub_const 1)
  exact ((h1.mul h2).mul h3).mul h4

/-- Complex differentiability of `completedRankinSelberg f` at every $s \notin \{0, 1\}$. -/
theorem differentiableAt_completedRankinSelberg {N : ℕ} [NeZero N] {k : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (completedRankinSelberg f) s := by
  refine ((differentiableAt_const _).mul
    (differentiableAt_nat_cpow_neg (NeZero.pos N) s)).mul
    (DifferentiableAt.fun_sum (u := N.divisors.attach) fun d _ ↦ ?_)
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  have hs1' : s ≠ ((1 : ℝ) : ℂ) := by simpa using hs1
  exact ((differentiableAt_const _).mul (differentiableAt_nat_cpow_neg hd_pos s)).mul
    ((thetaWeakFEPair f (N / d.1) (div_pos_of_mem_divisors d.2)).differentiableAt_Λ
      (Or.inl hs0) (Or.inl hs1'))

/-- For $1 \le k$, `rankinSelbergContinuation f` is complex-differentiable at every
$s \in \mathbb{C}$ with $0 < \mathrm{Re}(s)$ and $s \ne 1$. -/
theorem differentiableAt_rankinSelbergContinuation {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (rankinSelbergContinuation f) s := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  exact (differentiableAt_completedRankinSelberg f hs0 hs1).div
    (differentiableAt_rankinSelbergArchFactor hk hs)
    (rankinSelbergArchFactor_ne_zero hk hs)

end AnalyticRankExpDecay.ThetaRankinSelberg

end

end
