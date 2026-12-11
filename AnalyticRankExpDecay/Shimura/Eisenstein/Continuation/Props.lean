module

public import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Series

import Mathlib.Analysis.Complex.LocallyUniformLimit

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.Confluent.Basic
import AnalyticRankExpDecay.Shimura.Eisenstein.CuspFourier

/-!
# Properties of the continued Fourier series `cuspSeries`

The series `cuspSeries Zf Cf N k σ s z` of `Eisenstein/Continuation/Series.lean` is entire in `s`
and continuous in `z`, by the Weierstrass M-test with the uniform bound `exists_norm_cuspTerm_le`
(on discs in `s`, and on horizontal bands in `z`). For `Re s > 2` it is `eisNorm · E_σ`, by the
Fourier expansion `eisCusp_fourier`, the constant term `confl_zero` and the identities of
`cuspZ_continuation` and `confl_continuation`.

## Main results

* `differentiable_cuspSeries`: `cuspSeries` is entire in `s`.
* `continuous_cuspSeries`: `cuspSeries` is continuous in `z`.
* `cuspSeries_eq`: `cuspSeries = eisNorm · E_σ` for `Re s > 2`.
* `exists_norm_cuspSeries_le`: `‖cuspSeries s z‖ ≤ G(s) (y + 1/y)^P` on all of `ℍ`, with `G` of
  finite order.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Eisenstein

open AnalyticRankExpDecay.Shimura

variable {N k : ℕ} {Zf : ℤ → ℂ → ℂ} {Cf : ℝ → ℝ → ℂ → ℂ}

theorem differentiable_im_cpow (z : ℍ) : Differentiable ℂ (fun s : ℂ => (z.im : ℂ) ^ s) :=
  fun s => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast z.im_pos.ne'))

theorem continuous_im_cpow (w : ℂ) : Continuous (fun z : ℍ => (z.im : ℂ) ^ w) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h1 : ContinuousAt (fun u : ℂ => u ^ w) (z.im : ℂ) :=
    continuousAt_cpow_const (ofReal_mem_slitPlane.2 z.im_pos)
  exact ContinuousAt.comp (f := fun z : ℍ => ((z.im : ℝ) : ℂ)) (x := z) h1
    (continuous_ofReal.comp UpperHalfPlane.continuous_im).continuousAt

theorem differentiable_gammaFactor (k : ℕ) : Differentiable ℂ (gammaFactor k) := by
  have hw : Differentiable ℂ (weightShift k) := by unfold weightShift; fun_prop
  have h1 : Differentiable ℂ (fun s => zetaPole (weightShift k s)) :=
      differentiable_zetaPole.comp hw
  have h2 : Differentiable ℂ
      (fun s : ℂ => (2 : ℂ) ^ (2 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) :=
    fun s => (by fun_prop : DifferentiableAt ℂ
      (fun s : ℂ => 2 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2) s).const_cpow
      (Or.inl two_ne_zero)
  have h3 : Differentiable ℂ (fun s : ℂ => (Gamma s)⁻¹) := differentiable_one_div_Gamma
  have h4 : Differentiable ℂ (fun s : ℂ => (Gamma (s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))⁻¹) :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  unfold gammaFactor
  fun_prop

theorem differentiable_cuspTerm (hZd : ∀ ℓ, Differentiable ℂ (Zf ℓ))
    (hCd : ∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y)) (hN0 : 0 < N) (z : ℍ) (ℓ : ℤ) :
    Differentiable ℂ (fun s => cuspTerm Zf Cf N k s z ℓ) := by
  have hy := differentiable_im_cpow z
  unfold cuspTerm
  split_ifs with hℓ
  · have h1 := differentiable_gammaFactor k
    have h2 : Differentiable ℂ
        (fun s : ℂ => (z.im : ℂ) ^ (1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) :=
      fun s => (by fun_prop : DifferentiableAt ℂ
        (fun s : ℂ => 1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2) s).const_cpow
        (Or.inl (by exact_mod_cast z.im_pos.ne'))
    have h0 := hZd 0
    fun_prop
  · have hH : (0 : ℝ) < cuspPeriod N := by
      have := one_le_cuspPeriod hN0; linarith
    have hC := hCd ((ℓ : ℝ) / (cuspPeriod N : ℝ)) z.im
      (div_ne_zero (by exact_mod_cast hℓ) hH.ne') z.im_pos
    have hw : Differentiable ℂ (weightShift k) := by unfold weightShift; fun_prop
    have h0 := hZd ℓ
    fun_prop

theorem differentiable_cuspConst (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (z : ℍ) :
    Differentiable ℂ (fun s => cuspConst N n σ s z) := by
  unfold cuspConst
  split_ifs
  · exact (differentiable_im_cpow z).const_mul _
  · exact differentiable_const _

theorem continuous_cuspConst (N : ℕ) (n : ℤ) (σ : SL(2, ℤ)) (s : ℂ) :
    Continuous (fun z => cuspConst N n σ s z) := by
  unfold cuspConst
  split_ifs
  · exact (continuous_im_cpow s).const_mul _
  · exact continuous_const

/-- The summable majorant of the terms. -/
theorem summable_majorant (hN0 : 0 < N) (q : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun ℓ : ℤ => (1 + |(ℓ : ℝ)|) ^ q *
      Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * y))) := by
  have hH : (0 : ℝ) < cuspPeriod N := by
    have := one_le_cuspPeriod hN0; linarith
  refine (summable_one_add_abs_rpow_mul_exp q (c := Real.pi / (cuspPeriod N : ℝ) * y)
    (by positivity)).congr fun ℓ => ?_
  congr 2; ring

/-- **Entire in `s`.** -/
theorem differentiable_cuspSeries (hN0 : 0 < N) (hZd : ∀ ℓ, Differentiable ℂ (Zf ℓ))
    (hZb : ∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A))
    (hCd : ∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y))
    (hCb : ∀ T : ℝ, ∃ A B : ℝ, ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
        ‖Cf ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
          Real.exp (-(Real.pi * |ξ| * y)))
    (σ : SL(2, ℤ)) (z : ℍ) :
    Differentiable ℂ (fun s => cuspSeries Zf Cf N k σ s z) := by
  have htsum : Differentiable ℂ (fun s => ∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ) := by
    intro s0
    set R : ℝ := ‖s0‖ + 1 with hR
    have hR1 : 1 ≤ R := by linarith [norm_nonneg s0]
    obtain ⟨G, hG, hG0, p, q, hp, hq, hb⟩ :=
        exists_norm_cuspTerm_le (k := k) hN0 hZd hZb hCd hCb hR1
    obtain ⟨M, hM⟩ := hG.bounded_on_ball
    have hy := z.im_pos
    have hsum := (summable_majorant hN0 q hy).mul_left (M R * (z.im + z.im⁻¹) ^ p)
    have hon : DifferentiableOn ℂ (fun s => ∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ)
        (Metric.ball 0 R) := by
      refine differentiableOn_tsum_of_summable_norm hsum
        (fun ℓ => (differentiable_cuspTerm hZd hCd hN0 z ℓ).differentiableOn) Metric.isOpen_ball
        ?_
      intro ℓ s hs
      rw [mem_ball_zero_iff] at hs
      have hsre : |s.re| ≤ R := (abs_re_le_norm s).trans hs.le
      refine (hb s hsre z ℓ).trans ?_
      have hGM := hM R s hsre hs.le
      have : 0 ≤ (z.im + z.im⁻¹) ^ p := Real.rpow_nonneg (by positivity) _
      calc G s * (z.im + z.im⁻¹) ^ p * (1 + |(ℓ : ℝ)|) ^ q *
            Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))
          = G s * (z.im + z.im⁻¹) ^ p * ((1 + |(ℓ : ℝ)|) ^ q *
            Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))) := by ring
        _ ≤ M R * (z.im + z.im⁻¹) ^ p * ((1 + |(ℓ : ℝ)|) ^ q *
            Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))) := by
          gcongr
    exact hon.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [hR]))
  unfold cuspSeries
  exact ((differentiable_eisNormReg N k).mul (differentiable_cuspConst N _ σ z)).add htsum

/-- **Continuous in `z`.** -/
theorem continuous_cuspSeries (hN0 : 0 < N) (hZd : ∀ ℓ, Differentiable ℂ (Zf ℓ))
    (hZb : ∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A))
    (hCd : ∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y))
    (hCc : ∀ ξ : ℝ, ∀ s : ℂ, ξ ≠ 0 → ContinuousOn (fun y => Cf ξ y s) (Set.Ioi 0))
    (hCb : ∀ T : ℝ, ∃ A B : ℝ, ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
        ‖Cf ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
          Real.exp (-(Real.pi * |ξ| * y)))
    (σ : SL(2, ℤ)) (s : ℂ) :
    Continuous (cuspSeries Zf Cf N k σ s) := by
  have hH : (0 : ℝ) < cuspPeriod N := by
    have := one_le_cuspPeriod hN0; linarith
  have hterm : ∀ ℓ : ℤ, Continuous (fun z => cuspTerm Zf Cf N k s z ℓ) := by
    intro ℓ
    unfold cuspTerm
    split_ifs with hℓ
    · exact continuous_const.mul ((continuous_im_cpow s).mul (continuous_im_cpow _))
    · have hC : Continuous (fun z : ℍ => Cf ((ℓ : ℝ) / (cuspPeriod N : ℝ)) z.im s) :=
        (hCc _ s (div_ne_zero (by exact_mod_cast hℓ) hH.ne')).comp_continuous
          UpperHalfPlane.continuous_im (fun z => z.im_pos)
      have he : Continuous (fun z : ℍ =>
          Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ))) := by
        have := UpperHalfPlane.continuous_re
        fun_prop
      exact (continuous_const.mul ((continuous_im_cpow s).mul hC)).mul he
  have htsum : Continuous (fun z => ∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ) := by
    refine continuous_iff_continuousAt.2 fun z0 => ?_
    set T : ℝ := max 1 |s.re|
    obtain ⟨G, hG, hG0, p, q, hp, hq, hb⟩ :=
      exists_norm_cuspTerm_le (k := k) hN0 hZd hZb hCd hCb (le_max_left 1 |s.re|)
    have hy0 := z0.im_pos
    set V : Set ℍ := {z | z0.im / 2 < z.im ∧ z.im < 2 * z0.im} with hV
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const)
    have hz0 : z0 ∈ V := ⟨by linarith, by linarith⟩
    have hsum := (summable_majorant hN0 q (by positivity : 0 < z0.im / 2)).mul_left
      (G s * (2 * z0.im + 2 / z0.im) ^ p)
    have hon : ContinuousOn (fun z => ∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ) V := by
      refine continuousOn_tsum (fun ℓ => (hterm ℓ).continuousOn) hsum ?_
      intro ℓ z hz
      obtain ⟨h1, h2⟩ := hz
      have hzi : 0 < z.im := z.im_pos
      refine (hb s (le_max_right _ _) z ℓ).trans ?_
      have hyy : z.im + z.im⁻¹ ≤ 2 * z0.im + 2 / z0.im := by
        have : z.im⁻¹ ≤ 2 / z0.im := by
          rw [inv_eq_one_div, div_le_div_iff₀ hzi hy0]; linarith
        linarith
      have e1 : (z.im + z.im⁻¹) ^ p ≤ (2 * z0.im + 2 / z0.im) ^ p :=
        Real.rpow_le_rpow (by positivity) hyy hp
      have e2 : Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im)) ≤
          Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * (z0.im / 2))) := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1.le (by positivity)))
      calc G s * (z.im + z.im⁻¹) ^ p * (1 + |(ℓ : ℝ)|) ^ q *
            Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))
          ≤ G s * (2 * z0.im + 2 / z0.im) ^ p * (1 + |(ℓ : ℝ)|) ^ q *
            Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * (z0.im / 2))) := by
            have := hG0 s
            gcongr
        _ = _ := by ring
    exact hon.continuousAt (hVo.mem_nhds hz0)
  unfold cuspSeries
  exact (continuous_const.mul (continuous_cuspConst N _ σ s)).add htsum

/-- **Agreement with `eisNorm · E_σ` on `Re s > 2`.** -/
theorem cuspSeries_eq (hN : 4 ∣ N) (hN0 : 0 < N) (hk : 2 ≤ k) {σ : SL(2, ℤ)}
    (hσ : 0 < σ 1 0 ∨ σ = 1)
    (hZne : ∀ (ℓ : ℤ) (s : ℂ), ℓ ≠ 0 → 2 < s.re →
        Zf ℓ s = (weightShift k s - 1) * zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) σ ℓ s)
    (hZ0 : ∀ s : ℂ, 2 < s.re →
        zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) σ 0 s =
          riemannZeta (2 * weightShift k s - 1) * Zf 0 s)
    (hCe : ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → 2 < s.re → Cf ξ y s = confl (2 * k - 1) ξ y s)
    {s : ℂ} (hs : 2 < s.re) (z : ℍ) :
    cuspSeries Zf Cf N k σ s z = eisNorm N k s * eisCusp N (2 * k - 1) σ s z := by
  have hodd : Odd (2 * (k : ℤ) - 1) := ⟨(k : ℤ) - 1, by ring⟩
  have hn3 : (3 : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
  have hn1 : (1 : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
  have hH : (0 : ℝ) < cuspPeriod N := by
    have := one_le_cuspPeriod hN0; linarith
  have hwre : 1 < (weightShift k s).re := by
    unfold weightShift
    simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re,
      one_re]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hF := (eisCusp_fourier hN hN0 hn3 hσ hs z).mul_left (eisNorm N k s)
  have hterm : ∀ ℓ : ℤ, eisNorm N k s * (cuspZ N (2 * k - 1) σ ℓ s * ((z.im : ℂ)) ^ s *
        confl (2 * k - 1) (ℓ / (cuspPeriod N : ℝ)) z.im s *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ))) =
      cuspTerm Zf Cf N k s z ℓ := by
    intro ℓ
    by_cases hℓ : ℓ = 0
    · subst hℓ
      rw [cuspTerm, ite_eq_left rfl]
      simp only [Int.cast_zero, zero_div, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [confl_zero hn1 z.im_pos hs]
      have hΓ : Complex.Gamma (2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2 - 1) =
          Gamma (weightShift k s - 1 / 2) := by
        congr 1; unfold weightShift; push_cast; ring
      rw [hΓ, mul_inv, gammaFactor, ← zetaPole_eq hwre, eisNorm]
      linear_combination
          ((weightShift k s - 1) * (weightShift k s - 1 / 2) * Gamma (weightShift k s - 1 / 2) *
        ((z.im : ℂ) ^ s * ((2 : ℂ) ^ (2 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2) *
          Real.pi * Complex.exp (Real.pi * Complex.I * ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 4)) *
          ((Gamma s)⁻¹ * (Gamma (s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))⁻¹) *
          (z.im : ℂ) ^ (1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))) * hZ0 s hs
    · rw [cuspTerm, ite_eq_right hℓ]
      have hξ : (ℓ : ℝ) / (cuspPeriod N : ℝ) ≠ 0 := div_ne_zero (by exact_mod_cast hℓ) hH.ne'
      rw [← hCe _ _ _ hξ z.im_pos hs, eisNorm]
      linear_combination (-((weightShift k s - 1 / 2) * ((z.im : ℂ) ^ s *
        Cf ((ℓ : ℝ) / (cuspPeriod N : ℝ)) z.im s) *
        Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ)))) * hZne ℓ s hℓ hs
  have h2 : HasSum (fun ℓ : ℤ => cuspTerm Zf Cf N k s z ℓ)
      (eisNorm N k s * (eisCusp N (2 * k - 1) σ s z - cuspConst N (2 * k - 1) σ s z)) := by
    convert hF using 1
    funext ℓ
    exact (hterm ℓ).symm
  have h2w : 2 * weightShift k s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [cuspSeries, h2.tsum_eq, eisNormReg_eq h2w]
  ring

/-- **The bound on all of `ℍ`**: `‖cuspSeries s z‖ ≤ G(s) (y + 1/y)^P`. -/
theorem exists_norm_cuspSeries_le (hN0 : 0 < N) (hZd : ∀ ℓ, Differentiable ℂ (Zf ℓ))
    (hZb : ∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A))
    (hCd : ∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y))
    (hCb : ∀ T : ℝ, ∃ A B : ℝ, ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
        ‖Cf ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
          Real.exp (-(Real.pi * |ξ| * y)))
    (σ : SL(2, ℤ)) {T : ℝ} (hT : 1 ≤ T) :
    ∃ G : ℂ → ℝ, PolyExp T G ∧ (∀ s, 0 ≤ G s) ∧ ∃ P : ℝ, 0 ≤ P ∧
      ∀ s : ℂ, |s.re| ≤ T → ∀ z : ℍ,
        ‖cuspSeries Zf Cf N k σ s z‖ ≤ G s * (z.im + z.im⁻¹) ^ P := by
  obtain ⟨G, hG, hG0, p, q, hp, hq, hb⟩ := exists_norm_cuspTerm_le (k := k) hN0 hZd hZb hCd hCb hT
  have hH : (0 : ℝ) < cuspPeriod N := by
    have := one_le_cuspPeriod hN0; linarith
  obtain ⟨K, Q, hK, hQ, hKb⟩ := majorant_pointwise q (c := Real.pi / (cuspPeriod N : ℝ))
    (by positivity)
  set Z₂ : ℝ := ∑' ℓ : ℤ, ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹ with hZ₂
  have hZ0 : 0 ≤ Z₂ := tsum_nonneg fun ℓ => by positivity
  set ψ : ℝ := ‖psiCusp (2 * (k : ℤ) - 1) σ (0, 1)‖
  refine ⟨fun s => ‖eisNormReg N k s‖ * ψ + G s * (K * Z₂),
    ((polyExp_eisNormReg N k T).mul (PolyExp.const ψ)
      (fun _ => norm_nonneg _)).add ((hG.mul (PolyExp.const (K * Z₂))
        (fun _ => by positivity))),
    fun s => add_nonneg (by positivity) (mul_nonneg (hG0 s) (by positivity)), T + (p + Q),
    by linarith, ?_⟩
  intro s hs z
  have hy : 0 < z.im := z.im_pos
  have hyb : 1 ≤ z.im + z.im⁻¹ := one_le_add_inv hy
  have hc : ‖cuspConst N (2 * k - 1) σ s z‖ ≤ ψ * (z.im + z.im⁻¹) ^ T := by
    unfold cuspConst
    split_ifs
    · rw [norm_mul, norm_ofReal_cpow_eq_rpow_re hy]
      exact mul_le_mul_of_nonneg_left (rpow_le_add_inv_rpow hy hs) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hbd : ∀ ℓ : ℤ, ‖cuspTerm Zf Cf N k s z ℓ‖ ≤
      G s * K * (z.im + z.im⁻¹) ^ (p + Q) * ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹ := by
    intro ℓ
    refine (hb s hs z ℓ).trans ?_
    have h1 := hKb z.im hy ℓ
    have := hG0 s
    calc G s * (z.im + z.im⁻¹) ^ p * (1 + |(ℓ : ℝ)|) ^ q *
          Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))
        = G s * (z.im + z.im⁻¹) ^ p * ((1 + |(ℓ : ℝ)|) ^ q *
          Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im))) := by ring
      _ ≤ G s * (z.im + z.im⁻¹) ^ p * (K * (z.im + z.im⁻¹) ^ Q * ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹) := by
          gcongr
      _ = G s * K * ((z.im + z.im⁻¹) ^ p * (z.im + z.im⁻¹) ^ Q) *
          ((1 + |(ℓ : ℝ)|) ^ 2)⁻¹ := by ring
      _ = _ := by rw [← Real.rpow_add (by linarith)]
  have ht : ‖∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ‖ ≤
      G s * K * (z.im + z.im⁻¹) ^ (p + Q) * Z₂ :=
    tsum_of_norm_bounded (summable_inv_one_add_abs_sq.hasSum.mul_left _) hbd
  have hT5 : (z.im + z.im⁻¹) ^ T ≤ (z.im + z.im⁻¹) ^ (T + (p + Q)) :=
    Real.rpow_le_rpow_of_exponent_le hyb (by linarith)
  have hp5 : (z.im + z.im⁻¹) ^ (p + Q) ≤ (z.im + z.im⁻¹) ^ (T + (p + Q)) :=
    Real.rpow_le_rpow_of_exponent_le hyb (by linarith)
  have hG' := hG0 s
  calc ‖cuspSeries Zf Cf N k σ s z‖
      ≤ ‖eisNormReg N k s‖ * ‖cuspConst N (2 * k - 1) σ s z‖ +
          ‖∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ‖ := by
        rw [cuspSeries, ← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖eisNormReg N k s‖ * (ψ * (z.im + z.im⁻¹) ^ (T + (p + Q))) +
          G s * K * (z.im + z.im⁻¹) ^ (T + (p + Q)) * Z₂ := by
        gcongr
        · exact hc.trans (mul_le_mul_of_nonneg_left hT5 (norm_nonneg _))
        · exact ht.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp5 (by positivity)) hZ0)
    _ = (‖eisNormReg N k s‖ * ψ + G s * (K * Z₂)) * (z.im + z.im⁻¹) ^ (T + (p + Q)) := by ring


end AnalyticRankExpDecay.Shimura.Eisenstein

end

end
