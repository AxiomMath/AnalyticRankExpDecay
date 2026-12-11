module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Mellin.RapidDecay
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.VerticalStrip
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Separated.Identity
import AnalyticRankExpDecay.SecondMoment.Separated.ReciprocalSmoothing
import Mathlib.Tactic.Lemma

/-!
# The nonzero frequencies of the Li moment

This file bounds the normalized nonzero-frequency term `liNonzeroTerm g h X N t` of the Li
moment. Starting from the separated identity `liNonzeroTerm_eq_separated` and the uniform
residual-smoothing bound `exists_norm_gaussResidualSmoothing_le`, the triple vertical integral is
estimated pointwise: the Mellin transforms of the cutoff and of the majorant decay rapidly on
their lines, the numerator polynomials `P_h(Δ k; L, t)` are bounded and continuous in `t`, and
the remaining weight `((1 + |u|)(1 + |v|))⁻⁹` is integrable on `ℝ × ℝ`. The dyadic sums are
finite, since `P_h(Δ k; L, t)` vanishes once `4L < 1`, so they extend to double series over
`j₁, j₂`.

## Main results

* `liNonzeroTerm_norm_le`: `‖liNonzeroTerm g h X N t‖` is at most
  `C X^{-3/5} N^{1/5} (1 + |t|)^{1/5}` times a double dyadic series of `e^{-c √(log 2^{j₁+j₂+1})}`
  against the integrals over `ℝ × ℝ` of the squarefree-frequency sums of
  `|k|^{-3/5} ‖P_h(Δ k; N_{ℓ₁}, t + u) P_h(Δ k; N_{ℓ₂}, -t + v)‖ ((1 + |u|)(1 + |v|))⁻⁹`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter

/-! ### Vanishing at short lengths and the squarefree filter -/

/-- `P_h(m; N, t)` vanishes when `⌊4N⌋₊ = 0`, i.e. once `4N < 1`: the defining sum is empty. -/
private lemma liPolynomialG_eq_zero_of_floor (g h : HolomorphicNewform) (m : ℤ) (N t : ℝ)
    (hN : ⌊4 * N⌋₊ = 0) :
    liPolynomialG g h m N t = 0 := by
  unfold liPolynomialG liPolynomial
  simp [hN]

/-- For `ℓ ∈ {-1,0,1,2}`, `N ≥ 1` and `R > 8N`, the separated length satisfies `4 N_ℓ(N,R) < 1`. -/
private lemma four_mul_liSeparatedLength_lt_one {N R : ℝ} {ell : ℤ} (hN : 1 ≤ N)
    (hR : 8 * N < R) (hell : ell = -1 ∨ ell = 0 ∨ ell = 1 ∨ ell = 2) :
    4 * liSeparatedLength N R ell < 1 := by
  rcases hell with rfl | rfl | rfl | rfl
  · rw [liSeparatedLength]
    have hpow : (2 : ℝ) ^ ((-1 : ℤ) : ℝ) = 2⁻¹ := by
      have h : ((-1 : ℤ) : ℝ) = -(1 : ℝ) := by norm_num
      rw [h, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
    rw [hpow]
    rw [inv_eq_one_div]
    have hR0 : 0 < R := by nlinarith [hN, hR]
    have h : 4 * (N / ((1 / 2) * R)) = (8 * N) / R := by
      field_simp
      norm_num
    rw [h]
    rw [div_lt_one hR0]
    exact hR
  · rw [liSeparatedLength]
    have hpow : (2 : ℝ) ^ ((0 : ℤ) : ℝ) = 1 := by
      have h : ((0 : ℤ) : ℝ) = (0 : ℝ) := by norm_num
      rw [h, Real.rpow_zero]
    rw [hpow, one_mul]
    have hR0 : 0 < R := by nlinarith [hN, hR]
    have h : 4 * (N / R) = (4 * N) / R := by
      field_simp
    rw [h]
    rw [div_lt_one hR0]
    nlinarith [hN, hR]
  · rw [liSeparatedLength]
    have hpow : (2 : ℝ) ^ ((1 : ℤ) : ℝ) = 2 := by
      have h : ((1 : ℤ) : ℝ) = (1 : ℝ) := by norm_num
      rw [h, Real.rpow_one]
    rw [hpow]
    have hR0 : 0 < R := by nlinarith [hN, hR]
    have h : 4 * (N / (2 * R)) = (4 * N) / (2 * R) := by
      field_simp
    rw [h]
    rw [div_lt_one (by positivity)]
    nlinarith [hN, hR]
  · rw [liSeparatedLength]
    have hpow : (2 : ℝ) ^ ((2 : ℤ) : ℝ) = 4 := by
      have h : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h, Real.rpow_two]
      norm_num
    rw [hpow]
    have hR0 : 0 < R := by nlinarith [hN, hR]
    have h : 4 * (N / (4 * R)) = (4 * N) / (4 * R) := by
      field_simp
    rw [h]
    rw [div_lt_one (by positivity)]
    nlinarith [hN, hR]

/-- For `ℓ ∈ {-1,0,1,2}`, `N ≥ 1` and `R > 8N`, the separated length is below the
`1/4` threshold: `⌊4 N_ℓ(N,R)⌋₊ = 0`. -/
private lemma liSeparatedLength_floor_eq_zero {N R : ℝ} {ell : ℤ} (hN : 1 ≤ N)
    (hR : 8 * N < R) (hell : ell = -1 ∨ ell = 0 ∨ ell = 1 ∨ ell = 2) :
    ⌊4 * liSeparatedLength N R ell⌋₊ = 0 := by
  rw [Nat.floor_eq_zero]
  exact four_mul_liSeparatedLength_lt_one hN hR hell

/-- For fixed `N`, all sufficiently large dyadic radii exceed `8N`: there is `j₀` with
`8N < 2^j` for every `j ≥ j₀`. -/
private lemma exists_large_dyadic (N : ℝ) : ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → 8 * N < (2 : ℝ) ^ j := by
  have h : ∀ᶠ j in atTop, 8 * N < (2 : ℝ) ^ j :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (8 * N))
  rcases Filter.eventually_atTop.1 h with ⟨j₀, hj₀⟩
  exact ⟨j₀, hj₀⟩

/-- For `j` large enough, every `P_h(Δ k₁; N_ℓ(N, 2^j), t)` vanishes. -/
private lemma liPolynomialG_eq_zero_of_large_dyadic (g h : HolomorphicNewform) {N t : ℝ}
    (hN : 1 ≤ N) {ell : ℤ} (hell : ell = -1 ∨ ell = 0 ∨ ell = 1 ∨ ell = 2) {j₀ : ℕ}
    (hj₀ : ∀ j : ℕ, j₀ ≤ j → 8 * N < (2 : ℝ) ^ j) {j : ℕ} (hj : j₀ ≤ j) (m : ℤ) :
    liPolynomialG g h m (liSeparatedLength N ((2 : ℝ) ^ j) ell) t = 0 := by
  exact liPolynomialG_eq_zero_of_floor g h m _ t
    (liSeparatedLength_floor_eq_zero hN (hj₀ j hj) hell)

/-- Norm bound for the vertical integral: `‖𝒱_α(F)‖ ≤ (1/2π) ∫_ℝ ‖F(α+it)‖ dt`. -/
private lemma norm_verticalIntegral_le (alpha : ℝ) (F : ℂ → ℂ) :
    ‖verticalIntegral alpha F‖ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ‖F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  unfold verticalIntegral
  have hnorm : ‖∫ t : ℝ, F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∫ t : ℝ, ‖F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  calc
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          have hc : 1 / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by
            rw [Complex.ofReal_div]
            norm_num [Complex.ofReal_mul]
          rw [hc, ← Complex.real_smul]
          rw [norm_smul]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F (((alpha : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)

open scoped Classical in
/-- A squarefree integer is nonzero, so filtering by `k ≠ 0 ∧ Squarefree k` is filtering by
`Squarefree k`. -/
private lemma filter_ne_zero_and_squarefree_eq (a b : ℤ) :
    (Finset.Icc a b).filter (fun k : ℤ => k ≠ 0 ∧ Squarefree k) =
      (Finset.Icc a b).filter (fun k : ℤ => Squarefree k) := by
  classical
  apply Finset.ext
  intro k
  by_cases hk : k ∈ Finset.Icc a b
  · simp only [Finset.mem_filter, hk, true_and]
    constructor
    · rintro ⟨hne, hsf⟩
      exact hsf
    · intro hsf
      exact ⟨Squarefree.ne_zero hsf, hsf⟩
  · simp [hk]

/-! ### Mellin decay of the cutoff and of the majorant -/

/-- Twelve-fold (indeed any-fold) decay of `𝔐G` on the line `Re w = 1/10`. -/
private lemma liCutoff_mellin_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re = 1 / 10 →
      ‖mellinTransform (fun x : ℝ => (liCutoff x : ℂ)) w‖ ≤ C / (1 + |w.im|) ^ 12 := by
  obtain ⟨C, hC, h⟩ := liCutoff_mellin_decay (1 / 10) (1 / 10) 12
  exact ⟨C, hC, fun w hw => h w ⟨le_of_eq hw.symm, le_of_eq hw⟩⟩

private lemma liMajorant_smooth_decay :
    ContDiff ℝ (⊤ : ℕ∞) liMajorant ∧
      ∀ n k : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ^ k * |iteratedDeriv n liMajorant x| ≤ C := by
  obtain ⟨φ, hφ⟩ := (liMajorant_spec).2.2.1
  refine ⟨hφ ▸ φ.smooth ⊤, fun n k => ⟨SchwartzMap.seminorm ℝ k n φ, fun x hx => ?_⟩⟩
  have h := SchwartzMap.le_seminorm ℝ k n φ x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hφ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hx] at h
  exact h

private lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos.eq_1, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have e1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have e2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  have := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Rapid decay of `A_F` on the line `Re s = 3/5`. -/
private lemma liCosineMellinKernel_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = 3 / 5 →
      ‖liCosineMellinKernel s‖ ≤ C / (1 + |s.im|) ^ 26 := by
  obtain ⟨hsm, hdec⟩ := liMajorant_smooth_decay
  obtain ⟨CM, hCM0, hCM⟩ := Mellin.norm_mellinIntegral_le hsm hdec
    (σ := 2 / 5) (by norm_num) (by norm_num) 27
  obtain ⟨CG, hCG0, hCG⟩ := Complex.exists_norm_Gamma_le_strip (a := 3 / 5) (b := 3 / 5)
    (by norm_num)
  refine ⟨2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * CM * CG, by positivity, fun s hs => ?_⟩
  set y := s.im with hy
  have hy1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hy0 : (0 : ℝ) < 1 + |y| := by linarith
  have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = (2 * Real.pi) ^ (-(3 / 5 : ℝ)) := by
    have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hs]
  have hM : ‖mellinTransform (fun x => (liMajorant x : ℂ)) (1 - s)‖ ≤ CM / (1 + |y|) ^ 27 := by
    have := hCM (1 - s) (by simp [hs]; norm_num)
    have him : (1 - s).im = -y := by simp [hy]
    rw [him, abs_neg] at this
    exact this
  have hG : ‖Complex.Gamma s‖ ≤
      CG * (1 + |y|) ^ (1 / 10 : ℝ) * Real.exp (-(Real.pi / 2) * |y|) := by
    have := hCG s (le_of_eq hs.symm) (le_of_eq hs)
    rw [hs, show (3 / 5 : ℝ) - 1 / 2 = 1 / 10 by norm_num] at this
    exact this
  have hcos : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi / 2 * |y|) := by
    refine (norm_cos_le_exp _).trans (le_of_eq ?_)
    congr 1
    have : ((Real.pi : ℂ) * s / 2).im = Real.pi / 2 * y := by
      simp [Complex.mul_im, hy]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have hpow : (1 + |y|) ^ (1 / 10 : ℝ) ≤ 1 + |y| := by
    calc (1 + |y|) ^ (1 / 10 : ℝ) ≤ (1 + |y|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      _ = 1 + |y| := Real.rpow_one _
  unfold liCosineMellinKernel
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h2pi]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  calc 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) *
        ‖mellinTransform (fun x => (liMajorant x : ℂ)) (1 - s)‖ * ‖Complex.Gamma s‖ *
        ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
      ≤ 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * (CM / (1 + |y|) ^ 27) *
          (CG * (1 + |y|) ^ (1 / 10 : ℝ) * Real.exp (-(Real.pi / 2) * |y|)) *
          Real.exp (Real.pi / 2 * |y|) := by gcongr
    _ = 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * CM * CG * (1 + |y|) ^ (1 / 10 : ℝ) /
          (1 + |y|) ^ 27 := by
        have : Real.exp (-(Real.pi / 2) * |y|) * Real.exp (Real.pi / 2 * |y|) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * CM * CG * (1 + |y|) ^ (1 / 10 : ℝ) /
              (1 + |y|) ^ 27 *
                (Real.exp (-(Real.pi / 2) * |y|) * Real.exp (Real.pi / 2 * |y|)) := by
              ring
          _ = _ := by rw [this, mul_one]
    _ ≤ 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * CM * CG * (1 + |y|) / (1 + |y|) ^ 27 := by
        gcongr
    _ = 2 * (2 * Real.pi) ^ (-(3 / 5 : ℝ)) * CM * CG / (1 + |y|) ^ 26 := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring

/-! ### The numerator polynomials are bounded and continuous in `t` -/

/-- A `t`-independent bound for `‖P_h(m;L,t)‖`: the sum of the coefficient moduli. -/
private noncomputable def liPolynomialBound (h : HolomorphicNewform) (m : ℤ) (L : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊4 * L⌋₊,
    ‖((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
      ((liCutoff ((n : ℝ) / L) : ℝ) : ℂ)‖

private lemma liPolynomialBound_nonneg (h : HolomorphicNewform) (m : ℤ) (L : ℝ) :
    0 ≤ liPolynomialBound h m L :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma norm_liPolynomialG_le (g h : HolomorphicNewform) (m : ℤ) (L t : ℝ) :
    ‖liPolynomialG g h m L t‖ ≤ liPolynomialBound h m L := by
  unfold liPolynomialG liPolynomial liPolynomialBound
  refine norm_sum_le_of_le _ fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  split_ifs
  · have hcp : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
      simp
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have h0 : 0 ≤ ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ * ‖quadraticCharacter m (n : ℤ)‖ :=
      by positivity
    calc ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ * ‖quadraticCharacter m (n : ℤ)‖ *
          ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ * ‖((liCutoff ((n : ℝ) / L) : ℝ) : ℂ)‖
        ≤ ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ * ‖quadraticCharacter m (n : ℤ)‖ * 1 *
          ‖((liCutoff ((n : ℝ) / L) : ℝ) : ℂ)‖ := by gcongr
      _ = _ := by ring
  · rw [norm_zero]; exact norm_nonneg _

private lemma continuous_liPolynomialG (g h : HolomorphicNewform) (m : ℤ) (L : ℝ) :
    Continuous (fun t : ℝ => liPolynomialG g h m L t) := by
  unfold liPolynomialG liPolynomial
  refine continuous_finsetSum _ fun n hn => Continuous.if_const _ ?_ continuous_const
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcp : Continuous fun t : ℝ => (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) :=
    (by fun_prop : Continuous fun t : ℝ => (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)).const_cpow
      (Or.inl hn0)
  refine Continuous.mul ?_ continuous_const
  exact Continuous.mul continuous_const hcp

/-! ### Integrability of the weights -/

private lemma integrable_one_div_one_add_abs_pow (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun x : ℝ => 1 / (1 + |x|) ^ n) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (n : ℝ))
    (by rw [Module.finrank_self]; exact_mod_cast (by omega : 1 < n))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]

/-- A bounded continuous nonnegative `Q` divided by `((1+|u|)(1+|v|))^9` is integrable on
`ℝ × ℝ`, and so is each of its sections. -/
private lemma integrable_div_one_add_abs_mul_pow_nine (Q : ℝ × ℝ → ℝ) (hQc : Continuous Q) (B : ℝ)
    (hQ0 : ∀ p, 0 ≤ Q p) (hQB : ∀ p, Q p ≤ B) :
    Integrable (fun p : ℝ × ℝ => Q p / ((1 + |p.1|) * (1 + |p.2|)) ^ 9)
        (volume.prod volume) ∧
      ∀ a : ℝ, Integrable (fun b : ℝ => Q (a, b) / ((1 + |a|) * (1 + |b|)) ^ 9) := by
  have hw := integrable_one_div_one_add_abs_pow 9 (by norm_num)
  have hden : ∀ a b : ℝ, 0 < ((1 + |a|) * (1 + |b|)) ^ 9 := fun a b => by positivity
  have hbound : ∀ a b : ℝ, ‖Q (a, b) / ((1 + |a|) * (1 + |b|)) ^ 9‖ ≤
      B * ((1 / (1 + |a|) ^ 9) * (1 / (1 + |b|) ^ 9)) := by
    intro a b
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hQ0 _) (hden a b).le)]
    rw [show B * ((1 / (1 + |a|) ^ 9) * (1 / (1 + |b|) ^ 9)) = B / ((1 + |a|) * (1 + |b|)) ^ 9
      by rw [mul_pow]; field_simp]
    exact div_le_div_of_nonneg_right (hQB _) (hden a b).le
  have hcont : Continuous (fun p : ℝ × ℝ => Q p / ((1 + |p.1|) * (1 + |p.2|)) ^ 9) := by
    refine hQc.div (by fun_prop) (fun p => (hden p.1 p.2).ne')
  constructor
  · refine Integrable.mono' ((hw.mul_prod hw).const_mul B) hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    exact hbound p.1 p.2
  · intro a
    refine Integrable.mono' (hw.const_mul (B * (1 / (1 + |a|) ^ 9)))
      (hcont.comp (Continuous.prodMk_right a)).aestronglyMeasurable
      (Eventually.of_forall fun b => ?_)
    have := hbound a b
    linarith [this, show B * ((1 / (1 + |a|) ^ 9) * (1 / (1 + |b|) ^ 9)) =
      B * (1 / (1 + |a|) ^ 9) * (1 / (1 + |b|) ^ 9) by ring]

/-! ### The triple vertical integral against a factorized majorant -/

private lemma norm_tripleVerticalIntegral_le (F : ℂ → ℂ → ℂ → ℂ) (ω : ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ) (K : ℝ)
    (hω : Integrable ω) (hΨ : Integrable Ψ (volume.prod volume))
    (hΨs : ∀ a, Integrable (fun b => Ψ (a, b)))
    (hF : ∀ γ α β : ℝ, ‖F (((3 / 5 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
        (((-1 / 2 : ℝ) : ℂ) + (α : ℂ) * Complex.I) (((-1 / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I)‖ ≤
        K * ω γ * Ψ (α, β)) :
    ‖verticalIntegral (3 / 5) (fun s => verticalIntegral (-1 / 2) (fun u =>
        verticalIntegral (-1 / 2) (fun v => F s u v)))‖ ≤
      (1 / (2 * Real.pi)) ^ 3 * K * (∫ γ, ω γ) * ∫ p, Ψ p := by
  have hc0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have h1 : ∀ γ α : ℝ, ‖verticalIntegral (-1 / 2) (fun v =>
      F (((3 / 5 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) (((-1 / 2 : ℝ) : ℂ) + (α : ℂ) * Complex.I) v)‖ ≤
      1 / (2 * Real.pi) * (K * ω γ * ∫ b, Ψ (α, b)) := by
    intro γ α
    refine (norm_verticalIntegral_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hΨs α).const_mul _) (Eventually.of_forall fun b => hF γ α b)
  have h2 : ∀ γ : ℝ, ‖verticalIntegral (-1 / 2) (fun u => verticalIntegral (-1 / 2) (fun v =>
      F (((3 / 5 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) u v))‖ ≤
      1 / (2 * Real.pi) * (1 / (2 * Real.pi) * (K * ω γ * ∫ a, ∫ b, Ψ (a, b))) := by
    intro γ
    refine (norm_verticalIntegral_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    have heq : 1 / (2 * Real.pi) * (K * ω γ * ∫ a, ∫ b, Ψ (a, b)) =
        ∫ a, 1 / (2 * Real.pi) * (K * ω γ * ∫ b, Ψ (a, b)) := by
      rw [integral_const_mul, integral_const_mul]
    rw [heq]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hΨ.integral_prod_left.const_mul _).const_mul _) (Eventually.of_forall fun a => h1 γ a)
  refine (norm_verticalIntegral_le _ _).trans ?_
  have heq : (1 / (2 * Real.pi)) ^ 3 * K * (∫ γ, ω γ) * ∫ a, ∫ b, Ψ (a, b) =
      1 / (2 * Real.pi) * ∫ γ, 1 / (2 * Real.pi) * (1 / (2 * Real.pi) *
        (K * ω γ * ∫ a, ∫ b, Ψ (a, b))) := by
    have : (fun γ => 1 / (2 * Real.pi) * (1 / (2 * Real.pi) * (K * ω γ * ∫ a, ∫ b, Ψ (a, b)))) =
        fun γ => (1 / (2 * Real.pi) * (1 / (2 * Real.pi)) * K * ∫ a, ∫ b, Ψ (a, b)) * ω γ := by
      funext γ; ring
    rw [this, integral_const_mul]
    ring
  rw [Measure.volume_eq_prod, integral_prod Ψ hΨ, heq]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Eventually.of_forall fun γ => h2 γ)
  have : (fun γ => 1 / (2 * Real.pi) * (1 / (2 * Real.pi) * (K * ω γ * ∫ a, ∫ b, Ψ (a, b)))) =
      fun γ => (1 / (2 * Real.pi) * (1 / (2 * Real.pi)) * K * ∫ a, ∫ b, Ψ (a, b)) * ω γ := by
    funext γ; ring
  rw [this]
  exact hω.const_mul _

/-! ### Finite dyadic sums against the double `tsum` -/

private lemma sum_sum_le_tsum_tsum (G : ℕ → ℕ → ℝ) (hG : ∀ a b, 0 ≤ G a b) (j₀ : ℕ)
    (hz1 : ∀ a b, j₀ ≤ a → G a b = 0) (hz2 : ∀ a b, j₀ ≤ b → G a b = 0) (S : Finset ℕ) :
    ∑ a ∈ S, ∑ b ∈ S, G a b ≤ ∑' a, ∑' b, G a b := by
  have hs : ∀ a, Summable (fun b => G a b) := fun a =>
    summable_of_ne_finset_zero (s := Finset.range j₀) fun b hb =>
      hz2 a b (by simpa using hb)
  have hs2 : Summable (fun a => ∑' b, G a b) :=
    summable_of_ne_finset_zero (s := Finset.range j₀) fun a ha => by
      have : ∀ b, G a b = 0 := fun b => hz1 a b (by simpa using ha)
      simp [this]
  calc ∑ a ∈ S, ∑ b ∈ S, G a b ≤ ∑ a ∈ S, ∑' b, G a b :=
        Finset.sum_le_sum fun a _ => (hs a).sum_le_tsum S (fun b _ => hG a b)
    _ ≤ ∑' a, ∑' b, G a b :=
        hs2.sum_le_tsum S (fun a _ => tsum_nonneg fun b => hG a b)

/-! ### The pointwise bound on the integrand of the separated identity -/

private lemma one_add_abs_le_mul (a b : ℝ) : 1 + |a| ≤ (1 + |a + b|) * (1 + |b|) := by
  have h1 : |a| ≤ |a + b| + |b| := by
    calc |a| = |(a + b) + (-b)| := by ring_nf
      _ ≤ |a + b| + |-b| := abs_add_le _ _
      _ = |a + b| + |b| := by rw [abs_neg]
  nlinarith [abs_nonneg (a + b), abs_nonneg b, mul_nonneg (abs_nonneg (a + b)) (abs_nonneg b)]

private lemma le_mul_div_of_le_div_one_add_abs_add {CG : ℝ} (hCG : 0 ≤ CG) {a b M : ℝ}
    (hM : M ≤ CG / (1 + |a + b|) ^ 12) : M ≤ CG * (1 + |b|) ^ 12 / (1 + |a|) ^ 12 := by
  refine hM.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h12 : (1 + |a|) ^ 12 ≤ ((1 + |a + b|) * (1 + |b|)) ^ 12 :=
    pow_le_pow_left₀ (by positivity) (one_add_abs_le_mul a b) 12
  calc CG * (1 + |a|) ^ 12 ≤ CG * ((1 + |a + b|) * (1 + |b|)) ^ 12 := by gcongr
    _ = CG * (1 + |b|) ^ 12 * (1 + |a + b|) ^ 12 := by ring

private lemma norm_separatedIntegrand_le (g h : HolomorphicNewform) {X N : ℝ} (hX : 1 ≤ X)
    (hN : 1 ≤ N) (t : ℝ) (j₁ j₂ : ℕ) (L₁ L₂ : ℝ) (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0)
    {CA CG CR E : ℝ} (hCA : 0 ≤ CA) (hCG : 0 ≤ CG) (hCR : 0 ≤ CR) (hE : 0 ≤ E)
    (hA : ∀ s : ℂ, s.re = 3 / 5 → ‖liCosineMellinKernel s‖ ≤ CA / (1 + |s.im|) ^ 26)
    (hG : ∀ w : ℂ, w.re = 1 / 10 →
      ‖mellinTransform (fun x : ℝ => (liCutoff x : ℂ)) w‖ ≤ CG / (1 + |w.im|) ^ 12)
    (hR : ∀ k ∈ S, ∀ s : ℂ, s.re = 3 / 5 → ∀ u v : ℝ,
      ‖gaussResidualSmoothing g h k ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u v s‖ ≤
        CR * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) * E))
    (s u v : ℂ) (hs : s.re = 3 / 5) (hu : u.re = -1 / 2) (hv : v.re = -1 / 2) :
    ‖liCosineMellinKernel s * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
            gaussResidualSmoothing g h k₁ ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u.im v.im s *
            liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + u.im) *
            liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + v.im)‖ ≤
      (CA * CG ^ 2 * CR * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ) * E) *
        (1 / (1 + |s.im|) ^ 2) *
        ((∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
            ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + u.im) *
              liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + v.im)‖) /
          ((1 + |u.im|) * (1 + |v.im|)) ^ 9) := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  have hXn : ‖(X : ℂ) ^ (-s)‖ = X ^ (-(3 / 5 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    simp [hs]
  have hNn : ‖(N : ℂ) ^ (u + v + 2 * s)‖ = N ^ (1 / 5 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    congr 1
    simp [hs, hu, hv]
    norm_num
  have hM1 : ‖mellinTransform (fun x => (liCutoff x : ℂ)) (u + s)‖ ≤
      CG * (1 + |s.im|) ^ 12 / (1 + |u.im|) ^ 12 := by
    have := hG (u + s) (by simp [hu, hs]; norm_num)
    rw [Complex.add_im] at this
    exact le_mul_div_of_le_div_one_add_abs_add hCG this
  have hM2 : ‖mellinTransform (fun x => (liCutoff x : ℂ)) (v + s)‖ ≤
      CG * (1 + |s.im|) ^ 12 / (1 + |v.im|) ^ 12 := by
    have := hG (v + s) (by simp [hv, hs]; norm_num)
    rw [Complex.add_im] at this
    exact le_mul_div_of_le_div_one_add_abs_add hCG this
  set Q : ℝ := ∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
      ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + u.im) *
        liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + v.im)‖ with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun k _ => by positivity
  set a : ℝ := 1 + |u.im| with ha
  set b : ℝ := 1 + |v.im| with hb
  set γ : ℝ := 1 + |s.im| with hγ
  set T : ℝ := (1 + |t|) ^ ((1 : ℝ) / 5) with hT
  have ha1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg u.im]
  have hb1 : 1 ≤ b := by rw [hb]; linarith [abs_nonneg v.im]
  have hγ1 : 1 ≤ γ := by rw [hγ]; linarith [abs_nonneg s.im]
  have hT0 : 0 ≤ T := by positivity
  have hab : 1 ≤ a * b := by nlinarith
  have hsum : ‖∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
        gaussResidualSmoothing g h k₁ ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u.im v.im s *
        liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + u.im) *
        liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + v.im)‖ ≤
      CR * (T * a * b * E) * Q := by
    refine (norm_sum_le _ _).trans ?_
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (hS k hk))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hk0, norm_mul]
    have hre : (-s).re = -(3 / 5 : ℝ) := by simp [hs]
    rw [hre]
    have hRk := hR k hk s hs u.im v.im
    calc |(k : ℝ)| ^ (-(3 / 5 : ℝ)) *
          ‖gaussResidualSmoothing g h k ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u.im v.im s‖ *
          ‖liPolynomialG g h (frequencyDiscriminant k) L₁ (t + u.im)‖ *
          ‖liPolynomialG g h (frequencyDiscriminant k) L₂ (-t + v.im)‖
        ≤ |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * (CR * (T * a * b * E)) *
          ‖liPolynomialG g h (frequencyDiscriminant k) L₁ (t + u.im)‖ *
          ‖liPolynomialG g h (frequencyDiscriminant k) L₂ (-t + v.im)‖ := by
          gcongr
      _ = CR * (T * a * b * E) * (|(k : ℝ)| ^ (-(3 / 5 : ℝ)) *
          (‖liPolynomialG g h (frequencyDiscriminant k) L₁ (t + u.im)‖ *
            ‖liPolynomialG g h (frequencyDiscriminant k) L₂ (-t + v.im)‖)) := by ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hXn, hNn]
  have hA' := hA s hs
  calc ‖liCosineMellinKernel s‖ * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) *
        ‖mellinTransform (fun x => (liCutoff x : ℂ)) (u + s)‖ *
        ‖mellinTransform (fun x => (liCutoff x : ℂ)) (v + s)‖ *
        ‖∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u.im v.im s *
          liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + u.im) *
          liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + v.im)‖
      ≤ CA / γ ^ 26 * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) *
          (CG * γ ^ 12 / a ^ 12) * (CG * γ ^ 12 / b ^ 12) * (CR * (T * a * b * E) * Q) := by
        gcongr
    _ = (CA * CG ^ 2 * CR * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * T * E) * (1 / γ ^ 2) *
          (Q / (a * b) ^ 11) := by
        field_simp
    _ ≤ (CA * CG ^ 2 * CR * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * T * E) * (1 / γ ^ 2) *
          (Q / (a * b) ^ 9) := by
        gcongr
        norm_num

/-- The majorant `Ψ` of the inner `(u, v)`-integral: nonnegative, integrable on `ℝ × ℝ`, with
integrable sections. -/
private lemma integrable_innerMajorant (g h : HolomorphicNewform) (t L₁ L₂ : ℝ) (S : Finset ℤ) :
    Integrable (fun uv : ℝ × ℝ => (∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
        ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + uv.1) *
          liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + uv.2)‖) /
        ((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) (volume.prod volume) ∧
      (∀ uv : ℝ × ℝ, 0 ≤ (∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
        ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + uv.1) *
          liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + uv.2)‖) /
        ((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) ∧
      ∀ a : ℝ, Integrable (fun b : ℝ => (∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
        ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + (a, b).1) *
          liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + (a, b).2)‖) /
        ((1 + |(a, b).1|) * (1 + |(a, b).2|)) ^ 9) := by
  set Q : ℝ × ℝ → ℝ := fun uv => ∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
      ‖liPolynomialG g h (frequencyDiscriminant k₁) L₁ (t + uv.1) *
        liPolynomialG g h (frequencyDiscriminant k₁) L₂ (-t + uv.2)‖ with hQ
  have hQc : Continuous Q := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact (((continuous_liPolynomialG g h _ L₁).comp (continuous_const.add continuous_fst)).mul
      ((continuous_liPolynomialG g h _ L₂).comp (continuous_const.add continuous_snd))).norm
  have hQ0 : ∀ p, 0 ≤ Q p := fun p => Finset.sum_nonneg fun k _ => by positivity
  have hQB : ∀ p, Q p ≤ ∑ k₁ ∈ S, |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
      (liPolynomialBound h (frequencyDiscriminant k₁) L₁ *
        liPolynomialBound h (frequencyDiscriminant k₁) L₂) :=
    fun p => Finset.sum_le_sum fun k _ => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul]
      exact mul_le_mul (norm_liPolynomialG_le _ _ _ _ _) (norm_liPolynomialG_le _ _ _ _ _)
        (norm_nonneg _) (liPolynomialBound_nonneg _ _ _)
  obtain ⟨h1, h2⟩ := integrable_div_one_add_abs_mul_pow_nine Q hQc _ hQ0 hQB
  exact ⟨h1, fun uv => div_nonneg (hQ0 uv) (by positivity), h2⟩

open scoped Classical in
/-- **Bound for the normalized nonzero term.** The proof combines the separated identity
(`liNonzeroTerm_eq_separated`), the uniform residual-smoothing bound
(`exists_norm_gaussResidualSmoothing_le`) and the pointwise bound on the triple vertical integral.
The dyadic sums extend to `∑' j₁, ∑' j₂` because the summands vanish once `2^j > 8N`
(`liPolynomialG_eq_zero_of_large_dyadic`). -/
theorem liNonzeroTerm_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ h ∈ fixedTwistOrbit g, ∀ X N : ℝ, 1 ≤ X → 1 ≤ N → ∀ t : ℝ,
        ‖liNonzeroTerm g h X N t‖ ≤
          C * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ) *
            ∑' j₁ : ℕ, ∑' j₂ : ℕ,
              Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
              ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
                ∫ uv : ℝ × ℝ,
                  (∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                      (fun k : ℤ => Squarefree k),
                    |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                      ‖liPolynomialG g h (frequencyDiscriminant k₁)
                          (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                        liPolynomialG g h (frequencyDiscriminant k₁)
                          (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
                    (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) := by
  obtain ⟨c, CR, hc, hCR, hR⟩ := exists_norm_gaussResidualSmoothing_le hRP g
  obtain ⟨CA, hCA, hA⟩ := liCosineMellinKernel_bound
  obtain ⟨CG, hCG, hG⟩ := liCutoff_mellin_bound
  obtain ⟨Iω, hIω⟩ : ∃ I : ℝ, I = ∫ γ : ℝ, 1 / (1 + |γ|) ^ 2 := ⟨_, rfl⟩
  have hIω0 : 0 ≤ Iω := hIω ▸ integral_nonneg fun γ => by positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, C = (1 / (2 * Real.pi)) ^ 3 * Iω * (CA * CG ^ 2 * CR) :=
    ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := hC₁ ▸ by positivity
  refine ⟨C₁ + 1, c, by positivity, hc, ?_⟩
  intro h hh X N hX hN t
  rw [liNonzeroTerm_eq_separated hRP g hh hX hN t]
  simp_rw [filter_ne_zero_and_squarefree_eq]
  obtain ⟨j₀, hj₀⟩ := exists_large_dyadic N
  have hS : ∀ k ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
      (fun k : ℤ => Squarefree k), k ≠ 0 :=
    fun k hk => Squarefree.ne_zero (Finset.mem_filter.mp hk).2
  have hZ0 : 0 ≤ X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ) := by positivity
  calc _ ≤ ∑ j₁ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
        ∑ j₂ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
        ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
          C₁ * (X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ)) *
            (Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
              ∫ uv : ℝ × ℝ,
                (∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                    (fun k : ℤ => Squarefree k),
                  |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                    ‖liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                      liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
                  (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9)) := by
        refine norm_sum_le_of_le _ fun j₁ _ => norm_sum_le_of_le _ fun j₂ _ =>
          norm_sum_le_of_le _ fun ℓ₁ _ => norm_sum_le_of_le _ fun ℓ₂ _ => ?_
        obtain ⟨hΨ, hΨ0, hΨs⟩ := integrable_innerMajorant g h t
          (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂)
          ((Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
            (fun k : ℤ => Squarefree k))
        have hE0 : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) :=
          (Real.exp_pos _).le
        have hR' : ∀ k ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
            (fun k : ℤ => Squarefree k), ∀ s : ℂ, s.re = 3 / 5 → ∀ u v : ℝ,
            ‖gaussResidualSmoothing g h k ((2 : ℝ) ^ j₁) ((2 : ℝ) ^ j₂) t u v s‖ ≤
              CR * ((1 + |t|) ^ ((1 : ℝ) / 5) * (1 + |u|) * (1 + |v|) *
                Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂)))) :=
          fun k hk s hs u v => hR h hh k (hS k hk) (Finset.mem_filter.mp hk).2 _ _
            (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) s (le_of_eq hs.symm) u v t
        refine (norm_tripleVerticalIntegral_le _ (fun γ : ℝ => 1 / (1 + |γ|) ^ 2) _
          (CA * CG ^ 2 * CR * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ) *
            Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))))
          (integrable_one_div_one_add_abs_pow 2 le_rfl) hΨ hΨs ?_).trans
          (le_of_eq ?_)
        · intro γ α β
          have := norm_separatedIntegrand_le g h hX hN t j₁ j₂
            (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) _ hS
            hCA hCG hCR hE0 hA hG hR'
            (((3 / 5 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)
            (((-1 / 2 : ℝ) : ℂ) + (α : ℂ) * Complex.I)
            (((-1 / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I) (by simp) (by simp) (by simp)
          have e1 : ((((3 / 5 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).im = γ := by simp
          have e2 : ((((-1 / 2 : ℝ) : ℂ) + (α : ℂ) * Complex.I)).im = α := by simp
          have e3 : ((((-1 / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I)).im = β := by simp
          rw [e1, e2, e3] at this
          simp only [e2, e3]
          exact this
        · rw [hC₁, hIω]
          ring
    _ = C₁ * (X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ)) *
          ∑ j₁ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
          ∑ j₂ ∈ (Finset.range (⌊4 * N⌋₊ + 1)).filter (fun j : ℕ => (2 : ℝ) ^ j ≤ 4 * N),
            Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
            ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
              ∫ uv : ℝ × ℝ,
                (∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                    (fun k : ℤ => Squarefree k),
                  |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                    ‖liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                      liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
                  (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) := by
        simp only [Finset.mul_sum]
    _ ≤ C₁ * (X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ)) *
          ∑' j₁ : ℕ, ∑' j₂ : ℕ,
            Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
            ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
              ∫ uv : ℝ × ℝ,
                (∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                    (fun k : ℤ => Squarefree k),
                  |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                    ‖liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                      liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
                  (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_sum_le_tsum_tsum _ (fun a b => ?_) j₀ (fun a b ha => ?_) (fun a b hb => ?_) _
        · refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun ℓ₁ _ =>
            Finset.sum_nonneg fun ℓ₂ _ => integral_nonneg fun uv => ?_)
          exact (integrable_innerMajorant g h t _ _ _).2.1 uv
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ₁ hℓ₁ =>
            Finset.sum_eq_zero fun ℓ₂ _ => ?_)
          have hell : ℓ₁ = -1 ∨ ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ ℓ₁ = 2 := by simpa using hℓ₁
          simp [liPolynomialG_eq_zero_of_large_dyadic g h hN hell hj₀ ha]
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ₁ _ =>
            Finset.sum_eq_zero fun ℓ₂ hℓ₂ => ?_)
          have hell : ℓ₂ = -1 ∨ ℓ₂ = 0 ∨ ℓ₂ = 1 ∨ ℓ₂ = 2 := by simpa using hℓ₂
          simp [liPolynomialG_eq_zero_of_large_dyadic g h hN hell hj₀ hb]
    _ ≤ _ := by
        have hT0 : 0 ≤ ∑' j₁ : ℕ, ∑' j₂ : ℕ,
            Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
            ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
              ∫ uv : ℝ × ℝ,
                (∑ k₁ ∈ (Finset.Icc (-⌊liFrequencyCap X N⌋) ⌊liFrequencyCap X N⌋).filter
                    (fun k : ℤ => Squarefree k),
                  |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                    ‖liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                      liPolynomialG g h (frequencyDiscriminant k₁)
                        (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
                  (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) :=
          tsum_nonneg fun a => tsum_nonneg fun b => mul_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg fun ℓ₁ _ => Finset.sum_nonneg fun ℓ₂ _ =>
              integral_nonneg fun uv => (integrable_innerMajorant g h t _ _ _).2.1 uv)
        calc _ ≤ (C₁ + 1) * (X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (1 + |t|) ^ (1 / 5 : ℝ)) *
              _ := by gcongr; linarith
          _ = _ := by ring


end AnalyticRankExpDecay

end
