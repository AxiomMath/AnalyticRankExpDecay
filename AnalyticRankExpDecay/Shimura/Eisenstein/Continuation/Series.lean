module

public import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Analytic
public import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Growth
public import AnalyticRankExpDecay.Shimura.Eisenstein.CuspCoset

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NumberTheory.LSeries.DirichletStripBounds
import AnalyticRankExpDecay.Shimura.ZetaFacts

/-!
# The continued Fourier series of `eisNorm · E_σ` at a cusp

For `σ = 1` or `σ₁₀ > 0`, given the continued coefficient Dirichlet series `Zf`
(`cuspZ_continuation`) and the continued confluent integrals `Cf` (`confl_continuation`),
`cuspSeries Zf Cf N k σ s z = eisNormReg(s) cuspConst + ∑_ℓ cuspTerm ℓ`, with the terms

* `ℓ = 0`: `Zf 0 s · gammaFactor s · y^s y^{1 - 2s - n/2}`;
* `ℓ ≠ 0`: `(w - 1/2) Zf ℓ s · y^s Cf(ℓ/H, y, s) · e(ℓx/H)`.

Every factor is bounded in the class `PolyExp` of `Eisenstein/Continuation/Growth.lean`, which
gives a bound of the terms uniform in `ℓ` and `z`.

## Main results

* `eisNormReg`, `gammaFactor`, `cuspTerm`, `cuspSeries`: the series.
* `eisNormReg_eq`, `differentiable_eisNormReg`: `eisNormReg` is the entire form of `eisNorm`.
* `polyExp_gammaFactor`, `polyExp_eisNormReg`: growth bounds of the factors.
* `exists_norm_cuspTerm_le`: the bound of the terms.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura.Eisenstein

open AnalyticRankExpDecay.Shimura

/-! ### Definitions -/

/-- The entire form of `eisNorm`: `(w - 1) ((2w - 1) ζ(2w))/2 ∏_{p ∣ N} (1 - p^{-2w})`. -/
def eisNormReg (N k : ℕ) (s : ℂ) : ℂ :=
  (weightShift k s - 1) * (zetaReg (2 * weightShift k s) / 2) *
    ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * weightShift k s)))

/-- The archimedean factor of the constant term,
`(w - 1)(w - 1/2) ζ(2w - 1) Γ(w - 1/2) · 2^{2-2s-n/2} π e^{πin/4} / (Γ(s) Γ(s + n/2))`. -/
def gammaFactor (k : ℕ) (s : ℂ) : ℂ :=
  zetaPole (weightShift k s) * ((2 : ℂ) ^ (2 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2) * Real.pi *
    Complex.exp (Real.pi * Complex.I * ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 4)) *
    ((Gamma s)⁻¹ * (Gamma (s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))⁻¹)

/-- The `ℓ`-th term of the continued Fourier series. -/
def cuspTerm (Zf : ℤ → ℂ → ℂ) (Cf : ℝ → ℝ → ℂ → ℂ) (N k : ℕ) (s : ℂ) (z : ℍ) (ℓ : ℤ) : ℂ :=
  if ℓ = 0 then
    Zf 0 s * gammaFactor k s *
      ((z.im : ℂ) ^ s * (z.im : ℂ) ^ (1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))
  else
    (weightShift k s - 1 / 2) * Zf ℓ s * ((z.im : ℂ) ^ s * Cf (ℓ / (cuspPeriod N : ℝ)) z.im s) *
      Complex.exp (2 * Real.pi * Complex.I * ℓ * z.re / (cuspPeriod N : ℂ))

/-- The continued Fourier series of `eisNorm · E_σ`. -/
def cuspSeries (Zf : ℤ → ℂ → ℂ) (Cf : ℝ → ℝ → ℂ → ℂ) (N k : ℕ) (σ : SL(2, ℤ)) (s : ℂ)
    (z : ℍ) : ℂ :=
  eisNormReg N k s * cuspConst N (2 * (k : ℤ) - 1) σ s z + ∑' ℓ : ℤ, cuspTerm Zf Cf N k s z ℓ

/-! ### Elementary estimates -/

theorem n_half_eq (k : ℕ) : ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2 = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) := by
  push_cast; ring

theorem rpow_le_add_inv_rpow {y x X : ℝ} (hy : 0 < y) (hx : |x| ≤ X) :
    y ^ x ≤ (y + y⁻¹) ^ X := by
  have hyi : 0 < y⁻¹ := inv_pos.2 hy
  have h1 : 1 ≤ y + y⁻¹ := by
    rcases le_total 1 y with h | h
    · linarith
    · have : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 h
      linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hx)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow hy.le (by linarith) h
  · rw [abs_of_nonpos h, show y ^ x = y⁻¹ ^ (-x) by
      rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]]
    exact Real.rpow_le_rpow hyi.le (by linarith) (by linarith)

theorem one_le_add_inv {y : ℝ} (hy : 0 < y) : 1 ≤ y + y⁻¹ := by
  rcases le_total 1 y with h | h
  · have : 0 < y⁻¹ := inv_pos.2 hy
    linarith
  · have : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 h
    linarith

theorem norm_weightShift_sub_le (k : ℕ) (s : ℂ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖weightShift k s - c‖ ≤ ((k : ℝ) + 2) * (1 + ‖s‖) := by
  unfold weightShift
  have h1 : ‖2 * s + (k : ℂ) - 1 - c‖ ≤ 2 * ‖s‖ + k + (1 + 1) := by
    have e : 2 * s + (k : ℂ) - 1 - c = 2 * s + (k : ℂ) + (-1 - c) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_
    · rw [norm_mul]; simp
    · refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_one]; linarith
  have : 0 ≤ ‖s‖ := norm_nonneg s
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem abs_re_weightShift_le (k : ℕ) {s : ℂ} {T : ℝ} (hs : |s.re| ≤ T) :
    -2 * T + k - 1 ≤ (weightShift k s).re ∧ (weightShift k s).re ≤ 2 * T + k - 1 := by
  unfold weightShift
  simp only [sub_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, one_re]
  have := abs_le.1 hs
  constructor <;> linarith

/-! ### `PolyExp` bounds for the archimedean pieces -/

theorem polyExp_inv_Gamma_add (T : ℝ) (c : ℂ) :
    PolyExp T (fun s => ‖(Gamma (s + c))⁻¹‖) := by
  have key : ∀ s : ℂ, |s.re| ≤ T → ‖(Gamma (s + c))⁻¹‖ ≤
      ((1 + ‖c‖) * Real.exp (T + ‖c‖)) * ((1 + ‖s‖) ^ (1 : ℝ) *
        Real.exp ((1 + ‖c‖) ^ 2 * (1 + ‖s‖) ^ (2 : ℝ))) := by
    intro s hs
    refine (norm_inv_Gamma_le (s + c)).trans ?_
    have hx : 0 ≤ ‖s‖ := norm_nonneg s
    have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
    have h1 : ‖s + c‖ ≤ (1 + ‖c‖) * (1 + ‖s‖) := by
      refine (norm_add_le _ _).trans ?_; nlinarith
    have h2 : |(s + c).re| ≤ T + ‖c‖ := by
      rw [add_re]
      refine (abs_add_le _ _).trans (add_le_add hs (abs_re_le_norm c))
    have h3 : ‖s + c‖ ^ 2 ≤ (1 + ‖c‖) ^ 2 * (1 + ‖s‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Real.rpow_one, Real.rpow_two]
    calc ‖s + c‖ * Real.exp (|(s + c).re| + ‖s + c‖ ^ 2)
        ≤ ((1 + ‖c‖) * (1 + ‖s‖)) * Real.exp ((T + ‖c‖) + (1 + ‖c‖) ^ 2 * (1 + ‖s‖) ^ 2) :=
          mul_le_mul h1 (Real.exp_le_exp.2 (add_le_add h2 h3)) (Real.exp_pos _).le
            (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  refine PolyExp.of_le ?_ key
  refine (PolyExp.const _).mul ((PolyExp.one_add_norm_rpow zero_le_one).mul
    (PolyExp.expForm (by positivity) zero_le_two)
    (fun s => by positivity)) (fun s => by positivity)

theorem polyExp_gammaFactor (k : ℕ) (T : ℝ) : PolyExp T (fun s => ‖gammaFactor k s‖) := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_zetaPole_le (-2 * T + k - 1) (2 * T + k - 1)
  have hZ : PolyExp T (fun s => ‖zetaPole (weightShift k s)‖) := by
    refine PolyExp.of_le ((PolyExp.const (C * ((k : ℝ) + 3) ^ 2)).mul
      (PolyExp.one_add_norm_rpow (T := T) zero_le_two)
      (fun _ => by positivity)) ?_
    intro s hs
    obtain ⟨ha, hb⟩ := abs_re_weightShift_le k hs
    refine (hCb _ ha hb).trans ?_
    have hw : 1 + ‖weightShift k s‖ ≤ ((k : ℝ) + 3) * (1 + ‖s‖) := by
      have := norm_weightShift_sub_le k s 0 (by simp)
      rw [sub_zero] at this
      nlinarith [norm_nonneg s]
    rw [Real.rpow_two]
    calc C * (1 + ‖weightShift k s‖) ^ 2 ≤ C * (((k : ℝ) + 3) * (1 + ‖s‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hC
      _ = _ := by ring
  have h2 : PolyExp T (fun s => ‖(2 : ℂ) ^ (2 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2) *
      Real.pi * Complex.exp (Real.pi * Complex.I * ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 4)‖) := by
    refine PolyExp.of_le (PolyExp.const ((2 : ℝ) ^ (3 + 2 * T) * Real.pi)) ?_
    intro s hs
    have he : Complex.exp (Real.pi * Complex.I * ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 4) =
        Complex.exp (((Real.pi * (2 * (k : ℝ) - 1) / 4 : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    have h2n : ∀ w : ℂ, ‖(2 : ℂ) ^ w‖ = (2 : ℝ) ^ w.re := fun w => by
      simpa using norm_cpow_eq_rpow_re_of_pos two_pos w
    rw [norm_mul, norm_mul, he, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, h2n]
    refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [n_half_eq]
    simp only [sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero, ofReal_re]
    have := abs_le.1 hs
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h3 := (polyExp_inv_Gamma_add T 0).mul
    (polyExp_inv_Gamma_add T (((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))
    (fun _ => norm_nonneg _)
  refine PolyExp.of_le (((hZ.mul h2 (fun _ => norm_nonneg _)).mul h3
      (fun _ => by positivity))) ?_
  intro s _
  simp only [gammaFactor, add_zero, norm_mul]
  exact le_rfl

theorem polyExp_weightShift_sub_half (k : ℕ) (T : ℝ) : PolyExp T
    (fun s => ‖weightShift k s - 1 / 2‖) := by
  refine PolyExp.of_le ((PolyExp.const ((k : ℝ) + 2)).mul
    (PolyExp.one_add_norm_rpow (T := T) zero_le_one)
    (fun _ => by positivity)) ?_
  intro s _
  rw [Real.rpow_one]
  exact norm_weightShift_sub_le k s (1 / 2) (by norm_num)

/-! ### The normalizer -/

theorem eisNormReg_eq {N k : ℕ} {s : ℂ} (hs : 2 * weightShift k s ≠ 1) :
    eisNormReg N k s = eisNorm N k s := by
  unfold eisNormReg eisNorm zetaDelSq zetaReg
  rw [ite_eq_right hs]
  ring

theorem differentiable_eisNormReg (N k : ℕ) : Differentiable ℂ (eisNormReg N k) := by
  have hw : Differentiable ℂ (weightShift k) := by unfold weightShift; fun_prop
  have hz : Differentiable ℂ (fun s => zetaReg (2 * weightShift k s)) :=
    differentiable_zetaReg.comp (by fun_prop)
  have hp : ∀ p ∈ N.primeFactors, Differentiable ℂ
      (fun s => (1 - (p : ℂ) ^ (-(2 * weightShift k s)))) := by
    intro p hp s
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (((hw s).const_mul 2).neg.const_cpow (Or.inl hp0)).const_sub 1
  have hprod : Differentiable ℂ
      (fun s => ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * weightShift k s)))) := by
    intro s
    classical
    exact (HasFDerivAt.finsetProd (fun p hpN => (hp p hpN s).hasFDerivAt)).differentiableAt
  unfold eisNormReg
  fun_prop

theorem exists_norm_zetaReg_le (T : ℝ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ, |u.re| ≤ T →
    ‖zetaReg u‖ ≤ B * (2 + ‖u‖) ^ A := by
  obtain ⟨A, B, hB, hb⟩ := exists_norm_sub_one_mul_LFunction_le T
  refine ⟨|A|, max B 1, abs_nonneg _, by positivity, fun u hu => ?_⟩
  have h2 : 1 ≤ 2 + ‖u‖ := by linarith [norm_nonneg u]
  have hmono : (2 + ‖u‖) ^ A ≤ (2 + ‖u‖) ^ |A| :=
    Real.rpow_le_rpow_of_exponent_le h2 (le_abs_self A)
  have hpos : 1 ≤ (2 + ‖u‖) ^ |A| := Real.one_le_rpow h2 (abs_nonneg _)
  by_cases h1 : u = 1
  · subst h1
    rw [zetaReg, ite_eq_left rfl, norm_one]
    rw [norm_one] at hpos
    nlinarith [le_max_right B 1]
  · have := hb 1 (1 : DirichletCharacter ℂ 1) u hu
    rw [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] at this
    simp only [zetaReg, ite_eq_right h1]
    refine this.trans ?_
    calc B * (2 + ‖u‖) ^ A ≤ max B 1 * (2 + ‖u‖) ^ |A| :=
          mul_le_mul (le_max_left _ _) hmono (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = _ := rfl

theorem polyExp_eisNormReg (N k : ℕ) (T : ℝ) : PolyExp T (fun s => ‖eisNormReg N k s‖) := by
  set T' : ℝ := 2 * (2 * |T| + k + 1) with hT'
  obtain ⟨A, B, hA, hB, hb⟩ := exists_norm_zetaReg_le T'
  have hre : ∀ s : ℂ, |s.re| ≤ T → |(2 * weightShift k s).re| ≤ T' := by
    intro s hs
    obtain ⟨h1, h2⟩ := abs_re_weightShift_le k hs
    have hT : T ≤ |T| := le_abs_self T
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, abs_le]
    constructor <;> nlinarith [abs_nonneg T, neg_abs_le T]
  have hZ : PolyExp T (fun s => ‖zetaReg (2 * weightShift k s)‖) := by
    refine PolyExp.of_le ((PolyExp.const (B * (2 * (k : ℝ) + 6) ^ A)).mul
      (PolyExp.one_add_norm_rpow (T := T) hA) (fun _ => by positivity)) ?_
    intro s hs
    refine (hb _ (hre s hs)).trans ?_
    have hw := norm_weightShift_sub_le k s 0 (by simp)
    rw [sub_zero] at hw
    have h2w : 2 + ‖2 * weightShift k s‖ ≤ (2 * (k : ℝ) + 6) * (1 + ‖s‖) := by
      rw [norm_mul]; norm_num; nlinarith [norm_nonneg s]
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2w hA) hB
  have hP : PolyExp T
      (fun s => ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * weightShift k s)))‖) := by
    refine PolyExp.of_le (PolyExp.const (∏ p ∈ N.primeFactors, (1 + (p : ℝ) ^ T'))) ?_
    intro s hs
    refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ?_
    rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by norm_cast, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
    have := hre s hs
    rw [neg_re]
    linarith [neg_abs_le (2 * weightShift k s).re]
  have hW : PolyExp T (fun s => ‖weightShift k s - 1‖) := by
    refine PolyExp.of_le ((PolyExp.const ((k : ℝ) + 2)).mul
      (PolyExp.one_add_norm_rpow (T := T) zero_le_one)
      (fun _ => by positivity)) ?_
    intro s _
    rw [Real.rpow_one]
    exact norm_weightShift_sub_le k s 1 (by simp)
  refine PolyExp.of_le (((hW.mul hZ (fun _ => norm_nonneg _)).mul hP
      (fun _ => norm_nonneg _))) ?_
  intro s _
  simp only [eisNormReg, norm_mul, norm_div]
  norm_num
  have h0 := norm_nonneg (zetaReg (2 * weightShift k s))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    (by positivity)

/-! ### The bound of the terms -/

theorem one_le_cuspPeriod {N : ℕ} (hN0 : 0 < N) : (1 : ℝ) ≤ (cuspPeriod N : ℝ) := by
  unfold cuspPeriod; push_cast
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  linarith

theorem norm_exp_two_pi_I (ℓ : ℤ) (x : ℝ) (H : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ℓ * x / (H : ℂ))‖ = 1 := by
  have : 2 * Real.pi * Complex.I * ℓ * x / (H : ℂ) =
      (((2 * Real.pi * ℓ * x / H : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

/-- **The bound of the terms**, uniform in `ℓ` and `z`. -/
theorem exists_norm_cuspTerm_le {N k : ℕ} (hN0 : 0 < N) {Zf : ℤ → ℂ → ℂ} {Cf : ℝ → ℝ → ℂ → ℂ}
    (hZd : ∀ ℓ, Differentiable ℂ (Zf ℓ))
    (hZb : ∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A))
    (hCd : ∀ ξ y : ℝ, ξ ≠ 0 → 0 < y → Differentiable ℂ (Cf ξ y))
    (hCb : ∀ T : ℝ, ∃ A B : ℝ, ∀ ξ y : ℝ, ∀ s : ℂ, ξ ≠ 0 → 0 < y → |s.re| ≤ T →
        ‖Cf ξ y s‖ ≤ B * Real.exp (‖s‖ ^ A) * (|ξ| + |ξ|⁻¹) ^ A * (y + y⁻¹) ^ A *
          Real.exp (-(Real.pi * |ξ| * y)))
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ G : ℂ → ℝ, PolyExp T G ∧ (∀ s, 0 ≤ G s) ∧ ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧
      ∀ s : ℂ, |s.re| ≤ T → ∀ (z : ℍ) (ℓ : ℤ),
        ‖cuspTerm Zf Cf N k s z ℓ‖ ≤ G s * (z.im + z.im⁻¹) ^ p * (1 + |(ℓ : ℝ)|) ^ q *
          Real.exp (-(Real.pi / (cuspPeriod N : ℝ) * |(ℓ : ℝ)| * z.im)) := by
  obtain ⟨AZ, BZ, hZ⟩ := hZb T
  obtain ⟨AC, BC, hC⟩ := hCb T
  set H : ℝ := (cuspPeriod N : ℝ) with hHdef
  have hH : 1 ≤ H := one_le_cuspPeriod hN0
  have hZn : ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T → ‖Zf ℓ s‖ ≤
      |BZ| * (1 + |(ℓ : ℝ)|) ^ |AZ| * Real.exp (1 + (1 + ‖s‖) ^ max AZ 0) := by
    intro ℓ s hs
    have := growth_normalize (hZd ℓ) hT (K := BZ * (1 + |(ℓ : ℝ)|) ^ AZ) (A := AZ)
      (fun s hs => hZ ℓ s hs) s hs
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : 1 ≤ 1 + |(ℓ : ℝ)| := by linarith [abs_nonneg (ℓ : ℝ)]
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self _))
      (by positivity) (abs_nonneg _)
  have hCn : ∀ (ξ y : ℝ) (s : ℂ), ξ ≠ 0 → 0 < y → |s.re| ≤ T → ‖Cf ξ y s‖ ≤
      |BC| * (|ξ| + |ξ|⁻¹) ^ |AC| * (y + y⁻¹) ^ |AC| * Real.exp (-(Real.pi * |ξ| * y)) *
        Real.exp (1 + (1 + ‖s‖) ^ max AC 0) := by
    intro ξ y s hξ hy hs
    have := growth_normalize (hCd ξ y hξ hy) hT
      (K := BC * (|ξ| + |ξ|⁻¹) ^ AC * (y + y⁻¹) ^ AC * Real.exp (-(Real.pi * |ξ| * y)))
      (A := AC) (fun s hs => (hC ξ y s hξ hy hs).trans_eq (by ring)) s hs
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have hb1 : 1 ≤ |ξ| + |ξ|⁻¹ := one_le_add_inv (abs_pos.2 hξ)
    have hb2 : 1 ≤ y + y⁻¹ := one_le_add_inv hy
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hb2 (le_abs_self _)) (by positivity)
      (by positivity)
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _))
      (by positivity) (abs_nonneg _)
  set G0 : ℂ → ℝ := fun s => |BZ| * Real.exp (1 + (1 + ‖s‖) ^ max AZ 0) * ‖gammaFactor k s‖
    with hG0
  set G1 : ℂ → ℝ :=
      fun s => ‖weightShift k s - 1 / 2‖ * (|BZ| * Real.exp (1 + (1 + ‖s‖) ^ max AZ 0)) *
    (|BC| * (H + 1) ^ |AC| * Real.exp (1 + (1 + ‖s‖) ^ max AC 0)) with hG1
  have hG0p : PolyExp T G0 :=
    ((PolyExp.const |BZ|).mul (polyExp_exp_one_add (le_max_right AZ 0))
      (fun _ => by positivity)).mul (polyExp_gammaFactor k T)
      (fun _ => norm_nonneg _)
  have hG1p : PolyExp T G1 :=
    ((polyExp_weightShift_sub_half k T).mul ((PolyExp.const |BZ|).mul
      (polyExp_exp_one_add (le_max_right AZ 0)) (fun _ => by positivity))
      (fun _ => by positivity)).mul
      ((PolyExp.const (|BC| * (H + 1) ^ |AC|)).mul (polyExp_exp_one_add (le_max_right AC 0))
      (fun _ => by positivity))
      (fun _ => by positivity)
  have hG0n : ∀ s, 0 ≤ G0 s := fun s => by positivity
  have hG1n : ∀ s, 0 ≤ G1 s := fun s => by positivity
  refine ⟨fun s => G0 s + G1 s, hG0p.add hG1p, fun s => add_nonneg (hG0n s) (hG1n s),
    (2 + T + k) + (T + |AC|), |AZ| + |AC|, by positivity, by positivity, ?_⟩
  intro s hs z ℓ
  have hy : 0 < z.im := z.im_pos
  have hyb : 1 ≤ z.im + z.im⁻¹ := one_le_add_inv hy
  have hl1 : 1 ≤ 1 + |(ℓ : ℝ)| := by linarith [abs_nonneg (ℓ : ℝ)]
  have hT0 : 0 ≤ T := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hre : ‖(z.im : ℂ) ^ s * (z.im : ℂ) ^ (1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)‖ ≤
        (z.im + z.im⁻¹) ^ (2 + T + k) := by
      rw [norm_mul, norm_ofReal_cpow_eq_rpow_re hy, norm_ofReal_cpow_eq_rpow_re hy,
        ← Real.rpow_add hy, n_half_eq]
      refine rpow_le_add_inv_rpow hy ?_
      simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
      have := abs_le.1 hs
      rw [abs_le]; constructor <;> linarith
    have hZ0 := hZn 0 s hs
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one] at hZ0
    rw [cuspTerm, ite_eq_left rfl, norm_mul, norm_mul]
    simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow,
      mul_one, mul_zero, zero_mul, neg_zero, Real.exp_zero]
    calc ‖Zf 0 s‖ * ‖gammaFactor k s‖ *
          ‖(z.im : ℂ) ^ s * (z.im : ℂ) ^ (1 - 2 * s - ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)‖
        ≤ (|BZ| * Real.exp (1 + (1 + ‖s‖) ^ max AZ 0)) * ‖gammaFactor k s‖ *
            (z.im + z.im⁻¹) ^ (2 + T + k) := by
          gcongr
      _ = G0 s * (z.im + z.im⁻¹) ^ (2 + T + k) := rfl
      _ ≤ (G0 s + G1 s) * (z.im + z.im⁻¹) ^ (2 + T + k + (T + |AC|)) := by
          refine mul_le_mul (by linarith [hG1n s]) (Real.rpow_le_rpow_of_exponent_le hyb
            (by linarith [abs_nonneg AC])) (by positivity) (by linarith [hG0n s, hG1n s])
  · have hξ : (ℓ : ℝ) / H ≠ 0 := div_ne_zero (by exact_mod_cast hℓ) (by linarith)
    have hl : 1 ≤ |(ℓ : ℝ)| := by
      have := Int.one_le_abs hℓ
      rw [← Int.cast_abs]; exact_mod_cast this
    have habs : |(ℓ : ℝ) / H| = |(ℓ : ℝ)| / H := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < H)]
    have hxi : |(ℓ : ℝ) / H| + |(ℓ : ℝ) / H|⁻¹ ≤ (H + 1) * (1 + |(ℓ : ℝ)|) := by
      rw [habs, inv_div]
      have h1 : |(ℓ : ℝ)| / H ≤ |(ℓ : ℝ)| := div_le_self (by positivity) hH
      have h2 : H / |(ℓ : ℝ)| ≤ H := div_le_self (by linarith) hl
      nlinarith
    have hCl := hCn ((ℓ : ℝ) / H) z.im s hξ hy hs
    have hCl' : ‖Cf ((ℓ : ℝ) / H) z.im s‖ ≤
        (|BC| * (H + 1) ^ |AC| * Real.exp (1 + (1 + ‖s‖) ^ max AC 0)) *
          ((1 + |(ℓ : ℝ)|) ^ |AC| * (z.im + z.im⁻¹) ^ |AC| *
            Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im))) := by
      refine hCl.trans ?_
      have hb1 : 0 ≤ |(ℓ : ℝ) / H| + |(ℓ : ℝ) / H|⁻¹ := by positivity
      have e1 : (|(ℓ : ℝ) / H| + |(ℓ : ℝ) / H|⁻¹) ^ |AC| ≤
          (H + 1) ^ |AC| * (1 + |(ℓ : ℝ)|) ^ |AC| := by
        rw [← Real.mul_rpow (by linarith) (by positivity)]
        exact Real.rpow_le_rpow hb1 hxi (abs_nonneg _)
      have e2 : Real.exp (-(Real.pi * |(ℓ : ℝ) / H| * z.im)) =
          Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) := by
        rw [habs]; congr 2; ring
      rw [e2]
      calc |BC| * (|(ℓ : ℝ) / H| + |(ℓ : ℝ) / H|⁻¹) ^ |AC| * (z.im + z.im⁻¹) ^ |AC| *
            Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) * Real.exp (1 + (1 + ‖s‖) ^ max AC 0)
          ≤ |BC| * ((H + 1) ^ |AC| * (1 + |(ℓ : ℝ)|) ^ |AC|) * (z.im + z.im⁻¹) ^ |AC| *
            Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) * Real.exp (1 + (1 + ‖s‖) ^ max AC 0) := by
            gcongr
        _ = _ := by ring
    have hys : ‖(z.im : ℂ) ^ s‖ ≤ (z.im + z.im⁻¹) ^ T := by
      rw [norm_ofReal_cpow_eq_rpow_re hy]; exact rpow_le_add_inv_rpow hy hs
    have hZl := hZn ℓ s hs
    rw [cuspTerm, ite_eq_right hℓ]
    simp only [norm_mul, norm_exp_two_pi_I]
    calc ‖weightShift k s - 1 / 2‖ * ‖Zf ℓ s‖ * (‖(z.im : ℂ) ^ s‖ * ‖Cf ((ℓ : ℝ) / H) z.im s‖) * 1
        ≤ ‖weightShift k s - 1 / 2‖ *
            (|BZ| * (1 + |(ℓ : ℝ)|) ^ |AZ| * Real.exp (1 + (1 + ‖s‖) ^ max AZ 0)) *
            ((z.im + z.im⁻¹) ^ T *
              ((|BC| * (H + 1) ^ |AC| * Real.exp (1 + (1 + ‖s‖) ^ max AC 0)) *
                ((1 + |(ℓ : ℝ)|) ^ |AC| * (z.im + z.im⁻¹) ^ |AC| *
                  Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im))))) * 1 := by
          gcongr
      _ = G1 s * ((z.im + z.im⁻¹) ^ T * (z.im + z.im⁻¹) ^ |AC|) *
            ((1 + |(ℓ : ℝ)|) ^ |AZ| * (1 + |(ℓ : ℝ)|) ^ |AC|) *
            Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) := by
          simp only [hG1]; ring
      _ = G1 s * (z.im + z.im⁻¹) ^ (T + |AC|) * (1 + |(ℓ : ℝ)|) ^ (|AZ| + |AC|) *
            Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) := by
          rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
      _ ≤ (G0 s + G1 s) * (z.im + z.im⁻¹) ^ (2 + T + k + (T + |AC|)) *
            (1 + |(ℓ : ℝ)|) ^ (|AZ| + |AC|) * Real.exp (-(Real.pi / H * |(ℓ : ℝ)| * z.im)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact mul_le_mul (by linarith [hG0n s]) (Real.rpow_le_rpow_of_exponent_le hyb
            (by linarith)) (by positivity) (by linarith [hG0n s, hG1n s])


end AnalyticRankExpDecay.Shimura.Eisenstein

end

end
