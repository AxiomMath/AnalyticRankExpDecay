module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Mollifier.OddPoisson
import AnalyticRankExpDecay.Mollifier.QuadraticFourier
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Preliminaries for the bilinear finite-mollifier identity

The ingredients of `transfer_bilinear` (`AnalyticRankExpDecay.Mollifier.Bilinear.Identity`) that do not involve
the expectation side: reality of the Kronecker symbol and of multiplicative states; the bilinear
expansion of `K₁ T(h₁) conj (K₂ T(h₂))` over the mollifier product `v = u₁ u₂`; the odd Poisson
formula with its zero frequency split off, for `C²` compactly supported weights (whose quadratic
Poisson transform decays like `(1 + y²)⁻¹`); and Fourier inversion in the averaging variable for
admissible numerator weights (`AdmissibleWeight`), including the zero-mode integral.

## Main results

* `bilinear_expand`: the bilinear expansion over the mollifier product.
* `oddPoisson_nonzero_frequencies`: the nonzero frequencies of the odd Poisson formula for one
  modulus.
* `AdmissibleWeight`: smoothness, support and transfer-seminorm data of a numerator weight, with
  the integrability and smoothness of its Fourier transform in the averaging variable.
* `prod_inversion`, `zero_mode_integral`: the product of two Fourier inversions and the zero mode.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set

/-! ## Arithmetic preliminaries -/

open scoped ComplexConjugate

private lemma kroneckerLocal_conj (Δ : ℤ) (p : ℕ) :
    conj (kroneckerLocal Δ p) = kroneckerLocal Δ p := by
  unfold kroneckerLocal
  split_ifs <;> simp

/-- The Kronecker symbol is real. -/
lemma quadraticCharacter_conj (Δ n : ℤ) :
    conj (quadraticCharacter Δ n) = quadraticCharacter Δ n := by
  unfold quadraticCharacter
  split_ifs <;> simp [Finsupp.prod, map_prod, kroneckerLocal_conj]

lemma multiplicativeState_conj (ξ : ℕ → ℂ) (hξ : ∀ p, conj (ξ p) = ξ p) (n : ℕ) :
    conj (multiplicativeState ξ n) = multiplicativeState ξ n := by
  unfold multiplicativeState
  simp [Finsupp.prod, map_prod, hξ]

lemma finitePrimeExtension_conj (P : Finset ℕ) (s : (P \ ∅ : Finset ℕ) → Fin 3)
    (p : ℕ) : conj (finitePrimeExtension ∅ (fun _ => 0) P s p) =
      finitePrimeExtension ∅ (fun _ => 0) P s p := by
  unfold finitePrimeExtension
  split_ifs <;> simp

/-! ## The bilinear expansion -/

/-- Regrouping a double sum over the two mollifiers by the product `v = u₁ u₂`. -/
private lemma sum_mollifierProduct (g : HolomorphicNewform) {U : ℝ} (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (f : ℕ → ℂ) :
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v * f v =
      ∑ u1 ∈ k₁.support, ∑ u2 ∈ k₂.support, k₁ u1 * conj (k₂ u2) * f (u1 * u2) := by
  classical
  have happly (v : ℕ) : mollifierProductCoefficients k₁ k₂ v =
      ∑ u1 ∈ k₁.support, ∑ u2 ∈ k₂.support,
        if u1 * u2 = v then k₁ u1 * conj (k₂ u2) else 0 := by
    unfold mollifierProductCoefficients
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun u1 hu1 => ?_)
    refine Finset.sum_congr rfl (fun u2 hu2 => ?_)
    rw [ite_eq_left ⟨(hk₁ u1 hu1).1, (hk₂ u2 hu2).1⟩, Finsupp.single_apply]
  simp_rw [happly, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u1 hu1 => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u2 hu2 => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  rw [ite_eq_left]
  obtain ⟨h1p, h1U, h1c⟩ := hk₁ u1 hu1
  obtain ⟨h2p, h2U, h2c⟩ := hk₂ u2 hu2
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨Nat.mul_pos h1p h2p, ?_⟩, (odd_of_coprime_badProduct h1c).mul
    (odd_of_coprime_badProduct h2c)⟩
  apply Nat.le_floor
  push_cast
  have h0 : (0 : ℝ) ≤ u2 := Nat.cast_nonneg _
  nlinarith

/-- The weight `n^{-1/2}` is real. -/
private lemma cpow_neg_half_conj (n : ℕ) :
    conj ((n : ℂ) ^ (-(1 / 2 : ℂ))) = (n : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h : (n : ℂ) ^ (-(1 / 2 : ℂ)) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  rw [h, Complex.conj_ofReal]

private lemma cpow_neg_half_mul (n1 n2 : ℕ) :
    (n1 : ℂ) ^ (-(1 / 2 : ℂ)) * (n2 : ℂ) ^ (-(1 / 2 : ℂ)) =
      1 / (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ) := by
  have h (n : ℕ) : (n : ℂ) ^ (-(1 / 2 : ℂ)) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  rw [h, h, ← Complex.ofReal_mul, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  push_cast
  ring

/-- The bilinear expansion of `K₁ T(h₁) conj (K₂ T(h₂))` for a real multiplicative weight `χ`. -/
lemma bilinear_expand (g : HolomorphicNewform) {U : ℝ} (N : ℝ) (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (χ : ℕ → ℂ) (hχr : ∀ n, 0 < n → conj (χ n) = χ n)
    (hχm : ∀ a b, 0 < a → 0 < b → χ (a * b) = χ a * χ b) (h₁ h₂ : ℕ → ℂ) :
    (finitePolynomialEval k₁ χ * ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        (if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff g n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 : ℂ)) * h₁ n
        else 0)) *
      conj (finitePolynomialEval k₂ χ * ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        (if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff g n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 : ℂ)) * h₂ n
        else 0)) =
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
            h₁ n1 * conj (h₂ n2) / (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
          χ (v * n1 * n2) := by
  classical
  rw [sum_mollifierProduct g k₁ k₂ hk₁ hk₂]
  unfold finitePolynomialEval
  rw [map_mul, show ∀ A1 B1 A2 B2 : ℂ, (A1 * B1) * (A2 * B2) = (A1 * A2) * (B1 * B2) from
    fun _ _ _ _ => by ring, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u1 hu1 => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u2 hu2 => ?_)
  have hu1p := (hk₁ u1 hu1).1
  have hu2p := (hk₂ u2 hu2).1
  rw [map_mul, hχr u2 hu2p,
    show k₁ u1 * χ u1 * (conj (k₂ u2) * χ u2) = (k₁ u1 * conj (k₂ u2)) * (χ u1 * χ u2) by ring,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n1 hn1 => ?_)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n2 hn2 => ?_)
  have hn1p : 0 < n1 := (Finset.mem_Icc.mp hn1).1
  have hn2p : 0 < n2 := (Finset.mem_Icc.mp hn2).1
  by_cases hc : Nat.Coprime (n1 * n2) (badProduct g)
  · have hc1 : Nat.Coprime n1 (badProduct g) := Nat.Coprime.coprime_mul_right hc
    have hc2 : Nat.Coprime n2 (badProduct g) := Nat.Coprime.coprime_mul_left hc
    rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hc]
    rw [hχm _ _ (Nat.mul_pos (Nat.mul_pos hu1p hu2p) hn1p) hn2p,
      hχm _ _ (Nat.mul_pos hu1p hu2p) hn1p, hχm _ _ hu1p hu2p]
    simp only [map_mul, Complex.conj_ofReal, hχr n2 hn2p, cpow_neg_half_conj]
    have hw := cpow_neg_half_mul n1 n2
    have hs : (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt ((n1 : ℝ) * n2) := Real.sqrt_pos.mpr (by positivity)
      exact_mod_cast this.ne'
    rw [div_eq_mul_one_div _ (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ), ← hw]
    push_cast
    ring
  · rw [ite_eq_right hc]
    by_cases hc1 : Nat.Coprime n1 (badProduct g)
    · have hc2 : ¬ Nat.Coprime n2 (badProduct g) :=
        fun h2 => hc (Nat.coprime_mul_iff_left.mpr ⟨hc1, h2⟩)
      rw [ite_eq_right hc2]
      simp
    · rw [ite_eq_right hc1]
      simp

/-! ## Fourier-analytic preliminaries -/

open MeasureTheory

private lemma norm_arithmeticFourier_le (F : ℝ → ℂ) (y : ℝ) :
    ‖arithmeticFourier F y‖ ≤ ∫ t, ‖F t‖ := by
  unfold arithmeticFourier
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext t
  rw [norm_mul]
  have : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [this, mul_one]

/-- The arithmetic Fourier transform of a `C²` compactly supported function decays like
`(1 + y²)⁻¹`. -/
private lemma arithmeticFourier_decay (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖arithmeticFourier F y‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (deriv F) := hF.iterate_deriv' 1 1
  have hD1 : Differentiable ℝ (deriv F) := hD.differentiable (by norm_num)
  have hDD : Continuous (deriv (deriv F)) := (hF.iterate_deriv' 0 2).continuous
  have hci : Integrable F := hF.continuous.integrable_of_hasCompactSupport hc
  have hc1 : HasCompactSupport (deriv F) := hc.deriv
  have hc2 : HasCompactSupport (deriv (deriv F)) := hc1.deriv
  have hi1 : Integrable (deriv F) := hD.continuous.integrable_of_hasCompactSupport hc1
  have hi2 : Integrable (deriv (deriv F)) := hDD.integrable_of_hasCompactSupport hc2
  set A0 := ∫ t, ‖F t‖
  set A2 := ∫ t, ‖deriv (deriv F) t‖
  have hA0 : 0 ≤ A0 := integral_nonneg (fun _ => norm_nonneg _)
  have hA2 : 0 ≤ A2 := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨A0 + A2, by positivity, fun y => ?_⟩
  have h0 := norm_arithmeticFourier_le F y
  have h2 := norm_arithmeticFourier_le (deriv (deriv F)) y
  rw [arithmeticFourier_eq_fourier, Real.fourier_deriv hi1 hD1 hi2,
    Real.fourier_deriv hci hF1 hi1] at h2
  simp only [smul_eq_mul] at h2
  rw [arithmeticFourier_eq_fourier] at h0
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ = 2 * Real.pi * |y| := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, hn, norm_mul, hn] at h2
  set X := ‖FourierTransform.fourier F y‖
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hy2 : y ^ 2 ≤ (2 * Real.pi * |y|) * (2 * Real.pi * |y|) := by
    have : y ^ 2 = |y| * |y| := by rw [sq, ← abs_mul_abs_self]
    rw [this]
    have h1 : |y| ≤ 2 * Real.pi * |y| := by nlinarith [abs_nonneg y]
    exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
  have hX : 0 ≤ X := norm_nonneg _
  have key : (1 + y ^ 2) * X ≤ A0 + A2 := by
    nlinarith [mul_le_mul_of_nonneg_right hy2 hX]
  rw [arithmeticFourier_eq_fourier]
  rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

private lemma norm_quadraticGauss_le (k : ℤ) (m : ℕ) :
    ‖quadraticGauss k m‖ ≤ ‖gaussNormalizer m‖ * m := by
  unfold quadraticGauss quadraticGaussTau
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ b ∈ Finset.range m, ‖quadraticCharacter (b : ℤ) (m : ℤ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ))‖ ≤ 1 := by
    intro b _
    rw [norm_mul]
    have he : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ) =
        ((2 * Real.pi * b * k / m : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one]
    exact norm_quadraticCharacter_le_one _ _
  refine (Finset.sum_le_sum h1).trans ?_
  simp

/-- Decay of the quadratic Poisson transform of a `C²` compactly supported function. -/
private lemma quadraticPoissonTransform_decay (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F)
    (hc : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖quadraticPoissonTransform F y‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := arithmeticFourier_decay F hF hc
  refine ⟨2 * C, by positivity, fun y => ?_⟩
  rw [quadraticPoissonTransform_eq F (hF.continuous.integrable_of_hasCompactSupport hc)]
  have h1 : ‖(1 + Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖(1 + Complex.I)‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    simp only [Complex.norm_ofNat]
    linarith
  have h2 : ‖(1 - Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖(1 - Complex.I)‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    simp only [Complex.norm_ofNat]
    linarith
  have hy := hb y
  have hy' := hb (-y)
  rw [neg_sq] at hy'
  have hp : 0 ≤ C * (1 + y ^ 2)⁻¹ := by positivity
  calc _ ≤ ‖(1 + Complex.I) / 2 * arithmeticFourier F y‖ +
        ‖(1 - Complex.I) / 2 * arithmeticFourier F (-y)‖ := norm_add_le _ _
    _ ≤ 1 * (C * (1 + y ^ 2)⁻¹) + 1 * (C * (1 + y ^ 2)⁻¹) := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = 2 * C * (1 + y ^ 2)⁻¹ := by ring

private lemma summable_inv_one_add_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => (1 + ((k : ℝ) * c) ^ 2)⁻¹) := by
  have hs1 : Summable (fun k : ℤ => (c ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _
  have hs2 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs1.add hs2)
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, add_zero]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hpos : 0 < ((k : ℝ) * c) ^ 2 := by positivity
    calc (1 + ((k : ℝ) * c) ^ 2)⁻¹ ≤ (((k : ℝ) * c) ^ 2)⁻¹ :=
          inv_anti₀ hpos (by linarith)
      _ = (c ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2) := by
          rw [mul_pow]; field_simp

/-- Summability of the odd Poisson series. -/
private lemma summable_oddPoisson (m : ℕ) (hm : 0 < m) {D : ℝ} (hD : 0 < D) (F : ℝ → ℂ)
    (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    Summable (fun k : ℤ => (-1 : ℂ) ^ k * quadraticGauss k m *
      quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ)))) := by
  obtain ⟨C, hC, hb⟩ := quadraticPoissonTransform_decay F hF hc
  have hc' : 0 < D / (2 * (m : ℝ)) := by positivity
  refine Summable.of_norm_bounded ((summable_inv_one_add_sq_int hc').mul_left
    (‖gaussNormalizer m‖ * m * C)) (fun k => ?_)
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hk := hb ((k : ℝ) * D / (2 * (m : ℝ)))
  rw [show (k : ℝ) * D / (2 * (m : ℝ)) = (k : ℝ) * (D / (2 * (m : ℝ))) by ring] at hk
  calc ‖quadraticGauss k m‖ * ‖quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ)))‖
      ≤ (‖gaussNormalizer m‖ * m) * (C * (1 + ((k : ℝ) * (D / (2 * (m : ℝ)))) ^ 2)⁻¹) := by
        rw [show (k : ℝ) * D / (2 * (m : ℝ)) = (k : ℝ) * (D / (2 * (m : ℝ))) by ring]
        exact mul_le_mul (norm_quadraticGauss_le k m) hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The transform at frequency zero is the integral. -/
lemma quadraticPoissonTransform_zero (F : ℝ → ℂ) :
    quadraticPoissonTransform F 0 = ∫ t, F t := by
  unfold quadraticPoissonTransform
  simp

/-- The nonzero frequencies of the odd Poisson formula, for one modulus. -/
lemma oddPoisson_nonzero_frequencies (m : ℕ) (hm : Odd m) {D : ℝ} (hD : 0 < D) (F : ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    ((D / 2 : ℝ) : ℂ) * ∑' k : ℤ, (if k = 0 then 0 else
        ((-1 : ℂ) ^ k * quadraticGauss k m / (m : ℂ)) *
          quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ)))) =
      (∑' r : ℤ, if Odd r then quadraticCharacter (8 * r) (m : ℤ) * F ((r : ℝ) / D) else 0) -
        ((D / 2 : ℝ) : ℂ) * (quadraticGauss 0 m / (m : ℂ)) * quadraticPoissonTransform F 0 := by
  have hm0 : 0 < m := hm.pos
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [tsum_odd_quadraticCharacter_eq_poisson m hm D hD F hF hFc]
  have hs := summable_oddPoisson m hm0 hD F (hF.of_le (by norm_cast)) hFc
  rw [hs.tsum_eq_add_tsum_ite 0]
  have hite : (∑' k : ℤ, (if k = 0 then 0 else
        ((-1 : ℂ) ^ k * quadraticGauss k m / (m : ℂ)) *
          quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ))))) =
      (m : ℂ)⁻¹ * ∑' k : ℤ, (if k = 0 then 0 else (-1 : ℂ) ^ k * quadraticGauss k m *
          quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ)))) := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    split_ifs
    · simp
    · field_simp
  rw [hite]
  generalize (∑' k : ℤ, (if k = 0 then 0 else (-1 : ℂ) ^ k * quadraticGauss k m *
    quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ))))) = T
  simp only [zpow_zero, one_mul, Int.cast_zero, zero_mul, zero_div]
  push_cast
  field_simp
  ring

/-! ## Fourier transforms in the averaging variable -/

/-- Continuity of the arithmetic Fourier transform of a continuous compactly supported function. -/
lemma continuous_arithmeticFourier (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (arithmeticFourier f) := by
  have heq : arithmeticFourier f = fun y : ℝ => ∫ t in tsupport f,
      f t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))) := by
    funext y
    unfold arithmeticFourier
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  rw [heq]
  exact continuous_parametric_integral_of_continuous
    (f := fun (y : ℝ) (t : ℝ) => f t * Complex.exp
        (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ))))
    (by fun_prop) hc

/-- The arithmetic Fourier transform of a `C²` compactly supported function is integrable. -/
private lemma arithmeticFourier_integrable (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (arithmeticFourier f) := by
  obtain ⟨C, hC, hb⟩ := arithmeticFourier_decay f hf hc
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_arithmeticFourier f hf.continuous hc).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => hb y))

/-- The data of an admissible numerator weight used below. -/
structure AdmissibleWeight (I : Set ℝ) (N : ℝ) (H : ℝ → ℝ → ℂ) : Prop where
  compact : IsCompact I
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)
  vanish : ∀ t x : ℝ, ¬ (t ∈ I ∧ x ∈ Set.Icc (1 / 2 : ℝ) (2 * N)) → H t x = 0
  bdd : BddAbove (transferSeminormValues H)

lemma AdmissibleWeight.slice_contDiff {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) (x : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => H t x) :=
  hH.smooth.comp (contDiff_id.prodMk contDiff_const)

private lemma AdmissibleWeight.slice_support {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) (x : ℝ) : HasCompactSupport (fun t => H t x) :=
  HasCompactSupport.intro hH.compact (fun t ht => hH.vanish t x (fun h => ht h.1))

lemma AdmissibleWeight.eq_zero_of_not_mem {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) : ∀ t, t ∉ I → ∀ x, H t x = 0 :=
  fun t ht x => hH.vanish t x (fun h => ht h.1)

lemma AdmissibleWeight.fourier_integrable {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) (x : ℝ) : Integrable (fun ξ => averagingFourier H ξ x) :=
  arithmeticFourier_integrable _ ((hH.slice_contDiff x).of_le (by norm_cast))
    (hH.slice_support x)

lemma AdmissibleWeight.fourier_vanish {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) (ξ x : ℝ) (hx : x ∉ Set.Icc (1 / 2 : ℝ) (2 * N)) :
    averagingFourier H ξ x = 0 := by
  unfold averagingFourier arithmeticFourier
  have : ∀ t, H t x = 0 := fun t => hH.vanish t x (fun h => hx h.2)
  simp [this]

lemma AdmissibleWeight.fourier_contDiff {I : Set ℝ} {N : ℝ} {H : ℝ → ℝ → ℂ}
    (hH : AdmissibleWeight I N H) (ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => averagingFourier H ξ x) := by
  obtain ⟨R₀, hR₀⟩ := hH.compact.isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR : I ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  have hsub : ∀ t ∈ I, t ∈ Set.Ioc (-R - 1) R := by
    intro t ht
    have := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
    exact ⟨by linarith [this.1], this.2⟩
  have heq : (fun x => averagingFourier H ξ x) = fun x => ∫ t in (-R - 1)..R,
      H t x * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))) := by
    funext x
    unfold averagingFourier arithmeticFourier
    rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [hH.eq_zero_of_not_mem t (fun h => ht (hsub t h)) x, zero_mul]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (ξ : ℂ)))) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul hc).mul contDiff_const).neg
  rw [heq]
  exact ContDiff.parametric_intervalIntegral
    (f := fun p : ℝ × ℝ => H p.2 p.1 *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) * (ξ : ℂ))))
    ((hH.smooth.comp (contDiff_snd.prodMk contDiff_fst)).mul he)

lemma integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => conj (f x)) μ := by
  simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

lemma norm_exp_two_pi_I (a : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The product of two Fourier inversions. -/
lemma prod_inversion (f₁ f₂ : ℝ → ℂ) (τ : ℝ) :
    ∫ p : ℝ × ℝ, f₁ p.1 * conj (f₂ p.2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) =
      (∫ ξ, f₁ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (ξ : ℂ))) *
        conj (∫ ξ, f₂ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (ξ : ℂ))) := by
  rw [← integral_conj]
  rw [← integral_prod_mul (μ := volume) (ν := volume)]
  congr 1
  funext p
  rw [map_mul, ← Complex.exp_conj]
  have : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (p.1 : ℂ)) *
        Complex.exp (conj (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (p.2 : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [this]
  ring

lemma integrable_prod_kernel {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (τ : ℝ) :
    Integrable (fun p : ℝ × ℝ => f₁ p.1 * conj (f₂ p.2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) := by
  refine (hf₁.mul_prod (integrable_conj hf₂)).mul_bdd (c := 1) ?_
    (Filter.Eventually.of_forall (fun p => ?_))
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
          ((p.1 - p.2 : ℝ) : ℂ))).aestronglyMeasurable
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((τ * (p.1 - p.2) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I]

/-- The zero mode after Fourier inversion: Fubini in `(ξ₁, ξ₂, t)`. -/
lemma zero_mode_integral {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    {φ : ℝ → ℂ} (hφ : Integrable φ) :
    ∫ p : ℝ × ℝ, f₁ p.1 * conj (f₂ p.2) *
        ∫ t, φ t * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) =
      ∫ t, φ t * ((∫ ξ, f₁ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))) *
        conj (∫ ξ, f₂ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)))) := by
  have hint : Integrable
      (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) => φ t * (f₁ p.1 * conj (f₂ p.2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))))
      ((volume : Measure (ℝ × ℝ)).prod volume) := by
    have h0 := ((hf₁.mul_prod (integrable_conj hf₂)).mul_prod hφ)
    refine (h0.mul_bdd (c := 1) (g := fun q : (ℝ × ℝ) × ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) * ((q.1.1 - q.1.2 : ℝ) : ℂ))) ?_
      (Filter.Eventually.of_forall (fun q => ?_))).congr ?_
    · exact (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) *
            ((q.1.1 - q.1.2 : ℝ) : ℂ))).aestronglyMeasurable
    · rw [show 2 * (Real.pi : ℂ) * Complex.I * (q.2 : ℂ) * ((q.1.1 - q.1.2 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((q.2 * (q.1.1 - q.1.2) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I]
    · filter_upwards [] with q
      simp only [Function.uncurry]
      ring
  have hswap := integral_integral_swap hint
  calc _ = ∫ p : ℝ × ℝ, ∫ t, φ t * (f₁ p.1 * conj (f₂ p.2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) := by
        congr 1
        funext p
        rw [← integral_const_mul]
        congr 1
        funext t
        ring
    _ = ∫ t, ∫ p : ℝ × ℝ, φ t * (f₁ p.1 * conj (f₂ p.2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) := hswap
    _ = _ := by
        congr 1
        funext t
        rw [integral_const_mul, prod_inversion f₁ f₂ t]

end AnalyticRankExpDecay

end
