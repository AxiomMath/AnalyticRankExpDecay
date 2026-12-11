module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.SumPrimeReciprocals

import AnalyticRankExpDecay.FullSquare.HalfPower.ModelNorm
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorLocal
import AnalyticRankExpDecay.SymmetricSquare.GoodPrime
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Local
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import Mathlib.Tactic.Lemma

/-!
# The local factors of Li's regular numerator

For `h ∈ ℋ_g`, `0 < η < 1/3`, signed squarefree `k₁ ≠ 0`, `a ≥ 1` and `(α, β, γ)` in the closed
half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η` (`liNumeratorRegion η`), the local factor
`Z_{2,h,p}` of Li's regular numerator satisfies
* `‖Z_{2,h,p} - 1‖ ≤ 10¹¹ (p^{-3/2 + 3η/2} + p^{-1-η})` at a prime `p ∉ S_g`, `p ∤ a`;
* `‖Z_{2,h,p}‖ ≤ 3·10¹¹` at every prime.

At a good prime the local Gauss series is summed in closed form (`series_eq_of_not_dvd`,
`series_eq_of_padicValInt_eq_one`) through the generating function `∑ λ_h(p^i) t^i = 1 / Q(t)` of
the Hecke coefficients; the reciprocal polynomial of the primitive twist by `χ_{Δ(k₁)}` is
`Q_{ε l}` with `ε = χ_{k₁}(p)` when `p ∤ k₁`, and `1` otherwise. The local factor then takes the
shape treated in `SecondMoment/Li/NumeratorLocal`, and Deligne's bound `|λ_h(p)| ≤ 2` gives the
lower bounds `‖Q‖, ‖A‖, ‖P‖, ‖T‖ ≫ 1` that the local estimates need. Summing over the primes gives
the summable majorant `fullMajorant`.

## Main definitions

* `liNumeratorRegion`: the closed half-strips of Li's numerator lemma.
* `LiNumerator.goodMajorant`, `LiNumerator.fullMajorant`: the majorants of `‖Z_{2,h,p} - 1‖`.

## Main results

* `LiNumerator.norm_localFactor_sub_one_le`: the estimate at a good prime.
* `LiNumerator.norm_localFactor_le`: the local factors are bounded.
* `LiNumerator.norm_sub_one_le_fullMajorant`: `‖Z_{2,h,p} - 1‖ ≤ fullMajorant g η a p` for all `p`.
* `LiNumerator.summable_fullMajorant`: the majorant is summable over the primes.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.5.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

/-- The closed half-strips `Re α, Re β ≥ -η/2`, `Re γ ≥ 1/2 + η` of Li's numerator lemma, as a set
of triples `(α, β, γ)`. -/
def liNumeratorRegion (η : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {x | -η / 2 ≤ x.1.re ∧ -η / 2 ≤ x.2.1.re ∧ 1 / 2 + η ≤ x.2.2.re}

namespace LiNumerator

open Complex

/-! ### Arithmetic facts -/

lemma isFundamental_frequencyDiscriminant {k : ℤ} (hk : Squarefree k) (hk0 : k ≠ 0) :
    IsFundamental (frequencyDiscriminant k) := by
  unfold frequencyDiscriminant
  split_ifs with h
  · exact fundamental_of_squarefree_mod_four hk h
  · right
    refine ⟨k, hk0, hk, ?_, rfl⟩
    have h4 : ¬ (4 : ℤ) ∣ k := by
      intro h4
      have := hk 2 (by obtain ⟨c, hc⟩ := h4; exact ⟨c, by rw [hc]; ring⟩)
      exact absurd (Int.isUnit_iff.mp this) (by omega)
    omega

/-! ### Complex powers of a prime -/

section Cpow

variable {p : ℕ} (hp : p.Prime)

include hp

private lemma prime_cast_ne_zero : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero

private lemma cpow_mul_tau (α γ : ℂ) :
    (p : ℂ) ^ (-(1 + α)) * ((p : ℂ) * (p : ℂ) ^ (-γ)) =
      (p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ) := by
  have h0 := prime_cast_ne_zero hp
  conv_lhs => rw [show ((p : ℂ) * (p : ℂ) ^ (-γ)) = (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-γ) by
    rw [Complex.cpow_one]]
  rw [← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]
  congr 1; ring

private lemma cpow_half_sub_eq (γ : ℂ) :
    (p : ℂ) ^ ((1 / 2 : ℂ) - γ) = (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-γ) := by
  rw [← Complex.cpow_add _ _ (prime_cast_ne_zero hp), sub_eq_add_neg]

omit hp in
private lemma cpow_half_sq : ((p : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = p := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma cpow_half_mul : (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (1 / 2 : ℂ) = 1 := by
  rw [← Complex.cpow_add _ _ (prime_cast_ne_zero hp)]; simp

omit hp in
private lemma cpow_sq_x (α : ℂ) :
    (p : ℂ) ^ (-(1 + 2 * α)) = ((p : ℂ) ^ (-((1 / 2 : ℂ) + α))) ^ 2 := by
  rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring

private lemma cpow_mul_xy (α β : ℂ) :
    (p : ℂ) ^ (-(1 + α + β)) =
      (p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ (-((1 / 2 : ℂ) + β)) := by
  rw [← Complex.cpow_add _ _ (prime_cast_ne_zero hp)]; congr 1; ring

private lemma norm_cpow (z : ℂ) : ‖(p : ℂ) ^ z‖ = (p : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos hp.pos z

private lemma norm_cpow_le {z : ℂ} {e : ℝ} (hz : z.re ≤ e) : ‖(p : ℂ) ^ z‖ ≤ (p : ℝ) ^ e := by
  rw [norm_cpow hp]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hz

end Cpow

/-! ### Lower bounds from Deligne's bound -/

section Lower

variable (hRP : RamanujanPetersson) (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hph : ¬ p ∣ level h)

include hRP hp hph

omit hRP hp in
private lemma eval_reciprocalLocalPolynomial_eq_heckeQuad (t : ℂ) :
    (reciprocalLocalPolynomial h p).eval t =
    heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ) t := by
  rw [reciprocalLocalPolynomial_eval_expand, ite_eq_right hph]
  unfold heckeQuad; ring

omit hRP hp hph in
private lemma sub_le_norm_one_sub_mul {z t : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (ht : ‖t‖ ≤ s) :
    1 - s ≤ ‖1 - z * t‖ := by
  have h1 : ‖z * t‖ ≤ 1 * s := norm_mul_le_of_le hz ht
  have := norm_sub_norm_le (1 : ℂ) (z * t)
  rw [norm_one] at this
  linarith

private lemma le_norm_heckeQuad {t : ℂ} (ht : ‖t‖ ≤ 3 / 5) :
    4 / 25 ≤ ‖heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ) t‖ := by
  rw [← eval_reciprocalLocalPolynomial_eq_heckeQuad h hph, reciprocalLocalPolynomial_eval_eq_satake,
      norm_mul]
  obtain ⟨ha, hb⟩ := hRP.norm_satake_le_one h p hp
  have h1 := sub_le_norm_one_sub_mul ha ht
  have h2 := sub_le_norm_one_sub_mul hb ht
  nlinarith

private lemma le_norm_heckeQuadProd {a : ℂ} (ha : ‖a‖ ≤ 3 / 5) :
    1 / 50 ≤ ‖heckeQuadProd ((normalizedHeckeCoeff h p : ℝ) : ℂ) a‖ := by
  unfold heckeQuadProd
  rw [norm_mul]
  have h1 := le_norm_heckeQuad hRP h hp hph ha
  have h2 := le_norm_heckeQuad hRP h hp hph (t := -a) (by rwa [norm_neg])
  nlinarith

omit hRP hp in
/-- `P` factors through the Satake parameters as `(1 - α² t)(1 - t)(1 - β² t)`. -/
private lemma symSquareCubic_eq_satake (t : ℂ) :
    symSquareCubic ((normalizedHeckeCoeff h p : ℝ) : ℂ) t =
      (1 - satakeAlpha h p ^ 2 * t) * (1 - t) * (1 - satakeBeta h p ^ 2 * t) := by
  have hprod : satakeAlpha h p * satakeBeta h p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hph]
  unfold symSquareCubic
  rw [← satakeAlpha_add_satakeBeta_eq]
  linear_combination -(1 - t) * (2 * t + (satakeAlpha h p * satakeBeta h p + 1) * t ^ 2) * hprod

private lemma le_norm_symSquareCubic {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    1 / 8 ≤ ‖symSquareCubic ((normalizedHeckeCoeff h p : ℝ) : ℂ) t‖ := by
  rw [symSquareCubic_eq_satake h hph, norm_mul, norm_mul]
  obtain ⟨ha, hb⟩ := hRP.norm_satake_le_one h p hp
  have ha2 : ‖satakeAlpha h p ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  have hb2 : ‖satakeBeta h p ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
  have h1 := sub_le_norm_one_sub_mul ha2 ht
  have h2 := sub_le_norm_one_sub_mul hb2 ht
  have h3 : 1 - 1 / 2 ≤ ‖1 - t‖ := by
    have := norm_sub_norm_le (1 : ℂ) t
    rw [norm_one] at this; linarith
  have e1 : (1 / 2 : ℝ) * (1 / 2) ≤ ‖1 - satakeAlpha h p ^ 2 * t‖ * ‖1 - t‖ :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (norm_nonneg _)
  have e2 : (1 / 2 * (1 / 2) : ℝ) * (1 / 2) ≤
      ‖1 - satakeAlpha h p ^ 2 * t‖ * ‖1 - t‖ * ‖1 - satakeBeta h p ^ 2 * t‖ :=
    mul_le_mul e1 (by linarith) (by norm_num) (by positivity)
  linarith

private lemma le_norm_localDenominator {x y : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ^ 2 ≤ 1 / 2)
    (hx : ‖x‖ ≤ ρ)
    (hy : ‖y‖ ≤ ρ) : 1 / 2000 ≤ ‖localDenominator ((normalizedHeckeCoeff h p : ℝ) : ℂ) x y‖ := by
  unfold localDenominator
  have hX : ‖x ^ 2‖ ≤ 1 / 2 := by rw [norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2]
  have hY : ‖y ^ 2‖ ≤ 1 / 2 := by rw [norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hZ : ‖x * y‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have := mul_le_mul hx hy (norm_nonneg _) hρ0
    nlinarith
  have h0 : 1 / 2 ≤ ‖1 - x * y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (x * y)
    rw [norm_one] at this; linarith
  have one_le_prime_cast := le_norm_symSquareCubic hRP h hp hph hX
  have p2 := le_norm_symSquareCubic hRP h hp hph hZ
  have p3 := le_norm_symSquareCubic hRP h hp hph hY
  rw [norm_mul, norm_mul, norm_mul]
  have e1 : (1 / 2 : ℝ) * (1 / 8) ≤ ‖1 - x * y‖ * ‖symSquareCubic _ (x ^ 2)‖ :=
    mul_le_mul h0 one_le_prime_cast (by norm_num) (norm_nonneg _)
  have e2 : (1 / 2 * (1 / 8) : ℝ) * (1 / 8) ≤ ‖1 - x * y‖ * ‖symSquareCubic _ (x ^ 2)‖ *
      ‖symSquareCubic _ (x * y)‖ :=
    mul_le_mul e1 p2 (by norm_num) (by positivity)
  have e3 : (1 / 2 * (1 / 8) * (1 / 8) : ℝ) * (1 / 8) ≤
      ‖1 - x * y‖ * ‖symSquareCubic _ (x ^ 2)‖ * ‖symSquareCubic _ (x * y)‖ * ‖symSquareCubic _
          (y ^ 2)‖ :=
    mul_le_mul e2 p3 (by norm_num) (by positivity)
  linarith

end Lower

/-! ### The local Gauss series -/

private lemma even_part_eq (l a b : ℂ) (h1 : heckeQuad l a ≠ 0) (h2 : heckeQuad l b ≠ 0)
    (h3 : heckeQuad l (-a) ≠ 0)
    (h4 : heckeQuad l (-b) ≠ 0) :
    ((heckeQuad l a * heckeQuad l b)⁻¹ + (heckeQuad l (-a) * heckeQuad l (-b))⁻¹) / 2 =
        evenNumerator l a b / (heckeQuadProd l a * heckeQuadProd l b) := by
  unfold heckeQuadProd
  field_simp
  unfold heckeQuad evenNumerator
  ring

private lemma odd_part_eq (l a b : ℂ) (h1 : heckeQuad l a ≠ 0) (h2 : heckeQuad l b ≠ 0)
    (h3 : heckeQuad l (-a) ≠ 0)
    (h4 : heckeQuad l (-b) ≠ 0) :
    ((heckeQuad l a * heckeQuad l b)⁻¹ + (-1) * (heckeQuad l (-a) * heckeQuad l (-b))⁻¹) / 2 =
      l * (a * (1 + b ^ 2) + b * (1 + a ^ 2)) / (heckeQuadProd l a * heckeQuadProd l b) := by
  unfold heckeQuadProd
  field_simp
  unfold heckeQuad
  ring

private lemma localPairCoeff_zero (h : HolomorphicNewform) (p : ℕ) (x y : ℂ) :
    localPairCoeff h p x y 0 = 1 := by
  simp [localPairCoeff, ofReal_normalizedHeckeCoeff_one]

section Series

variable (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hph : ¬ p ∣ level h)

include hp hph

/-- The generating function at `±τ`, `τ = p · p^{-γ}`. -/
private lemma gen_tau (α β γ : ℂ) :
    localPairGenerating h p ((p : ℂ) ^ (-(1 + α))) ((p : ℂ) ^ (-(1 + β)))
        ((p : ℂ) * (p : ℂ) ^ (-γ)) =
      (heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)) *
        heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)))⁻¹ := by
  unfold localPairGenerating
  rw [eval_reciprocalLocalPolynomial_eq_heckeQuad h hph, eval_reciprocalLocalPolynomial_eq_heckeQuad
      h hph, cpow_mul_tau hp, cpow_mul_tau hp]

private lemma gen_neg_tau (α β γ : ℂ) :
    localPairGenerating h p ((p : ℂ) ^ (-(1 + α))) ((p : ℂ) ^ (-(1 + β)))
        (-((p : ℂ) * (p : ℂ) ^ (-γ))) =
      (heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
          (-((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))) *
        heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
          (-((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))))⁻¹ := by
  unfold localPairGenerating
  rw [eval_reciprocalLocalPolynomial_eq_heckeQuad h hph, eval_reciprocalLocalPolynomial_eq_heckeQuad
      h hph, mul_neg, mul_neg, cpow_mul_tau hp, cpow_mul_tau hp]

/-- The local Gauss series at a good prime `p ∤ k₁`. -/
private lemma series_eq_of_not_dvd {k1 : ℤ} (hk1 : k1 ≠ 0) (hpk : ¬ (p : ℤ) ∣ k1) (α β γ : ℂ)
    (h1 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)) ≠ 0)
    (h2 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      ((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)) ≠ 0)
    (h3 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      (-((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))) ≠ 0)
    (h4 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      (-((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))) ≠ 0) :
    let l : ℂ := ((normalizedHeckeCoeff h p : ℝ) : ℂ)
    let x : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + α))
    let y : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + β))
    let r : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - γ)
    gaussLocalSeries h p α β γ k1 =
      (1 + (1 - 1 / (p : ℂ)) *
          (evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
          1)) /
          (1 - (p : ℂ) ^ (-(2 * γ))) +
        kroneckerLocal k1 p * l * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) /
          (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) := by
  intro l x y r
  have hm0 : padicValInt p k1 = 0 := padicValInt.eq_zero_of_not_dvd hpk
  have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
  simp only [gaussLocalSeries, ite_eq_right hk1, hm0, zero_add, Finset.range_one, ite_eq_left he0,
    Finset.filter_singleton, Nat.not_even_one, ite_false, Finset.sum_singleton,
    localPairCoeff_zero, pow_zero, Nat.totient_one, Nat.cast_one, mul_one, Nat.zero_mod,
    Nat.cast_zero, sub_zero, zpow_zero, one_mul, Int.ediv_one, neg_zero, zero_sub, pow_one,
    Nat.not_odd_zero, Finset.sum_empty, zpow_neg_one]
  rw [gen_tau h hp hph, gen_neg_tau h hp hph, even_part_eq _ _ _ h1 h2 h3 h4,
    odd_part_eq _ _ _ h1 h2 h3 h4]
  have hu : (p : ℂ) ^ (-γ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl (prime_cast_ne_zero hp))
  have hhalf : (p : ℂ) ^ (-(1 / 2 : ℂ)) * ((p : ℂ) ^ (-γ))⁻¹ * r = 1 := by
    simp only [r]
    rw [cpow_half_sub_eq hp]
    calc (p : ℂ) ^ (-(1 / 2 : ℂ)) * ((p : ℂ) ^ (-γ))⁻¹ * ((p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-γ))
        = ((p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (1 / 2 : ℂ)) * (((p : ℂ) ^ (-γ))⁻¹ *
          (p : ℂ) ^ (-γ)) := by ring
      _ = 1 := by rw [cpow_half_mul hp, inv_mul_cancel₀ hu, one_mul]
  linear_combination (kroneckerLocal k1 p * l * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) /
    (heckeQuadProd l (x * r) * heckeQuadProd l (y * r))) * hhalf

/-- The local Gauss series at a good prime with `p ∥ k₁`. -/
private lemma series_eq_of_padicValInt_eq_one {k1 : ℤ} (hk1 : k1 ≠ 0) (hm1 : padicValInt p k1 = 1)
    (α β γ : ℂ)
    (h1 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)) ≠ 0)
    (h2 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      ((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ)) ≠ 0)
    (h3 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      (-((p : ℂ) ^ (-((1 / 2 : ℂ) + α)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))) ≠ 0)
    (h4 : heckeQuad ((normalizedHeckeCoeff h p : ℝ) : ℂ)
      (-((p : ℂ) ^ (-((1 / 2 : ℂ) + β)) * (p : ℂ) ^ ((1 / 2 : ℂ) - γ))) ≠ 0) :
    let l : ℂ := ((normalizedHeckeCoeff h p : ℝ) : ℂ)
    let x : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + α))
    let y : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + β))
    let r : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - γ)
    gaussLocalSeries h p α β γ k1 =
      (1 + (1 - 1 / (p : ℂ)) *
          (evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
          1)) /
          (1 - (p : ℂ) ^ (-(2 * γ))) -
        evenDefect l x y r / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) := by
  intro l x y r
  have hf1 : (Finset.range (1 + 1)).filter Even = {0} := by decide
  have hf2 : (Finset.range (1 + 1)).filter (fun b => Odd (b + 1)) = {0} := by decide
  have he2 : Even (1 + 1 : ℕ) := ⟨1, rfl⟩
  simp only [gaussLocalSeries, ite_eq_right hk1, hm1, hf1, hf2, Finset.sum_singleton,
      ite_eq_left he2,
    localPairCoeff_zero, pow_zero, Nat.totient_one, Nat.cast_one, mul_one, Nat.one_mod,
    sub_self, zpow_zero, one_mul]
  have hu : (p : ℂ) ^ (-γ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl (prime_cast_ne_zero hp))
  have hz : ((p : ℂ) ^ (-γ)) ^ ((-1 : ℤ) - 1) = (((p : ℂ) ^ (-γ)) ^ 2)⁻¹ := by
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, zpow_neg]; norm_cast
  have hneg : ((-1 : ℂ)) ^ (1 + 1) = 1 := by norm_num
  rw [gen_tau h hp hph, gen_neg_tau h hp hph, hneg, one_mul,
      even_part_eq _ _ _ h1 h2 h3 h4, hz]
  have hD : heckeQuadProd l (x * r) * heckeQuadProd l (y * r) ≠ 0 := by
    unfold heckeQuadProd; exact mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h2 h4)
  have hW : evenNumerator l (x * r) (y * r) = heckeQuadProd l (x * r) * heckeQuadProd l (y * r) +
      r ^ 2 * evenDefect l x y r := by
    rw [← evenNumerator_sub_heckeQuadProd_mul_eq]; ring
  have key : evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
      1 =
      r ^ 2 * evenDefect l x y r / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) := by
    rw [hW, add_div, div_self hD]; ring
  rw [key]
  have hr2 : r ^ 2 = (p : ℂ) * ((p : ℂ) ^ (-γ)) ^ 2 := by
    simp only [r]; rw [cpow_half_sub_eq hp, mul_pow, cpow_half_sq]
  have hk : (-1 / (p : ℂ)) * (((p : ℂ) ^ (-γ)) ^ 2)⁻¹ * r ^ 2 = -1 := by
    rw [hr2]; field_simp [prime_cast_ne_zero hp]
  linear_combination (evenDefect l x y r / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r))) * hk

end Series

/-! ### The primitive twist at a good prime -/

section Twist

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)

include hp hp2

private lemma two_ne_zero_zmod [Fact p.Prime] : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

private lemma isSquare_four_mul [Fact p.Prime] (z : ZMod p) :
    IsSquare (4 * z) ↔ IsSquare z := by
  have h2 := two_ne_zero_zmod hp hp2
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d / 2, ?_⟩
    field_simp
    linear_combination hd
  · rintro ⟨c, hc⟩
    exact ⟨2 * c, by rw [hc]; ring⟩

private lemma not_dvd_four_mul {k : ℤ} (hpk : ¬ (p : ℤ) ∣ k) : ¬ (p : ℤ) ∣ 4 * k := by
  intro hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h4 | h4
  · have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
  · exact hpk h4

private lemma not_dvd_freq {k : ℤ} (hpk : ¬ (p : ℤ) ∣ k) :
    ¬ (p : ℤ) ∣ frequencyDiscriminant k := by
  unfold frequencyDiscriminant
  split_ifs
  · exact hpk
  · exact not_dvd_four_mul hp hp2 hpk

private lemma kronecker_freq {k : ℤ} (hpk : ¬ (p : ℤ) ∣ k) :
    kroneckerLocal (frequencyDiscriminant k) p = kroneckerLocal k p := by
  have := Fact.mk hp
  unfold frequencyDiscriminant
  split_ifs
  · rfl
  · unfold kroneckerLocal
    rw [ite_eq_right hp2, ite_eq_right hp2, ite_eq_right (not_dvd_four_mul hp hp2 hpk),
        ite_eq_right hpk]
    have e : IsSquare (((4 * k : ℤ)) : ZMod p) ↔ IsSquare ((k : ℤ) : ZMod p) := by
      push_cast; exact isSquare_four_mul hp hp2 _
    by_cases hs : IsSquare ((k : ℤ) : ZMod p)
    · rw [ite_eq_left hs, ite_eq_left (e.2 hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (e.1 h))]

omit hp in
private lemma kronecker_sq {k : ℤ} (hpk : ¬ (p : ℤ) ∣ k) : kroneckerLocal k p ^ 2 = 1 := by
  unfold kroneckerLocal
  rw [ite_eq_right hp2, ite_eq_right hpk]
  split_ifs <;> norm_num

omit hp2 in
private lemma quadraticCharacter_prime (Δ : ℤ) : quadraticCharacter Δ (p : ℤ) = kroneckerLocal Δ
    p := by
  unfold quadraticCharacter
  have hn0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnn : ¬ (p : ℤ) < 0 := by omega
  rw [ite_eq_right hn0, ite_eq_right (fun h => hnn h.1), one_mul, Int.natAbs_natCast,
      hp.factorization,
    Finsupp.prod_single_index (by simp), pow_one]

omit hp2 in
private lemma padicValInt_eq_one {k : ℤ} (hk : Squarefree k) (hk0 : k ≠ 0) (hpk : (p : ℤ) ∣ k) :
    padicValInt p k = 1 := by
  have := Fact.mk hp
  have h1 : 1 ≤ padicValInt p k :=
    ((padicValInt_dvd_iff 1 k).1 (by simpa using hpk)).resolve_left hk0
  have h2 : ¬ 2 ≤ padicValInt p k := by
    intro h
    have hd := (padicValInt_dvd_iff 2 k).2 (Or.inr h)
    have hu := hk (p : ℤ) (by simpa [sq] using hd)
    rw [Int.isUnit_iff] at hu
    have := hp.two_le
    omega
  omega

variable (h : HolomorphicNewform) (hph : ¬ p ∣ level h)

include hph

/-- At `p ∤ k₁` the twisted reciprocal polynomial is `Q_{ε λ}` with `ε = χ_{k₁}(p)`. -/
private lemma twist_eval_of_not_dvd {k : ℤ} (hk : Squarefree k) (hk0 : k ≠ 0) (hpk : ¬ (p : ℤ) ∣ k)
    (t : ℂ) :
    (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k)) p).eval t =
      heckeQuad (kroneckerLocal k p * ((normalizedHeckeCoeff h p : ℝ) : ℂ)) t := by
  have hΔ := isFundamental_frequencyDiscriminant hk hk0
  obtain ⟨hl, hv⟩ := primitiveTwist_prime_of_not_dvd h _ hΔ p hp (not_dvd_freq hp hp2 hpk)
  rw [Nat.padicValNat_def, Nat.padicValNat_def] at hv
  have hv0 : multiplicity p (level h) = 0 := multiplicity_eq_zero_of_not_dvd hph
  have hnd : ¬ p ∣ level (primitiveTwist h (frequencyDiscriminant k)) := by
    intro hd
    have := Fact.mk hp
    have := one_le_multiplicity_of_dvd (HolomorphicNewform.level_ne_zero _) hd
    omega
  rw [reciprocalLocalPolynomial_eval_expand, ite_eq_right hnd, hl, quadraticCharacter_prime hp,
    kronecker_freq hp hp2 hpk]
  unfold heckeQuad; ring

omit hp2 in
/-- At `p ∣ k₁` the twisted reciprocal polynomial is `1`. -/
private lemma twist_eval_of_dvd {k : ℤ} (hk : Squarefree k) (hk0 : k ≠ 0) (hpk : (p : ℤ) ∣ k)
    (t : ℂ) :
    (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k)) p).eval t = 1 := by
  have hΔ := isFundamental_frequencyDiscriminant hk hk0
  have hpΔ : (p : ℤ) ∣ frequencyDiscriminant k := by
    unfold frequencyDiscriminant
    split_ifs
    · exact hpk
    · exact dvd_mul_of_dvd_right hpk 4
  obtain ⟨hl, hv⟩ := primitiveTwist_prime_of_dvd h _ hΔ p hp hpΔ hph
  have hΔ0 : frequencyDiscriminant k ≠ 0 := by
    rcases hΔ with h | ⟨m, hm, -, -, he⟩
    · exact h.1
    · rw [he]; exact mul_ne_zero (by norm_num) hm
  have hv1 : 1 ≤ padicValInt p (frequencyDiscriminant k) := by
    have := Fact.mk hp
    exact ((padicValInt_dvd_iff 1 _).1 (by simpa using hpΔ)).resolve_left hΔ0
  rw [Nat.padicValNat_def] at hv
  have hd : p ∣ level (primitiveTwist h (frequencyDiscriminant k)) :=
    dvd_of_one_le_multiplicity (by omega)
  rw [reciprocalLocalPolynomial_eval_expand, ite_eq_left hd, hl]
  simp

end Twist

/-! ### Real exponents -/

section Real

/-- `ρ_p = p^{-(1/2 - η/2)}`, the size of `p^{-(1/2 + α)}`. -/
noncomputable def alphaRadius (η : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 - η / 2))

/-- `q_p = p^{-η}`, the size of `p^{1/2 - γ}`. -/
noncomputable def gammaRadius (η : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-η)

variable {η : ℝ} {p : ℕ} (hp : p.Prime)

include hp

private lemma one_le_prime_cast : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le

private lemma prime_cast_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos

private lemma alphaRadius_nonneg : 0 ≤ alphaRadius η p := Real.rpow_nonneg (prime_cast_pos hp).le _

private lemma gammaRadius_nonneg : 0 ≤ gammaRadius η p := Real.rpow_nonneg (prime_cast_pos hp).le _

private lemma alphaRadius_le_one (hη1 : η < 1 / 3) : alphaRadius η p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_prime_cast hp) (by linarith)

private lemma gammaRadius_le_one (hη0 : 0 < η) : gammaRadius η p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_prime_cast hp) (by linarith)

private lemma rpow_pow (e : ℝ) (n : ℕ) : ((p : ℝ) ^ e) ^ n = (p : ℝ) ^ (e * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (prime_cast_pos hp).le]

private lemma alphaRadius_sq_gammaRadius_sq : alphaRadius η p ^ 2 * gammaRadius η p ^ 2 = (p : ℝ) ^
    (-(1 + η)) := by
  unfold alphaRadius gammaRadius
  rw [rpow_pow hp, rpow_pow hp, ← Real.rpow_add (prime_cast_pos hp)]
  congr 1; push_cast; ring

private lemma alphaRadius_cube : alphaRadius η p ^ 3 = (p : ℝ) ^ (-(3 / 2 - 3 * η / 2)) := by
  unfold alphaRadius
  rw [rpow_pow hp]
  congr 1; push_cast; ring

private lemma alphaRadius_sq_le (hp3 : 3 ≤ p) (hη1 : η < 1 / 3) : alphaRadius η p ^ 2 ≤ 1 / 2 := by
  have hp0 := prime_cast_pos hp
  have e : alphaRadius η p ^ 2 = (p : ℝ) ^ (-(1 - η)) := by
    unfold alphaRadius; rw [rpow_pow hp]; congr 1; push_cast; ring
  rw [e]
  have h1 : (p : ℝ) ^ (-(1 - η)) ≤ (p : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_prime_cast hp) (by linarith)
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h3 : ((p : ℝ) ^ (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hp0.le _) (by norm_num)
    rw [rpow_pow hp] at h3
    have h4 : (p : ℝ) ^ ((2 / 3 : ℝ) * (3 : ℕ)) = (p : ℝ) ^ 2 := by
      rw [show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [h4] at h3
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    nlinarith
  rw [Real.rpow_neg hp0.le (2 / 3)] at h1
  have : ((p : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  linarith

private lemma alphaRadius_sq_gammaRadius_sq_le (hp3 : 3 ≤ p) (hη0 : 0 < η) : alphaRadius η p ^ 2 *
    gammaRadius η p ^ 2 ≤ 1 / 3 := by
  rw [alphaRadius_sq_gammaRadius_sq hp]
  have h1 : (p : ℝ) ^ (-(1 + η)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_prime_cast hp) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have : (p : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
  linarith

end Real

/-! ### The good local factor -/

section Factor

variable {g h : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
  (hph : ¬ p ∣ level h)

include hp hph

private lemma factor_eq (hpg : p ∉ badPrimes g) {a : ℕ} (hpa : ¬ p ∣ a) (α β γ : ℂ) (k1 : ℤ) :
    gaussRegularLocalFactor g h p α β γ k1 a =
      gaussLocalSeries h p α β γ k1 *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + α))) *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β))) /
        localDenominator ((normalizedHeckeCoeff h p : ℝ) : ℂ) ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)))
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β))) := by
  unfold gaussRegularLocalFactor
  rw [ite_eq_right hpg, ite_eq_right hpa, symmetricSquareLocalFactor_of_not_dvd h hp hph,
    symmetricSquareLocalFactor_of_not_dvd h hp hph,
    symmetricSquareLocalFactor_of_not_dvd h hp hph, ← symSquareCubic_eq_satake h hph,
    ← symSquareCubic_eq_satake h hph, ← symSquareCubic_eq_satake h hph, cpow_sq_x α, cpow_sq_x β,
    cpow_mul_xy hp α β]
  unfold localDenominator
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma factor_eq_dvd (hpg : p ∉ badPrimes g) {a : ℕ} (hpa : p ∣ a) (α β γ : ℂ) (k1 : ℤ) :
    gaussRegularLocalFactor g h p α β γ k1 a =
      (1 - (p : ℂ) ^ (-(2 * γ)))⁻¹ *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + α))) *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β))) /
        localDenominator ((normalizedHeckeCoeff h p : ℝ) : ℂ) ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)))
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β))) := by
  unfold gaussRegularLocalFactor
  rw [ite_eq_right hpg, ite_eq_left hpa, symmetricSquareLocalFactor_of_not_dvd h hp hph,
    symmetricSquareLocalFactor_of_not_dvd h hp hph,
    symmetricSquareLocalFactor_of_not_dvd h hp hph, ← symSquareCubic_eq_satake h hph,
    ← symSquareCubic_eq_satake h hph, ← symSquareCubic_eq_satake h hph, cpow_sq_x α, cpow_sq_x β,
    cpow_mul_xy hp α β]
  unfold localDenominator
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Factor

private lemma inv_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖(1 - w)⁻¹‖ ≤ 2 := by
  have h1 : 1 / 2 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this; linarith
  rw [norm_inv]
  calc ‖1 - w‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 := by norm_num

/-! ### The local estimates -/

section Bounds

variable (hRP : RamanujanPetersson) {g h : HolomorphicNewform} (hh : h ∈ fixedTwistOrbit g) {η : ℝ}
  (hη0 : 0 < η) (hη1 : η < 1 / 3) {p : ℕ} (hp : p.Prime) {α β γ : ℂ}
  (hα : -η / 2 ≤ α.re) (hβ : -η / 2 ≤ β.re) (hγ : 1 / 2 + η ≤ γ.re)

include hRP hh hη0 hη1 hp hα hβ hγ


/-- **The good local estimate.** At a prime `p ∉ S_g`, `p ∤ a`,
`‖Z_{2,h,p} - 1‖ ≤ 10¹¹ (ρ³ + ρ² q²)`. -/
theorem norm_localFactor_sub_one_le {k1 : ℤ} (hk1sq : Squarefree k1) (hk1 : k1 ≠ 0) {a : ℕ}
    (hpg : p ∉ badPrimes g) (hpa : ¬ p ∣ a) :
    ‖gaussRegularLocalFactor g h p α β γ k1 a - 1‖ ≤
      100000000000 * (alphaRadius η p ^ 3 + alphaRadius η p ^ 2 * gammaRadius η p ^ 2) := by
  have hph := not_dvd_level_of_mem_orbit hh hp hpg
  have hp2 : p ≠ 2 := fun e => hpg (e ▸ g.two_mem_badPrimes)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hρ0 := alphaRadius_nonneg (η := η) hp
  have hρ1 := alphaRadius_le_one (η := η) hp hη1
  have hq0 := gammaRadius_nonneg (η := η) hp
  have hq1 := gammaRadius_le_one (η := η) hp hη0
  have hρ2 := alphaRadius_sq_le (η := η) hp hp3 hη1
  have hρq := alphaRadius_sq_gammaRadius_sq_le (η := η) hp hp3 hη0
  set l : ℂ := ((normalizedHeckeCoeff h p : ℝ) : ℂ) with hl_def
  set x : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + α)) with hx_def
  set y : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + β)) with hy_def
  set r : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - γ) with hr_def
  set w : ℂ := (p : ℂ) ^ (-(2 * γ)) with hw_def
  have hx : ‖x‖ ≤ alphaRadius η p := norm_cpow_le hp (by simp; linarith)
  have hy : ‖y‖ ≤ alphaRadius η p := norm_cpow_le hp (by simp; linarith)
  have hr : ‖r‖ ≤ gammaRadius η p := norm_cpow_le hp (by simp; linarith)
  have hw : ‖w‖ ≤ alphaRadius η p ^ 2 * gammaRadius η p ^ 2 := by
    rw [alphaRadius_sq_gammaRadius_sq hp]; exact norm_cpow_le hp (by simp; linarith)
  have hw1 : 1 / 2 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this; linarith
  have hs : ‖x * r‖ ≤ 3 / 5 ∧ ‖y * r‖ ≤ 3 / 5 := by
    have h1 : alphaRadius η p * gammaRadius η p ≤ 3 / 5 := by nlinarith [mul_nonneg hρ0 hq0]
    exact ⟨(norm_mul_le_of_le hx hr).trans h1, (norm_mul_le_of_le hy hr).trans h1⟩
  have hA := le_norm_heckeQuadProd hRP h hp hph hs.1
  have hB := le_norm_heckeQuadProd hRP h hp hph hs.2
  have hT := le_norm_localDenominator hRP h hp hph hρ0 hρ2 hx hy
  have hQne : ∀ t : ℂ, ‖t‖ ≤ 3 / 5 → heckeQuad l t ≠ 0 := fun t ht h0 => by
    have := le_norm_heckeQuad hRP h hp hph ht
    rw [← hl_def, h0, norm_zero] at this; norm_num at this
  have h1 := hQne _ hs.1
  have h2 := hQne _ hs.2
  have h3 := hQne (-(x * r)) (by rw [norm_neg]; exact hs.1)
  have h4 := hQne (-(y * r)) (by rw [norm_neg]; exact hs.2)
  have hl : ‖l‖ ≤ 2 := by
    rw [hl_def, ← satakeAlpha_add_satakeBeta_eq]
    obtain ⟨e1, e2⟩ := hRP.norm_satake_le_one h p hp
    linarith [norm_add_le (satakeAlpha h p) (satakeBeta h p)]
  have hc : ‖1 - 1 / (p : ℂ)‖ ≤ 1 := by
    have e : (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have : 0 < 1 / (p : ℝ) := by positivity
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
    rw [abs_le]; constructor <;> linarith
  rw [factor_eq hp hph hpg hpa α β γ k1]
  by_cases hpk : (p : ℤ) ∣ k1
  · rw [series_eq_of_padicValInt_eq_one h hp hph hk1 (padicValInt_eq_one hp hk1sq hk1 hpk) α
      β γ h1 h2 h3 h4,
      twist_eval_of_dvd hp h hph hk1sq hk1 hpk,
          twist_eval_of_dvd hp h hph hk1sq hk1 hpk,
      mul_one, mul_one]
    exact norm_localExpr_sub_one_le_of_dvd hl hc hρ0 hρ1 hq0 hq1 hx hy hr hw hw1 hA hB hT
  · rw [series_eq_of_not_dvd h hp hph hk1 hpk α β γ h1 h2 h3 h4,
      twist_eval_of_not_dvd hp hp2 h hph hk1sq hk1 hpk,
          twist_eval_of_not_dvd hp hp2 h hph hk1sq hk1 hpk]
    exact norm_localExpr_sub_one_le_of_not_dvd hl (kronecker_sq hp2 hpk) hc hρ0 hρ1 hq0 hq1 hx hy hr
        hw
        hw1 hA hB hT

/-- **The local factors are bounded**, uniformly in `p`, `k₁`, `a` and the imaginary parts. -/
theorem norm_localFactor_le {k1 : ℤ} (hk1sq : Squarefree k1) (hk1 : k1 ≠ 0) (a : ℕ) :
    ‖gaussRegularLocalFactor g h p α β γ k1 a‖ ≤ 300000000000 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hw2 : ‖(p : ℂ) ^ (-(2 * γ))‖ ≤ 1 / 2 := by
    have h1 : ‖(p : ℂ) ^ (-(2 * γ))‖ ≤ (p : ℝ) ^ (-1 : ℝ) := norm_cpow_le hp (by simp; linarith)
    rw [Real.rpow_neg_one] at h1
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
    linarith
  by_cases hpg : p ∈ badPrimes g
  · unfold gaussRegularLocalFactor
    rw [ite_eq_left hpg]
    linarith [inv_one_sub_le hw2]
  by_cases hpa : p ∣ a
  · have hph := not_dvd_level_of_mem_orbit hh hp hpg
    have hp2 : p ≠ 2 := fun e => hpg (e ▸ g.two_mem_badPrimes)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hρ0 := alphaRadius_nonneg (η := η) hp
    have hρ1 := alphaRadius_le_one (η := η) hp hη1
    have hρ2 := alphaRadius_sq_le (η := η) hp hp3 hη1
    have hx : ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + α))‖ ≤ alphaRadius η p :=
        norm_cpow_le hp (by simp; linarith)
    have hy : ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + β))‖ ≤ alphaRadius η p :=
        norm_cpow_le hp (by simp; linarith)
    have hT := le_norm_localDenominator hRP h hp hph hρ0 hρ2 hx hy
    rw [factor_eq_dvd hp hph hpg hpa α β γ k1]
    have hq1 := norm_reciprocalLocalPolynomial_eval_le hRP (primitiveTwist h
        (frequencyDiscriminant k1)) hp (hx.trans hρ1)
    have hq2 := norm_reciprocalLocalPolynomial_eval_le hRP (primitiveTwist h
        (frequencyDiscriminant k1)) hp (hy.trans hρ1)
    have hN := norm_mul_le_of_le (norm_mul_le_of_le (inv_one_sub_le hw2) hq1) hq2
    have hD : ‖(1 - (p : ℂ) ^ (-(2 * γ)))⁻¹ *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + α))) *
        (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β))) /
        localDenominator ((normalizedHeckeCoeff h p : ℝ) : ℂ) ((p : ℂ) ^ (-((1 / 2 : ℂ) + α)))
          ((p : ℂ) ^ (-((1 / 2 : ℂ) + β)))‖ ≤ 2 * 4 * 4 / (1 / 2000) := by
      rw [norm_div]
      exact div_le_div₀ (by norm_num) hN (by norm_num) hT
    linarith
  · have hg := norm_localFactor_sub_one_le hRP hh hη0 hη1 hp hα hβ hγ hk1sq hk1 hpg hpa
    have hρ0 := alphaRadius_nonneg (η := η) hp
    have hρ1 := alphaRadius_le_one (η := η) hp hη1
    have hq0 := gammaRadius_nonneg (η := η) hp
    have hq1 := gammaRadius_le_one (η := η) hp hη0
    have h3 : alphaRadius η p ^ 3 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have h4 : alphaRadius η p ^ 2 * gammaRadius η p ^ 2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hρ0 hρ1) (pow_le_one₀ hq0 hq1) (by positivity)
        zero_le_one).trans_eq (one_mul 1)
    have : ‖gaussRegularLocalFactor g h p α β γ k1 a‖ ≤
        ‖gaussRegularLocalFactor g h p α β γ k1 a - 1‖ + 1 := by
      simpa using norm_add_le (gaussRegularLocalFactor g h p α β γ k1 a - 1) 1
    nlinarith

end Bounds

/-! ### The majorant -/

section Majorant

/-- The good-prime majorant `10¹¹ (ρ_p³ + ρ_p² q_p²) = 10¹¹ (p^{-3/2+3η/2} + p^{-1-η})`. -/
noncomputable def goodMajorant (η : ℝ) (p : {p : ℕ // p.Prime}) : ℝ :=
  100000000000 * (alphaRadius η p.1 ^ 3 + alphaRadius η p.1 ^ 2 * gammaRadius η p.1 ^ 2)

private lemma goodMajorant_nonneg (η : ℝ) (p : {p : ℕ // p.Prime}) : 0 ≤ goodMajorant η p := by
  unfold goodMajorant
  have := alphaRadius_nonneg (η := η) p.2
  have := gammaRadius_nonneg (η := η) p.2
  positivity

lemma summable_goodMajorant {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    Summable (goodMajorant η) := by
  have e : goodMajorant η = fun p : {p : ℕ // p.Prime} =>
      100000000000 * (((p : ℕ) : ℝ) ^ (-(3 / 2 - 3 * η / 2)) + ((p : ℕ) : ℝ) ^ (-(1 + η))) := by
    funext p
    unfold goodMajorant
    rw [alphaRadius_cube p.2, alphaRadius_sq_gammaRadius_sq p.2]
  rw [e]
  refine Summable.mul_left _ (Summable.add ?_ ?_)
  · exact Nat.Primes.summable_rpow.2 (by linarith)
  · exact Nat.Primes.summable_rpow.2 (by linarith)

/-- The full majorant: `goodMajorant` plus `3·10¹¹ + 1` at the primes of `S_g` and of `a`. -/
noncomputable def fullMajorant (g : HolomorphicNewform) (η : ℝ) (a : ℕ)
    (p : {p : ℕ // p.Prime}) : ℝ :=
  goodMajorant η p + if p.1 ∈ badPrimes g ∪ a.primeFactors then 300000000001 else 0

lemma summable_fullMajorant (g : HolomorphicNewform) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3)
    (a : ℕ) : Summable (fullMajorant g η a) := by
  classical
  refine (summable_goodMajorant hη0 hη1).add ?_
  refine summable_of_ne_finset_zero (s := (badPrimes g ∪ a.primeFactors).subtype Nat.Prime) ?_
  intro p hp
  rw [Finset.mem_subtype] at hp
  rw [ite_eq_right hp]

/-- The local factors are dominated by `fullMajorant`. -/
theorem norm_sub_one_le_fullMajorant (hRP : RamanujanPetersson) {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3) {k1 : ℤ}
    (hk1sq : Squarefree k1) (hk1 : k1 ≠ 0) {a : ℕ} (ha : 1 ≤ a) (p : {p : ℕ // p.Prime})
    {x : ℂ × ℂ × ℂ} (hx : x ∈ liNumeratorRegion η) :
    ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ ≤ fullMajorant g η a p := by
  obtain ⟨hα, hβ, hγ⟩ := hx
  unfold fullMajorant
  have hG := goodMajorant_nonneg η p
  by_cases hS : p.1 ∈ badPrimes g ∪ a.primeFactors
  · rw [ite_eq_left hS]
    have h1 := norm_localFactor_le hRP hh hη0 hη1 p.2 hα hβ hγ hk1sq hk1 a
    have : ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a - 1‖ ≤
        ‖gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a‖ + 1 := by
      simpa using norm_sub_le (gaussRegularLocalFactor g h p.1 x.1 x.2.1 x.2.2 k1 a) 1
    linarith
  · rw [ite_eq_right hS, add_zero]
    have hpg : p.1 ∉ badPrimes g := fun h' => hS (Finset.mem_union_left _ h')
    have hpa : ¬ p.1 ∣ a := fun h' => hS (Finset.mem_union_right _
      (Nat.mem_primeFactors.2 ⟨p.2, h', by omega⟩))
    exact norm_localFactor_sub_one_le hRP hh hη0 hη1 p.2 hα hβ hγ hk1sq hk1 hpg hpa

end Majorant

end LiNumerator


end AnalyticRankExpDecay
