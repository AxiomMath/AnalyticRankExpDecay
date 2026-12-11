module

public import AnalyticRankExpDecay.LocalParameters.Defs

import AnalyticRankExpDecay.LocalParameters.GeometricFrobenius
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.GoodPrimeParameter
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The symmetric-square local polynomial at good primes, for every parameter system

For every system `Φ` with `IsFormParameterSystem Φ`, every primitive form `g` and every prime
`p ∤ q_g`, the local polynomial of `Φ g p` at the geometric Frobenius is `1 - λ_g(p) X + X²`, so
`PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial` gives the
symmetric-square local polynomial `(1 - α² X)(1 - X)(1 - β² X)` with `α + β = λ_g(p)`,
`α β = 1`. Hence its coefficients are real (it is `1 - (λ² - 1) X + (λ² - 1) X² - X³`), and,
since `|α|, |β| ≤ 1` (`RamanujanPetersson.norm_satake_le_one`), it has no zero in the open unit
disc.

## Main results

- `symSquareLocalPolynomial_good`: the symmetric-square local polynomial of `Φ g p` at `p ∤ q_g`.
- `symSquareLocalPolynomial_good_eq_map`: it is the image of a real polynomial.
- `symSquareLocalReal_good`: its coefficients are real.
- `symSquareLocalRoots_good`: it has no zero in the open unit disc.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Polynomial

/-- The symmetric-square local polynomial of any parameter system at a good prime. -/
theorem symSquareLocalPolynomial_good {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) =
      (1 - C (satakeAlpha g p ^ 2) * X) * (1 - C (satakeAlpha g p * satakeBeta g p) * X) *
        (1 - C (satakeBeta g p ^ 2) * X) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsys := hΦ g (.prime p hp)
  rcases hsys with ⟨hdet, hloc⟩
  have hloc' := hloc _ geometricFrobeniusLift_hasFrobeniusDegree
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  refine PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial _ _
    ((normalizedHeckeCoeff g p : ℝ) : ℂ) _ _ ?_ (hdet _) (satakeAlpha_add_satakeBeta_eq g p) hprod
  rw [hloc', reciprocalLocalPolynomial, ite_eq_right hpq, one_mul]

/-- The good-prime symmetric-square polynomial is the image of a real polynomial. -/
theorem symSquareLocalPolynomial_good_eq_map {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) =
      (1 - C ((normalizedHeckeCoeff g p) ^ 2 - 1) * X +
        C ((normalizedHeckeCoeff g p) ^ 2 - 1) * X ^ 2 - X ^ 3 : ℝ[X]).map Complex.ofRealHom := by
  rw [symSquareLocalPolynomial_good hΦ g hp hpq]
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  have hsum := satakeAlpha_add_satakeBeta_eq g p
  set a := satakeAlpha g p
  set b := satakeBeta g p
  have e1 : C a * C b = (1 : ℂ[X]) := by rw [← map_mul, hprod, map_one]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  rw [← hsum]
  simp only [map_mul, map_pow, map_sub, map_add, map_one]
  linear_combination (X + (C a ^ 2 + C a * C b + C b ^ 2 - 1) * X ^ 2 -
    ((C a * C b) ^ 2 + C a * C b + 1) * X ^ 3) * e1

/-- At a good prime, the symmetric-square local polynomial of every parameter system has real
coefficients. -/
theorem symSquareLocalReal_good {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) (i : ℕ) :
    haveI : Fact p.Prime := ⟨hp⟩
    (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).coeff i).im = 0 := by
  rw [symSquareLocalPolynomial_good_eq_map hΦ g hp hpq, Polynomial.coeff_map]
  simp

/-- At a good prime, the symmetric-square local polynomial of every parameter system has no zero
in the open unit disc, by Deligne's bound `RamanujanPetersson.norm_satake_le_one`. -/
theorem symSquareLocalRoots_good (hRP : RamanujanPetersson) {Φ : HolomorphicNewform →
    (v : RationalPlace) → LocalParameter v 2} (hΦ : IsFormParameterSystem Φ)
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) (z : ℂ) (hz : ‖z‖ < 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0 := by
  rw [symSquareLocalPolynomial_good hΦ g hp hpq]
  obtain ⟨ha, hb⟩ := hRP.norm_satake_le_one g p hp
  have hfac : ∀ c : ℂ, ‖c‖ ≤ 1 → 1 - c * z ≠ 0 := by
    intro c hc h
    have h1 : c * z = 1 := by linear_combination -h
    have : ‖c * z‖ < 1 := by
      rw [norm_mul]
      calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hz
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X]
  refine mul_ne_zero (mul_ne_zero (hfac _ ?_) (hfac _ ?_)) (hfac _ ?_)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  · rw [norm_mul]; nlinarith [norm_nonneg (satakeAlpha g p), norm_nonneg (satakeBeta g p)]
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb

end AnalyticRankExpDecay

end
