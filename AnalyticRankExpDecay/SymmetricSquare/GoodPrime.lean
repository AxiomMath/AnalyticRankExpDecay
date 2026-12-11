module

public import AnalyticRankExpDecay.SymmetricSquare.Defs

import AnalyticRankExpDecay.LocalParameters.Explicit
import AnalyticRankExpDecay.LocalParameters.LocalFactorPolynomial
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.GoodPrimeParameter

/-!
# The symmetric-square local factor at a good prime

At a prime `p ∤ q_g` the chosen local parameter `ρ = formParameter g p` has local polynomial
`1 - λ_g(p) X + X²` at the geometric Frobenius and determinant one, so
`PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial` applies with the
Satake parameters `α = satakeAlpha g p`, `β = satakeBeta g p` (`α + β = λ_g(p)`, `α β = 1`).

## Main results

- `symSquareLocalPolynomial_formParameter_of_not_dvd`: the symmetric-square local polynomial of
  `formParameter g p` at the Frobenius is `(1 - α² X)(1 - α β X)(1 - β² X)`.
- `symSquareLocalPolynomial_formParameter_of_not_dvd_of_mul_eq_one`: the same with `α β = 1`.
- `symmetricSquareLocalFactor_of_not_dvd`:
  `L_p(s, sym² g) = ((1 - α² p^{-s})(1 - p^{-s})(1 - β² p^{-s}))⁻¹`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Polynomial

/-- **The symmetric-square local polynomial at a good prime.** For `p ∤ q_g`, with
`α = α_g(p)`, `β = β_g(p)`:
`det(1 - X Sym²ρ_{g,p}(Frob) | (Sym² V)^{I} ∩ ker N) = (1 - α² X)(1 - α β X)(1 - β² X)`. -/
theorem symSquareLocalPolynomial_formParameter_of_not_dvd
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    haveI : Fact p.Prime := ⟨hp⟩
    (formParameter g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) =
      (1 - C (satakeAlpha g p ^ 2) * X) * (1 - C (satakeAlpha g p * satakeBeta g p) * X) *
        (1 - C (satakeBeta g p ^ 2) * X) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsys := LocalParameters.isFormParameterSystem_formParameterSystem g (.prime p hp)
  rcases hsys with ⟨hdet, -⟩
  have hloc := localFactorPolynomial_formParameter g p hp
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  refine PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial _ _
    ((normalizedHeckeCoeff g p : ℝ) : ℂ) _ _ ?_ (hdet _) (satakeAlpha_add_satakeBeta_eq g p) hprod
  rw [hloc, reciprocalLocalPolynomial, ite_eq_right hpq, one_mul]

/-- The symmetric-square local polynomial at a good prime, with `α β = 1`:
`(1 - α² X)(1 - X)(1 - β² X)`. -/
theorem symSquareLocalPolynomial_formParameter_of_not_dvd_of_mul_eq_one
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    haveI : Fact p.Prime := ⟨hp⟩
    (formParameter g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) =
      (1 - C (satakeAlpha g p ^ 2) * X) * (1 - X) * (1 - C (satakeBeta g p ^ 2) * X) := by
  rw [symSquareLocalPolynomial_formParameter_of_not_dvd g hp hpq, satakeAlpha_mul_satakeBeta_eq,
    ite_eq_right hpq, map_one, one_mul]

/-- The symmetric-square local factor at a good prime:
`L_p(s, sym² g) = ((1 - α² p^{-s})(1 - p^{-s})(1 - β² p^{-s}))⁻¹`. -/
theorem symmetricSquareLocalFactor_of_not_dvd (g : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g) (s : ℂ) :
    symmetricSquareLocalFactor g p s =
      ((1 - satakeAlpha g p ^ 2 * (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s)) *
        (1 - satakeBeta g p ^ 2 * (p : ℂ) ^ (-s)))⁻¹ := by
  have key := symSquareLocalPolynomial_formParameter_of_not_dvd_of_mul_eq_one g hp hpq
  unfold formParameter at key
  unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
  rw [dite_eq_left hp, key]
  simp

end AnalyticRankExpDecay

end
