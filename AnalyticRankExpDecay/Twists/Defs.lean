module

public import AnalyticRankExpDecay.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Definitions for quadratic twists

The local data of a newform `g` and of its quadratic twists `g ⊗ χ_Δ` used throughout
*Exponential tails for analytic ranks of quadratic twists* (§4):
bad primes and the class modulus, Satake parameters and reciprocal local polynomials, the local
classes `𝒞_{g,s,a}` of discriminants, the fixed discriminants `𝒜_g` and the primitive seeds
`(g ⊗ χ_δ)^new`, the completed central value and the root number of a primitive twist, and the
twisted `L`-function with finitely many local factors deleted.

## Main definitions

* `primeDiscriminant`, `badPrimes`, `badProduct`, `classModulus`: `p^*`, `S_g`, `P_g`, `Q_g`.
* `reciprocalLocalPolynomial`, `satakeAlpha`, `satakeBeta`: `Q_{g,p}(X)` and its inverse roots.
* `reciprocalHeckeCoeff`: the coefficients `μ_h(n)` of `L(s, h)⁻¹`.
* `localClass`, `fixedWeightedClass`: the classes `𝒞_{g,s,a}` and `ℐ_{f,s₀,a}(D, c)`.
* `fixedDiscriminants`, `primitiveSeed`, `fixedTwistOrbit`: `𝒜_g`, `g_δ` and `ℋ_g`.
* `primitiveCentralCompletion`, `primitiveRootNumber`: `Λ*_{g,Δ}` and `ε_{g,Δ}`.
* `deletedTwistL`: `L^{(S)}(s, g ⊗ χ_Δ)`.
* `arithmeticFourier`: `ℱ₂(F)(y) = ∫ F(t) e^{-2πity} dt`.
-/

@[expose] public section

open MeasureTheory

namespace AnalyticRankExpDecay

/-- For an odd prime `p`, the prime discriminant `p^* = (-1)^((p-1)/2) p`. -/
def primeDiscriminant (p : ℕ) : ℤ := (-1) ^ ((p - 1) / 2) * (p : ℤ)

/-- The set of bad primes `S_g = {p prime : p ∣ 2 q_g}`. -/
def badPrimes (g : HolomorphicNewform) : Finset ℕ := (2 * level g).primeFactors

/-- The modulus `Q_g = 8 ∏_{p ∣ q_g, p > 2} p`. -/
def classModulus (g : HolomorphicNewform) : ℕ :=
  8 * ∏ p ∈ (level g).primeFactors.filter (2 < ·), p

/-- The native scale `X_δ(D) = D / |δ|`. -/
noncomputable def nativeScale (D : ℝ) (d : ℤ) : ℝ := D / |(d : ℝ)|

/-- The reciprocal local polynomial `Q_{g,p}(X) = 1 - λ_g(p) X + 1_{p ∤ q_g} X²`. -/
noncomputable def reciprocalLocalPolynomial (g : HolomorphicNewform) (p : ℕ) :
    Polynomial ℂ :=
  1 - Polynomial.C ((normalizedHeckeCoeff g p : ℝ) : ℂ) * Polynomial.X +
    (if p ∣ level g then 0 else 1) * Polynomial.X ^ 2

/-- The Satake parameter
`α_g(p) = (λ_g(p) + √(λ_g(p)² - 4·1_{p ∤ q_g})) / 2`, with the principal complex square root. -/
noncomputable def satakeAlpha (g : HolomorphicNewform) (p : Nat) : Complex :=
  (((normalizedHeckeCoeff g p : ℝ) : ℂ) +
    (((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 - 4 * (if p ∣ level g then 0 else 1)) ^
      (1 / 2 : ℂ)) / 2

/-- `P_g = ∏_{p ∈ S_g} p`, the product of the bad primes of `g`. -/
def badProduct (g : HolomorphicNewform) : ℕ := ∏ p ∈ badPrimes g, p

/-- `𝒜_g = {δ₂ ∏_{p ∈ J} p^* : δ₂ ∈ {1,-4,8,-8}, J ⊆ S_g \ {2}}`. -/
def fixedDiscriminants (g : HolomorphicNewform) : Finset ℤ :=
  (({1, -4, 8, -8} : Finset ℤ) ×ˢ ((badPrimes g).erase 2).powerset).image
    (fun x => x.1 * ∏ p ∈ x.2, primeDiscriminant p)

/-- `𝒞_{g,s,a} = {s r : r ∈ ℕ, r > 0, r squarefree, r ≡ a (mod Q_g)}`.
The conditions `s ∈ {±1}`, `(a,Q_g)=1`, `s a ≡ 1 (mod 4)` are the parameter range in which the
class is used; the set is defined for all integers `s`, `a`. -/
def localClass (g : HolomorphicNewform) (s a : ℤ) : Set ℤ :=
  {m | ∃ r : ℕ, 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus g : ℤ)] ∧ m = s * r}

/-- `β_g(p) = (λ_g(p) - √(λ_g(p)² - 4·1_{p ∤ q_g})) / 2`, with the principal complex
square root (the same as in `satakeAlpha`). -/
noncomputable def satakeBeta (g : HolomorphicNewform) (p : Nat) : Complex :=
  (((normalizedHeckeCoeff g p : ℝ) : ℂ) -
    (((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 - 4 * (if p ∣ level g then 0 else 1)) ^
      (1 / 2 : ℂ)) / 2

/-- For `g_Δ = (g ⊗ χ_Δ)^new`,
`Λ*_{g,Δ}(z) = (2π)^(k_g/2) / Γ(k_g/2) · q_{g_Δ}^(z/2) · ∫_ℝ g_Δ(i e^t) e^((k_g/2 + z) t) dt`. -/
noncomputable def primitiveCentralCompletion (g : HolomorphicNewform) (d : Int) (z : Complex) :
    Complex :=
  let h := primitiveTwist g d
  (((2 * Real.pi : ℂ) ^ ((weight g : ℂ) / 2)) / Complex.Gamma ((weight g : ℂ) / 2)) *
    (((level h : ℕ) : ℂ) ^ (z / 2)) *
    ∫ t : ℝ, (h.f : UpperHalfPlane → ℂ) (impExp t) *
      Complex.exp (((weight g : ℂ) / 2 + z) * (t : ℂ))

/-- `L^{(S)}(s, g ⊗ χ_Δ) = L(s, g ⊗ χ_Δ) ∏_{p ∈ S} L_p(s, (g ⊗ χ_Δ)^new)⁻¹`, where `S` is a finite
set of primes (non-primes in `S` are ignored) and
`L_p(s,h)⁻¹ = Q_{h,p}(p^{-s}) = 1 - λ_h(p) p^{-s} + 1_{p ∤ q_h} p^{-2s}`. -/
noncomputable def deletedTwistL (g : HolomorphicNewform) (d : ℤ) (S : Finset ℕ) (s : ℂ) : ℂ :=
  twistL g d s *
    ∏ p ∈ S.filter Nat.Prime,
      (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-s))

/-- `g_δ = (g ⊗ χ_δ)^new`, the primitive seed attached to `g` and `δ` (intended for
`δ ∈ 𝒜_g`, defined for all integers `δ`). -/
noncomputable def primitiveSeed (g : HolomorphicNewform) (d : ℤ) : HolomorphicNewform :=
  primitiveTwist g d

/-- `ε_{g,Δ} = Λ*_{g,Δ}(1) / Λ*_{g,Δ}(-1)`, using complex division. -/
noncomputable def primitiveRootNumber (g : HolomorphicNewform) (d : Int) : Complex :=
  primitiveCentralCompletion g d 1 / primitiveCentralCompletion g d (-1)

/-- `ℱ₂(F)(y) = ∫_ℝ F(t) e^{-2π i t y} dt`. -/
noncomputable def arithmeticFourier (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, F t * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))

open scoped Classical in
/-- `ℋ_g = {(g ⊗ χ_δ)^new : δ ∈ 𝒜_g}`, as a finite set with repetitions removed. -/
noncomputable def fixedTwistOrbit (g : HolomorphicNewform) : Finset HolomorphicNewform :=
  (fixedDiscriminants g).image (primitiveSeed g)

/-! ### Reciprocal Hecke coefficients and weighted classes -/

open scoped Classical in
/-- `μ_h(n) = ∏_{p ∣ n} c_p` for `n ≥ 1`, where `c_p = -λ_h(p)` if `v_p(n) = 1`,
`c_p = 1_{p ∤ q_h}` if `v_p(n) = 2` and `c_p = 0` if `v_p(n) ≥ 3`; and `μ_h(0) = 0`. -/
noncomputable def reciprocalHeckeCoeff (h : HolomorphicNewform) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    ∏ p ∈ n.primeFactors,
      (if n.factorization p = 1 then -normalizedHeckeCoeff h p
        else if n.factorization p = 2 then (if p ∣ level h then (0 : ℝ) else 1)
        else 0)

open scoped Classical in
/-- `ℐ_{f,s₀,a}(D, c) = {Δ ∈ [-⌊cD⌋, ⌊cD⌋] : Δ ∈ 𝒞_{f,s₀,a}}`. -/
noncomputable def fixedWeightedClass (f : HolomorphicNewform) (sgn a : ℤ) (D c : ℝ) : Finset ℤ :=
  (Finset.Icc (-Int.floor (c * D)) (Int.floor (c * D))).filter
    (fun Delta => Delta ∈ localClass f sgn a)

end AnalyticRankExpDecay
