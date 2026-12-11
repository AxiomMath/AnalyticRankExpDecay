module

public import AnalyticRankExpDecay.LocalParameters.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Definitions for the symmetric square and the square-pair series

The symmetric-square `L`-function `L(s, sym² g)`, built from the symmetric squares of the local
Weil–Deligne parameters of `g` (monodromy retained at ramified primes) and continued to an entire
function, the Rankin–Selberg function `L(s, g × g) = ζ(s) L(s, sym² g)`, their versions with the
local factors at a finite set of primes deleted, and the square-pair Dirichlet series
`𝒟_h(u, v) = ∑_{n₁n₂ = □} λ_h(n₁) λ_h(n₂) n₁^{-1/2-u} n₂^{-1/2-v} ∏_{p ∣ n₁n₂} (1 - p⁻¹)` with its
Euler product and meromorphic continuation.

## Main definitions

* `symmetricSquareLocalFactor`, `symmetricSquareEulerProduct`: `L_p(s, sym² g)` and `∏_p L_p`.
* `IsSymmetricSquareContinuation`, `symmetricSquareL`: the entire continuation `L(s, sym² g)`.
* `rankinL`, `deletedSymmetricSquareL`: `L(s, g × g)` and `L^{(S)}(s, sym² g)`.
* `deletedZeta`, `analyticZetaInverse`: `ζ^{(S)}(z)` and `ζ(s)⁻¹` (with value `0` at `s = 1`).
* `squarePairSeries`: the series `𝒟_h(u, v)`.
* `squarePairLocalSeries`, `squarePairLocalFactor`, `squarePairResidual`: the local factors of
  `𝒟_h` and the residual Euler product `𝒥_h(u, v)`.
* `squarePairContinuation`: `𝒟_h^{mer}(u, v) = ζ^{(S)}(1+u+v) L^{(S)}(1+2u, sym² h) ⋯ 𝒥_h(u, v)`.
-/

@[expose] public section

open scoped Quaternion

namespace AnalyticRankExpDecay

/-! ### The square-pair series and the deleted zeta function -/

open scoped Classical in
/-- `𝒟_h(u,v) = ∑_{n₁ n₂ = □, (n₁n₂, P_g) = 1} λ_h(n₁) λ_h(n₂) n₁^(-1/2-u) n₂^(-1/2-v)
∏_{p ∣ n₁n₂} (1 - p⁻¹)` for `Re u, Re v > 0`, and `0` elsewhere. -/
noncomputable def squarePairSeries (g h : HolomorphicNewform) (u v : ℂ) : ℂ :=
  if 0 < u.re ∧ 0 < v.re then
    ∑' n : ℕ × ℕ,
      if 0 < n.1 ∧ 0 < n.2 ∧ IsSquare (n.1 * n.2) ∧ Nat.Coprime (n.1 * n.2) (badProduct g) then
        (normalizedHeckeCoeff h n.1 : ℂ) * (normalizedHeckeCoeff h n.2 : ℂ) *
          (n.1 : ℂ) ^ (-(1 / 2 : ℂ) - u) * (n.2 : ℂ) ^ (-(1 / 2 : ℂ) - v) *
          ∏ p ∈ (n.1 * n.2).primeFactors, (1 - 1 / (p : ℂ))
      else 0
  else 0

/-- `ζ^{(S_g)}(z) = ζ(z) ∏_{p ∈ S_g} (1 - p^(-z))`, with the total value of `ζ` at `z = 1`. -/
noncomputable def deletedZeta (g : HolomorphicNewform) (z : ℂ) : ℂ :=
  riemannZeta z * ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-z))

/-- `ζ(s)⁻¹`: `0` at `s = 1`, and `1 / ζ(s)` for `s ≠ 1`. -/
noncomputable def analyticZetaInverse (s : ℂ) : ℂ :=
  if s = 1 then 0 else 1 / riemannZeta s

/-! ### The symmetric-square `L`-function -/

section SymmetricSquare

/-- The local factor `L_p(s, sym² ρ_{g,p})` of the symmetric square of the local parameter of
`g` at the prime `p`, with monodromy retained: the inverse of the evaluation at `p^{-s}` of the
local polynomial `det(1 - X Sym²ρ(Frob) | (Sym² V)^{I} ∩ ker N)`. It is `1` if `p` is not
prime. (The local factor of the chosen parameter system `formParameterSystem`, whose value at
`(g, p)` is `formParameter g p`.) -/
noncomputable def symmetricSquareLocalFactor (g : HolomorphicNewform) (p : ℕ) (s : ℂ) : ℂ :=
  symmetricSquareLocalFactorOf formParameterSystem g p s

/-- The Euler product `∏_p L_p(s, sym² g)` over all primes (the unconditional infinite product;
it is the `L`-function for `Re s > 1`). -/
noncomputable def symmetricSquareEulerProduct (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  symmetricSquareEulerProductOf formParameterSystem g s

/-- `f` is the continuation of the symmetric-square Euler product of `g`: an entire function
agreeing with the Euler product for `Re s > 1`. -/
def IsSymmetricSquareContinuation (g : HolomorphicNewform) (f : ℂ → ℂ) : Prop :=
  IsSymmetricSquareContinuationOf formParameterSystem g f

/-- `L(s, sym² g)`: the symmetric-square `L`-function, formed from the symmetric squares of the
local Weil–Deligne parameters `ρ_{g,p}` (monodromy retained at ramified primes) and continued
from its Euler product (a chosen entire continuation if one exists, and the Euler product
itself otherwise); this is `symmetricSquareLOf` at the chosen parameter system
`formParameterSystem`. -/
noncomputable def symmetricSquareL (g : HolomorphicNewform) : ℂ → ℂ :=
  symmetricSquareLOf formParameterSystem g

end SymmetricSquare

/-- `L(s, g × g) = ζ(s) L(s, sym² g)`. -/
noncomputable def rankinL (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  riemannZeta s * symmetricSquareL g s

/-- `L^{(S)}(s, sym² g) = L(s, sym² g) ∏_{p ∈ S} L_p(s, sym² g)⁻¹` (non-primes in `S` have
trivial local factor). -/
noncomputable def deletedSymmetricSquareL (g : HolomorphicNewform) (S : Finset ℕ) : ℂ → ℂ :=
  fun s => symmetricSquareL g s * ∏ p ∈ S, (symmetricSquareLocalFactor g p s)⁻¹

/-! ### Local rational expressions from the Hecke recurrence -/

/-- The coefficient `[X^b]` of the product of two Hecke generating series at a prime `p`:
`∑_{i+j=b} λ_h(p^i) λ_h(p^j) x^i y^j`. -/
noncomputable def localPairCoeff (h : HolomorphicNewform) (p : ℕ) (x y : ℂ) (b : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (b + 1),
    ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ) * ((normalizedHeckeCoeff h (p ^ (b - i)) : ℝ) : ℂ) *
      x ^ i * y ^ (b - i)

/-- The rational expression for `∑_b localPairCoeff h p x y b * t^b`, obtained from the Hecke
recurrence `∑_i λ_h(p^i) X^i = 1 / Q_{h,p}(X)`: `1 / (Q_{h,p}(x t) Q_{h,p}(y t))`. -/
noncomputable def localPairGenerating (h : HolomorphicNewform) (p : ℕ) (x y t : ℂ) : ℂ :=
  (((reciprocalLocalPolynomial h p).eval (x * t)) *
    ((reciprocalLocalPolynomial h p).eval (y * t)))⁻¹

/-- The local square-pair generating series at `p`, as a rational expression:
`1 + (1 - p⁻¹) ∑_{a+b>0, a+b even} λ_h(p^a) λ_h(p^b) p^{-a(1/2+u) - b(1/2+v)}`, where the even part
of the double Hecke series is `(F(x,y) + F(-x,-y))/2` with `F = 1/(Q_{h,p}(x) Q_{h,p}(y))`. -/
noncomputable def squarePairLocalSeries (h : HolomorphicNewform) (p : ℕ) (u v : ℂ) : ℂ :=
  let x : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + u))
  let y : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + v))
  1 + (1 - 1 / (p : ℂ)) *
    ((localPairGenerating h p x y 1 + localPairGenerating h p x y (-1)) / 2 - 1)

/-- The local factor of `𝒥_h(u,v)` at `p`: one at `p ∈ S_g`; otherwise the local square-pair series
times the reciprocal local factors of `ζ(1+u+v)` and of `L(·, sym² h)` at `1+2u`, `1+u+v`,
`1+2v`. -/
noncomputable def squarePairLocalFactor (g h : HolomorphicNewform) (p : ℕ) (u v : ℂ) : ℂ :=
  if p ∈ badPrimes g then 1
  else
    squarePairLocalSeries h p u v * (1 - (p : ℂ) ^ (-(1 + u + v))) *
      (symmetricSquareLocalFactor h p (1 + 2 * u))⁻¹ *
      (symmetricSquareLocalFactor h p (1 + u + v))⁻¹ *
      (symmetricSquareLocalFactor h p (1 + 2 * v))⁻¹

/-- `𝒥_h(u,v)`: the Euler product over all primes of `squarePairLocalFactor` (total product value
outside the domain of convergence). -/
noncomputable def squarePairResidual (g h : HolomorphicNewform) (u v : ℂ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime}, squarePairLocalFactor g h p.1 u v

/-- `𝒟_h^{mer}(u,v) = ζ^{(S_g)}(1+u+v) L^{(S_g)}(1+2u, sym² h) L^{(S_g)}(1+u+v, sym² h)
L^{(S_g)}(1+2v, sym² h) 𝒥_h(u,v)` away from its polar hyperplane `u + v = 0` (the pole of
`ζ(1+u+v)`), and `0` on that hyperplane. -/
noncomputable def squarePairContinuation (g h : HolomorphicNewform) (u v : ℂ) : ℂ :=
  if u + v = 0 then 0
  else
    deletedZeta g (1 + u + v) *
      deletedSymmetricSquareL h (badPrimes g) (1 + 2 * u) *
      deletedSymmetricSquareL h (badPrimes g) (1 + u + v) *
      deletedSymmetricSquareL h (badPrimes g) (1 + 2 * v) *
      squarePairResidual g h u v

end AnalyticRankExpDecay
