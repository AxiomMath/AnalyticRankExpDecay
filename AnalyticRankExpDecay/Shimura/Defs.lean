module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

public import AnalyticRankExpDecay.Basic

/-!
# Shimura's integral: definitions

The objects of Shimura's proof that the imprimitive symmetric square
`F_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}` of a newform `g` is entire and satisfies
the convexity bound.

Conventions: `g` is a `HolomorphicNewform` of level `q = level g` and weight `k = weight g`,
`λ = normalizedHeckeCoeff g`; `N` is a level divisible by `4` (in the application `N = 4q`) and
`n = 2k - 1` is odd, so the half-integral weight is `n/2`. The symmetric-square variable `w` and
the Eisenstein variable `s` are related by `w = 2s + k - 1` (`weightShift`).

## Main definitions

* `symSqImp g w`: the imprimitive symmetric square `F_g(w)`.
* `symSqImp2 g w`: `G_g(w) = ζ(2w) ∏_{p ∣ 2q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}`, what Shimura's
  integral at level `4q` produces (`G_g = (1 - 4^{-w}) F_g` when `q` is odd, `twoFactor`).
* `rankinSelf g w`: the Rankin–Selberg function `ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n)² n^{-w}`.
* `zetaDel m w = ζ(w) ∏_{p ∣ m} (1 - p^{-w})` and `zetaReg w = (w - 1) ζ(w)`.
* `thetaS z = θ(z) = ∑_{n ∈ ℤ} e(n² z)`, and Shimura's theta multiplier `shimuraJ`,
  `j(γ, z) = (c/d) ε_d⁻¹ (cz + d)^{1/2}` (`shimuraEps`, `pairJ`), with `(c/d)` TauCeti's
  Kronecker symbol; these agree with the definitions of `AnalyticRankExpDecay.ModularForms.HalfIntegral`.
* `shimuraEis N n s z`: the Eisenstein series
  `E(z, s) = ∑_{γ ∈ Γ_∞ \ Γ₀(N)} conj(j(γ, z))^{-n} Im(γz)^s`, summed over the bottom rows
  `eisPairs N`, and its normalizer `eisNorm N k s = (w - 1)(w - 1/2) ζ(2w) ∏_{p ∣ N} (1 - p^{-2w})`.
* `gamma0Integral N Φ`: the integral over `Γ₀(N) \ ℍ` against `dx dy / y²`, as a sum over the
  cosets `SL₂(ℤ)/Γ₀(N)` of integrals over the standard fundamental domain.
* `shimuraIntegrand g E z = g(z) conj(θ(z)) E(z) (Im z)^k`, the integrand of Shimura's integral.
* `confl n ξ y s = ∫_ℝ (x + iy)^{-s} (x - iy)^{-(s + n/2)} e(-ξx) dx`, the confluent
  (Whittaker) integral giving the Fourier coefficients of `E`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. (2) 97 (1973), 440–481.
* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
-/

@[expose] public section

open Complex UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### The Dirichlet series -/

/-- `λ(n)` as a complex number. -/
def heckeEigenC (g : HolomorphicNewform) (n : ℕ) : ℂ := ((normalizedHeckeCoeff g n : ℝ) : ℂ)

/-- `ζ^{(m)}(w) = ζ(w) ∏_{p ∣ m} (1 - p^{-w})`. -/
def zetaDel (m : ℕ) (w : ℂ) : ℂ :=
  riemannZeta w * ∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-w))

/-- **The imprimitive symmetric square** `F_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}`. -/
def symSqImp (g : HolomorphicNewform) (w : ℂ) : ℂ :=
  riemannZeta (2 * w) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))) *
    LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) w

/-- Shimura's function at level `4q`: `G_g(w) = ζ(2w) ∏_{p ∣ 2q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}`. -/
def symSqImp2 (g : HolomorphicNewform) (w : ℂ) : ℂ :=
  riemannZeta (2 * w) * (∏ p ∈ (2 * level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))) *
    LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) w

/-- The Rankin–Selberg function `R_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n)² n^{-w}`. -/
def rankinSelf (g : HolomorphicNewform) (w : ℂ) : ℂ :=
  riemannZeta (2 * w) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))) *
    LSeries (fun n => heckeEigenC g n ^ 2) w

/-- The factor `G_g / F_g`: `1 - 4^{-w}` for odd `q`, `1` for even `q`. -/
def twoFactor (q : ℕ) (w : ℂ) : ℂ := if 2 ∣ q then 1 else 1 - (4 : ℂ) ^ (-w)

/-- The entire function `(w - 1) ζ(w)` (value `1` at `w = 1`). -/
def zetaReg (w : ℂ) : ℂ := if w = 1 then 1 else (w - 1) * riemannZeta w

/-! ### The theta multiplier -/

/-- Shimura's `ε_d`: `1` if `d ≡ 1 (mod 4)`, `i` if `d ≡ 3 (mod 4)`, `0` if `d` is even. -/
def shimuraEps (d : ℤ) : ℂ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then Complex.I else 0

/-- The multiplier part `(c/d) ε_d⁻¹` of Shimura's automorphy factor. -/
def multJ (c d : ℤ) : ℂ := (TauCeti.kroneckerSym c d : ℂ) * (shimuraEps d)⁻¹

/-- `j(c, d; z) = (c/d) ε_d⁻¹ (cz + d)^{1/2}` (principal branch). -/
def pairJ (c d : ℤ) (z : ℍ) : ℂ := multJ c d * ((c : ℂ) * (z : ℂ) + d) ^ (1 / 2 : ℂ)

/-- Shimura's automorphy factor `j(γ, z)` of `θ` (meaningful for `γ ∈ Γ₀(4)`). -/
def shimuraJ (γ : SL(2, ℤ)) (z : ℍ) : ℂ := pairJ (γ 1 0) (γ 1 1) z

/-- `θ(z) = ∑_{n ∈ ℤ} e(n² z)`. -/
def thetaS (z : ℍ) : ℂ := jacobiTheta (2 * (z : ℂ))

/-! ### The half-integral weight Eisenstein series -/

/-- The bottom rows `(c, d)` of `Γ_∞ \ Γ₀(N)`: `N ∣ c`, `d > 0`, `gcd(c, d) = 1`. -/
def eisPairs (N : ℕ) : Set (ℤ × ℤ) :=
  {p | (N : ℤ) ∣ p.1 ∧ 0 < p.2 ∧ IsCoprime p.1 p.2}

/-- `Im(γz) = Im z / |cz + d|²` for the bottom row `(c, d)`. -/
def imRow (p : ℤ × ℤ) (z : ℍ) : ℝ := z.im / Complex.normSq ((p.1 : ℂ) * (z : ℂ) + p.2)

/-- The term `conj(j(γ, z))^{-n} Im(γz)^s`. -/
def eisTerm (n : ℤ) (s : ℂ) (z : ℍ) (p : ℤ × ℤ) : ℂ :=
  (starRingEnd ℂ (pairJ p.1 p.2 z)) ^ (-n) * ((imRow p z : ℝ) : ℂ) ^ s

/-- **Shimura's Eisenstein series** of half-integral weight `n/2` (`n` odd) and level `N`
(`4 ∣ N`): `E(z, s) = ∑_{γ ∈ Γ_∞ \ Γ₀(N)} conj(j(γ, z))^{-n} Im(γz)^s`, absolutely convergent for
`2 Re s + n/2 > 2`. -/
def shimuraEis (N : ℕ) (n : ℤ) (s : ℂ) (z : ℍ) : ℂ :=
  ∑' p : eisPairs N, eisTerm n s z p

/-- `w = 2s + k - 1`. -/
def weightShift (k : ℕ) (s : ℂ) : ℂ := 2 * s + k - 1

/-- `s = (w - k + 1)/2`. -/
def weightUnshift (k : ℕ) (w : ℂ) : ℂ := (w - k + 1) / 2

/-- `ζ(2w) ∏_{p ∣ N} (1 - p^{-2w})`. -/
def zetaDelSq (N : ℕ) (w : ℂ) : ℂ :=
  riemannZeta (2 * w) * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))

/-- The normalizer `(w - 1)(w - 1/2) ζ(2w) ∏_{p ∣ N} (1 - p^{-2w})`, `w = 2s + k - 1`. -/
def eisNorm (N k : ℕ) (s : ℂ) : ℂ :=
  (weightShift k s - 1) * (weightShift k s - 1 / 2) * zetaDelSq N (weightShift k s)

/-! ### Integration over `Γ₀(N) \ ℍ` -/

/-- `∫_{Γ₀(N) \ ℍ} Φ dμ`, computed as `∑_{r ∈ SL₂(ℤ)/Γ₀(N)} ∫_𝒟 Φ(r.out⁻¹ • τ) dμ(τ)` with `𝒟`
the standard fundamental domain of `SL₂(ℤ)` and `μ` the invariant measure `dx dy / y²`. -/
def gamma0Integral (N : ℕ) (Φ : ℍ → ℂ) : ℂ :=
  ∑ᶠ r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
    ∫ τ in ModularGroup.fd, Φ ((Quotient.out r)⁻¹ • τ)

/-- The integrand `g(z) conj(θ(z)) E(z) (Im z)^k` of Shimura's integral. -/
def shimuraIntegrand (g : HolomorphicNewform) (E : ℍ → ℂ) (z : ℍ) : ℂ :=
  g.f z * starRingEnd ℂ (thetaS z) * E z * ((z.im ^ g.k : ℝ) : ℂ)

/-! ### The confluent integral -/

/-- `confl n ξ y s = ∫_ℝ (x + iy)^{-s} (x - iy)^{-(s + n/2)} e(-ξx) dx` (principal branches; the
integral converges absolutely for `2 Re s + n/2 > 1`). -/
def confl (n : ℤ) (ξ y : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) + y * Complex.I) ^ (-s) * ((x : ℂ) - y * Complex.I) ^ (-(s + n / 2)) *
    Complex.exp (-(2 * Real.pi * Complex.I * ξ * x))

end AnalyticRankExpDecay.Shimura

end

end
