module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.SymmetricSquare.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Definitions for the second moment

The notation of the second-moment estimates: the divisor functions `d_h`, the averaging weight
`Φ₀` and the weighted norms `‖A‖_{2,Φ;I,D}`, the quadratic Gauss sums `τ_k(m)` and `G_k(m)`, the
Li cutoff `G`, the Li polynomials `P_h(m; N, t)` and moments `B_h(M, N, t)` with the weak range
conditions, the Li majorant `F_Li` with the smoothed moment and its zero and nonzero terms, the
dual kernel `𝒢_t`, and the Gauss–Euler series `Z_h(α, β, γ; k₁, a)` with its Euler product, residual
and residual smoothing.

## Main definitions

* `divisorFunction`, `finitePolynomialEval`: `d_h(n)` and `𝒫(a, ξ)`.
* `averagingWeight`, `weightedNorm`: `Φ₀` and `‖A‖_{2,Φ;I,D}`.
* `quadraticGaussTau`, `gaussNormalizer`, `quadraticGauss`: `τ_k(m)`, `a_m` and
  `G_k(m) = a_m τ_k(m)`.
* `liCutoff`, `liCompanionCutoff`, `liSeparationCutoff`: the dyadic cutoffs.
* `liPolynomial`, `liPolynomialG`, `liMoment`, `integerLiMoment`: `P_h^W`, `P_h`, `B_h` and
  `B_h^{all}`.
* `WeakLiRange`, `WeakLiLengthRange`: the weak bounds `𝖶_g` and `𝖵_g` for `B_h`.
* `LiMajorant`, `liMajorant`, `smoothedLiMoment`, `liZeroTerm`, `liNonzeroTerm`: the majorant
  `F_Li`, `𝒮_h`, `𝒵_h` and `𝒯_h`.
* `liDualKernel`, `liCosineMellinKernel`: `𝒢_t(x)` and `A_F(s)`.
* `gaussEulerSeries`, `gaussLocalSeries`, `gaussRegularLocalFactor`, `gaussRegularNumerator`,
  `gaussEulerResidual`, `gaussResidualSmoothing`: `Z_h`, its local factors, `Z_{2,h}`, `Y_h` and
  `ℛ_h`.
* `deletedEulerNumerator`: the coefficients of `∏_{p ∈ S_g} Q_{h_δ ⊗ χ_e, p}(p^{-z})`.
-/

@[expose] public section

open scoped Real ModularForm MatrixGroups
open MeasureTheory
open scoped Quaternion
open Filter Topology

namespace AnalyticRankExpDecay

/-! ### Divisor function -/

open scoped Classical in
/-- `d_h(n)`: the number of `h`-tuples in `{1, …, n}^h` with product `n`; `d_h(0) = 0`. -/
noncomputable def divisorFunction (h n : Nat) : Nat :=
  if n = 0 then 0
  else ((Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 n)).filter
    (fun a => ∏ i, a i = n)).card

/-! ### Finite polynomials -/

/-- `𝒫(a, ξ) = ∑_{n ∈ supp a} a(n) ξ(n)`. -/
noncomputable def finitePolynomialEval (a : ℕ →₀ ℂ) (xi : Nat → Complex) : Complex :=
  ∑ n ∈ a.support, a n * xi n

/-! ### Smooth weight and weighted norm -/

/-- `Φ₀(x) = smoothTransition(4x - 2) * smoothTransition(6 - 2x)`. -/
noncomputable def averagingWeight (x : Real) : Real :=
  Real.smoothTransition (4 * x - 2) * Real.smoothTransition (6 - 2 * x)

/-- `‖A‖_{2,Φ;I,D} = (∑_{Δ ∈ I} Φ(|Δ|/D) |A(Δ)|²)^{1/2}`. -/
noncomputable def weightedNorm (I : Finset Int) (Phi : Real → Real) (D : Real)
    (A : Int → Complex) : Real :=
  Real.sqrt (∑ Δ ∈ I, Phi (|(Δ : Real)| / D) * ‖A Δ‖ ^ 2)

/-! ### Gauss sums, the Li cutoffs and the Li moments -/

/-- For odd `m ≥ 1`, `τ_k(m) = ∑_{b=0}^{m-1} (b/m) e^{2π i b k / m}`. -/
noncomputable def quadraticGaussTau (k : ℤ) (m : ℕ) : ℂ :=
  ∑ b ∈ Finset.range m,
    quadraticCharacter (b : ℤ) (m : ℤ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ))

/-- For odd `m ≥ 1`, `a_m = (1 - i)/2 + (-1/m) (1 + i)/2`. -/
noncomputable def gaussNormalizer (m : ℕ) : ℂ :=
  (1 - Complex.I) / 2 + quadraticCharacter (-1) (m : ℤ) * ((1 + Complex.I) / 2)

/-- `G_k(m) = a_m τ_k(m)`, the multiplicative Gauss sum. -/
noncomputable def quadraticGauss (k : ℤ) (m : ℕ) : ℂ :=
  gaussNormalizer m * quadraticGaussTau k m

/-- The fixed dyadic cutoff `G(x) = r(x) (1 - r(x/2))` with `r(x) = smoothTransition(4x - 3)`
(so `r = 0` on `x ≤ 3/4`, `r = 1` on `x ≥ 1`). It is nonnegative and smooth, supported in
`[3/4, 2]`, equals `1` on `[1, 3/2]`, and satisfies `G(x) + G(x/2) = 1` on `[1, 3]`. -/
noncomputable def liCutoff : ℝ → ℝ := fun x =>
  Real.smoothTransition (4 * x - 3) * (1 - Real.smoothTransition (2 * x - 3))

/-- The finitely supported Dirichlet-coefficient function `E_{h,δ,e}` of the finite product
`∏_{p ∈ S_g} Q_{h_δ ⊗ χ_e, p}(p^{-z})`, where `h_δ = primitiveSeed h δ` and
`Q_{k,p}(X) = ∑_j c_j X^j` contributes `c_j` at `p^j`. The product is the Dirichlet convolution
(the multiplication of `MonoidAlgebra ℂ ℕ`); its coefficient at `a` is `E[a]`. -/
noncomputable def deletedEulerNumerator (g h : HolomorphicNewform) (d e : Int) : Nat →₀ Complex :=
  (∏ p ∈ badPrimes g,
      (reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h d) e) p).sum
        (fun j c => MonoidAlgebra.single (p ^ j) c) : MonoidAlgebra ℂ ℕ).coeff

/-- `V(x) = G(2x) + G(x) + G(x/2)`. -/
noncomputable def liCompanionCutoff (x : ℝ) : ℝ :=
  liCutoff (2 * x) + liCutoff x + liCutoff (x / 2)

/-- `𝒢_t(x) = ∫_{(c)} Γ(k/2+z-it)/Γ(k/2-z+it) 𝔐G(-z) x^{-z} dz/(2πi)`, written with the
vertical integral convention `verticalIntegral`. -/
noncomputable def liDualKernel (k : ℕ) (t x c : ℝ) : ℂ :=
  verticalIntegral c fun z =>
    Complex.Gamma ((k : ℂ) / 2 + z - (t : ℂ) * Complex.I) /
        Complex.Gamma ((k : ℂ) / 2 - z + (t : ℂ) * Complex.I) *
      mellinTransform (fun y => (liCutoff y : ℂ)) (-z) * (x : ℂ) ^ (-z)

/-- `w(x) = x^{1/4}` for `0 < x ≤ 1` and `w(x) = x^{-4}` for `x > 1` (taken to be `0` for
`x ≤ 0`, outside the range of the definition). -/
noncomputable def dualLengthEnvelope (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then x ^ ((1 : ℝ) / 4)
  else if 1 < x then x ^ (-(4 : ℝ)) else 0

/-- `Δ(h) = h` if `h ≡ 1 (mod 4)`, and `Δ(h) = 4h` otherwise. -/
def frequencyDiscriminant (h : ℤ) : ℤ :=
  if h % 4 = 1 then h else 4 * h

open Classical in
/-- `Z_h(α,β,γ;k₁,a) = ∑_{k₂ ≥ 1} ∑_{(n₁n₂, aP_g)=1} λ_h(n₁)λ_h(n₂) G_{k₁k₂²}(n₁n₂) /
(n₁^{1+α} n₂^{1+β} k₂^{2γ})` for `Re α, Re β > 1`, `Re γ > 1/2`, and `0` outside this
half-space. The summation runs over `k₂, n₁, n₂ ≥ 1`. -/
noncomputable def gaussEulerSeries (g h : HolomorphicNewform) (alpha beta gamma : ℂ)
    (k1 : ℤ) (a : ℕ) : ℂ :=
  if 1 < alpha.re ∧ 1 < beta.re ∧ 1 / 2 < gamma.re then
    ∑' k2 : ℕ, if 0 < k2 then
      ∑' n : ℕ × ℕ,
        if 0 < n.1 ∧ 0 < n.2 ∧ Nat.Coprime (n.1 * n.2) (a * badProduct g) then
          ((normalizedHeckeCoeff h n.1 : ℝ) : ℂ) * ((normalizedHeckeCoeff h n.2 : ℝ) : ℂ) *
            quadraticGauss (k1 * (k2 : ℤ) ^ 2) (n.1 * n.2) /
            (((n.1 : ℂ) ^ (1 + alpha)) * ((n.2 : ℂ) ^ (1 + beta)) *
              ((k2 : ℂ) ^ (2 * gamma)))
        else 0
    else 0
  else 0

/-- `P_h^W(m;N,t) = ∑_{1 ≤ n ≤ ⌊4N⌋, (n,P_g)=1} λ_h(n) χ_m(n) n^(-1/2-it) W(n/N)`.
The support hypothesis on `W` (in `[3/8,4]`) is not part of the definition. -/
noncomputable def liPolynomial (g h : HolomorphicNewform) (W : ℝ → ℂ) (m : ℤ) (N t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊4 * N⌋₊,
    if Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * W ((n : ℝ) / N)
    else 0

/-- The integers `m` with `M ≤ |m| < 2M`. -/
noncomputable def liDyadicRange (M : ℝ) : Finset ℤ :=
  open scoped Classical in
  (Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).filter (fun m => M ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * M)

/-- `P_h(m;N,t) = P_h^G(m;N,t)` with the fixed dyadic cutoff `G = liCutoff`. -/
noncomputable def liPolynomialG (g h : HolomorphicNewform) (m : ℤ) (N t : ℝ) : ℂ :=
  liPolynomial g h (fun x => (liCutoff x : ℂ)) m N t

/-- `B_h(M,N,t) = ∑_{M ≤ |m| < 2M, Fund(m)} |P_h(m;N,t)|²`. -/
noncomputable def liMoment (g h : HolomorphicNewform) (M N t : ℝ) : ℝ :=
  open scoped Classical in
  ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), ‖liPolynomialG g h m N t‖ ^ 2

/-- `B_h^{all}(M,N,t) = ∑_{M ≤ |m| < 2M} |P_h(m;N,t)|²`, over all integers `m`. -/
noncomputable def integerLiMoment (g h : HolomorphicNewform) (M N t : ℝ) : ℝ :=
  ∑ m ∈ liDyadicRange M, ‖liPolynomialG g h m N t‖ ^ 2

/-- `A_infl(A,M,N,t) = A (1+|t|)^3 max{1, N/M}^2`. -/
noncomputable def inflationParameter (A M N t : ℝ) : ℝ :=
  A * (1 + |t|) ^ 3 * (max 1 (N / M)) ^ 2

/-- `𝒦(a,b,h,E,N,t) = a q_h E² (1+|t|)² / (4π² b N)`. -/
noncomputable def dualNumeratorScale (a b : ℕ) (h : HolomorphicNewform) (E N t : ℝ) : ℝ :=
  (a : ℝ) * (level h : ℝ) * E ^ 2 * (1 + |t|) ^ 2 / (4 * Real.pi ^ 2 * (b : ℝ) * N)

/-! ### The Li majorant -/

/-- `Maj(F)`: `F : ℝ → ℝ` is even, nonnegative, Schwartz, `F(x) ≥ 1` for `|x| ≤ 4`, and
`ℱ₂(F)` vanishes outside `[-1/16, 1/16]`. -/
def LiMajorant (F : ℝ → ℝ) : Prop :=
  Function.Even F ∧ (∀ x, 0 ≤ F x) ∧
    (∃ f : SchwartzMap ℝ ℝ, (f : ℝ → ℝ) = F) ∧
    (∀ x, |x| ≤ 4 → 1 ≤ F x) ∧
    ∀ y : ℝ, 1 / 16 < |y| → arithmeticFourier (fun t => (F t : ℂ)) y = 0

open Classical in
/-- `F_Li`: a chosen function satisfying `Maj` (`LiMajorant`) if one exists, and the zero function
otherwise. -/
noncomputable def liMajorant : ℝ → ℝ :=
  if h : ∃ F : ℝ → ℝ, LiMajorant F then h.choose else fun _ => 0

/-! ### The residual coefficient -/

/-- `C_h(k₁; r₁, r₂, r₃) = ∑_{a ∣ r₁} ∑_{b ∣ r₂} μ_h(a) χ_{Δ(k₁)}(a) μ_h(b) χ_{Δ(k₁)}(b) / √(ab) ·
λ_h(r₁/a) λ_h(r₂/b) G_{k₁ r₃²}(r₁r₂/(ab)) / (r₁r₂/(ab))`, set to `0` if a coordinate is zero or
`(r₁r₂, P_g) > 1`. -/
noncomputable def gaussResidualCoeff (g h : HolomorphicNewform) (k1 : ℤ) (r1 r2 r3 : ℕ) : ℂ :=
  open Classical in
  if r1 = 0 ∨ r2 = 0 ∨ r3 = 0 ∨ ¬ Nat.Coprime (r1 * r2) (badProduct g) then 0
  else
    ∑ a ∈ r1.divisors, ∑ b ∈ r2.divisors,
      ((reciprocalHeckeCoeff h a : ℂ) * quadraticCharacter (frequencyDiscriminant k1) (a : ℤ) *
          (reciprocalHeckeCoeff h b : ℂ) * quadraticCharacter (frequencyDiscriminant k1) (b : ℤ) /
          ((Real.sqrt ((a * b : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((normalizedHeckeCoeff h (r1 / a) : ℂ) * (normalizedHeckeCoeff h (r2 / b) : ℂ) *
          quadraticGauss (k1 * (r3 : ℤ) ^ 2) ((r1 / a) * (r2 / b)) /
          (((r1 / a) * (r2 / b) : ℕ) : ℂ))

/-! ### Four-copy cutoff, separated length, weak range -/

/-- `V_*(x) = G(x/2) + G(x) + G(2x) + G(4x)`. -/
noncomputable def liSeparationCutoff (x : ℝ) : ℝ :=
  liCutoff (x / 2) + liCutoff x + liCutoff (2 * x) + liCutoff (4 * x)

/-- `N_ℓ(N, R) = N / (2^ℓ R)` (with the positive real power `2^ℓ`), used for
`ℓ ∈ {-1, 0, 1, 2}`. -/
noncomputable def liSeparatedLength (N R : ℝ) (ell : ℤ) : ℝ :=
  N / ((2 : ℝ) ^ (ell : ℝ) * R)

/-- `𝖶_g(A₀; M_*)`: for every `h ∈ ℋ_g`, real `1 ≤ M ≤ M_*`, real `N > 0` and `t ∈ ℝ`,
`B_h(M, N, t) ≤ A₀ (1 + |t|)² {M + N log(2 + N/M)}`. -/
def WeakLiRange (g : HolomorphicNewform) (A0 Mstar : ℝ) : Prop :=
  ∀ h ∈ fixedTwistOrbit g, ∀ M : ℝ, 1 ≤ M → M ≤ Mstar → ∀ N : ℝ, 0 < N → ∀ t : ℝ,
    liMoment g h M N t ≤ A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))

/-! ### The Li smoothed moment, zero term and nonzero term -/

/-- `𝒮_h(X,N,t) = ∑_{m ∈ ℤ} F_Li(m/X) |P_h(m;N,t)|²`, interpreted as a total real sum
(convergence is asserted separately). -/
noncomputable def smoothedLiMoment (g h : HolomorphicNewform) (X N t : ℝ) : ℝ :=
  ∑' m : ℤ, liMajorant ((m : ℝ) / X) * ‖liPolynomialG g h m N t‖ ^ 2

/-- The pair coefficient
`λ_h(n₁) λ_h(n₂) G(n₁/N) G(n₂/N) / (n₁^{1/2+it} n₂^{1/2-it})`
occurring in the Li zero and nonzero terms. -/
noncomputable def liPairCoefficient (h : HolomorphicNewform) (N t : ℝ) (n₁ n₂ : ℕ) : ℂ :=
  ((normalizedHeckeCoeff h n₁ : ℝ) : ℂ) * ((normalizedHeckeCoeff h n₂ : ℝ) : ℂ) *
    ((liCutoff ((n₁ : ℝ) / N) : ℝ) : ℂ) * ((liCutoff ((n₂ : ℝ) / N) : ℝ) : ℂ) /
    ((n₁ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (n₂ : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))

/-- `𝒵_h(X,N,t) = X ℱ₂(F_Li)(0) ∑_{1 ≤ n₁,n₂ ≤ ⌊2N⌋, (n₁n₂,P_g)=1, n₁n₂ = □}
λ_h(n₁)λ_h(n₂)G(n₁/N)G(n₂/N) / (n₁^{1/2+it} n₂^{1/2-it}) ∏_{p ∣ n₁n₂} (1 - p⁻¹)`. -/
noncomputable def liZeroTerm (g h : HolomorphicNewform) (X N t : ℝ) : ℂ :=
  (X : ℂ) * arithmeticFourier (fun x => (liMajorant x : ℂ)) 0 *
    ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      open Classical in
      if Nat.Coprime (n₁ * n₂) (badProduct g) ∧ IsSquare (n₁ * n₂) then
        liPairCoefficient h N t n₁ n₂ * ∏ p ∈ (n₁ * n₂).primeFactors, (1 - 1 / (p : ℂ))
      else 0

/-- `𝒯_h(X,N,t) = ∑_{1 ≤ n₁,n₂ ≤ ⌊2N⌋, (n₁n₂,P_g)=1}
λ_h(n₁)λ_h(n₂)G(n₁/N)G(n₂/N) / (n₁^{1/2+it} n₂^{1/2-it})
∑_{k ∈ ℤ∖{0}} G_k(n₁n₂)/(n₁n₂) ℱ₂(F_Li)(kX/(n₁n₂))`, with no outer factor `X`. -/
noncomputable def liNonzeroTerm (g h : HolomorphicNewform) (X N t : ℝ) : ℂ :=
  ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Icc 1 ⌊2 * N⌋₊,
    if Nat.Coprime (n₁ * n₂) (badProduct g) then
      liPairCoefficient h N t n₁ n₂ *
        ∑' k : {k : ℤ // k ≠ 0},
          (quadraticGauss k.1 (n₁ * n₂) / ((n₁ * n₂ : ℕ) : ℂ)) *
            arithmeticFourier (fun x => (liMajorant x : ℂ)) ((k.1 : ℝ) * X / ((n₁ * n₂ : ℕ) : ℝ))
    else 0

/-! ### The weak length range and the deleted-factor evaluation -/

/-- `𝖵_g(A₀; M, N_*)`: for every `h ∈ ℋ_g`, every real `0 < N ≤ N_*` and every `t ∈ ℝ`,
`B_h(M,N,t) ≤ A₀ (1+|t|)² {M + N log(2 + N/M)}`, at the fixed real conductor endpoint `M`. -/
def WeakLiLengthRange (g : HolomorphicNewform) (A0 M Nstar : ℝ) : Prop :=
  ∀ h ∈ fixedTwistOrbit g, ∀ N : ℝ, 0 < N → N ≤ Nstar → ∀ t : ℝ,
    liMoment g h M N t ≤ A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M))

/-! ### Local rational expressions from the Hecke recurrence -/

open Classical in
/-- The local Gauss series at an odd prime `p ∉ S_g`, `p ∤ a`, as a rational expression:
`∑_{c ≥ 0} ∑_{i,j ≥ 0} λ_h(p^i) λ_h(p^j) G_{k₁ p^{2c}}(p^{i+j}) p^{-i(1+α) - j(1+β) - 2γ c}`,
evaluated by the Gauss prime-power table (`p^A ∥ k` with `A = v_p(k₁) + 2c`: `G_k(p^b) = φ(p^b)` for
even `b ≤ A`, `0` for odd `b ≤ A`, `-p^A` for `b = A + 1` even, `(k p^{-A}/p) p^A √p` for
`b = A + 1` odd, `0` for `b ≥ A + 2`; and for `k₁ = 0` the first two rows for all `b`) together
with the Hecke generating function `1 / Q_{h,p}`. -/
noncomputable def gaussLocalSeries (h : HolomorphicNewform) (p : ℕ) (alpha beta gamma : ℂ)
    (k1 : ℤ) : ℂ :=
  let x : ℂ := (p : ℂ) ^ (-(1 + alpha))
  let y : ℂ := (p : ℂ) ^ (-(1 + beta))
  let w : ℂ := (p : ℂ) ^ (-(2 * gamma))
  let u : ℂ := (p : ℂ) ^ (-gamma)
  let tau : ℂ := (p : ℂ) * u
  let H : ℂ → ℂ := fun t => localPairGenerating h p x y t
  let hb : ℕ → ℂ := fun b => localPairCoeff h p x y b
  if k1 = 0 then
    (1 + (1 - 1 / (p : ℂ)) * ((H p + H (-p)) / 2 - 1)) / (1 - w)
  else
    let m0 : ℕ := padicValInt p k1
    let eps : ℂ := kroneckerLocal (k1 / (p : ℤ) ^ m0) p
    let kappa : ℂ := if Even (m0 + 1) then -1 / (p : ℂ) else eps * (p : ℂ) ^ (-(1 / 2 : ℂ))
    let first : ℂ :=
      ((∑ b ∈ (Finset.range (m0 + 1)).filter Even, hb b * (Nat.totient (p ^ b) : ℂ)) +
        u ^ (((m0 % 2 : ℕ) : ℤ) - (m0 : ℤ)) * (1 - 1 / (p : ℂ)) *
          ((H tau + H (-tau)) / 2 -
            ∑ b ∈ (Finset.range (m0 + 1)).filter Even, hb b * tau ^ b)) / (1 - w)
    let second : ℂ :=
      kappa * u ^ (-(m0 : ℤ) - 1) *
        ((H tau + (-1) ^ (m0 + 1) * H (-tau)) / 2 -
          ∑ b ∈ (Finset.range (m0 + 1)).filter (fun b => Odd (b + m0)), hb b * tau ^ b)
    first + second

open Classical in
/-- The local factor of `Z_{2,h}(α,β,γ;k₁,a)` at the prime `p`: `(1 - p^{-2γ})⁻¹` at `p ∈ S_g`;
otherwise the local Gauss series (only the `k₂` coordinate if `p ∣ a`), multiplied by the two
reciprocal standard factors `Q_{h⊗χ_{Δ(k₁)},p}(p^{-s})` at `s = 1/2+α, 1/2+β`, the local factor
`(1 - p^{-(1+α+β)})⁻¹` of `ζ^{(S_g)}(1+α+β)` and the local factors of `L(·, sym² h)` at
`1+2α`, `1+α+β`, `1+2β`. -/
noncomputable def gaussRegularLocalFactor (g h : HolomorphicNewform) (p : ℕ)
    (alpha beta gamma : ℂ) (k1 : ℤ) (a : ℕ) : ℂ :=
  if p ∈ badPrimes g then (1 - (p : ℂ) ^ (-(2 * gamma)))⁻¹
  else
    (if p ∣ a then (1 - (p : ℂ) ^ (-(2 * gamma)))⁻¹ else gaussLocalSeries h p alpha beta gamma k1) *
      (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
        ((p : ℂ) ^ (-((1 / 2 : ℂ) + alpha))) *
      (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
        ((p : ℂ) ^ (-((1 / 2 : ℂ) + beta))) *
      (1 - (p : ℂ) ^ (-(1 + alpha + beta)))⁻¹ *
      symmetricSquareLocalFactor h p (1 + 2 * alpha) *
      symmetricSquareLocalFactor h p (1 + alpha + beta) *
      symmetricSquareLocalFactor h p (1 + 2 * beta)

/-- `Z_{2,h}(α,β,γ;k₁,a)`: the Euler product over all primes of `gaussRegularLocalFactor` (total
product value outside the domain of convergence). -/
noncomputable def gaussRegularNumerator (g h : HolomorphicNewform) (alpha beta gamma : ℂ)
    (k1 : ℤ) (a : ℕ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime}, gaussRegularLocalFactor g h p.1 alpha beta gamma k1 a

/-- `K(X,N) = N² / (4X)`. -/
noncomputable def liFrequencyCap (X N : ℝ) : ℝ := N ^ 2 / (4 * X)

/-- `A_F(s) = 2 (2π)^{-s} 𝔐F_Li(1-s) Γ(s) cos(π s / 2)`. -/
noncomputable def liCosineMellinKernel (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℂ) ^ (-s)) * mellinTransform (fun x => (liMajorant x : ℂ)) (1 - s) *
    Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

/-- `Y_h(α,β,γ;k₁,a) = Z_{2,h}(α,β,γ;k₁,a) · ζ(1+α+β)⁻¹ / ∏_{p ∈ S_g} (1 - p^{-1-α-β}) ·
∏_{z ∈ {1+2α, 1+α+β, 1+2β}} L^{(S_g)}(z, sym² h)⁻¹`, with total division and the
convention `ζ(1)⁻¹ = 0` (`analyticZetaInverse`). -/
noncomputable def gaussEulerResidual (g h : HolomorphicNewform) (alpha beta gamma : ℂ)
    (k1 : ℤ) (a : ℕ) : ℂ :=
  gaussRegularNumerator g h alpha beta gamma k1 a *
    (analyticZetaInverse (1 + alpha + beta) /
      ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + alpha + beta)))) *
    (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * alpha))⁻¹ *
    (deletedSymmetricSquareL h (badPrimes g) (1 + alpha + beta))⁻¹ *
    (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * beta))⁻¹

/-- `ℛ_h(k₁;R₁,R₂,t,u,v;s) = ∫_{(0)}∫_{(0)} Y_h(i(u+t)+ω₁, i(v-t)+ω₂, s; k₁, 1)
R₁^{ω₁} R₂^{ω₂} 𝔐G(ω₁) 𝔐G(ω₂) dω₂ dω₁ / (2πi)²`, with `G = liCutoff`.
Since `(2πi)⁻¹ ∫_{(0)} F(ω) dω = 𝒱₀(F)`, the double integral is an iterated `verticalIntegral 0`. -/
noncomputable def gaussResidualSmoothing (g h : HolomorphicNewform) (k1 : ℤ)
    (R1 R2 t u v : ℝ) (s : ℂ) : ℂ :=
  verticalIntegral 0 fun w1 =>
    verticalIntegral 0 fun w2 =>
      gaussEulerResidual g h (((u + t : ℝ) : ℂ) * Complex.I + w1)
          (((v - t : ℝ) : ℂ) * Complex.I + w2) s k1 1 *
        (R1 : ℂ) ^ w1 * (R2 : ℂ) ^ w2 *
        mellinTransform (fun x => (liCutoff x : ℂ)) w1 *
        mellinTransform (fun x => (liCutoff x : ℂ)) w2

end AnalyticRankExpDecay
