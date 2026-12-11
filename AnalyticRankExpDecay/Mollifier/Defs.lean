module

public import Mathlib.Data.Nat.Squarefree

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

/-!
# Definitions for the mollified mean square

The notation of the finite-mollifier step: the finite prime expectations `𝔼_{ν,S,η;𝒫}` over
states `ξ_p ∈ {-1, 0, 1}`, the transfer mollifier `K_r` and the transfer and model numerators, the
Poisson, transfer and numerator seminorms with the admissibility condition `TransferAdmissible`,
the square-part mass `𝔅_H(v)`, the squarefree leg series `ℒ_{g,d,S}(z₁, z₂)` with its residual
Euler product and continuation, the dyadic shells `F̃_R` of the quadratic Poisson transform and the
corresponding shell Mellin kernels and transfer blocks, and the transfer Mellin expression.

## Main definitions

* `finitePrimeExtension`, `finitePrimeExpectation`, `integerPrimeExpectation`,
  `squarefreePrimeExpectation`: the finite prime expectations.
* `transferMollifier`, `transferNumerator`, `modelNumerator`, `fullModelNumerator`,
  `fullClassNumerator`, `fixedLocalMollifier`: mollifiers and numerators.
* `quadraticPoissonTransform`, `poissonSeminorm`, `transferSeminorm`, `numeratorSeminorm`,
  `smoothFourNorm`: the transforms and seminorms.
* `transferError`, `TransferAdmissible`: the error term `𝓔(D, U, N, ε)` and the admissible data.
* `squarepartIndex`, `squarepartMass`: the square-part mass `𝔅_H(v)`.
* `squarefreeLegSeries`, `squarefreeLegResidual`, `squarefreeLegContinuation`: `ℒ_{g,d,S}`,
  `E_{g,d,S}` and `ℒ^an_{g,d,S}`.
* `arithmeticShellCutoff`, `arithmeticFourierShell`, `shellMellinKernel`: the shells `F̃_R` and
  their Mellin kernels.
* `transferNonzero`, `transferNonzeroBlock`: the nonzero-frequency sum and its shell blocks.
* `transferMellinTerm`, `transferMellinExpression`: the transfer Mellin expression `𝓘_σ`.
* `progressionState`, `progressionFixedCharacter`, `fixedPrimeNumeratorWeight`,
  `recombinedWeight`: the progression state `η_{Q,s,a}` and the recombined weight `H^η`.
-/

@[expose] public section

open MeasureTheory

namespace AnalyticRankExpDecay

/-- `F̃(y) = ∫_ℝ (cos(2π t y) + sin(2π t y)) F(t) dt`, the real quadratic Poisson transform. -/
noncomputable def quadraticPoissonTransform (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ t : ℝ, ((Real.cos (2 * Real.pi * t * y) + Real.sin (2 * Real.pi * t * y) : ℝ) : ℂ) * F t

/-- The extension `ξ^ext` of an assignment `s` on `P \ S` (states indexed by `Fin 3`, index `i`
standing for the state `i - 1`) by `η` on `S` and `0` elsewhere. -/
noncomputable def finitePrimeExtension (S : Finset ℕ) (eta : ℕ → ℂ) (P : Finset ℕ)
    (s : (P \ S : Finset ℕ) → Fin 3) : ℕ → ℂ := fun p =>
  if h : p ∈ P \ S then (((s ⟨p, h⟩ : Fin 3) : ℕ) : ℂ) - 1
  else if p ∈ S then eta p else 0

/-- `𝔼_{ν,S,η;𝒫} A`: the sum over assignments `ξ_p ∈ {-1,0,1}` for `p ∈ 𝒫 \ S` of
`A(ξ^ext) ∏_{p ∈ 𝒫 \ S} μ_{ν,p}(ξ_p)`. -/
noncomputable def finitePrimeExpectation (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (P : Finset ℕ) (A : (ℕ → ℂ) → ℂ) : ℂ :=
  ∑ s : (P \ S : Finset ℕ) → Fin 3,
    A (finitePrimeExtension S eta P s) *
      ∏ p : (P \ S : Finset ℕ), ((primeStateLaw nu p (s p) : ℝ) : ℂ)

/-- `K_r = ∑_{u ≥ 1} k_u χ_{8r}(u)` over the finite support of `k`
(the range `u ≤ ⌊U⌋` and the vanishing of `k_u` for `(u,P_g) > 1` are conditions on `k`). -/
noncomputable def transferMollifier (k : ℕ →₀ ℂ) (r : ℤ) : ℂ :=
  finitePolynomialEval k (fun u => if 0 < u then quadraticCharacter (8 * r) (u : ℤ) else 0)

/-- `T_r(H) = ∑_{1 ≤ n ≤ ⌊2N⌋, (n,P_g)=1} λ_g(n) χ_{8r}(n) n^(-1/2) H(r/D,n)`. -/
noncomputable def transferNumerator (g : HolomorphicNewform) (D N : ℝ) (H : ℝ → ℝ → ℂ)
    (r : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
    if Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter (8 * r) (n : ℤ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ)) * H ((r : ℝ) / D) (n : ℝ)
    else 0

/-- `T(t,ξ;H) = ∑_{1 ≤ n ≤ ⌊2N⌋, (n,P_g)=1} λ_g(n) ξ(n) n^(-1/2) H(t,n)`, where `ξ(n)` is the
multiplicative state built from the prime states `xi`. -/
noncomputable def modelNumerator (g : HolomorphicNewform) (N t : ℝ) (H : ℝ → ℝ → ℂ)
    (xi : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
    if Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * multiplicativeState xi n *
        (n : ℂ) ^ (-(1 / 2 : ℂ)) * H t (n : ℝ)
    else 0

/-- `𝒜(F) = sup {(1+|x|)^16 |F̃^{(h)}(x)| : 0 ≤ h ≤ 12, x ∈ ℝ}`, with `F̃` the quadratic
Poisson transform (the supremum is `0` by convention if the set is unbounded). -/
noncomputable def poissonSeminorm (F : ℝ → ℂ) : ℝ :=
  sSup {a : ℝ | ∃ h : ℕ, h ≤ 12 ∧ ∃ x : ℝ,
    a = (1 + |x|) ^ 16 * ‖iteratedDeriv h (quadraticPoissonTransform F) x‖}

/-- `𝓜(H) = sup {|∂_t^h 𝒟_x^m H(t,x)| : h ≤ 32, m ≤ 12, t, x ∈ ℝ}`
(the supremum is `0` by convention if the set is unbounded). -/
noncomputable def transferSeminorm (H : ℝ → ℝ → ℂ) : ℝ :=
  sSup {a : ℝ | ∃ h : ℕ, h ≤ 32 ∧ ∃ m : ℕ, m ≤ 12 ∧ ∃ t x : ℝ,
    a = ‖iteratedDeriv h
      (fun s : ℝ => (logarithmicDerivative^[m] (fun y : ℝ => H s y)) x) t‖}

/-- `𝓜₁₂(H) = sup {|𝒟_x^m H(x)| : 0 ≤ m ≤ 12, x > 0}`
(the supremum is `0` by convention if the set is unbounded). -/
noncomputable def numeratorSeminorm (H : ℝ → ℂ) : ℝ :=
  sSup {a : ℝ | ∃ m : ℕ, m ≤ 12 ∧ ∃ x : ℝ, 0 < x ∧
    a = ‖(logarithmicDerivative^[m] H) x‖}

/-- `𝓔(D,U,N,ε) = ε^{-73} (log D)^{70000} U² N (UN)^{2ε}`. -/
noncomputable def transferError (D U N eps : ℝ) : ℝ :=
  eps ^ (-(73 : ℤ)) * (Real.log D) ^ 70000 * U ^ 2 * N * (U * N) ^ (2 * eps)

/-- `w_v = ∑_{u₁u₂ = v} k_{1,u₁} · conj(k_{2,u₂})`, with `u₁, u₂ ≥ 1`
(the bound `u ≤ U` is a condition on the supports of `k₁`, `k₂`). -/
noncomputable def mollifierProductCoefficients (k1 k2 : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ∑ u1 ∈ k1.support, ∑ u2 ∈ k2.support,
    if 0 < u1 ∧ 0 < u2 then
      Finsupp.single (u1 * u2) (k1 u1 * (starRingEnd ℂ) (k2 u2))
    else 0

open scoped Classical in
/-- `c_c(t) = ∏_{p ∣ c} (p - 1)`, with the factor at `p` replaced by `-1` when `p ∤ t`
(intended for squarefree `c`). -/
def squarefreeRamanujanFactor (c t : ℕ) : ℤ :=
  ∏ p ∈ c.primeFactors, if p ∣ t then ((p : ℤ) - 1) else -1

open scoped Classical in
/-- `a₀(v,b) = ∏_{p ∣ v, p ∤ b} p`. -/
def outsideSquarepartRadical (v b : Nat) : Nat :=
  ∏ p ∈ v.primeFactors.filter (fun p => ¬ p ∣ b), p

open scoped Classical in
/-- `d_Q = Q⁻¹ ∏_{p ∤ Q} (1 - p⁻²)`, the product running over all primes not dividing `Q`. -/
noncomputable def squarefreeProgressionDensity (Q : ℕ) : ℝ :=
  (Q : ℝ)⁻¹ * ∏' p : {p : ℕ // p.Prime ∧ ¬ p ∣ Q}, (1 - ((p : ℝ) ^ 2)⁻¹)

/-- The radical `rad(b) = ∏_{p ∣ b} p` of a natural number. -/
def natRadical (b : ℕ) : ℕ := ∏ p ∈ b.primeFactors, p

open scoped Classical in
/-- The pairs `(b, d)` indexing the square-part mass: `b` odd with `1 ≤ b ≤ √(2H)`,
no prime `p ∣ v` with `p ∤ b` has `v_p(v) > 1`, and `d ∣ rad(b)` with `v ∣ a₀ d b²`,
where `a₀ = a₀(v,b)`. -/
noncomputable def squarepartIndex (H : ℝ) (v : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊Real.sqrt (2 * H)⌋₊).filter
      (fun b => Odd b ∧ ∀ p ∈ v.primeFactors, ¬ p ∣ b → v.factorization p ≤ 1)).sigma
    (fun b => (natRadical b).divisors.filter
      (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2))
  |>.image (fun x => (x.1, x.2))

/-- `𝔅_H(v) = ∑_{1 ≤ b ≤ √(2H), b odd} ∑_{d ∣ rad b, v ∣ a₀ d b²}
(rad(b)/d) d₄(a₀ d b²/v) 72^{ω(vb)} / (b² √(a₀ d))`, with `a₀ = a₀(v,b)`, omitting pairs
with `v_p(v) > 1` at some `p ∤ b`. -/
noncomputable def squarepartMass (H : ℝ) (v : ℕ) : ℝ :=
  ∑ x ∈ squarepartIndex H v,
    ((natRadical x.1 / x.2 : ℕ) : ℝ) *
      (divisorFunction 4 (outsideSquarepartRadical v x.1 * x.2 * x.1 ^ 2 / v) : ℝ) *
      (72 : ℝ) ^ (v * x.1).primeFactors.card /
      ((x.1 : ℝ) ^ 2 * Real.sqrt ((outsideSquarepartRadical v x.1 * x.2 : ℕ) : ℝ))

/-- The set of values `|∂_t^h 𝒟_x^m H(t,x)|` whose supremum is `𝓜(H)` (`transferSeminorm`);
`𝓜(H)` is finite exactly when this set is bounded above. -/
def transferSeminormValues (H : ℝ → ℝ → ℂ) : Set ℝ :=
  {a : ℝ | ∃ h : ℕ, h ≤ 32 ∧ ∃ m : ℕ, m ≤ 12 ∧ ∃ t x : ℝ,
    a = ‖iteratedDeriv h
      (fun s : ℝ => (logarithmicDerivative^[m] (fun y : ℝ => H s y)) x) t‖}

/-- `𝖠_{g,C,I}(D,U,N,ε;k,H)`: `I ⊂ (0,∞)` compact, `C > 0`; `D ≥ e^16`, `1 ≤ U,N ≤ D²`,
`UN ≤ D`, `0 < ε ≤ 1/32`, `ε + 1/log D ≤ 1/8`; `k` is supported on positive `u ≤ U` coprime to
`P_g` with `|k_u| ≤ C (log D) log(2 + log D) d₆(u) u^{-1/2}`; and `H` is smooth, vanishes outside
`I × [1/2, 2N]`, and has finite `𝓜(H)`. -/
def TransferAdmissible (g : HolomorphicNewform) (C : ℝ) (I : Set ℝ) (D U N eps : ℝ)
    (k : ℕ →₀ ℂ) (H : ℝ → ℝ → ℂ) : Prop :=
  IsCompact I ∧ I ⊆ Set.Ioi 0 ∧ 0 < C ∧
  Real.exp 16 ≤ D ∧ 1 ≤ U ∧ 1 ≤ N ∧ U ≤ D ^ 2 ∧ N ≤ D ^ 2 ∧ U * N ≤ D ∧
  0 < eps ∧ eps ≤ 1 / 32 ∧ eps + 1 / Real.log D ≤ 1 / 8 ∧
  (∀ u ∈ k.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g)) ∧
  (∀ u : ℕ, ‖k u‖ ≤ C * Real.log D * Real.log (2 + Real.log D) * (divisorFunction 6 u : ℝ) *
      (u : ℝ) ^ (-(1 / 2 : ℝ))) ∧
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) ∧
  (∀ t x : ℝ, ¬ (t ∈ I ∧ x ∈ Set.Icc (1 / 2 : ℝ) (2 * N)) → H t x = 0) ∧
  BddAbove (transferSeminormValues H)

/-- `T^full(t, ξ; H) = ∑_{1 ≤ n ≤ ⌊2N⌋} λ_g(n) ξ(n) n^{-1/2} H(t, n)`, where `ξ(n)` is the
multiplicative state `∏_{p ∣ n} ξ_p^{v_p(n)}` built from the prime states `xi`. -/
noncomputable def fullModelNumerator (g : HolomorphicNewform) (N t : ℝ)
    (H : ℝ → ℝ → ℂ) (xi : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
    (normalizedHeckeCoeff g n : ℂ) * multiplicativeState xi n *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * H t n

/-- `T^full_{s,r}(H) = ∑_{1 ≤ n ≤ ⌊2N⌋} λ_g(n) χ_{sr}(n) n^{-1/2} H(r/D, n)`. -/
noncomputable def fullClassNumerator (g : HolomorphicNewform) (D N : ℝ)
    (H : ℝ → ℝ → ℂ) (s r : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
    (normalizedHeckeCoeff g n : ℂ) * quadraticCharacter (s * r) (n : ℤ) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * H (r / D) n

open scoped Classical in
/-- `K^full(ξ) = K_S(ξ|_S) K_0(ξ)`, where `K_S` is a fixed polynomial `KS` in the primes of `S`
(applied to `ξ` restricted to `S`, extended by `0`) and `K_0` is the literal polynomial with
coefficients `k`, evaluated at the multiplicative state of `ξ`. -/
noncomputable def fixedLocalMollifier (S : Finset ℕ) (KS : (ℕ → ℂ) → ℂ) (k : ℕ →₀ ℂ)
    (xi : ℕ → ℂ) : ℂ :=
  KS (fun p => if p ∈ S then xi p else 0) * finitePolynomialEval k (multiplicativeState xi)

/-- `𝔼_{int,S,η;𝒫} A = 𝔼_{ν,S,η;𝒫} A` for `ν_p = 1/p`. -/
noncomputable def integerPrimeExpectation (S P : Finset ℕ) (eta : ℕ → ℂ)
    (A : (ℕ → ℂ) → ℂ) : ℂ :=
  finitePrimeExpectation (fun p => 1 / (p : ℝ)) S eta P A

/-- `𝔼_{sf,S,η;𝒫} A = 𝔼_{ν,S,η;𝒫} A` for `ν_p = 1/(p+1)`. -/
noncomputable def squarefreePrimeExpectation (S P : Finset ℕ) (eta : ℕ → ℂ)
    (A : (ℕ → ℂ) → ℂ) : ℂ :=
  finitePrimeExpectation (fun p => 1 / ((p : ℝ) + 1)) S eta P A

/-- `η_{Q,s,a}(p) = χ_{sa}(p)` if `p ∣ Q`, and `0` otherwise. -/
noncomputable def progressionState (Q : ℕ) (s a : ℤ) (p : ℕ) : ℂ :=
  if p ∣ Q then quadraticCharacter (s * a) (p : ℤ) else 0

/-- `ρ(x) = smoothTransition (2 - |x|)`. -/
noncomputable def arithmeticShellCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - |x|)

/-- `χ_fixed(n) = ∏_{p ∣ n} η_{Q,s,a}(p)^{v_p(n)}` for `n ≥ 1`. -/
noncomputable def progressionFixedCharacter (Q : ℕ) (s a : ℤ) (n : ℕ) : ℂ :=
  multiplicativeState (progressionState Q s a) n

/-- `F̃_R(x) = ρ(x) F̃(x)` for `R = 1`, and `F̃_R(x) = [ρ(x/R) - ρ(2x/R)] F̃(x)` for the
other (dyadic `R ≥ 2`) values of `R`. -/
noncomputable def arithmeticFourierShell (F : ℝ → ℂ) (R x : ℝ) : ℂ :=
  if R = 1 then (arithmeticShellCutoff x : ℂ) * quadraticPoissonTransform F x
  else ((arithmeticShellCutoff (x / R) - arithmeticShellCutoff (2 * x / R) : ℝ) : ℂ) *
    quadraticPoissonTransform F x

/-- `ℬ(D;w,H₁,H₂,F) = (D/2) ∑_{1 ≤ v ≤ U², v odd} w_v ∑_{1 ≤ n₁,n₂ ≤ ⌊2N⌋, (n₁n₂,P_g)=1}
λ_g(n₁)λ_g(n₂)H₁(n₁)·conj(H₂(n₂))/√(n₁n₂) ∑_{k≠0} (-1)^k G_k(v n₁ n₂)/(v n₁ n₂) ·
F̃(kD/(2 v n₁ n₂))`. The sum over `k ≠ 0` is an unconditional `tsum` over `ℤ`
(with the term at `k = 0` omitted). -/
noncomputable def transferNonzero (g : HolomorphicNewform) (D U N : ℝ) (w : ℕ →₀ ℂ)
    (H1 H2 F : ℝ → ℂ) : ℂ :=
  open scoped Classical in
  ((D / 2 : ℝ) : ℂ) *
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, w v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
            H1 (n1 : ℝ) * (starRingEnd ℂ) (H2 (n2 : ℝ)) /
            (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
          ∑' k : ℤ, if k = 0 then 0 else
            ((-1 : ℂ) ^ k * quadraticGauss k (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
              quadraticPoissonTransform F ((k : ℝ) * D / (2 * ((v * n1 * n2 : ℕ) : ℝ)))

/-- `ℒ_{g,d,S_aux}(z₁,z₂) = ∑_{r₁,r₂ ≥ 1, r₁r₂ squarefree, (r₁r₂, ∏_{p ∈ S_aux} p) = 1}
λ_g(r₁)χ_d(r₁)λ_g(r₂)χ_d(r₂) r₁^{-z₁} r₂^{-z₂}` for `Re z₁, Re z₂ > 1`, and `0` otherwise.
Non-primes in `S_aux` are ignored. -/
noncomputable def squarefreeLegSeries (g : HolomorphicNewform) (d : ℤ) (Sprime : Finset ℕ)
    (z1 z2 : ℂ) : ℂ :=
  open scoped Classical in
  if 1 < z1.re ∧ 1 < z2.re then
    ∑' r : ℕ × ℕ,
      if 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ Squarefree (r.1 * r.2) ∧
          Nat.Coprime (r.1 * r.2) (∏ p ∈ Sprime.filter Nat.Prime, p) then
        ((normalizedHeckeCoeff g r.1 : ℝ) : ℂ) * quadraticCharacter d (r.1 : ℤ) *
          ((normalizedHeckeCoeff g r.2 : ℝ) : ℂ) * quadraticCharacter d (r.2 : ℤ) *
          (r.1 : ℂ) ^ (-z1) * (r.2 : ℂ) ^ (-z2)
      else 0
  else 0

/-- `E_{g,d,S_aux}(z₁,z₂)`: the product over all primes `p` of the local factor
`[1 + λ_g(p)χ_d(p)(p^{-z₁} + p^{-z₂})] Q_{g⊗χ_d,p}(p^{-z₁}) Q_{g⊗χ_d,p}(p^{-z₂})` for
`p ∉ S_aux`, and `Q_{g⊗χ_d,p}(p^{-z₁}) Q_{g⊗χ_d,p}(p^{-z₂})` for `p ∈ S_aux`. It is the
unconditional infinite product `∏'` (value `1` when not multipliable). -/
noncomputable def squarefreeLegResidual (g : HolomorphicNewform) (d : ℤ) (Sprime : Finset ℕ)
    (z1 z2 : ℂ) : ℂ :=
  open scoped Classical in
  ∏' p : Nat.Primes,
    (if (p : ℕ) ∈ Sprime then 1 else
        1 + ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
          ((p : ℂ) ^ (-z1) + (p : ℂ) ^ (-z2))) *
      (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-z1)) *
      (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-z2))

/-- `W^ε_{F,R,α}(s) = ∫_0^∞ G(x) F̃_R(εα/x) x^{s-1} dx` with `G = liCutoff`, i.e. the Mellin
transform at `s` of `x ↦ G(x) F̃_R(εα/x)`. -/
noncomputable def shellMellinKernel (F : ℝ → ℂ) (R alpha : ℝ) (eps : ℤ) (s : ℂ) : ℂ :=
  mellinTransform
    (fun x => (liCutoff x : ℂ) * arithmeticFourierShell F R ((eps : ℝ) * alpha / x)) s

/-- `ℬ_{H₀,R}(D;w,H₁,H₂,F)`: the sum defining `transferNonzero`, with each summand multiplied by
`G(v n₁ n₂ / H₀)` (`G = liCutoff`) and `F̃` replaced by the shell `F̃_R`. -/
noncomputable def transferNonzeroBlock (g : HolomorphicNewform) (D U N H0 R : ℝ) (w : ℕ →₀ ℂ)
    (H1 H2 F : ℝ → ℂ) : ℂ :=
  open scoped Classical in
  ((D / 2 : ℝ) : ℂ) *
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, w v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
            H1 (n1 : ℝ) * (starRingEnd ℂ) (H2 (n2 : ℝ)) /
            (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
          ((liCutoff (((v * n1 * n2 : ℕ) : ℝ) / H0) : ℝ) : ℂ) *
          ∑' k : ℤ, if k = 0 then 0 else
            ((-1 : ℂ) ^ k * quadraticGauss k (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
              arithmeticFourierShell F R ((k : ℝ) * D / (2 * ((v * n1 * n2 : ℕ) : ℝ)))

/-- `ℒ^an_{g,d,S_aux}(z₁,z₂) = L(z₁,g⊗χ_d) L(z₂,g⊗χ_d) E_{g,d,S_aux}(z₁,z₂)`. -/
noncomputable def squarefreeLegContinuation (g : HolomorphicNewform) (d : ℤ) (Sprime : Finset ℕ)
    (z1 z2 : ℂ) : ℂ :=
  twistL g d z1 * twistL g d z2 * squarefreeLegResidual g d Sprime z1 z2

/-- `H_b(t,x) = smoothTransition(2x-1) · H(t, b x)`. -/
noncomputable def fixedPrimeNumeratorWeight (H : ℝ → ℝ → ℂ) (b : ℕ) (t x : ℝ) : ℂ :=
  ((Real.smoothTransition (2 * x - 1) : ℝ) : ℂ) * H t ((b : ℝ) * x)

/-- `Ȟ(ξ,x) = ∫_ℝ H(t,x) e^{-2π i t ξ} dt`, the Fourier transform in the first variable. -/
noncomputable def averagingFourier (H : ℝ → ℝ → ℂ) (xi x : ℝ) : ℂ :=
  arithmeticFourier (fun t => H t x) xi

/-- For a nonzero integer `m`, the largest `r ≥ 1` with `r² ∣ m`, namely `∏ p^(⌊v_p(m)/2⌋)`.
Then `m = k r²` with `k = m / r²` squarefree; this is the signed squarefree extraction. -/
def squareRootOfSquarePart (m : ℤ) : ℕ :=
  m.natAbs.factorization.prod fun p k => p ^ (k / 2)

/-- The summand of `transferMellinExpression` for the indices `v, b, d, e₁, ε, t`
(with `e₂ = J / e₁`). With `L = log D`, `A = a₀(v,b) d`, `J = A b² / v`, `c = rad(b)/d`,
`α_t = t b² D / (2 c H₀)`, `ε c t = k₁ r²`, `S_aux = S_g ∪ {p : p ∣ v b r}`, it equals
`D w_v λ_g(e₁) λ_g(e₂) / (2c√(AJ)) (-1)^t χ_{εct}(A) c_c(t)` times the triple vertical integral
over `Re s = σ`, `Re w₁ = Re w₂ = 1/L` (each with the `1/(2π)` normalisation, i.e. `dz/(2πi)`) of
`𝔐H₁(w₁) 𝔐H̄₂(w₂) e₁^{-w₁} e₂^{-w₂} W^ε_{F,R,α_t}(s) (H₀/(A b²))^s
ℒ^an_{g,Δ(k₁),S_aux}(1+s+w₁, 1+s+w₂)`. -/
noncomputable def transferMellinTerm (g : HolomorphicNewform) (D H0 R sigma : ℝ) (w : ℕ →₀ ℂ)
    (H1 H2 F : ℝ → ℂ) (v b d e1 : ℕ) (eps : ℤ) (t : ℕ) : ℂ :=
  let L : ℝ := Real.log D
  let a0 : ℕ := outsideSquarepartRadical v b
  let A : ℕ := a0 * d
  let J : ℕ := A * b ^ 2 / v
  let e2 : ℕ := J / e1
  let c : ℕ := natRadical b / d
  let alpha : ℝ := (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * (c : ℝ) * H0)
  let m : ℤ := eps * (c : ℤ) * (t : ℤ)
  let r : ℕ := squareRootOfSquarePart m
  let k1 : ℤ := m / ((r : ℤ) ^ 2)
  let Saux : Finset ℕ := badPrimes g ∪ (v * b * r).primeFactors
  (((D : ℂ) * w v * (normalizedHeckeCoeff g e1 : ℝ) * (normalizedHeckeCoeff g e2 : ℝ)) /
      (2 * (c : ℂ) * (Real.sqrt ((A : ℝ) * J) : ℝ))) *
    ((-1 : ℂ) ^ t * quadraticCharacter m (A : ℤ) * (squarefreeRamanujanFactor c t : ℂ)) *
    verticalIntegral sigma fun s =>
      verticalIntegral (1 / L) fun w1 =>
        verticalIntegral (1 / L) fun w2 =>
          mellinTransform H1 w1 * mellinTransform (fun x => (starRingEnd ℂ) (H2 x)) w2 *
            (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) *
            shellMellinKernel F R alpha eps s *
            (((H0 / ((A : ℝ) * (b : ℝ) ^ 2) : ℝ) : ℂ) ^ s) *
            squarefreeLegContinuation g (frequencyDiscriminant k1) Saux (1 + s + w1) (1 + s + w2)

/-- `𝓘_σ(D,U,N,H₀,R; w,H₁,H₂,F)`: the transfer Mellin expression. For `D > 1` and
`U, N, H₀, R > 0` it is the sum of `transferMellinTerm` over `1 ≤ v ≤ ⌊U²⌋` with `(v,P_g)=1`;
`1 ≤ b`, `b² ≤ 2H₀`, `(b,P_g)=1`, `v_p(v) ≤ 1` for primes `p ∤ b`; `d ∣ rad(b)` with
`v ∣ a₀(v,b) d b²`; `e₁ ∣ J` (`e₂ = J/e₁`); `ε = ±1`; and `1 ≤ t ≤ ⌊8 R c H₀/(b² D)⌋`
(`c = rad(b)/d`). For other values of the scales the value is `0`. -/
noncomputable def transferMellinExpression (g : HolomorphicNewform) (D U N H0 R sigma : ℝ)
    (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ) : ℂ :=
  open scoped Classical in
  if 1 < D ∧ 0 < U ∧ 0 < N ∧ 0 < H0 ∧ 0 < R then
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun v => Nat.Coprime v (badProduct g)),
      ∑ b ∈ (Finset.Icc 1 ⌊2 * H0⌋₊).filter (fun b : ℕ =>
          ((b : ℝ) ^ 2 ≤ 2 * H0) ∧ Nat.Coprime b (badProduct g) ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ b → v.factorization p ≤ 1),
        ∑ d ∈ (natRadical b).divisors.filter
            (fun d => v ∣ outsideSquarepartRadical v b * d * b ^ 2),
          ∑ e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors,
            ∑ eps ∈ ({1, -1} : Finset ℤ),
              ∑ t ∈ Finset.Icc 1
                  ⌊8 * R * ((natRadical b / d : ℕ) : ℝ) * H0 / ((b : ℝ) ^ 2 * D)⌋₊,
                transferMellinTerm g D H0 R sigma w H1 H2 F v b d e1 eps t
  else 0

/-- `‖W‖_{C⁴} = sup {|W^{(j)}(x)| : j ∈ {0,…,4}, x ∈ ℝ}`, the total real supremum
(`sSup` of the set of values, which is `0` by convention when the set is unbounded). -/
noncomputable def smoothFourNorm (W : ℝ → ℂ) : ℝ :=
  sSup {a : ℝ | ∃ j : ℕ, j ≤ 4 ∧ ∃ x : ℝ, a = ‖iteratedDeriv j W x‖}

/-- `H^η(t,x) = ∑_{1 ≤ b ≤ ⌊2N⌋, p ∣ b ⇒ p ∈ S_g} λ_g(b) η(b) b^{-1/2} H_b(t,x)`, where
`η(b) = ∏_{p ∣ b} η_p^{v_p(b)}` is the multiplicative state. -/
noncomputable def recombinedWeight (g : HolomorphicNewform) (N : ℝ) (eta : ℕ → ℂ)
    (H : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  open scoped Classical in
  ∑ b ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g),
    ((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState eta b *
      (b : ℂ) ^ (-(1 / 2 : ℂ)) * fixedPrimeNumeratorWeight H b t x

end AnalyticRankExpDecay
