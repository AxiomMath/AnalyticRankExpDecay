module

public import Mathlib.Probability.ProductMeasure

public import AnalyticRankExpDecay.Twists.Defs
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Definitions for the prime model

The probabilistic prime model of *Exponential tails for analytic ranks of quadratic twists*, §6,
and the polynomials built on it. A state assigns to each
prime `p` a value `ξ_p ∈ {-1, 0, 1}`, prescribed by `η` on a finite set `S` and distributed by the
three-state law `μ_{ν,p}` (masses `(1-ν_p)/2, ν_p, (1-ν_p)/2`) elsewhere; `primeModelMeasure` is the
product law on `ℕ → Fin 3`. On it live the finite and partial Euler products `L_H(s, ξ)`, their
`E`-logarithms and half powers, the model `L`-function `L(s, f; ξ)` and the model norms
`‖A‖_{r,ν}`. The band decomposition (`bandUpper`, `bandLower`, `bandCount`, `ModelBandData`), the
block degrees `k_s` and endpoints `z_s`, and the literal Dirichlet polynomials
(`dirichletConvolution`, `literalTaylor`, `blockPolynomial`, `smallReciprocal`, …) give the
auxiliary polynomial `B_i` and the companion polynomial `V_i`.

## Main definitions

* `primeStateLaw`, `primeStateMeasure`, `primeModelMeasure`: the law `ℙ_{ν,S,η}`.
* `multiplicativeState`, `fixedClassState`: `ξ(n) = ∏_{p ∣ n} ξ_p^{v_p(n)}` and `η_{f,s₀,a}`.
* `fixedEulerFactor`, `finiteGoodEuler`, `finiteEuler`, `prefixEuler`, `modelL`,
  `modelEulerTail`: Euler products of the model.
* `goodEulerLog`, `eulerHalfPower`, `fixedEulerHalf`, `finiteEulerHalf`: logarithms and half
  powers.
* `modelNorm`: `‖A‖_{r,ν} = (∫ |A(ξ_ω)|^r dℙ)^{1/r}`.
* `logScale`, `logLogScale`, `modelShift`, `modelSigma`: `L = log D`, `ℓ = log L`, `δ = j/L` and
  `σ = 1/2 + δ`.
* `bandTop`, `bandBottom`, `bandUpper`, `bandLower`, `bandCount`, `ModelBandData`: the bands.
* `blockDegree`, `stopDegree`, `retainedCount`, `blockEndpoint`, `finalEndpoint`: blocks of primes.
* `dirichletConvolution`, `literalPower`, `literalTaylor`, `dirichletConvolutionProd`: literal
  Dirichlet polynomials.
* `reciprocalCoeff`, `halfReciprocalCoeff`: `μ_f^{(S)}(n)` and `μ_{f,1/2}^{(S)}(n)`.
* `auxiliaryPolynomial`, `companionPolynomial`: `B_i` and `V_i`.
* `localRelative`, `blockRelative`, `auxiliaryRelative`: the relative factors `𝒞`, `𝒯`, `ℛ = 𝒯𝒞`.
-/

@[expose] public section

open MeasureTheory

namespace AnalyticRankExpDecay

/-- The three-state local law `μ_{ν,p}` on `{-1,0,1}`, as a mass function indexed by `Fin 3`
with index `i` standing for the state `i - 1`: index `0 ↔ -1`, `1 ↔ 0`, `2 ↔ 1`.
Thus `μ(0) = ν_p` and `μ(1) = μ(-1) = (1 - ν_p)/2`. -/
noncomputable def primeStateLaw (nu : ℕ → ℝ) (p : ℕ) : Fin 3 → ℝ :=
  ![(1 - nu p) / 2, nu p, (1 - nu p) / 2]

/-- The multiplicative state `ξ(n) = ∏_{p ∣ n} ξ_p^{v_p(n)}` (the empty product `1` at `n = 0`,
which lies outside the range `n ≥ 1` of the definition). -/
def multiplicativeState (xi : ℕ → ℂ) (n : ℕ) : ℂ :=
  n.factorization.prod fun p k => xi p ^ k

open scoped Classical in
/-- `η_{f,s₀,a}(p) = χ_{s₀ a}(p)` for `p ∈ S_f`, and `0` otherwise. Here `sgn = s₀`. -/
noncomputable def fixedClassState (f : HolomorphicNewform) (sgn a : Int) (p : Nat) : Complex :=
  if p ∈ badPrimes f then quadraticCharacter (sgn * a) (p : Int) else 0

/-- `ν^int(p) = 1/p`. -/
noncomputable def integerZeroMass (p : Nat) : Real := (p : Real)⁻¹

/-- `ν^sf(p) = 1/(p+1)`. -/
noncomputable def squarefreeZeroMass (p : Nat) : Real := ((p : Real) + 1)⁻¹

/-- `ξ_ω(p) = ω(p) - 1 ∈ ℂ`. -/
def decodePrimeState (omega : Nat → Fin 3) (p : Nat) : Complex := ((omega p : Nat) : Complex) - 1

open scoped Classical in
/-- `ι(z) = 0` if `z = -1`, `1` if `z = 0`, and `2` otherwise. -/
noncomputable def encodePrimeState (z : Complex) : Fin 3 :=
  if z = -1 then 0 else if z = 0 then 1 else 2

/-- `ℋ(x) = {p ∈ [2, ⌊x⌋] : p prime, p ∉ S}`. -/
noncomputable def goodPrimePrefix (S : Finset Nat) (x : Real) : Finset Nat :=
  (Finset.Icc 2 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p ∉ S)

open MeasureTheory

/-- The coordinate law at a prime `p ∉ S`, as a measure on `Fin 3`: the masses
`((1-ν_p)/2, ν_p, (1-ν_p)/2)` of `primeStateLaw`, placed at the indices `0, 1, 2`. -/
noncomputable def primeStateMeasure (nu : ℕ → ℝ) (p : ℕ) : Measure (Fin 3) :=
  ∑ i : Fin 3, ENNReal.ofReal (primeStateLaw nu p i) • Measure.dirac i

open scoped Classical in
/-- The coordinatewise laws of the prime model: at `p ∈ S` the point mass at `ι(η_p)`; at a prime
`p ∉ S` the law `primeStateMeasure ν p`; at every remaining coordinate the point mass at index
`1`. -/
noncomputable def primeModelCoordinate (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ) (p : ℕ) :
    Measure (Fin 3) :=
  if p ∈ S then Measure.dirac (encodePrimeState (eta p))
  else if p.Prime then primeStateMeasure nu p
  else Measure.dirac 1

/-- For `ν_p ∈ [0,1]`, the coordinate law `primeStateMeasure ν p` is a probability measure. -/
theorem isProbabilityMeasure_primeStateMeasure (nu : ℕ → ℝ) (p : ℕ)
    (h : nu p ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (primeStateMeasure nu p) := by
  constructor
  obtain ⟨h0, h1⟩ := h
  simp only [primeStateMeasure, primeStateLaw, Fin.sum_univ_three, add_apply,
    smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_eq_one]
  linarith

/-- `ℙ_{ν,S,η}`: the countable product measure on `ℕ → Fin 3` whose coordinate at `p ∈ S` is the
point mass at `ι(η_p)`, at a prime `p ∉ S` is the law `((1-ν_p)/2, ν_p, (1-ν_p)/2)`, and
elsewhere is the point mass at index `1`. The hypotheses record the parameter ranges. -/
noncomputable def primeModelMeasure (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) : Measure (ℕ → Fin 3) :=
  haveI : ∀ p, IsProbabilityMeasure (primeModelCoordinate nu S eta p) := by
    intro p
    unfold primeModelCoordinate
    by_cases hS : p ∈ S
    · simp only [hS, ite_true]; infer_instance
    · by_cases hp : p.Prime
      · simp only [hS, hp, ite_true, ite_false]
        exact isProbabilityMeasure_primeStateMeasure nu p (hnu p hp hS)
      · simp only [hS, hp, ite_false]; infer_instance
  Measure.infinitePi (fun p => primeModelCoordinate nu S eta p)

/-- `L_S(s) = ∏_{p ∈ S} Q_{f,p}(η_p p^{-s})⁻¹`. -/
noncomputable def fixedEulerFactor (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  ∏ p ∈ S, ((reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s)))⁻¹

/-- `L_H^∘(s, ξ) = ∏_{p ∈ H} Q_{f,p}(ξ_p p^{-s})⁻¹`, with `p^{-s}` the complex power of the
natural number `p` embedded in `ℂ`. -/
noncomputable def finiteGoodEuler (f : HolomorphicNewform) (H : Finset ℕ) (xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  ∏ p ∈ H, ((reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-s)))⁻¹

/-- `L = log D`. -/
noncomputable def logScale (D : ℝ) : ℝ := Real.log D

/-- `b = 1/16`. -/
noncomputable def bandTop : ℝ := 1 / 16

/-- `𝒩_i = j (i + 1)`. -/
def bandWork (j i : ℕ) : ℕ := j * (i + 1)

open MeasureTheory

/-- `‖A‖_{r,ν} = (∫ |A(ξ_ω)|^r dℙ_{ν,S,η}(ω))^{1/r}`, with real powers via `Real.rpow`. -/
noncomputable def modelNorm (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (r : ℝ) (A : (ℕ → ℂ) → ℂ) : ℝ :=
  (∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta)) ^ (1 / r)

/-- `L_H(s, ξ) = L_S(s) L_H^∘(s, ξ)`. -/
noncomputable def finiteEuler (f : HolomorphicNewform) (S H : Finset ℕ) (eta xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  fixedEulerFactor f S eta s * finiteGoodEuler f H xi s

/-- The local Euler-logarithm series at a prime `p` with state `z`:
`∑_{h ≥ 1} (α_f(p)^h + β_f(p)^h) z^h p^{-hs} / h`. -/
noncomputable def localEulerLogSeries (f : HolomorphicNewform) (p : ℕ) (z s : ℂ) : ℂ :=
  ∑' h : ℕ, (satakeAlpha f p ^ (h + 1) + satakeBeta f p ^ (h + 1)) * z ^ (h + 1) *
    (p : ℂ) ^ (-(((h : ℂ) + 1) * s)) / ((h : ℂ) + 1)

/-- `log_E L_H^∘(s, ξ) = ∑_{p ∈ H} ∑_{h ≥ 1} (α_f(p)^h + β_f(p)^h) ξ_p^h p^{-hs} / h`. -/
noncomputable def goodEulerLog (f : HolomorphicNewform) (H : Finset ℕ) (xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  ∑ p ∈ H, localEulerLogSeries f p (xi p) s

/-- `L_S(s)_E^{1/2} = exp ((1/2) ∑_{p ∈ S} ∑_{h ≥ 1} (α_f(p)^h + β_f(p)^h) η_p^h p^{-hs} / h)`. -/
noncomputable def fixedEulerHalf (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (eta p) s)

/-- `ℓ = log L`, where `L = log D`. -/
noncomputable def logLogScale (D : ℝ) : ℝ := Real.log (logScale D)

/-- `L_{≤x}(s, ξ) = L_{ℋ(x)}(s, ξ)`, including the prescribed factor `L_S(s)`. -/
noncomputable def prefixEuler (f : HolomorphicNewform) (S : Finset ℕ) (eta xi : ℕ → ℂ)
    (x : ℝ) (s : ℂ) : ℂ :=
  finiteEuler f S (goodPrimePrefix S x) eta xi s

/-- `(L_H^∘(s, ξ))^{1/2}_E = exp ((1/2) log_E L_H^∘(s, ξ))`. -/
noncomputable def eulerHalfPower (f : HolomorphicNewform) (H : Finset ℕ) (xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * goodEulerLog f H xi s)

open Filter Topology in
open scoped Classical in
/-- `L(s, f; ξ)` is the limit of `L_{ℋ(T)}(s, ξ)` as the integer `T → ∞`, and is `0` if
that limit does not exist. -/
noncomputable def modelL (f : HolomorphicNewform) (S : Finset ℕ) (eta xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  if ∃ l : ℂ, Tendsto (fun T : ℕ => prefixEuler f S eta xi (T : ℝ) s) atTop (𝓝 l) then
    limUnder atTop (fun T : ℕ => prefixEuler f S eta xi (T : ℝ) s)
  else 0

/-- `δ = j / L`, where `L = log D`. -/
noncomputable def modelShift (D : ℝ) (j : ℕ) : ℝ := (j : ℝ) / logScale D

/-- `v_* = L^{-8/J}`. -/
noncomputable def bandBottom (D : ℝ) (J : ℕ) : ℝ := Real.rpow (logScale D) (-8 / (J : ℝ))

/-- `u_i = b 2^{-i}`. -/
noncomputable def bandUpper (i : ℕ) : ℝ := bandTop / 2 ^ i

/-- `L_H(s)_E^{1/2} = L_S(s)_E^{1/2} (L_H^∘(s))_E^{1/2}`. -/
noncomputable def finiteEulerHalf (f : HolomorphicNewform) (S H : Finset ℕ) (eta xi : ℕ → ℂ)
    (s : ℂ) : ℂ :=
  fixedEulerHalf f S eta s * eulerHalfPower f H xi s

/-- `L_{>x}^∘(s, ξ) = L(s, f; ξ) / L_{≤x}(s, ξ)`. -/
noncomputable def modelEulerTail (f : HolomorphicNewform) (S : Finset ℕ) (eta xi : ℕ → ℂ)
    (x : ℝ) (s : ℂ) : ℂ :=
  modelL f S eta xi s / prefixEuler f S eta xi x s

/-- `σ = 1/2 + δ`. -/
noncomputable def modelSigma (D : ℝ) (j : ℕ) : ℝ := 1 / 2 + modelShift D j

/-- `M = ⌈log (b / v_*) / log 2⌉`. -/
noncomputable def bandCount (D : ℝ) (J : ℕ) : ℕ :=
  Nat.ceil (Real.log (bandTop / bandBottom D J) / Real.log 2)

/-- `𝔞 = 20000`. -/
def degreeGrowth : ℝ := 20000

/-- `𝔟 = 2000`. -/
def stopGrowth : ℝ := 2000

/-- `w_i = u_i / 2` for `i < M - 1`, and `w_{M-1} = v_*`, where `M` is the band count. -/
noncomputable def bandLower (D : ℝ) (J i : ℕ) : ℝ :=
  if i + 1 < bandCount D J then bandUpper i / 2 else bandBottom D J

/-- `𝔨 = 1600000000`. -/
def minDegree : ℕ := 1600000000

/-- `k_0 = 2 ⌈𝔞 ℓ⌉` and `k_{s+1} = 2 ⌈𝔞 log k_s⌉`. -/
noncomputable def blockDegree (D : ℝ) : ℕ → ℕ
  | 0 => 2 * Nat.ceil (degreeGrowth * logLogScale D)
  | s + 1 => 2 * Nat.ceil (degreeGrowth * Real.log (blockDegree D s))

/-- `Ω(n) = ∑_{p ∣ n} v_p(n)` for `n ≥ 1`, with `Ω(0) = 0`. -/
noncomputable def totalPrimeDegree (n : ℕ) : ℕ := n.factorization.sum (fun _ e => e)

/-- The literal Dirichlet convolution `(A * B)(n) = ∑_{u ∈ Icc 1 n, u ∣ n} A(u) B(n/u)` of
finitely supported sequences; the coefficient at `0` is `0`. -/
noncomputable def dirichletConvolution (A B : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (Finset.image₂ (· * ·) A.support B.support)
    (fun n => ∑ u ∈ (Finset.Icc 1 n).filter (· ∣ n), A u * B (n / u))
    (by
      intro n hn
      obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hu
      have hA : A u ≠ 0 := left_ne_zero_of_mul hne
      have hB : B (n / u) ≠ 0 := right_ne_zero_of_mul hne
      exact Finset.mem_image₂.mpr ⟨u, by simpa using hA, n / u, by simpa using hB,
        Nat.mul_div_cancel' hu.2⟩)

/-- `E_k(x) = ∑_{a=0}^k x^a / a!`. -/
noncomputable def taylorSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), x ^ a / (Nat.factorial a : ℝ)

/-- `ε₀ = e^{-𝔨/𝔞} / 1024`. -/
noncomputable def primeBudget : ℝ := Real.exp (-(minDegree : ℝ) / degreeGrowth) / 1024

/-- `Band(D, J, j, i)`: `D > e^e`, `J ≥ max(256, 2𝔨)`, `J ≤ j ≤ L/64`, `v_* < b` and `i < M`. -/
def ModelBandData (D : ℝ) (J j i : ℕ) : Prop :=
  D > Real.exp (Real.exp 1) ∧ J ≥ max 256 (2 * minDegree) ∧ J ≤ j ∧
    (j : ℝ) ≤ logScale D / 64 ∧ bandBottom D J < bandTop ∧ i < bandCount D J

/-- `K_i = 2 ⌈(𝔨 + 𝔟 log (2 + 𝒩_i)) / 2⌉`. -/
noncomputable def stopDegree (j i : ℕ) : ℕ :=
  2 * Nat.ceil (((minDegree : ℝ) + stopGrowth * Real.log (2 + (bandWork j i : ℝ))) / 2)

/-- `η = w_i / 1024`. -/
noncomputable def smallPrimeBudget (D : ℝ) (J i : ℕ) : ℝ := bandLower D J i / 1024

/-- The `a`-fold literal convolution power `A^{*a}`; the exponent `0` gives the unit sequence
supported at `1`. -/
noncomputable def literalPower (A : ℕ →₀ ℂ) : ℕ → ℕ →₀ ℂ
  | 0 => Finsupp.single 1 1
  | a + 1 => dirichletConvolution (literalPower A a) A

/-- `E_k[A] = ∑_{a=0}^k A^{*a} / a!`, with convolution exponent `0` the unit sequence at `1`. -/
noncomputable def literalTaylor (k : ℕ) (A : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ∑ a ∈ Finset.range (k + 1), ((Nat.factorial a : ℂ)⁻¹) • literalPower A a

/-- The local value at a prime `p` and exponent `h` of the reciprocal coefficient:
`1, -λ_f(p), 1, 0` for `h = 0, 1, 2, ≥ 3`. -/
noncomputable def reciprocalLocalCoeff (f : HolomorphicNewform) (p h : ℕ) : ℂ :=
  match h with
  | 0 => 1
  | 1 => -(normalizedHeckeCoeff f p : ℂ)
  | 2 => 1
  | _ + 3 => 0

open scoped Classical in
/-- `μ_f^{(S)}(n)`: the multiplicative sequence, zero on indices divisible by a prime of `S`
(and at `0`), whose factors outside `S` at the prime `p` have values `1, -λ_f(p), 1, 0` at
exponents `0, 1, 2, h ≥ 3`. -/
noncomputable def reciprocalCoeff (f : HolomorphicNewform) (S : Finset ℕ) (n : ℕ) : ℂ :=
  if n = 0 ∨ ∃ p ∈ S, p ∣ n then 0
  else ∏ p ∈ n.primeFactors, reciprocalLocalCoeff f p (n.factorization p)

/-- `c₀* = ε₀ e^{-(𝔨+2)/𝔞}`. -/
noncomputable def endpointConstant : ℝ :=
  primeBudget * Real.exp (-((minDegree : ℝ) + 2) / degreeGrowth)

/-- `R_i`: the least `s ≥ 0` with `k_s ≤ K_i`, and `0` if there is no such `s`
(the junk value of `sInf ∅`). The retained indices are `Finset.range (R_i)`. -/
noncomputable def retainedCount (D : ℝ) (j i : ℕ) : ℕ :=
  sInf {s : ℕ | blockDegree D s ≤ stopDegree j i}

/-- `z_s = D^{ε₀ w_i / k_s²}` for `0 ≤ s < R_i`. -/
noncomputable def blockEndpoint (D : ℝ) (J i s : ℕ) : ℝ :=
  Real.rpow D (primeBudget * bandLower D J i / (blockDegree D s : ℝ) ^ 2)

/-- `y = (η L / (512 log (2 + L)))²`. -/
noncomputable def smallPrimeCutoff (D : ℝ) (J i : ℕ) : ℝ :=
  (smallPrimeBudget D J i * logScale D / (512 * Real.log (2 + logScale D))) ^ 2

/-- `n_y = ⌊η L / (2 log (2 + L))⌋`. -/
noncomputable def smallPrimeDegree (D : ℝ) (J i : ℕ) : ℕ :=
  Nat.floor (smallPrimeBudget D J i * logScale D / (2 * Real.log (2 + logScale D)))

open scoped Classical in
/-- `M_y`: the finitely supported sequence whose coefficient at `n` is `μ_f^{(S)}(n) n^{-σ}` when
every prime divisor of `n` lies outside `S` and is at most `y`, and `Ω(n) ≤ n_y`; all other
coefficients vanish. Such `n` satisfy `n ≤ (max 1 ⌊y⌋)^{n_y}`, so the sum below runs over a
finite range containing the whole support. -/
noncomputable def smallReciprocal (f : HolomorphicNewform) (S : Finset ℕ) (sigma y : ℝ)
    (ny : ℕ) : ℕ →₀ ℂ :=
  ∑ n ∈ (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter
      (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ S ∧ (p : ℝ) ≤ y) ∧ totalPrimeDegree n ≤ ny),
    Finsupp.single n (reciprocalCoeff f S n * (((n : ℝ) ^ (-sigma) : ℝ) : ℂ))

/-- `θ_i = ε₀ w_i / k_{max{R_i-1,0}}²`; natural subtraction gives the `max`, so `k₀` is used when
`R_i = 0`. -/
noncomputable def endpointExponent (D : ℝ) (J j i : ℕ) : ℝ :=
  primeBudget * bandLower D J i / (blockDegree D (retainedCount D j i - 1) : ℝ) ^ 2

open scoped Classical in
/-- `N_y`: the finitely supported sequence whose coefficient at `n` is `λ_f(n) n^{-σ}` when every
prime divisor of `n` lies outside `S` and is at most `y`, and `Ω(n) ≤ n_y`; all other coefficients
vanish. Such `n` satisfy `n ≤ (max 1 ⌊y⌋)^{n_y}`, so the sum runs over a finite range containing
the support. -/
noncomputable def smallNumerator (f : HolomorphicNewform) (S : Finset ℕ) (sigma y : ℝ)
    (ny : ℕ) : ℕ →₀ ℂ :=
  ∑ n ∈ (Finset.range ((max 1 (Nat.floor y)) ^ ny + 1)).filter
      (fun n => (∀ p : ℕ, p.Prime → p ∣ n → p ∉ S ∧ (p : ℝ) ≤ y) ∧ totalPrimeDegree n ≤ ny),
    Finsupp.single n ((normalizedHeckeCoeff f n : ℂ) * (((n : ℝ) ^ (-sigma) : ℝ) : ℂ))

open scoped Classical in
/-- `P_s`: the finitely supported sequence whose coefficient at a prime `p` is `λ_f(p) p^{-σ}`
when `p ∉ S`, `p > y` and `lower < p ≤ upper` (`lower = 1` for `s = 0`, otherwise
`lower = z_{s-1}`, `upper = z_s`); all other coefficients vanish. -/
noncomputable def blockPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y lower upper : ℝ) : ℕ →₀ ℂ :=
  ∑ p ∈ (Finset.range (Nat.floor upper + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper),
    Finsupp.single p ((normalizedHeckeCoeff f p : ℂ) * (((p : ℝ) ^ (-sigma) : ℝ) : ℂ))

/-- `b_{2,p} = 1 - λ_f(p)² / 2`. -/
noncomputable def quadraticLogCoeff (f : HolomorphicNewform) (p : ℕ) : ℝ :=
  1 - (normalizedHeckeCoeff f p) ^ 2 / 2

/-- `b_{3,p} = λ_f(p) - λ_f(p)³ / 3`. -/
noncomputable def cubicLogCoeff (f : HolomorphicNewform) (p : ℕ) : ℝ :=
  normalizedHeckeCoeff f p - (normalizedHeckeCoeff f p) ^ 3 / 3

/-- `E_S(σ) = Re (L_S(σ)⁻¹)`. -/
noncomputable def fixedReciprocal (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (sigma : ℝ) : ℝ :=
  Complex.re ((fixedEulerFactor f S eta (sigma : ℂ))⁻¹)

/-- `Z_i = D^{θ_i}`, with real power. -/
noncomputable def finalEndpoint (D : ℝ) (J j i : ℕ) : ℝ :=
  Real.rpow D (endpointExponent D J j i)

open scoped Classical in
/-- `A₂(σ; y, z) = ∑_{y < p ≤ z, p ∉ S} b_{2,p} p^{-2σ}`, over primes `p`. -/
noncomputable def quadraticDrift (f : HolomorphicNewform) (S : Finset ℕ) (sigma y z : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
    quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma))

open scoped Classical in
/-- `Q_{≤x}(s) = ∏_{p ≤ x, p ∉ S} Q_{f,p}(ξ_p p^{-s})`, over primes `p`. -/
noncomputable def smallReciprocalProduct (f : HolomorphicNewform) (S : Finset ℕ)
    (xi : ℕ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  ∏ p ∈ (Finset.range (Nat.floor x + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ (p : ℝ) ≤ x),
    (reciprocalLocalPolynomial f p).eval (xi p * (p : ℂ) ^ (-s))

open scoped Classical in
/-- `e₁ = -∑_{y < p ≤ z, p ∉ S} ∑_{h ≥ 4} (α_f(p)^h + β_f(p)^h) ξ_p^h p^{-hσ} / h`. -/
noncomputable def localLogRemainder (f : HolomorphicNewform) (S : Finset ℕ) (xi : ℕ → ℂ)
    (sigma y z : ℝ) : ℂ :=
  -∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
    ∑' h : ℕ, (satakeAlpha f p ^ (h + 4) + satakeBeta f p ^ (h + 4)) * xi p ^ (h + 4) *
      (p : ℂ) ^ (-(((h : ℂ) + 4) * (sigma : ℂ))) / ((h : ℂ) + 4)

/-- `𝒯 = ∏_{0 ≤ s < R} e^{P_s} E_{k_s}(-P_s)`. -/
noncomputable def blockRelative (R : ℕ) (k : ℕ → ℕ) (P : ℕ → ℝ) : ℝ :=
  ∏ s ∈ Finset.range R, Real.exp (P s) * taylorSum (k s) (-P s)

/-- `W_i^* = 1 + (j θ_i)⁻¹`. -/
noncomputable def tailLoss (D : ℝ) (J j i : ℕ) : ℝ :=
  1 + ((j : ℝ) * endpointExponent D J j i)⁻¹

/-- `C₂(σ; y, z) = exp (A₂(σ; y, z))`. -/
noncomputable def driftScalar (f : HolomorphicNewform) (S : Finset ℕ) (sigma y z : ℝ) : ℝ :=
  Real.exp (quadraticDrift f S sigma y z)

open scoped Classical in
/-- The literal polynomial
`W(σ; y, z) = -A₂(σ; y, z) + ∑_{y < p ≤ z, p ∉ S} (b_{2,p} p^{-2σ} X_p² + b_{3,p} p^{-3σ} X_p³)`,
as a finitely supported sequence; `X_p^h` is the sequence supported at the physical index `p^h`,
and the constant term sits at index `0`. -/
noncomputable def correctionPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (sigma y z : ℝ) : ℕ →₀ ℂ :=
  Finsupp.single 0 (-((quadraticDrift f S sigma y z : ℝ) : ℂ)) +
    ∑ p ∈ (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z),
      (Finsupp.single (p ^ 2)
          (((quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * sigma)) : ℝ)) : ℂ) +
        Finsupp.single (p ^ 3)
          (((cubicLogCoeff f p * (p : ℝ) ^ (-(3 * sigma)) : ℝ)) : ℂ))

/-- The coefficient of `z ^ j` in the binomial series `(1 + z) ^ (1/2)`, namely
`(1/2)(1/2 - 1)⋯(1/2 - j + 1) / j!`. -/
noncomputable def halfBinomial (j : ℕ) : ℂ :=
  (∏ k ∈ Finset.range j, ((1 / 2 : ℂ) - k)) / (j.factorial : ℂ)

/-- The coefficient of `z ^ h` in `(1 - α z)^{1/2} (1 - β z)^{1/2}`, both factors expanded by the
binomial series with constant coefficient `1`. -/
noncomputable def halfReciprocalLocalCoeff (f : HolomorphicNewform) (p h : ℕ) : ℂ :=
  ∑ ij ∈ Finset.antidiagonal h,
    (halfBinomial ij.1 * (-satakeAlpha f p) ^ ij.1) * (halfBinomial ij.2 * (-satakeBeta f p) ^ ij.2)

open scoped Classical in
/-- `μ_{f,1/2}^{(S)}(n)`: multiplicative, supported on `(n, ∏_{p ∈ S} p) = 1`, with
`∑_h μ(p^h) z^h = (1 - α_f(p) z)^{1/2} (1 - β_f(p) z)^{1/2}` for primes `p ∉ S`
(and `μ(0) = 0`). -/
noncomputable def halfReciprocalCoeff (f : HolomorphicNewform) (S : Finset ℕ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ Nat.Coprime n (∏ p ∈ S, p) then
    ∏ p ∈ n.primeFactors, halfReciprocalLocalCoeff f p (n.factorization p)
  else 0

/-- Moves the constant term of a finitely supported sequence from the junk index `0` to the
unit index `1` of the literal Dirichlet convolution algebra, where the unit sequence is supported
(`literalPower A 0 = single 1 1`). The correction polynomial `W` stores its constant term `-A₂`
at index `0`; for convolution purposes it must be read at index `1`. -/
noncomputable def constantAtUnit (A : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  Finsupp.single 1 (A 0) + A.erase 0

/-- The ordered literal convolution product `∏*_{s < R} F s`, started from the unit sequence at
`1`. -/
noncomputable def dirichletConvolutionProd (R : ℕ) (F : ℕ → ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  (List.range R).foldl (fun acc s => dirichletConvolution acc (F s)) (Finsupp.single 1 1)

/-- Lower endpoint of the `s`-th prime block: `1` for `s = 0`, and `z_{s-1}` otherwise. -/
noncomputable def blockLowerEndpoint (D : ℝ) (J i s : ℕ) : ℝ :=
  if s = 0 then 1 else blockEndpoint D J i (s - 1)

/-- The product `∏*_{0 ≤ s < R_i} E_{k_s}[ε P_s]` over the retained blocks, with `ε = ±1` given by
`sgn`. -/
noncomputable def retainedBlockTaylorProduct (f : HolomorphicNewform) (S : Finset ℕ)
    (D : ℝ) (J j i : ℕ) (sgn : ℂ) : ℕ →₀ ℂ :=
  dirichletConvolutionProd (retainedCount D j i) fun s =>
    literalTaylor (blockDegree D s)
      (sgn • blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s))

/-- `B_i = E_S(σ) C₂ M_y * E₂[W] * ∏*_{0 ≤ s < R_i} E_{k_s}[-P_s]`. Here `σ = 1/2 + δ`,
`y` is the small-prime cutoff, `n_y` the small degree, and `W = W(σ; y, Z_i)` with `Z_i` the final
endpoint. -/
noncomputable def auxiliaryPolynomial (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (J j i : ℕ) : ℕ →₀ ℂ :=
  (((fixedReciprocal f S eta (modelSigma D j) *
      driftScalar f S (modelSigma D j) (smallPrimeCutoff D J i) (finalEndpoint D J j i) : ℝ)
      : ℂ)) •
    dirichletConvolution
      (dirichletConvolution
        (smallReciprocal f S (modelSigma D j) (smallPrimeCutoff D J i) (smallPrimeDegree D J i))
        (literalTaylor 2
          (constantAtUnit
            (correctionPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
              (finalEndpoint D J j i)))))
      (retainedBlockTaylorProduct f S D J j i (-1))

/-- `V_i = 2 E_S(σ)⁻¹ C₂⁻¹ N_y * E₂[-W] * ∏*_{0 ≤ s < R_i} E_{k_s}[P_s]`. -/
noncomputable def companionPolynomial (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (J j i : ℕ) : ℕ →₀ ℂ :=
  (((2 * (fixedReciprocal f S eta (modelSigma D j))⁻¹ *
      (driftScalar f S (modelSigma D j) (smallPrimeCutoff D J i) (finalEndpoint D J j i))⁻¹ : ℝ)
      : ℂ)) •
    dirichletConvolution
      (dirichletConvolution
        (smallNumerator f S (modelSigma D j) (smallPrimeCutoff D J i) (smallPrimeDegree D J i))
        (literalTaylor 2
          (-constantAtUnit
            (correctionPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
              (finalEndpoint D J j i)))))
      (retainedBlockTaylorProduct f S D J j i 1)

/-- `𝒞 = (M_y / Q_{≤y}) E₂(W) e^{-W - e₁}`. -/
noncomputable def localRelative (My Qy W e1 : ℂ) : ℂ :=
  My / Qy * (1 + W + W ^ 2 / 2) * Complex.exp (-W - e1)

/-- `ℛ = 𝒯 𝒞`: the auxiliary relative factor, product of the block factor `T` and the local
relative factor `C`. -/
noncomputable def auxiliaryRelative (T C : ℂ) : ℂ := T * C

end AnalyticRankExpDecay
