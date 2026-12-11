module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

/-!
# Definitions for the full square

The objects of the full-square step: the smooth logarithmic cutoff `ψ_log`, its density
`ρ₀ = -ψ_log'` and the transform `F(z) = ∫_{1/2}^1 ρ₀(u) e^{uz} du`, the half-reciprocal polynomial
`P_X(σ)` of length `X = D^{1/256}`, the full square `M_full = P_X(σ)²`, its value at a quadratic
character, and the set of discriminants where that value is large.

## Main definitions

* `logCutoff`: the smooth cutoff `ψ_log`, equal to `1` below `1/2` and to `0` above `1`.
* `cutoffDensity`, `cutoffTransform`, `cutoffKernel`: `ρ₀`, `F` and `𝒦_X(w) = F(w log X) / w`.
* `halfReciprocalPolynomial`: `P_X(σ)`, the cut-off half power of the reciprocal Euler product.
* `fullSquare`, `fullSquareCharacterValue`: `M_full` and `M_full(χ_Δ)`.
* `fullCapSet`: the discriminants with `M_full(χ_Δ) > L³ e^{j/100}`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The smooth bump `u ↦ exp (-1 / ((u - 1/2)(1 - u)))` on `(1/2, 1)`, and `0` elsewhere
(endpoint values are zero). -/
noncomputable def logCutoffBump (u : ℝ) : ℝ :=
  if 1 / 2 < u ∧ u < 1 then Real.exp (-1 / ((u - 1 / 2) * (1 - u))) else 0

/-- The logarithmic cutoff `ψ_log(x) = (∫_{max(x,1/2)}^1 bump) / (∫_{1/2}^1 bump)` for `x < 1`,
and `ψ_log(x) = 0` for `x ≥ 1`. -/
noncomputable def logCutoff (x : ℝ) : ℝ :=
  if x < 1 then
    (∫ u in (max x (1 / 2))..1, logCutoffBump u) / ∫ u in (1 / 2 : ℝ)..1, logCutoffBump u
  else 0

/-- `X = D^{1/256}`. -/
noncomputable def fullLength (D : ℝ) : ℝ := Real.rpow D (1 / 256)

/-- `ρ₀(u) = -ψ_log'(u)`. -/
noncomputable def cutoffDensity (u : ℝ) : ℝ := -deriv logCutoff u

open scoped Classical in
/-- `P_X(σ)`: for a positive integer `n < X` the coefficient is
`E_S(σ)^{1/2} μ_{f,1/2}^{(S)}(n) n^{-σ} ψ_log(log n / log X)`; all other coefficients vanish. -/
noncomputable def halfReciprocalPolynomial (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (sigma X : ℝ) : ℕ →₀ ℂ :=
  ∑ n ∈ (Finset.Ico 1 (Nat.ceil X)).filter (fun n : ℕ => (n : ℝ) < X),
    Finsupp.single n
      (((Real.sqrt (fixedReciprocal f S eta sigma) : ℝ) : ℂ) * halfReciprocalCoeff f S n *
        (((n : ℝ) ^ (-sigma) : ℝ) : ℂ) *
        ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ))

/-- `F(z) = ∫_{1/2}^1 ρ₀(u) e^{uz} du`, the transform of the cutoff density. -/
noncomputable def cutoffTransform (z : ℂ) : ℂ :=
  ∫ u in (1 / 2 : ℝ)..1, (cutoffDensity u : ℂ) * Complex.exp ((u : ℂ) * z)

/-- `M_full = P_X(σ) * P_X(σ)` with `X = D^{1/256}` and `σ = 1/2 + δ`. -/
noncomputable def fullSquare (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (j : ℕ) : ℕ →₀ ℂ :=
  dirichletConvolution
    (halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D))
    (halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D))

/-- `𝒦_X(w) = F(w log X) / w`, where `F` is `cutoffTransform` (intended for `X > 1`). -/
noncomputable def cutoffKernel (X : ℝ) (w : ℂ) : ℂ :=
  cutoffTransform (w * (Real.log X : ℂ)) / w

/-- The value `M_full(χ_Δ) = ∑_n M_full(n) χ_Δ(n)` of the full square polynomial
`fullSquare f S η D j` at the quadratic character `χ_Δ`, as a real number (the real part of
the finite polynomial evaluation). -/
noncomputable def fullSquareCharacterValue (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (D : ℝ) (j : ℕ) (Delta : ℤ) : ℝ :=
  (finitePolynomialEval (fullSquare f S eta D j) (fun n : ℕ => quadraticCharacter Delta (n : ℤ))).re

/-- `ℰ_F = {Δ ∈ ℐ_{f,s₀,a}(D,c) : M_full(χ_Δ) > L³ e^{j/100}}` with `L = log D`. -/
noncomputable def fullCapSet (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (sgn a : ℤ) (D c : ℝ) (j : ℕ) : Finset ℤ := by
  classical
  exact (fixedWeightedClass f sgn a D c).filter
    (fun Delta => (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
      fullSquareCharacterValue f S eta D j Delta)

end AnalyticRankExpDecay
