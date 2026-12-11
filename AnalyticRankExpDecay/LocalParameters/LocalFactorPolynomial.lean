module

public import AnalyticRankExpDecay.LocalParameters.Defs

import AnalyticRankExpDecay.LocalParameters.Explicit
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The local factor formulas of the chosen parameter system

For every primitive form `g` and every prime `p`, the local polynomial
`det(1 - X ρ_{g,p}(Frob) | V^{I} ∩ ker N)` of `formParameter g (.prime p hp)` at the chosen
geometric Frobenius lift is `Q_{g,p} = 1 - λ_g(p) X + 1_{p ∤ q} X²`.

This is part of the definition of a parameter of `g`: `IsFormParameter g (.prime p hp) ρ` requires,
at every prime `p`, that `ρ.localFactorPolynomial w = reciprocalLocalPolynomial g p` for every `w`
of Frobenius degree `-1`. So the formula follows from `isFormParameterSystem_formParameterSystem`
(`Explicit.lean`) once one knows that `geometricFrobeniusLift p` has Frobenius degree `-1`
(`geometricFrobeniusLift_hasFrobeniusDegree`, `GeometricFrobenius.lean`). The values of `λ_g(p)`
at the primes dividing the level are in `NewForms/LocalFactor.lean`.

## Main results

* `localFactorPolynomial_formParameter`: the local polynomial of `ρ_{g,p}` is `Q_{g,p}`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

/-- The local polynomial of `ρ_{g,p}` is `Q_{g,p}` (Atkin–Li; Iwaniec–Kowalski, Chapter 14): the
chosen system `formParameterSystem` is a parameter system
(`LocalParameters.isFormParameterSystem_formParameterSystem`). -/
theorem localFactorPolynomial_formParameter (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime) :
    haveI : Fact p.Prime := ⟨hp⟩
    (formParameter g (.prime p hp) : PadicLocalParameter p 2).localFactorPolynomial
      (geometricFrobeniusLift p) = reciprocalLocalPolynomial g p := by
  have : Fact p.Prime := ⟨hp⟩
  exact (LocalParameters.isFormParameterSystem_formParameterSystem g (.prime p hp)).2 _
    geometricFrobeniusLift_hasFrobeniusDegree

end AnalyticRankExpDecay
