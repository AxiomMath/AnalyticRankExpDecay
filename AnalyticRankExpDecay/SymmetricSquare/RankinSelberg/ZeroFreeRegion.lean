module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.SymmetricSquare.Defs
public import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.EulerProduct

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.SymmetricSquare.LocalExact
import AnalyticRankExpDecay.SymmetricSquare.LocalGood
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ExceptionalZero
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.Pole
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ReciprocalBound

/-!
# The Rankin–Selberg zero-free region

Two zero-free-region statements on `L(s, g × g) = ζ(s) L(s, sym² g)`: a zero-free region with a
reciprocal bound at height `|t| ≥ 1` (`RamanujanPetersson.exists_rankinL_ne_zero_inv_uniformBound`),
and at most one exceptional zero, real and below `1`
(`RamanujanPetersson.exists_rankinL_eq_zero_unique`).

The proofs (`AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ReciprocalBound` and
`AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ExceptionalZero`) need a `SymSquareBase Φ`: real local
coefficients and no local roots in the unit disc at every prime, an entire continuation, the
convexity bound and the pole at `1`. `HasSymSquareProperties` gives the local properties only at
primes `p² ∣ q_g`; at the other primes they hold for every parameter system
(`symSquareLocalReal_good`, `symSquareLocalReal_exact` and their `Roots` analogues), and the pole is
`rankinPole_of_entire`. `symSquareBase_of` assembles these pieces.

## Main results

* `AnalyticRankExpDecay.RankinSelberg.symSquareBase_of`: `SymSquareBase Φ` from the local properties at
  `p² ∣ q_g`, the entire continuation and the convexity bound.
* `AnalyticRankExpDecay.RankinSelberg.exists_ne_zero_inv_uniformBound_of_components`,
  `AnalyticRankExpDecay.RankinSelberg.exists_eq_zero_unique_of_components`: the two bounds for every
  parameter system with these components.
* `AnalyticRankExpDecay.RamanujanPetersson.exists_rankinL_ne_zero_inv_uniformBound`,
  `AnalyticRankExpDecay.RamanujanPetersson.exists_rankinL_eq_zero_unique`: the two bounds for the chosen
  parameter system.

## References

* P. Humphries, *Standard zero-free regions for Rankin–Selberg L-functions via sieve theory*, with
  an appendix by F. Brumley, Math. Z. 292 (2019), 1105–1122, Theorem 1.9 and Theorem A.1.
* P. Humphries, J. Thorner, *Towards a GL_n variant of the Hoheisel phenomenon*, Trans. Amer. Math.
  Soc. 375 (2022), 1801–1824, arXiv:2004.09488, Theorem 2.1.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

namespace RankinSelberg

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-- `SymSquareBase Φ` from the local properties at `p² ∣ q_g`, the entire continuation and the
convexity bound of a parameter system. -/
theorem symSquareBase_of (hRP : RamanujanPetersson) (hΦ : IsFormParameterSystem Φ)
    (hReal : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (i : ℕ),
      haveI : Fact p.Prime := ⟨hp⟩
      (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).coeff i).im = 0)
    (hRoots : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (z : ℂ),
      ‖z‖ < 1 →
      haveI : Fact p.Prime := ⟨hp⟩
      ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0)
    (hEnt : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f)
    (hConv : ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
        ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)) :
    SymSquareBase Φ where
  localReal := by
    intro g p hp i
    by_cases h1 : p ∣ level g
    · by_cases h2 : p ^ 2 ∣ level g
      · exact hReal g p hp h2 i
      · exact symSquareLocalReal_exact hΦ g hp h1 h2 i
    · exact symSquareLocalReal_good hΦ g hp h1 i
  localRoots := by
    intro g p hp z hz
    by_cases h1 : p ∣ level g
    · by_cases h2 : p ^ 2 ∣ level g
      · exact hRoots g p hp h2 z hz
      · exact symSquareLocalRoots_exact hΦ g hp h1 h2 z hz
    · exact symSquareLocalRoots_good hRP hΦ g hp h1 z hz
  entire := hEnt
  convexity := hConv
  rankinPole := fun g => rankinPole_of_entire hRP hΦ hRoots hEnt g

/-- **At most one exceptional zero** of `ζ(s) L(s, sym² g)` near `Re s = 1`, real and below one,
for every parameter system with the components `localReal`, `localRoots`, `entire`, `convexity`
(Humphries–Thorner, Theorem 2.1(1), `n = 2`, `F = ℚ`). -/
theorem exists_eq_zero_unique_of_components (hRP : RamanujanPetersson)
    (hΦ : IsFormParameterSystem Φ)
    (hReal : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (i : ℕ),
      haveI : Fact p.Prime := ⟨hp⟩
      (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).coeff i).im = 0)
    (hRoots : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (z : ℂ),
      ‖z‖ < 1 →
      haveI : Fact p.Prime := ⟨hp⟩
      ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0)
    (hEnt : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f)
    (hConv : ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
        ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)) :
    ∀ g : HolomorphicNewform, ∃ b : ℝ, 0 < b ∧
      ∀ s₁ s₂ : ℂ, 1 - b / Real.log (3 + |s₁.im|) ≤ s₁.re →
        1 - b / Real.log (3 + |s₂.im|) ≤ s₂.re →
        riemannZeta s₁ * symmetricSquareLOf Φ g s₁ = 0 →
        riemannZeta s₂ * symmetricSquareLOf Φ g s₂ = 0 → s₁ = s₂ ∧ s₁.im = 0 ∧ s₁.re < 1 :=
  exists_eq_zero_unique_of_symSquareBase hΦ (symSquareBase_of hRP hΦ hReal hRoots hEnt hConv)
    hRP

/-- **The zero-free region and reciprocal bound at height `|t| ≥ 1`** for
`ζ(s) L(s, sym² g)`, for every parameter system with the components `localReal`, `localRoots`,
`entire`, `convexity`. -/
theorem exists_ne_zero_inv_uniformBound_of_components (hRP : RamanujanPetersson)
    (hΦ : IsFormParameterSystem Φ)
    (hReal : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (i : ℕ),
      haveI : Fact p.Prime := ⟨hp⟩
      (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).coeff i).im = 0)
    (hRoots : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (z : ℂ),
      ‖z‖ < 1 →
      haveI : Fact p.Prime := ⟨hp⟩
      ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0)
    (hEnt : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f)
    (hConv : ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
        ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)) :
    ∀ g : HolomorphicNewform, ∃ b : ℝ, 0 < b ∧
      (∀ σ t : ℝ, 1 ≤ |t| → 1 - b / Real.log (3 + |t|) ≤ σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
          symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      UniformBound {z : ℝ × ℝ | 1 ≤ |z.2| ∧ 1 - b / Real.log (3 + |z.2|) ≤ z.1}
        (fun z : ℝ × ℝ => (riemannZeta ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) *
          symmetricSquareLOf Φ g ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹)
        (fun z : ℝ × ℝ => Real.log (3 + |z.2|)) :=
  exists_ne_zero_inv_uniformBound_of_symSquareBase hΦ
    (symSquareBase_of hRP hΦ hReal hRoots hEnt hConv) hRP

end RankinSelberg

namespace RamanujanPetersson

/-- **The Rankin–Selberg zero-free region** (Humphries, Theorem 1.9, (1.10)–(1.11)): there is
`b > 0` such that for `|t| ≥ 1` and `σ ≥ 1 - b / log(3+|t|)`, `L(σ+it, g × g) ≠ 0` and
`|L(σ+it, g × g)|⁻¹ ≪_g log(3+|t|)`. -/
theorem exists_rankinL_ne_zero_inv_uniformBound (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) :
    ∃ b : ℝ, 0 < b ∧
      (∀ σ t : ℝ, 1 ≤ |t| → 1 - b / Real.log (3 + |t|) ≤ σ →
        rankinL g ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      UniformBound {z : ℝ × ℝ | 1 ≤ |z.2| ∧ 1 - b / Real.log (3 + |z.2|) ≤ z.1}
        (fun z : ℝ × ℝ => (rankinL g ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹)
        (fun z : ℝ × ℝ => Real.log (3 + |z.2|)) :=
  RankinSelberg.exists_ne_zero_inv_uniformBound_of_components hRP
    LocalParameters.isFormParameterSystem_formParameterSystem
    hRP.hasSymSquareProperties_formParameterSystem.localReal
    hRP.hasSymSquareProperties_formParameterSystem.localRoots
    hRP.hasSymSquareProperties_formParameterSystem.entire
    hRP.hasSymSquareProperties_formParameterSystem.convexity g

/-- **At most one exceptional zero** of `L(·, g × g)` (Brumley, appendix to Humphries, Theorem
A.1): there is `b > 0` such that the region `σ ≥ 1 - b / log(3+|t|)` contains at most one zero of
`L(·, g × g)`, which if present is real and strictly less than one. -/
theorem exists_rankinL_eq_zero_unique (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ b : ℝ, 0 < b ∧
      ∀ s₁ s₂ : ℂ, 1 - b / Real.log (3 + |s₁.im|) ≤ s₁.re →
        1 - b / Real.log (3 + |s₂.im|) ≤ s₂.re →
        rankinL g s₁ = 0 → rankinL g s₂ = 0 → s₁ = s₂ ∧ s₁.im = 0 ∧ s₁.re < 1 :=
  RankinSelberg.exists_eq_zero_unique_of_components hRP
    LocalParameters.isFormParameterSystem_formParameterSystem
    hRP.hasSymSquareProperties_formParameterSystem.localReal
    hRP.hasSymSquareProperties_formParameterSystem.localRoots
    hRP.hasSymSquareProperties_formParameterSystem.entire
    hRP.hasSymSquareProperties_formParameterSystem.convexity g

end RamanujanPetersson

end AnalyticRankExpDecay

end
