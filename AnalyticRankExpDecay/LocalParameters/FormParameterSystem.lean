module

public import AnalyticRankExpDecay.SymmetricSquare.Defs
public import AnalyticRankExpDecay.SymmetricSquare.Imprimitive

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Five
import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Three
import AnalyticRankExpDecay.Shimura.Entire
import AnalyticRankExpDecay.SymmetricSquare.LocalExact
import AnalyticRankExpDecay.SymmetricSquare.LocalGood
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.Pole
import Mathlib.Tactic.Lemma
public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Parameter
import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Two

/-!
# A parameter system with the symmetric-square properties

At every prime `p` there is a two-dimensional Weil–Deligne parameter of `ℚ_p` with determinant `1`
whose symmetric square has no inertia invariants (`exists_isSqTrivialParameter`). The
constructions are explicit: a wild dihedral parameter for `p ≥ 5`, and special constructions at
`p = 3` and `p = 2` (directory `TrivialSymSquare`). With them, the system `Φ₁` of
`TrivialSymSquare/Parameter.lean` (which uses such a parameter at the primes `p² ∣ q_g`) has the
symmetric-square properties `HasSymSquareProperties`:

* at `p² ∣ q_g` its symmetric-square local polynomial is `1`, so it is real and has no zero in the
  open unit disc;
* its symmetric-square Euler product has an entire continuation, by Shimura's integral
  (`Shimura.exists_isSymmetricSquareContinuationOf`);
* it satisfies the convexity bound (`Shimura.exists_norm_symmetricSquareLOf_le`, from the
  Rankin–Selberg bound on the left line and Phragmén–Lindelöf).

Hence the chosen system `formParameterSystem` has these properties too, and the file ends with
the derived statements about `L(s, sym² g)` and `L(s, g × g)` that the development uses, stated in
the namespace `AnalyticRankExpDecay.RamanujanPetersson`, so that they apply as `hRP.name`.

## Main results

* `LocalParameters.exists_isSqTrivialParameter`: a parameter with trivial symmetric square at
  every prime.
* `LocalParameters.hasSymSquareProperties_Φ₁`: `Φ₁` has the properties `HasSymSquareProperties`.
* `RamanujanPetersson.exists_isSymmetricSquareContinuation`,
  `RamanujanPetersson.exists_tendsto_sub_one_mul_rankinL`,
  `RamanujanPetersson.exists_norm_symmetricSquareL_le`,
  `RamanujanPetersson.im_coeff_symSquareLocalPolynomial_formParameter`,
  `RamanujanPetersson.eval_symSquareLocalPolynomial_formParameter_ne_zero`: the properties of
  `L(s, sym² g)` and `L(s, g × g)` used later.

## References

* C. J. Bushnell, G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, Berlin, 2006.
* S. Gelbart, H. Jacquet, *A relation between automorphic representations of GL(2) and GL(3)*, Ann.
  Sci. École Norm. Sup. (4) 11 (1978), 471–542.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

/-- **A parameter with trivial symmetric square at every odd prime.** -/
theorem sqTrivialParameter_exists_of_ne_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∃ ρ : PadicLocalParameter p 2, IsSqTrivialParameter ρ := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h3 : p = 3
  · subst h3
    exact AtThree.sqTrivialParameter_exists_three
  · have h5 : 5 ≤ p := by
      have := hp.two_le
      have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    exact Cyclo.sqTrivialParameter_exists_of_five_le h5

/-- **A parameter with trivial symmetric square** (Bushnell–Henniart, for odd `p` and for
`p = 2`): at every prime `p` there is a two-dimensional parameter with determinant one and no
inertia invariants on `V` and on `Sym² V`. -/
theorem exists_isSqTrivialParameter (p : ℕ) [hp : Fact p.Prime] :
    ∃ ρ : PadicLocalParameter p 2, IsSqTrivialParameter ρ := by
  by_cases hp2 : p = 2
  · subst hp2; exact AtTwo.sqTrivialParameter_exists_two
  · exact sqTrivialParameter_exists_of_ne_two p hp.out hp2

lemma isSqTrivialParameter_sqTrivialParameter (p : ℕ) [Fact p.Prime] :
    IsSqTrivialParameter (sqTrivialParameter p) := by
  have h' := exists_isSqTrivialParameter p
  rw [sqTrivialParameter, dite_eq_left h']
  exact h'.choose_spec

/-- **`Φ₁` is trivial at `p² ∣ q`** (the form of `SymSquareTrivialAtSq`). -/
theorem symSquareTrivialAtSq_Φ₁ : SymSquareTrivialAtSq Φ₁ := by
  intro g p hp h2
  have : Fact p.Prime := ⟨hp⟩
  change (primeParameter₁ g p).symSquareLocalPolynomial (geometricFrobeniusLift p) = 1
  rw [primeParameter₁, ite_eq_left (show p ^ 2 ∣ level g from h2)]
  exact symSquareLocalPolynomial_of_symSquareInvariants_eq_bot _
    (isSqTrivialParameter_sqTrivialParameter p).2.2 _

/-- **`Φ₁` has the properties `HasSymSquareProperties`**. -/
theorem hasSymSquareProperties_Φ₁ (hRP : RamanujanPetersson) : HasSymSquareProperties Φ₁ := by
  have h1 : SymSquareTrivialAtSq Φ₁ := symSquareTrivialAtSq_Φ₁
  refine ⟨fun g p hp h2 i => ?_, fun g p hp h2 z _ => ?_,
    Shimura.exists_isSymmetricSquareContinuationOf hRP isFormParameterSystem_Φ₁ h1,
    Shimura.exists_norm_symmetricSquareLOf_le hRP isFormParameterSystem_Φ₁ h1⟩
  · rw [h1 g p hp h2, Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [h1 g p hp h2]
    simp

end AnalyticRankExpDecay.LocalParameters

namespace AnalyticRankExpDecay.RamanujanPetersson

open LocalParameters Filter Topology

/-- The chosen parameter system `formParameterSystem` has the properties
`HasSymSquareProperties`. -/
theorem hasSymSquareProperties_formParameterSystem (hRP : RamanujanPetersson) :
    HasSymSquareProperties formParameterSystem :=
  (formParameterSystem_spec ⟨Φ₁, isFormParameterSystem_Φ₁, hasSymSquareProperties_Φ₁ hRP⟩).2

/-- `L(·, sym² g)` is entire: the Euler product `∏_p L_p(s, sym² g)` of the actual local factors
has an entire continuation (Gelbart–Jacquet; Shimura). -/
theorem exists_isSymmetricSquareContinuation (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ f : ℂ → ℂ, IsSymmetricSquareContinuation g f :=
  hRP.hasSymSquareProperties_formParameterSystem.entire g

/-- The Rankin–Selberg pole (Gelbart–Jacquet, Theorem (2.2)(4)): `L(·, g × g)` has a simple pole at
`s = 1`, i.e. `(s - 1) L(s, g × g)` tends to a nonzero limit as `s → 1`. -/
theorem exists_tendsto_sub_one_mul_rankinL (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℂ => (s - 1) * rankinL g s) (𝓝[≠] 1) (𝓝 c) :=
  AnalyticRankExpDecay.rankinPole_of_entire hRP isFormParameterSystem_formParameterSystem
    hRP.hasSymSquareProperties_formParameterSystem.localRoots
    hRP.hasSymSquareProperties_formParameterSystem.entire g

/-- The convexity bound `|L(σ+it, sym² g)| ≪_η (1+|t|)^{3(1-σ)/2+η}` on `0 ≤ σ ≤ 1`. -/
theorem exists_norm_symmetricSquareL_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖symmetricSquareLOf formParameterSystem g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η) :=
  hRP.hasSymSquareProperties_formParameterSystem.convexity g η hη

/-- The symmetric-square local polynomials of `ρ_{g,p}` have real coefficients (by the local Rankin
comparison, they are the local polynomials of the self-dual Gelbart–Jacquet lift). -/
theorem im_coeff_symSquareLocalPolynomial_formParameter (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime) (i : ℕ) :
    haveI : Fact p.Prime := ⟨hp⟩
    (((formParameter g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).coeff i).im = 0 := by
  have hΦ := isFormParameterSystem_formParameterSystem
  by_cases h1 : p ∣ level g
  · by_cases h2 : p ^ 2 ∣ level g
    · exact hRP.hasSymSquareProperties_formParameterSystem.localReal g p hp h2 i
    · exact AnalyticRankExpDecay.symSquareLocalReal_exact hΦ g hp h1 h2 i
  · exact AnalyticRankExpDecay.symSquareLocalReal_good hΦ g hp h1 i

/-- The symmetric-square local root parameters of `ρ_{g,p}` have modulus at most one: the
polynomial `det(1 - X Sym²ρ_{g,p}(Frob) | (Sym² V)^{I} ∩ ker N)` has no zero in the open unit
disc. -/
theorem eval_symSquareLocalPolynomial_formParameter_ne_zero (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : ‖z‖ < 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((formParameter g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0 := by
  have hΦ := isFormParameterSystem_formParameterSystem
  by_cases h1 : p ∣ level g
  · by_cases h2 : p ^ 2 ∣ level g
    · exact hRP.hasSymSquareProperties_formParameterSystem.localRoots g p hp h2 z hz
    · exact AnalyticRankExpDecay.symSquareLocalRoots_exact hΦ g hp h1 h2 z hz
  · exact AnalyticRankExpDecay.symSquareLocalRoots_good hRP hΦ g hp h1 z hz

end AnalyticRankExpDecay.RamanujanPetersson
