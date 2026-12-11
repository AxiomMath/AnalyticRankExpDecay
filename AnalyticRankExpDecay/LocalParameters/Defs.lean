module

public import AnalyticRankExpDecay.Twists.Defs

public import Mathlib.Analysis.Quaternion
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Local Langlands parameters of primitive forms

The local parameters through which the symmetric-square `L`-function of a primitive form is
defined. At a prime `p`, a `d`-dimensional Weil–Deligne parameter is a Frobenius-semisimple
representation of the Weil group `W_{ℚ_p}` (the elements of `Gal(ℚ̄_p/ℚ_p)` acting on the residue
field `𝔽̄_p` as an integer power of Frobenius) together with a nilpotent monodromy operator; at the
real place it is a semisimple representation of `W_ℝ = ℂ^× ⊔ jℂ^×`, realised in the Hamilton
quaternions. A parameter system assigns to every primitive form `g` and place `v` a parameter of
`g` at `v` (`IsFormParameter`); the symmetric-square local factors and Euler product are formed
from the symmetric squares of these parameters, and `formParameter` is the parameter of a chosen
system with the symmetric-square properties `HasSymSquareProperties`.

## Main definitions

* `RationalPlace`: the places of `ℚ`, the real place and the primes.
* `weilGroup`, `PadicLocalParameter`: `W_{ℚ_p}` and its Weil–Deligne representations `(ρ, N)`.
* `realWeilGroup`, `RealLocalParameter`, `LocalParameter`: `W_ℝ`, its representations, and the
  parameters at an arbitrary place.
* `PadicLocalParameter.localFactorPolynomial`: `det(1 - Xρ(w) | V^I ∩ ker N)`.
* `PadicLocalParameter.symSquareLocalPolynomial`: the same for `Sym² ρ`, with monodromy
  `N ⊗ 1 + 1 ⊗ N`.
* `IsFormParameter`, `IsFormParameterSystem`: parameters of primitive forms.
* `symmetricSquareLocalFactorOf`, `symmetricSquareEulerProductOf`, `symmetricSquareLOf`: the
  symmetric-square `L`-function of a parameter system.
* `HasSymSquareProperties`, `formParameterSystem`, `formParameter`: the chosen parameter system.

## Main results

* `formParameterSystem_spec`: if some parameter system has the properties `HasSymSquareProperties`,
  so does `formParameterSystem`.
-/

@[expose] public section

open scoped Quaternion
open Filter Topology

namespace AnalyticRankExpDecay

/-- `Place_ℚ`: the disjoint union of the real place and the set of positive rational primes. -/
inductive RationalPlace : Type
  /-- the real (archimedean) place -/
  | real : RationalPlace
  /-- the `p`-adic place for a prime `p` -/
  | prime (p : ℕ) (hp : p.Prime) : RationalPlace
  deriving DecidableEq

/-! ### The Weil group of `ℚ_p` -/

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The absolute Galois group `Gal(ℚ̄_p / ℚ_p)` (with `ℚ̄_p` the algebraic closure of `ℚ_p`),
carrying the Krull topology. -/
abbrev PadicGalois : Type := AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]

/-- The valuation ring `𝒪` of `ℚ̄_p`: the elements integral over `ℤ_p`. -/
abbrev PadicIntegers : Type := integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])

/-- The maximal ideal of `𝒪 = PadicIntegers p`, written as the radical of `p 𝒪` (the unique
prime of `𝒪` over `p`); the residue field `𝒪 / 𝔪` is `𝔽̄_p`. -/
noncomputable def padicMaximalIdeal : Ideal (PadicIntegers p) :=
  (Ideal.span {(p : PadicIntegers p)}).radical

variable {p}

/-- The action of an element of the absolute Galois group on the integers `𝒪` of `ℚ̄_p`. -/
noncomputable def galoisOnIntegers (σ : PadicGalois p) (x : PadicIntegers p) :
    PadicIntegers p :=
  ⟨σ x.1, IsIntegral.map
    ((σ : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]).restrictScalars ℤ_[p]) x.2⟩

/-- `σ` acts on the residue field `𝒪 / 𝔪 = 𝔽̄_p` as `x ↦ x^(p^(b-a))`, in the form
`σ(x)^(p^a) ≡ x^(p^b) (mod 𝔪)` for all `x ∈ 𝒪`. -/
def FrobeniusRelation (σ : PadicGalois p) (a b : ℕ) : Prop :=
  ∀ x : PadicIntegers p,
    Ideal.Quotient.mk (padicMaximalIdeal p) (galoisOnIntegers σ x) ^ (p ^ a) =
      Ideal.Quotient.mk (padicMaximalIdeal p) x ^ (p ^ b)

/-- `σ` acts on the residue field `𝔽̄_p` as the `n`-th power of the arithmetic Frobenius
`x ↦ x^p`, for `n ∈ ℤ` (the exponent `n = b - a` is unique, as `𝔽̄_p` is infinite). -/
def HasFrobeniusDegree (σ : PadicGalois p) (n : ℤ) : Prop :=
  ∃ a b : ℕ, (b : ℤ) - a = n ∧ FrobeniusRelation σ a b

/-- `σ` acts trivially on the residue field `𝔽̄_p`, i.e. `σ` lies in the inertia subgroup. -/
def IsPadicInertia (σ : PadicGalois p) : Prop :=
  ∀ x : PadicIntegers p,
    Ideal.Quotient.mk (padicMaximalIdeal p) (galoisOnIntegers σ x) =
      Ideal.Quotient.mk (padicMaximalIdeal p) x

variable (p)

/-- The Weil group `W_{ℚ_p}`: the inverse image in `Gal(ℚ̄_p/ℚ_p)` of the integer powers of the
Frobenius of `Gal(𝔽̄_p/𝔽_p)`; i.e. the `σ` acting on the residue field `𝔽̄_p` as `x ↦ x^(p^n)`
for some `n ∈ ℤ`. -/
noncomputable def weilGroup : Subgroup (PadicGalois p) where
  carrier := {σ | ∃ a b : ℕ, FrobeniusRelation σ a b}
  one_mem' := ⟨0, 0, fun x => by simp [galoisOnIntegers]⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨a + c, d + b, fun x => ?_⟩
    have e : galoisOnIntegers (σ * τ) x = galoisOnIntegers σ (galoisOnIntegers τ x) := rfl
    set m := Ideal.Quotient.mk (padicMaximalIdeal p)
    calc m (galoisOnIntegers (σ * τ) x) ^ (p ^ (a + c))
        = (m (galoisOnIntegers σ (galoisOnIntegers τ x)) ^ (p ^ a)) ^ (p ^ c) := by
          rw [e, pow_add, pow_mul]
      _ = (m (galoisOnIntegers τ x) ^ (p ^ c)) ^ (p ^ b) := by
          rw [h, ← pow_mul, ← pow_mul, mul_comm]
      _ = m x ^ (p ^ (d + b)) := by
          rw [h', ← pow_mul, pow_add]
  inv_mem' := by
    rintro σ ⟨a, b, h⟩
    refine ⟨b, a, fun x => ?_⟩
    have h1 := h (galoisOnIntegers σ⁻¹ x)
    have e : galoisOnIntegers σ (galoisOnIntegers σ⁻¹ x) = x := by
      ext; simp [galoisOnIntegers]
    rw [e] at h1
    exact h1.symm

/-- A `d`-dimensional Weil–Deligne parameter at the finite place `p`: a Frobenius-semisimple
continuous representation `ρ : W_{ℚ_p} → GL_d(ℂ)` with finite inertia image, together with a
nilpotent `N ∈ M_d(ℂ)` such that `ρ(w) N ρ(w)⁻¹ = |w| N`, where `|w| = p^n` if `w` acts on the
residue field as the `n`-th power of the arithmetic Frobenius. (Continuity for the Weil topology
is expressed, given the finiteness of the inertia image, as: `ρ` is trivial on the inertia
elements lying in some open subgroup of the Galois group.) -/
structure PadicLocalParameter (d : ℕ) where
  /-- the representation of the Weil group -/
  rho : weilGroup p →* Matrix.GeneralLinearGroup (Fin d) ℂ
  /-- the nilpotent monodromy operator -/
  N : Matrix (Fin d) (Fin d) ℂ
  /-- the inertia image is finite -/
  inertia_image_finite :
    {A : Matrix.GeneralLinearGroup (Fin d) ℂ |
      ∃ w : weilGroup p, IsPadicInertia (w : PadicGalois p) ∧ rho w = A}.Finite
  /-- continuity: `ρ` is trivial on the inertia elements of some open subgroup -/
  continuous_inertia : ∃ U : OpenSubgroup (PadicGalois p),
    ∀ w : weilGroup p, IsPadicInertia (w : PadicGalois p) → (w : PadicGalois p) ∈ U → rho w = 1
  /-- Frobenius-semisimplicity: `ρ(Φ)` is semisimple for the lifts `Φ` of the Frobenius -/
  frobenius_semisimple : ∀ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) 1 →
    Module.End.IsSemisimple
      (Matrix.toLin' ((rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))
  /-- `N` is nilpotent -/
  nilpotent : IsNilpotent N
  /-- `ρ(w) N ρ(w)⁻¹ = |w| N` -/
  monodromy : ∀ (w : weilGroup p) (n : ℤ), HasFrobeniusDegree (w : PadicGalois p) n →
    ((rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * N *
        (((rho w)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      ((p : ℂ) ^ n) • N

end Padic

/-! ### The Weil group of `ℝ` -/

/-- The quaternion `i`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The Weil group `W_ℝ = ℂ^× ⊔ j ℂ^×` (with `j² = -1`, `j z j⁻¹ = z̄`), realised inside the unit
group of the Hamilton quaternions as the units commuting or anticommuting with `i`. -/
def realWeilGroup : Subgroup ℍ[ℝ]ˣ where
  carrier := {u | (u : ℍ[ℝ]) * quaternionI = quaternionI * u ∨
    (u : ℍ[ℝ]) * quaternionI = -(quaternionI * u)}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    rintro u v (hu | hu) (hv | hv)
    · left
      simp only [Units.val_mul]
      rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    · right
      simp only [Units.val_mul]
      rw [mul_assoc, hv, mul_neg, ← mul_assoc, hu, mul_assoc]
    · right
      simp only [Units.val_mul]
      rw [mul_assoc, hv, ← mul_assoc, hu, neg_mul, mul_assoc]
    · left
      simp only [Units.val_mul]
      rw [mul_assoc, hv, mul_neg, ← mul_assoc, hu, neg_mul, neg_neg, mul_assoc]
  inv_mem' := by
    rintro u hu
    have h1 : ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (u : ℍ[ℝ]) = 1 := by simp
    have h2 : (u : ℍ[ℝ]) * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 := by simp
    rcases hu with hu | hu
    · left
      calc ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * quaternionI
          = ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (quaternionI * (u * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))) := by
            rw [h2, mul_one]
        _ = ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((quaternionI * u) * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
            rw [mul_assoc]
        _ = quaternionI * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
            rw [← hu, ← mul_assoc, ← mul_assoc, h1, one_mul]
    · right
      calc ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * quaternionI
          = ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (quaternionI * (u * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]))) := by
            rw [h2, mul_one]
        _ = ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((quaternionI * u) * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
            rw [mul_assoc]
        _ = -(quaternionI * ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) := by
            have : quaternionI * (u : ℍ[ℝ]) = -((u : ℍ[ℝ]) * quaternionI) := by rw [hu, neg_neg]
            rw [this, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h1, one_mul]

/-- A `d`-dimensional semisimple continuous representation of `W_ℝ`: the topology on
`W_ℝ` is the subspace topology from the unit group of the quaternions, and semisimplicity means
that every invariant subspace has an invariant complement. -/
structure RealLocalParameter (d : ℕ) where
  /-- the representation of `W_ℝ` -/
  rho : realWeilGroup →* Matrix.GeneralLinearGroup (Fin d) ℂ
  /-- `ρ` is continuous -/
  continuous_rho : Continuous rho
  /-- semisimplicity: every invariant subspace has an invariant complement -/
  semisimple : ∀ V : Submodule ℂ (Fin d → ℂ),
    (∀ (w : realWeilGroup), ∀ v ∈ V,
      ((rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ).mulVec v ∈ V) →
    ∃ V' : Submodule ℂ (Fin d → ℂ), IsCompl V V' ∧
      ∀ (w : realWeilGroup), ∀ v ∈ V',
        ((rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ).mulVec v ∈ V'

/-- `Par(v, d)`: the type of `d`-dimensional local parameters at the place `v` of `ℚ`:
Weil–Deligne parameters at a finite place and semisimple continuous representations of `W_ℝ` at
the real place. -/
def LocalParameter : RationalPlace → ℕ → Type
  | .real, d => RealLocalParameter d
  | .prime p hp, d => haveI : Fact p.Prime := ⟨hp⟩; PadicLocalParameter p d

/-! ### The parameter of a primitive form -/

section FormParameter

/-- The subspace `V^{I} ∩ ker N` of a Weil–Deligne parameter at the prime `p`: the vectors killed
by the monodromy operator and fixed by every inertia element of the Weil group. -/
noncomputable def PadicLocalParameter.invariants {p : ℕ} [Fact p.Prime] {d : ℕ}
    (ρ : PadicLocalParameter p d) : Submodule ℂ (Fin d → ℂ) :=
  LinearMap.ker (Matrix.toLin' ρ.N) ⊓
    ⨅ (w : weilGroup p) (_ : IsPadicInertia (w : PadicGalois p)),
      LinearMap.ker (Matrix.toLin' ((ρ.rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - LinearMap.id)

open Classical in
/-- `det (1 - X · ρ(w) | V^{I} ∩ ker N)`, the local `L`-polynomial of `ρ` computed with the
element `w` of the Weil group (it is `0` if `w` does not preserve the invariants, which never
happens for elements of the Weil group). -/
noncomputable def PadicLocalParameter.localFactorPolynomial {p : ℕ} [Fact p.Prime] {d : ℕ}
    (ρ : PadicLocalParameter p d) (w : weilGroup p) : Polynomial ℂ :=
  if h : ∀ v ∈ ρ.invariants, Matrix.toLin' ((ρ.rho w : Matrix.GeneralLinearGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) v ∈ ρ.invariants then
    (LinearMap.charpoly (LinearMap.restrict (Matrix.toLin' ((ρ.rho w :
      Matrix.GeneralLinearGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) h)).reverse
  else 0

/-- `IsFormParameter g v ρ` says that the two-dimensional local parameter `ρ` at the place `v`
is a parameter of the primitive form `g` in the unitary normalization:

* at the real place, `ρ` restricted to `ℂ^×` is `χ ⊕ χ⁻¹` with `χ(z) = (z/|z|)^(k-1)`
  (the discrete series parameter of weight `k`);
* at a prime `p`, `det ρ = 1` (trivial central character) and, for a geometric Frobenius lift `w`,
  the local `L`-polynomial `det(1 - X ρ(w) | V^{I} ∩ ker N)` equals `1 - λ_g(p) X + 1_{p ∤ q} X²`,
  the reciprocal local Euler factor of `g` (the unramified Satake parameter at good primes,
  the Steinberg-type parameter at primes dividing the level exactly once). -/
def IsFormParameter (g : HolomorphicNewform) : (v : RationalPlace) → LocalParameter v 2 → Prop
  | .real, ρ =>
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ u : realWeilGroup,
      (u : ℍ[ℝ]ˣ).val.imJ = 0 → (u : ℍ[ℝ]ˣ).val.imK = 0 →
        (A : Matrix (Fin 2) (Fin 2) ℂ) *
            ((((ρ : RealLocalParameter 2).rho u : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ) *
            (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![
            (((⟨(u : ℍ[ℝ]ˣ).val.re, (u : ℍ[ℝ]ˣ).val.imI⟩ : ℂ) /
              ((‖(⟨(u : ℍ[ℝ]ˣ).val.re, (u : ℍ[ℝ]ˣ).val.imI⟩ : ℂ)‖ : ℝ) : ℂ)) ^ (weight g - 1)),
            ((((⟨(u : ℍ[ℝ]ˣ).val.re, (u : ℍ[ℝ]ˣ).val.imI⟩ : ℂ) /
              ((‖(⟨(u : ℍ[ℝ]ˣ).val.re, (u : ℍ[ℝ]ˣ).val.imI⟩ : ℂ)‖ : ℝ) : ℂ)) ^ (weight g - 1)))⁻¹]
  | .prime p hp, ρ =>
    haveI : Fact p.Prime := ⟨hp⟩
    (∀ w : weilGroup p, Matrix.det ((((ρ : PadicLocalParameter p 2).rho w :
        Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1) ∧
    ∀ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) (-1) →
      (ρ : PadicLocalParameter p 2).localFactorPolynomial w = reciprocalLocalPolynomial g p

/-- The trivial parameter at any place (the identity representation with zero monodromy); it
shows that the type of local parameters is nonempty. -/
noncomputable def trivialLocalParameter : (v : RationalPlace) → (d : ℕ) → LocalParameter v d
  | .real, d =>
    { rho := 1
      continuous_rho := continuous_const
      semisimple := fun V hV => by
        obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
        refine ⟨V', hV', fun w v hv => ?_⟩
        simpa using hv }
  | .prime p hp, d =>
    haveI : Fact p.Prime := ⟨hp⟩
    { rho := 1
      N := 0
      inertia_image_finite := by
        refine Set.Finite.subset (Set.finite_singleton 1) ?_
        rintro A ⟨w, _, rfl⟩
        simp
      continuous_inertia := ⟨⊤, fun w _ _ => by simp⟩
      frobenius_semisimple := fun w _ => by
        simp
      nilpotent := by simp
      monodromy := fun w n _ => by simp }

instance (v : RationalPlace) (d : ℕ) : Nonempty (LocalParameter v d) :=
  ⟨trivialLocalParameter v d⟩

/-! #### The symmetric square of a local parameter -/

/-- The space of symmetric tensors in `ℂ² ⊗ ℂ²`, i.e. `Sym² ℂ²`: the fixed vectors of the
swap of the two tensor factors. -/
noncomputable def symmetricTensors :
    Submodule ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  LinearMap.ker ((TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).toLinearMap - LinearMap.id)

/-- The action `A ⊗ A` of a `2 × 2` matrix on `ℂ² ⊗ ℂ²` (it preserves `Sym² ℂ²`). -/
noncomputable def tensorSquareAction (A : Matrix (Fin 2) (Fin 2) ℂ) :
    TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) →ₗ[ℂ] TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A)

/-- The monodromy operator `N ⊗ 1 + 1 ⊗ N` of the symmetric (tensor) square of the
Weil–Deligne parameter with monodromy `N` (it preserves `Sym² ℂ²`). -/
noncomputable def tensorSquareMonodromy (N : Matrix (Fin 2) (Fin 2) ℂ) :
    TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) →ₗ[ℂ] TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  TensorProduct.map (Matrix.toLin' N) LinearMap.id +
    TensorProduct.map LinearMap.id (Matrix.toLin' N)

/-- The subspace `(Sym² V)^{I} ∩ ker N_{Sym²}` of the symmetric square of a two-dimensional
Weil–Deligne parameter at `p`: the symmetric tensors killed by the monodromy operator
`N ⊗ 1 + 1 ⊗ N` and fixed by `ρ(w) ⊗ ρ(w)` for every inertia element `w` of the Weil group. -/
noncomputable def PadicLocalParameter.symSquareInvariants {p : ℕ} [Fact p.Prime]
    (ρ : PadicLocalParameter p 2) :
    Submodule ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  symmetricTensors ⊓ LinearMap.ker (tensorSquareMonodromy ρ.N) ⊓
    ⨅ (w : weilGroup p) (_ : IsPadicInertia (w : PadicGalois p)),
      LinearMap.ker (tensorSquareAction
        ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) -
          LinearMap.id)

open Classical in
/-- `det (1 - X · Sym²ρ(w) | (Sym² V)^{I} ∩ ker N_{Sym²})`, the local `L`-polynomial of the
symmetric square of `ρ` computed with the element `w` of the Weil group (junk value `0` if `w`
does not preserve the invariants, which never happens for elements of the Weil group). -/
noncomputable def PadicLocalParameter.symSquareLocalPolynomial {p : ℕ} [Fact p.Prime]
    (ρ : PadicLocalParameter p 2) (w : weilGroup p) : Polynomial ℂ :=
  if h : ∀ v ∈ ρ.symSquareInvariants,
      tensorSquareAction ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) v ∈ ρ.symSquareInvariants then
    (LinearMap.charpoly (LinearMap.restrict (tensorSquareAction
      ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) h)).reverse
  else 0

/-- A chosen geometric Frobenius lift in the Weil group of `ℚ_p`, i.e. an element acting on the
residue field as the inverse of the arithmetic Frobenius. -/
noncomputable def geometricFrobeniusLift (p : ℕ) [Fact p.Prime] : weilGroup p :=
  Classical.epsilon (fun w : weilGroup p => HasFrobeniusDegree (w : PadicGalois p) (-1))

/-! #### Symmetric-square objects of a system of local parameters

A *parameter system* `Φ` assigns to every primitive form `g` and every place `v` a
two-dimensional local parameter `Φ g v`. The symmetric-square local factors, Euler product and
`L`-function below are formed from an arbitrary system; `symmetricSquareLocalFactor`,
`symmetricSquareL`, … (in `SymmetricSquare/Defs`) are their values at the chosen system
`formParameterSystem`. -/

open Classical in
/-- The local factor `L_p(s, sym² Φ(g, p))` of the symmetric square of the parameter that the
system `Φ` assigns to `g` at the prime `p`, with monodromy retained: the inverse of the
evaluation at `p^{-s}` of `det(1 - X Sym²ρ(Frob) | (Sym² V)^{I} ∩ ker N)`. It is `1` if `p` is not
prime. -/
noncomputable def symmetricSquareLocalFactorOf
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (p : ℕ) (s : ℂ) : ℂ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    ((((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval ((p : ℂ) ^ (-s)))⁻¹)
  else 1

/-- The Euler product `∏_p L_p(s, sym² Φ(g, p))` over all primes. -/
noncomputable def symmetricSquareEulerProductOf
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime}, symmetricSquareLocalFactorOf Φ g p.1 s

/-- `f` is an entire function agreeing with the symmetric-square Euler product of the system `Φ`
at `g` for `Re s > 1`. -/
def IsSymmetricSquareContinuationOf
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s = symmetricSquareEulerProductOf Φ g s

open Classical in
/-- The symmetric-square `L`-function of `g` formed from the system `Φ`: a chosen entire
continuation of its Euler product if one exists, and the Euler product itself otherwise. -/
noncomputable def symmetricSquareLOf
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) : ℂ → ℂ :=
  if h : ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f then h.choose
  else symmetricSquareEulerProductOf Φ g

/-! #### The parameter system of the primitive forms -/

/-- `Φ` is a system of parameters of the primitive forms: `Φ g v` satisfies `IsFormParameter g v`
for every primitive form `g` and every place `v`. -/
def IsFormParameterSystem
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2) : Prop :=
  ∀ (g : HolomorphicNewform) (v : RationalPlace), IsFormParameter g v (Φ g v)

/-! #### The functional equation and finite order of `L(s, sym² g)` (per parameter system)

See the module docstring of `AnalyticRankExpDecay.SymmetricSquare.Convexity` for the gamma factor and the
references. -/

/-- The symmetric-square properties of a parameter system `Φ` used in the proof of the main
theorems: real local polynomials and no local zero in the open unit disc at the primes `p² ∣ q_g`
(the other primes are proved for every system), an entire continuation of the Euler product, and
the degree-three convexity bound. The explicit system `Φ₁` has these properties
(`LocalParameters.hasSymSquareProperties_Φ₁` in `LocalParameters/FormParameterSystem`). -/
structure HasSymSquareProperties
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2) : Prop where
  /-- The symmetric-square local polynomials have real coefficients, at primes `p` with
  `p² ∣ q_g` (at the other primes this holds for every parameter system and is proved, see
  `AnalyticRankExpDecay.SymmetricSquare.LocalGood` and `AnalyticRankExpDecay.SymmetricSquare.LocalExact`). -/
  localReal : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (i : ℕ),
    haveI : Fact p.Prime := ⟨hp⟩
    (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).coeff i).im = 0
  /-- The symmetric-square local polynomials have no zero in the open unit disc, at primes `p`
  with `p² ∣ q_g` (the other primes are proved, as for `localReal`). -/
  localRoots : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q → ∀ (z : ℂ),
    ‖z‖ < 1 →
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0
  /-- The symmetric-square Euler product has an entire continuation. -/
  entire : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f
  /-- The degree-three convexity bound `|L(σ+it, sym² g)| ≪_η (1+|t|)^{3(1-σ)/2+η}` on
  `0 ≤ σ ≤ 1`. For the system `Φ₁` it is derived from Shimura's theorem (`AnalyticRankExpDecay.Shimura`). -/
  convexity : ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)

open Classical in
/-- The chosen system of parameters of the primitive forms: a system satisfying
`IsFormParameterSystem` and `HasSymSquareProperties` if one exists (the actual local Langlands
parameters form one), and otherwise a parameter satisfying `IsFormParameter g v` chosen at each
`(g, v)`. -/
noncomputable def formParameterSystem :
    HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2 :=
  if h : ∃ Φ, IsFormParameterSystem Φ ∧ HasSymSquareProperties Φ then h.choose
  else fun g v => Classical.epsilon (IsFormParameter g v)

/-- If some parameter system has the symmetric-square properties, the chosen system
`formParameterSystem` is a parameter system with these properties. -/
theorem formParameterSystem_spec (h : ∃ Φ, IsFormParameterSystem Φ ∧ HasSymSquareProperties Φ) :
    IsFormParameterSystem formParameterSystem ∧ HasSymSquareProperties formParameterSystem := by
  unfold formParameterSystem
  split_ifs
  exact h.choose_spec

/-- `ρ_{g,v} ∈ Par(v, 2)`: the local Langlands parameter of the local component at `v` of the
automorphic representation generated by the adelization of `g`, in the unitary normalization.
It is the value at `(g, v)` of the chosen parameter system `formParameterSystem`: a system of
parameters satisfying `IsFormParameter` (which characterizes `ρ_{g,v}` up to isomorphism at the
real place, at good primes and at primes exactly dividing the level) whose symmetric squares have
the properties `HasSymSquareProperties` of the actual parameters. -/
noncomputable def formParameter (g : HolomorphicNewform) (v : RationalPlace) :
    LocalParameter v 2 :=
  formParameterSystem g v

end FormParameter

end AnalyticRankExpDecay
