module

public import AnalyticRankExpDecay.LocalParameters.Explicit

import AnalyticRankExpDecay.NewForms.LocalFactor
import Mathlib.Tactic.Lemma

/-!
# Parameters with trivial symmetric square

A two-dimensional Weil–Deligne parameter `ρ` at `p` *has trivial symmetric square*
(`IsSqTrivialParameter`) if `det ρ = 1`, `V^I ∩ ker N = 0` and `(Sym² V)^I ∩ ker N_{Sym²} = 0`.
Its local polynomial and its symmetric-square local polynomial are then `1` at every element of
the Weil group, so it is a parameter of every form `g` with `p² ∣ q_g` (where `Q_{g,p} = 1`).
Such a parameter exists at every prime (`exists_isSqTrivialParameter`, proved in
`LocalParameters/FormParameterSystem` from the constructions of `TrivialSymSquare`). The system
`Φ₁` is `Φ₀` of `LocalParameters/Explicit` with, at `p² ∣ q`, a parameter with trivial symmetric
square when one exists.

## Main results

* `IsSqTrivialParameter`: the definition.
* `isSqTrivialParameter_of_inertia`: if `N = 0`, `det ρ = 1` and inertia contains `a`, `b` with
  `ρ(a) = diag(ζ, ζ⁻¹)`, `ζ² ≠ 1`, and `ρ(b) = [[0, c], [-c⁻¹, 0]]`, then `ρ` has trivial
  symmetric square.
* `isFormParameterSystem_Φ₁`: `Φ₁` is a parameter system.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ρ` has determinant one and no inertia invariants on `V` and on `Sym² V` (after `ker N`). -/
def IsSqTrivialParameter (ρ : PadicLocalParameter p 2) : Prop :=
  (∀ w : weilGroup p, Matrix.det (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ) = 1) ∧ ρ.invariants = ⊥ ∧ ρ.symSquareInvariants = ⊥

open Polynomial Matrix TensorProduct AnalyticRankExpDecay

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Parameters with trivial symmetric square -/

lemma localFactorPolynomial_of_invariants_eq_bot (ρ : PadicLocalParameter p 2)
    (h : ρ.invariants = ⊥) (w : weilGroup p) : ρ.localFactorPolynomial w = 1 := by
  rw [localFactorPolynomial_eq_of_invariants _ w ⊥ h
    (fun v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _),
    charpoly_restrict_bot, show (1 : ℂ[X]) = C 1 from C_1.symm, reverse_C]

lemma symSquareLocalPolynomial_of_symSquareInvariants_eq_bot (ρ : PadicLocalParameter p 2)
    (h : ρ.symSquareInvariants = ⊥) (w : weilGroup p) : ρ.symSquareLocalPolynomial w = 1 := by
  rw [symSquareLocalPolynomial_eq_of_invariants _ w ⊥ h
    (fun v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _),
    charpoly_restrict_bot, show (1 : ℂ[X]) = C 1 from C_1.symm, reverse_C]

/-! ### Parameters of finite image -/

lemma isSemisimple_of_pow_eq_one {A : Matrix (Fin 2) (Fin 2) ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : A ^ n = 1) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := X ^ n - C 1) (separable_X_pow_sub_C 1 (by exact_mod_cast hn) one_ne_zero).squarefree ?_
  rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← Matrix.toLin'_pow, hA, Matrix.toLin'_one]
  exact sub_eq_zero.mpr rfl

/-! ### The criterion -/

/-- The tensor basis of `ℂ² ⊗ ℂ²`. -/
noncomputable abbrev tensorBasis : Module.Basis (Fin 2 × Fin 2) ℂ
    (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

lemma tensorBasis_repr_tmul (x y : Fin 2 → ℂ) (i j : Fin 2) :
    tensorBasis.repr (x ⊗ₜ y) (i, j) = x i * y j := by
  simp [tensorBasis, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

lemma tensorBasis_repr_comm (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (i j : Fin 2) :
    tensorBasis.repr (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x) (i, j) =
      tensorBasis.repr x (j, i) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

lemma tensorBasis_repr_tensorSquareAction (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (i j : Fin 2) :
    tensorBasis.repr (tensorSquareAction A x) (i, j) =
      ∑ k, ∑ l, A i k * A j l * tensorBasis.repr x (k, l) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [tensorSquareAction, TensorProduct.map_tmul, tensorBasis_repr_tmul,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]

/-- **The criterion.** If `N = 0`, `det ρ = 1`, and inertia contains `a`, `b` with
`ρ(a) = diag(ζ, ζ⁻¹)`, `ζ² ≠ 1`, and `ρ(b) = [[0, c], [-c⁻¹, 0]]`, then `ρ` has trivial symmetric
square. -/
theorem isSqTrivialParameter_of_inertia (ρ : PadicLocalParameter p 2)
    (hdet : ∀ w : weilGroup p, Matrix.det (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1)
    (a b : weilGroup p) (ha : IsPadicInertia (a : PadicGalois p))
    (hb : IsPadicInertia (b : PadicGalois p)) (ζ c : ℂ) (hζ : ζ ^ 2 ≠ 1) (hc : c ≠ 0)
    (hρa : ((ρ.rho a : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![ζ, 0; 0, ζ⁻¹])
    (hρb : ((ρ.rho b : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, c; -c⁻¹, 0]) :
    IsSqTrivialParameter ρ := by
  have hζ1 : ζ ≠ 1 := by rintro rfl; simp at hζ
  refine ⟨hdet, ?_, ?_⟩
  · refine eq_bot_iff.mpr ((inf_le_right.trans (iInf₂_le a ha)).trans fun v hv => ?_)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply, hρa] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Fin.isValue, toLin'_apply, mulVec, dotProduct, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, add_zero,
      zero_add] at h0 h1
    have hv0 : v 0 = 0 := by
      have : (ζ - 1) * v 0 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)
    have hv1 : v 1 = 0 := by
      have hinv : ζ⁻¹ ≠ 1 := fun h => hζ1 (inv_eq_one.mp h)
      have : (ζ⁻¹ - 1) * v 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hinv)
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [hv0, hv1]
  · refine eq_bot_iff.mpr fun x hx => ?_
    have hx12 := Submodule.mem_inf.mp hx
    have hxs : x ∈ symmetricTensors := (Submodule.mem_inf.mp hx12.1).1
    have hxa := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx12.2 a) ha
    have hxb := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx12.2 b) hb
    rw [symmetricTensors, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      LinearMap.id_apply] at hxs
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply, hρa] at hxa
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply, hρb] at hxb
    set r := fun i j => tensorBasis.repr x (i, j)
    have hsym : r 1 0 = r 0 1 := by
      simp only [r]; rw [← tensorBasis_repr_comm, LinearEquiv.coe_coe] at *; rw [hxs]
    have ha' := fun i j => congrArg (fun y => tensorBasis.repr y (i, j)) hxa
    have hb' := fun i j => congrArg (fun y => tensorBasis.repr y (i, j)) hxb
    simp only [tensorBasis_repr_tensorSquareAction, Fin.sum_univ_two] at ha' hb'
    have a00 := ha' 0 0
    have a11 := ha' 1 1
    have b01 := hb' 0 1
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_zero, neg_mul] at a00 a11 b01
    have hζ2 : ζ⁻¹ ^ 2 ≠ 1 := by rw [inv_pow]; exact fun h => hζ (inv_eq_one.mp h)
    have r00 : r 0 0 = 0 := by
      have : (ζ ^ 2 - 1) * r 0 0 = 0 := by simp only [r]; linear_combination a00
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ)
    have r11 : r 1 1 = 0 := by
      have : (ζ⁻¹ ^ 2 - 1) * r 1 1 = 0 := by simp only [r]; linear_combination a11
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ2)
    have r01 : r 0 1 = 0 := by
      have h2 : (2 : ℂ) * r 0 1 = 0 := by
        have : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
        simp only [r] at hsym ⊢
        linear_combination (-1 : ℂ) * b01 - hsym - (tensorBasis.repr x (1, 0)) * this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [Submodule.mem_bot]
    apply tensorBasis.repr.injective
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact r00
    · exact r01
    · exact hsym.trans r01
    · exact r11

/-! ### The patched system `Φ₁` -/


open Classical in
/-- A parameter with trivial symmetric square at `p` if one exists, else `ramifiedParameter`
(which is also a parameter of every form with `p² ∣ q`). -/
noncomputable def sqTrivialParameter (p : ℕ) [Fact p.Prime] : PadicLocalParameter p 2 :=
  if h : ∃ ρ : PadicLocalParameter p 2, IsSqTrivialParameter ρ then h.choose
  else ramifiedParameter

/-- The parameter of `g` at `p` in `Φ₁`. -/
noncomputable def primeParameter₁ (g : HolomorphicNewform) (p : ℕ) [Fact p.Prime] :
    PadicLocalParameter p 2 :=
  if p ^ 2 ∣ level g then sqTrivialParameter p else primeParameter g p

/-- **The system `Φ₁`**: `Φ₀`, with a parameter with trivial symmetric square at `p² ∣ q`. -/
noncomputable def Φ₁ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2
  | g, .real => realParameter (weight g - 1)
  | g, .prime p hp => haveI : Fact p.Prime := ⟨hp⟩; primeParameter₁ g p

lemma isFormParameter_of_sq_dvd (g : HolomorphicNewform) (h2 : p ^ 2 ∣ level g)
    (ρ : PadicLocalParameter p 2)
    (hdet : ∀ w : weilGroup p, Matrix.det (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1)
    (hloc : ∀ w : weilGroup p, ρ.localFactorPolynomial w = 1) :
    (∀ w : weilGroup p, Matrix.det (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) = 1) ∧
    ∀ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) (-1) →
      ρ.localFactorPolynomial w = reciprocalLocalPolynomial g p := by
  refine ⟨hdet, fun w _ => ?_⟩
  have h : p ∣ level g := (dvd_pow_self p two_ne_zero).trans h2
  rw [hloc, reciprocalLocalPolynomial, ite_eq_left h,
    normalizedHeckeCoeff_eq_zero_of_sq_dvd_level g hp.out h2]
  simp

/-- **`Φ₁` is a parameter system** (with no hypothesis: the fallback `ramifiedParameter` is also
a parameter at `p² ∣ q`). -/
theorem isFormParameterSystem_Φ₁ : IsFormParameterSystem Φ₁ := by
  intro g v
  cases v with
  | real => exact isFormParameter_realParameter g
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    change (∀ w : weilGroup p, Matrix.det ((((primeParameter₁ g p).rho w :
        Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1) ∧
      ∀ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) (-1) →
        (primeParameter₁ g p).localFactorPolynomial w = reciprocalLocalPolynomial g p
    unfold primeParameter₁
    split_ifs with h2
    · unfold sqTrivialParameter
      split_ifs with hex
      · exact isFormParameter_of_sq_dvd g h2 _ hex.choose_spec.1
          (localFactorPolynomial_of_invariants_eq_bot _ hex.choose_spec.2.1)
      · exact isFormParameter_of_sq_dvd g h2 _ det_ramifiedParameter
          localFactorPolynomial_ramifiedParameter
    · exact isFormParameter_primeParameter g p

end AnalyticRankExpDecay.LocalParameters
