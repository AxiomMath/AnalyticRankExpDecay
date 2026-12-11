module

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.RingTheory.Coalgebra.CoassocSimps

import AnalyticRankExpDecay.LocalParameters.Explicit
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The symmetric-square local polynomial at an unramified place

Let `ρ` be a two-dimensional Weil–Deligne parameter at a prime `p` and `w` an element of the Weil
group with `det ρ(w) = 1`. If the local polynomial of `ρ` at `w` is `1 - λ X + X²`, then `V^{I} ∩
ker N` is all of `V`, so inertia acts trivially and `N = 0`; the invariants of the symmetric square
are then all of `Sym² V`. Computing the matrix of `Sym² ρ(w)` in the basis
`e₀ ⊗ e₀, e₀ ⊗ e₁ + e₁ ⊗ e₀, e₁ ⊗ e₁` gives its characteristic polynomial in terms of the trace `λ`
and the determinant `1`, which factors over the roots `α, β` of `X² - λ X + 1`.

## Main results

- `PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial`: if
  `det ρ(w) = 1`, the local polynomial is `1 - λ X + X²`, `α + β = λ` and `α β = 1`, then the
  symmetric-square local polynomial at `w` is `(1 - α² X)(1 - α β X)(1 - β² X)`.
- `LocalParameters.reverse_X_sub_C`: the reverse of `X - r` is `1 - r X`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Polynomial TensorProduct

namespace SymmetricSquare

/-- The characteristic polynomial of the restriction of `A` to the whole space. -/
private theorem charpoly_restrict_top (A : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Submodule ℂ (Fin 2 → ℂ)) (hS : S = ⊤)
    (hf : ∀ v ∈ S, Matrix.toLin' A v ∈ S) :
    ((Matrix.toLin' A).restrict hf).charpoly = A.charpoly := by
  subst hS
  exact LocalParameters.charpoly_restrict_top A hf

/-- The standard vectors. -/
private noncomputable abbrev e (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

/-- The tensor basis of `ℂ² ⊗ ℂ²`. -/
private noncomputable abbrev bT : Module.Basis (Fin 2 × Fin 2) ℂ
    (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

/-- The basis vectors `e₀⊗e₀, e₀⊗e₁ + e₁⊗e₀, e₁⊗e₁` of `Sym² ℂ²`. -/
private noncomputable def symVec : Fin 3 → TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  ![e 0 ⊗ₜ e 0, e 0 ⊗ₜ e 1 + e 1 ⊗ₜ e 0, e 1 ⊗ₜ e 1]

private theorem bT_repr_comm (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (i j : Fin 2) :
    bT.repr (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x) (i, j) = bT.repr x (j, i) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem mem_symmetricTensors_iff (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :
    x ∈ symmetricTensors ↔ TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x = x := by
  simp [symmetricTensors, LinearMap.mem_ker, sub_eq_zero]

private theorem symVec_mem (i : Fin 3) : symVec i ∈ symmetricTensors := by
  rw [mem_symmetricTensors_iff]
  fin_cases i <;> simp [symVec, add_comm]

private theorem symVec_linearIndependent : LinearIndependent ℂ symVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrArg (fun x => bT.repr x (0, 0)) hc
  have h01 := congrArg (fun x => bT.repr x (0, 1)) hc
  have h11 := congrArg (fun x => bT.repr x (1, 1)) hc
  simp [Fin.sum_univ_three, symVec] at h00 h01 h11
  intro i
  fin_cases i <;> simp [h00, h01, h11]

private theorem symVec_span (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    (hx : x ∈ symmetricTensors) :
    x = bT.repr x (0, 0) • symVec 0 + bT.repr x (0, 1) • symVec 1 +
      bT.repr x (1, 1) • symVec 2 := by
  rw [mem_symmetricTensors_iff] at hx
  have hs : bT.repr x (1, 0) = bT.repr x (0, 1) := by
    rw [← bT_repr_comm, hx]
  apply bT.ext_elem
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [symVec, hs]

/-- `A ⊗ A` preserves the symmetric tensors. -/
private theorem tensorSquareAction_mem (A : Matrix (Fin 2) (Fin 2) ℂ)
    (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (hx : x ∈ symmetricTensors) :
    tensorSquareAction A x ∈ symmetricTensors := by
  rw [mem_symmetricTensors_iff] at hx ⊢
  have key : ∀ y : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ),
      TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) (tensorSquareAction A y) =
        tensorSquareAction A (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul x y => simp [tensorSquareAction]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [key, hx]

/-- The basis `e₀⊗e₀, e₀⊗e₁ + e₁⊗e₀, e₁⊗e₁` of `Sym² ℂ²`. -/
private noncomputable def symBasis : Module.Basis (Fin 3) ℂ symmetricTensors :=
  Module.Basis.mk (v := fun i => (⟨symVec i, symVec_mem i⟩ : symmetricTensors))
    (LinearIndependent.of_comp symmetricTensors.subtype symVec_linearIndependent)
    (by
      rintro ⟨x, hx⟩ -
      have hx' : (⟨x, hx⟩ : symmetricTensors) =
          bT.repr x (0, 0) • (⟨symVec 0, symVec_mem 0⟩ : symmetricTensors) +
            bT.repr x (0, 1) • (⟨symVec 1, symVec_mem 1⟩ : symmetricTensors) +
            bT.repr x (1, 1) • (⟨symVec 2, symVec_mem 2⟩ : symmetricTensors) :=
        Subtype.ext (by simpa using symVec_span x hx)
      rw [hx']
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private theorem symBasis_apply (i : Fin 3) :
    (symBasis i : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) =
    symVec i := by
  simp [symBasis]

/-- The matrix of `Sym² A` in the basis `symBasis`. -/
private noncomputable def symSquareMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![A 0 0 ^ 2, 2 * A 0 0 * A 0 1, A 0 1 ^ 2;
    A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1;
    A 1 0 ^ 2, 2 * A 1 0 * A 1 1, A 1 1 ^ 2]

private theorem bT_repr_tensorSquareAction (A : Matrix (Fin 2) (Fin 2) ℂ) (a b i j : Fin 2) :
    bT.repr (tensorSquareAction A (e a ⊗ₜ e b)) (i, j) = A i a * A j b := by
  simp [tensorSquareAction, Matrix.toLin'_apply,
    mul_comm]

private theorem tensorSquareAction_symVec (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    tensorSquareAction A (symVec j) = ∑ i, symSquareMatrix A i j • symVec i := by
  apply bT.ext_elem
  rintro ⟨a, b⟩
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [symVec, symSquareMatrix, Fin.sum_univ_three, bT_repr_tensorSquareAction] <;>
    ring

/-- The characteristic polynomial of `Sym² A` on the symmetric tensors. -/
private theorem charpoly_restrict_symmetricTensors (A : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Submodule ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))) (hS : S = symmetricTensors)
    (hf : ∀ v ∈ S, tensorSquareAction A v ∈ S) :
    ((tensorSquareAction A).restrict hf).charpoly = (symSquareMatrix A).charpoly := by
  subst hS
  refine LocalParameters.charpoly_restrict_eq _ _ hf symBasis _ ?_
  intro j
  simpa [symBasis_apply] using tensorSquareAction_symVec A j

/-- The characteristic polynomial of `symSquareMatrix A` in terms of `t = tr A`, `D = det A`. -/
private theorem symSquareMatrix_charpoly (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symSquareMatrix A).charpoly =
      X ^ 3 - C (A.trace ^ 2 - A.det) * X ^ 2 + C (A.det * (A.trace ^ 2 - A.det)) * X -
        C (A.det ^ 3) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply, symSquareMatrix]
  simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, map_pow, Matrix.cons_val_one, map_add, map_mul,
    Matrix.cons_val, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.diagonal_apply_ne, zero_sub,
    mul_neg, neg_mul, neg_neg, zero_ne_one, one_ne_zero, map_sub]
  have h2 : (C (2 : ℂ) : ℂ[X]) = 2 := map_ofNat C 2
  rw [h2]
  ring

section Parameter

variable {p : ℕ} [Fact p.Prime]

/-- If the local polynomial has a nonzero `X²` coefficient, then `V^{I} ∩ ker N = V`. -/
private theorem invariants_eq_top {ρ : PadicLocalParameter p 2} {w : weilGroup p}
    (h2 : (ρ.localFactorPolynomial w).coeff 2 ≠ 0) : ρ.invariants = ⊤ := by
  classical
  unfold PadicLocalParameter.localFactorPolynomial at h2
  split_ifs at h2 with h
  · by_contra hne
    have hle := Submodule.finrank_le ρ.invariants
    rw [Module.finrank_fin_fun] at hle
    have hne' : Module.finrank ℂ ρ.invariants ≠ 2 := fun h' =>
      hne (Submodule.eq_top_of_finrank_eq (by rw [h', Module.finrank_fin_fun]))
    have hlt : Module.finrank ℂ ρ.invariants < 2 := lt_of_le_of_ne hle hne'
    apply h2
    rw [coeff_reverse, LinearMap.charpoly_natDegree, revAt_eq_self_of_lt hlt]
    apply coeff_eq_zero_of_natDegree_lt
    rw [LinearMap.charpoly_natDegree]
    exact hlt
  · simp at h2

private theorem N_eq_zero_of_invariants_eq_top {ρ : PadicLocalParameter p 2}
    (h : ρ.invariants = ⊤) : ρ.N = 0 := by
  have hk : Matrix.toLin' ρ.N = 0 := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ρ.invariants := h ▸ Submodule.mem_top
    exact (Submodule.mem_inf.1 hv).1
  exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').1 hk

private theorem rho_inertia_eq_one {ρ : PadicLocalParameter p 2} (h : ρ.invariants = ⊤)
    (w : weilGroup p) (hw : IsPadicInertia (w : PadicGalois p)) :
    ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have hk : Matrix.toLin' ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.toLin' 1 := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ρ.invariants := h ▸ Submodule.mem_top
    have h1 := (Submodule.mem_inf.1 hv).2
    rw [Submodule.mem_iInf] at h1
    have h2 := h1 w
    rw [Submodule.mem_iInf] at h2
    have h3 := h2 hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h3
    simpa using h3
  exact Matrix.toLin'.injective hk

private theorem symSquareInvariants_eq {ρ : PadicLocalParameter p 2} (h : ρ.invariants = ⊤) :
    ρ.symSquareInvariants = symmetricTensors := by
  have hN := N_eq_zero_of_invariants_eq_top h
  apply le_antisymm
  · intro v hv
    exact (Submodule.mem_inf.1 (Submodule.mem_inf.1 hv).1).1
  · intro v hv
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hv, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, hN]
      simp [tensorSquareMonodromy, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
    · rw [Submodule.mem_iInf]
      intro w
      rw [Submodule.mem_iInf]
      intro hw
      rw [LinearMap.mem_ker, rho_inertia_eq_one h w hw]
      simp [tensorSquareAction, TensorProduct.map_id]

/-- The cubic identity behind `Sym²` at an unramified place. -/
private theorem cubic_eq_prod (α β : ℂ) (hprod : α * β = 1) :
    (X ^ 3 - C ((α + β) ^ 2 - 1) * X ^ 2 + C (1 * ((α + β) ^ 2 - 1)) * X - C (1 ^ 3) : ℂ[X]) =
      (X - C (α ^ 2)) * (X - C (α * β)) * (X - C (β ^ 2)) := by
  have hp : C α * C β = (1 : ℂ[X]) := by rw [← map_mul, hprod, map_one]
  simp only [map_sub, map_mul, map_pow, map_one, map_add, one_mul, one_pow]
  linear_combination (-(X ^ 2 + (C α ^ 2 + C β ^ 2 + C α * C β - 1) * X -
    (C α ^ 2 * C β ^ 2 + C α * C β + 1))) * hp

end Parameter

end SymmetricSquare

open SymmetricSquare

/-- At an element `w` of the Weil group whose local polynomial on `V^{I} ∩ ker N` is
`1 - λ X + X²` and with `det ρ(w) = 1`: if `α + β = λ` and `α β = 1`, then the symmetric-square
local polynomial is `(1 - α² X)(1 - α β X)(1 - β² X)`. -/
theorem PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial
    {p : ℕ} [Fact p.Prime] (ρ : PadicLocalParameter p 2) (w : weilGroup p) (lam α β : ℂ)
    (hloc : ρ.localFactorPolynomial w = 1 - C lam * X + X ^ 2)
    (hdet : Matrix.det ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1)
    (hsum : α + β = lam) (hprod : α * β = 1) :
    ρ.symSquareLocalPolynomial w =
      (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) := by
  classical
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hA
  have h2 : (ρ.localFactorPolynomial w).coeff 2 ≠ 0 := by
    rw [hloc]
    simp [coeff_one]
  have hI := invariants_eq_top h2
  -- the trace of `ρ(w)` is `λ`
  have htr : A.trace = lam := by
    have hpres : ∀ v ∈ ρ.invariants, Matrix.toLin' A v ∈ ρ.invariants := by
      intro v _
      rw [hI]
      exact Submodule.mem_top
    have hloc' := hloc
    unfold PadicLocalParameter.localFactorPolynomial at hloc'
    rw [dite_eq_left hpres, charpoly_restrict_top A _ hI hpres] at hloc'
    have hnd : A.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      simp
    have hc := congrArg (fun q : ℂ[X] => q.coeff 1) hloc'
    rw [coeff_reverse, hnd, revAt_le (by norm_num), Matrix.charpoly_fin_two] at hc
    simpa [coeff_C, coeff_one] using hc
  have hS := symSquareInvariants_eq hI
  have hpres2 : ∀ v ∈ ρ.symSquareInvariants, tensorSquareAction A v ∈ ρ.symSquareInvariants := by
    rw [hS]
    exact tensorSquareAction_mem A
  unfold PadicLocalParameter.symSquareLocalPolynomial
  rw [dite_eq_left hpres2, charpoly_restrict_symmetricTensors A _ hS hpres2,
    symSquareMatrix_charpoly, htr, hdet, ← hsum, cubic_eq_prod α β hprod, reverse_mul_of_domain,
    reverse_mul_of_domain,
    LocalParameters.reverse_X_sub_C, LocalParameters.reverse_X_sub_C,
        LocalParameters.reverse_X_sub_C]

end AnalyticRankExpDecay

end
