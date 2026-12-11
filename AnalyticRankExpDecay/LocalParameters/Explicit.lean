module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit

public import AnalyticRankExpDecay.LocalParameters.RealPlace
public import AnalyticRankExpDecay.LocalParameters.WeilGroup

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.LocalFactor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# An explicit parameter system

We construct an explicit system `Φ₀` of two-dimensional local parameters of the primitive forms
and prove that it is a parameter system (`IsFormParameterSystem Φ₀`). Writing `n(w)` for the
Frobenius degree of `w ∈ W_{ℚ_p}`:

* at the real place, the discrete-series parameter of weight `k` (`RealPlace.lean`);
* at a good prime `p ∤ q`, the unramified parameter `w ↦ diag(α^{-n(w)}, β^{-n(w)})`, `N = 0`,
  with `α + β = λ_g(p)` and `αβ = 1`;
* at `p ∥ q`, the Steinberg-type parameter `w ↦ diag(λ^{-n(w)}, λ^{n(w)})` with `N = E₁₂`
  (here `λ_g(p)² p = 1`, by `NewForms/LocalFactor.lean`);
* at `p² ∣ q`, the ramified parameter `w ↦ χ(w) · 1` with `χ` the quadratic character
  `σ ↦ σ(√p)/√p` of `WeilGroup.lean` and `N = 0`: its inertia invariants are `0`, so its local
  polynomial is `1 = Q_{g,p}` (as `λ_g(p) = 0`).

In each case the local polynomial `det(1 - X ρ(w) | V^I ∩ ker N)` at an element `w` of Frobenius
degree `-1` is computed by restricting to the invariants (`charpoly_restrict_eq`) and is
`Q_{g,p}(X) = 1 - λ_g(p) X + 𝟙_{p ∤ q} X²`.

## Main results

* `Φ₀`: the explicit parameter system.
* `isFormParameterSystem_Φ₀`: `Φ₀ g v` is a parameter of `g` at every place `v`.
* `isFormParameterSystem_formParameterSystem`: the chosen system `formParameterSystem` is a
  parameter system, with no hypothesis (in the branch where no system with the symmetric-square
  properties exists it falls back to `Φ₀`).
* `charpoly_restrict_eq`: the characteristic polynomial of a restriction, from a basis of the
  subspace.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

open Polynomial Matrix AnalyticRankExpDecay

/-! ### Linear algebra -/

/-- The characteristic polynomial of a restriction, computed from a basis of the subspace. -/
theorem charpoly_restrict_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ V) (f : V →ₗ[ℂ] V) (hf : ∀ v ∈ S, f v ∈ S) (b : Module.Basis ι ℂ S)
    (M : Matrix ι ι ℂ) (hM : ∀ j, f (b j) = ∑ i, M i j • (b i : V)) :
    (f.restrict hf).charpoly = M.charpoly := by
  have : f.restrict hf = Matrix.toLin b b M := by
    apply b.ext
    intro j
    rw [Matrix.toLin_self]
    apply Subtype.ext
    simp [LinearMap.restrict_apply, hM j]
  rw [this, Matrix.charpoly_toLin]

theorem toLin'_single (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    Matrix.toLin' A (Pi.single j 1) = ∑ i, A i j • (Pi.single i 1 : Fin 2 → ℂ) := by
  ext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]

theorem charpoly_restrict_top (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ v ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ)), Matrix.toLin' A v ∈ (⊤ : Submodule ℂ _)) :
    ((Matrix.toLin' A).restrict hf).charpoly = A.charpoly :=
  charpoly_restrict_eq ⊤ _ hf
    ((Pi.basisFun ℂ (Fin 2)).map (LinearEquiv.ofTop (⊤ : Submodule ℂ (Fin 2 → ℂ)) rfl).symm) A
    (fun j => by simpa using toLin'_single A j)

theorem charpoly_restrict_bot {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (hf : ∀ v ∈ (⊥ : Submodule ℂ V), f v ∈ (⊥ : Submodule ℂ V)) :
    (f.restrict hf).charpoly = 1 := by
  have h := LinearMap.charpoly_natDegree (f.restrict hf)
  rw [finrank_bot] at h
  exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) h

theorem reverse_X_sub_C (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, natDegree_X,
    show (X : ℂ[X]) = X * C 1 by rw [C_1, mul_one], reverse_X_mul, reverse_C]
  simp only [C_1, C_neg, pow_one, neg_mul]
  ring

theorem isSemisimple_toLin'_diagonal (d : Fin 2 → ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' (Matrix.diagonal d)) := by
  by_cases h : d 0 = d 1
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (irreducible_X_sub_C (d 0)).squarefree ?_
    have : Matrix.diagonal d = Matrix.scalar (Fin 2) (d 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h]
    rw [this]
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [Matrix.toLin'_apply, Matrix.scalar_apply, Module.algebraMap_end_apply]
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := (X - C (d 0)) * (X - C (d 1))) ?_ ?_
    · refine ((separable_X_sub_C).mul separable_X_sub_C ?_).squarefree
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
    · refine LinearMap.ext fun v => funext fun i => ?_
      fin_cases i <;>
        simp [Matrix.toLin'_apply,
          Module.algebraMap_end_apply, Pi.smul_apply, vecHead, vecTail]

/-! ### Diagonal powers -/

/-- `n ↦ diag(u₀ⁿ, u₁ⁿ)`. -/
noncomputable def diagPow (u : Fin 2 → ℂˣ) :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun n :=
    ⟨diagonal fun i => ((u i ^ n.toAdd : ℂˣ) : ℂ), diagonal fun i => ((u i ^ (-n.toAdd) : ℂˣ) : ℂ),
      by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
         rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one],
      by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
         rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]⟩
  map_one' := by
    ext i j; simp [diagonal, Matrix.one_apply]
  map_mul' m n := by
    ext i j
    simp only [Units.val_mul, diagonal_mul_diagonal, toAdd_mul, _root_.zpow_add]

@[simp] lemma diagPow_val (u : Fin 2 → ℂˣ) (n : Multiplicative ℤ) :
    ((diagPow u n : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal fun i => ((u i ^ n.toAdd : ℂˣ) : ℂ) := rfl

@[simp] lemma diagPow_inv_val (u : Fin 2 → ℂˣ) (n : Multiplicative ℤ) :
    (((diagPow u n)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal fun i => ((u i ^ (-n.toAdd) : ℂˣ) : ℂ) := rfl

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Unramified parameters -/

/-- The unramified parameter `w ↦ diag(u₀^{n(w)}, u₁^{n(w)})` with monodromy `N`. -/
noncomputable def unramifiedParameter (u : Fin 2 → ℂˣ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (hN : IsNilpotent N)
    (hmon : ∀ n : ℤ, (diagonal fun i => ((u i ^ n : ℂˣ) : ℂ)) * N *
      (diagonal fun i => ((u i ^ (-n) : ℂˣ) : ℂ)) = ((p : ℂ) ^ n) • N) :
    PadicLocalParameter p 2 where
  rho := (diagPow u).comp frobDegreeHom
  N := N
  inertia_image_finite := by
    refine (Set.finite_singleton 1).subset ?_
    rintro A ⟨w, hw, rfl⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, frobDegreeHom_apply,
      frobDegree_of_isPadicInertia hw, Set.mem_singleton_iff]
    exact map_one (diagPow u)
  continuous_inertia := ⟨⊤, fun w hw _ => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, frobDegreeHom_apply,
      frobDegree_of_isPadicInertia hw]
    exact map_one (diagPow u)⟩
  frobenius_semisimple w _ := isSemisimple_toLin'_diagonal _
  nilpotent := hN
  monodromy w n hn := by
    rw [hasFrobeniusDegree_iff] at hn
    simp only [MonoidHom.coe_comp, Function.comp_apply, frobDegreeHom_apply]
    rw [diagPow_val, diagPow_inv_val]
    simpa [hn] using hmon n

lemma unramifiedParameter_rho_val (u : Fin 2 → ℂˣ) (N) (hN) (hmon) (w : weilGroup p) :
    (((unramifiedParameter (p := p) u N hN hmon).rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun i => ((u i ^ frobDegree w : ℂˣ) : ℂ) := rfl

lemma unramifiedParameter_invariants (u : Fin 2 → ℂˣ) (N) (hN) (hmon) :
    (unramifiedParameter (p := p) u N hN hmon).invariants = LinearMap.ker (Matrix.toLin' N) := by
  have h : (⨅ (w : weilGroup p) (_ : IsPadicInertia (w : PadicGalois p)),
      LinearMap.ker (Matrix.toLin' (((unramifiedParameter (p := p) u N hN hmon).rho w :
        Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - LinearMap.id)) = ⊤ := by
    refine iInf_eq_top.mpr fun w => iInf_eq_top.mpr fun hw => ?_
    rw [unramifiedParameter_rho_val, frobDegree_of_isPadicInertia hw]
    simp only [zpow_zero, Units.val_one, diagonal_one, Matrix.toLin'_one, sub_self]
    exact LinearMap.ker_zero
  rw [PadicLocalParameter.invariants, h, inf_top_eq]
  rfl

lemma det_unramifiedParameter (u : Fin 2 → ℂˣ) (hu : u 0 * u 1 = 1) (N) (hN) (hmon)
    (w : weilGroup p) :
    Matrix.det (((unramifiedParameter (p := p) u N hN hmon).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [unramifiedParameter_rho_val, det_diagonal, Fin.prod_univ_two, ← Units.val_mul,
    ← mul_zpow, hu, _root_.one_zpow, Units.val_one]

/-- The local polynomial of a parameter, once its invariants are known. -/
lemma localFactorPolynomial_eq_of_invariants (ρ : PadicLocalParameter p 2) (w : weilGroup p)
    (S : Submodule ℂ (Fin 2 → ℂ)) (hS : ρ.invariants = S)
    (hf : ∀ v ∈ S, Matrix.toLin' (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) v ∈ S) :
    ρ.localFactorPolynomial w = (LinearMap.charpoly (LinearMap.restrict (Matrix.toLin'
      ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        hf)).reverse := by
  subst hS
  rw [PadicLocalParameter.localFactorPolynomial, dite_eq_left hf]

lemma reverse_mul_X_sub_C (a b : ℂ) :
    ((X - C a) * (X - C b)).reverse = 1 - C (a + b) * X + C (a * b) * X ^ 2 := by
  rw [reverse_mul_of_domain, LocalParameters.reverse_X_sub_C, LocalParameters.reverse_X_sub_C,
    C_add, C_mul]
  ring

/-! ### Good primes: the unramified principal series -/

/-- The unramified parameter with geometric Frobenius `diag(α, β)`, `αβ = 1`, `N = 0`. -/
noncomputable def goodParameter (α β : ℂ) (h : α * β = 1) : PadicLocalParameter p 2 :=
  unramifiedParameter ![(Units.mkOfMulEqOne α β h)⁻¹, Units.mkOfMulEqOne α β h] 0
    IsNilpotent.zero (fun n => by simp)

lemma det_goodParameter (α β : ℂ) (h : α * β = 1) (w : weilGroup p) :
    Matrix.det (((goodParameter (p := p) α β h).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  det_unramifiedParameter _ (by simp) _ _ _ w

lemma localFactorPolynomial_goodParameter (α β : ℂ) (h : α * β = 1) (w : weilGroup p)
    (hw : frobDegree w = -1) :
    (goodParameter (p := p) α β h).localFactorPolynomial w =
      1 - C (α + β) * X + C (α * β) * X ^ 2 := by
  have hS : (goodParameter (p := p) α β h).invariants = ⊤ := by
    rw [goodParameter, unramifiedParameter_invariants, map_zero, LinearMap.ker_zero]
  rw [localFactorPolynomial_eq_of_invariants _ w ⊤ hS (fun _ _ => Submodule.mem_top),
    charpoly_restrict_top]
  have hρ : (((goodParameter (p := p) α β h).rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![α, β] := by
    have hβ : α⁻¹ = β := (eq_inv_of_mul_eq_one_right h).symm
    rw [goodParameter, unramifiedParameter_rho_val, hw]
    congr 1; ext i; fin_cases i <;> simp [hβ]
  rw [hρ, charpoly_diagonal, Fin.prod_univ_two]
  simpa using reverse_mul_X_sub_C α β

/-! ### Primes `p ∥ q`: the Steinberg-type parameter -/

/-- The Steinberg-type parameter with geometric Frobenius `diag(c, c⁻¹)` and `N = E₁₂`, for
`c² p = 1`. -/
lemma isNilpotent_E12 : IsNilpotent (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]⟩

omit hp in
lemma ne_zero_of_sq_mul_eq_one {c : ℂ} (hc : c ^ 2 * p = 1) : c ≠ 0 := by
  rintro rfl; simp at hc

noncomputable def exactParameter (c : ℂ) (hc : c ^ 2 * p = 1) : PadicLocalParameter p 2 :=
  unramifiedParameter ![(Units.mk0 c (ne_zero_of_sq_mul_eq_one hc))⁻¹,
    Units.mk0 c (ne_zero_of_sq_mul_eq_one hc)] !![0, 1; 0, 0]
    isNilpotent_E12
    (fun n => by
      have hpc : (p : ℂ) = (c ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hc
      have key3 : (c ^ n)⁻¹ * (c ^ n)⁻¹ = (p : ℂ) ^ n := by
        rw [← mul_inv, ← mul_zpow, ← sq, hpc, _root_.inv_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, key3])

lemma det_exactParameter (c : ℂ) (hc : c ^ 2 * p = 1) (w : weilGroup p) :
    Matrix.det (((exactParameter (p := p) c hc).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  det_unramifiedParameter _ (by simp) _ _ _ w

lemma ker_E12 : LinearMap.ker (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) =
    Submodule.span ℂ (Set.range fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℂ)) := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro hv
    have h1 : v 1 = 0 := by
      have := congrFun hv 0
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    refine ⟨fun _ => v 0, ?_⟩
    ext i; fin_cases i <;> simp [h1]
  · rintro ⟨a, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.toLin'_apply]

lemma localFactorPolynomial_exactParameter (c : ℂ) (hc : c ^ 2 * p = 1) (w : weilGroup p)
    (hw : frobDegree w = -1) :
    (exactParameter (p := p) c hc).localFactorPolynomial w = 1 - C c * X := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  set S := Submodule.span ℂ (Set.range fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℂ))
  have hS : (exactParameter (p := p) c hc).invariants = S := by
    rw [exactParameter, unramifiedParameter_invariants, ker_E12]
  have hρ : (((exactParameter (p := p) c hc).rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![c, c⁻¹] := by
    rw [exactParameter, unramifiedParameter_rho_val, hw]
    congr 1; ext i; fin_cases i <;> simp
  have hli : LinearIndependent ℂ (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℂ)) :=
    linearIndependent_unique_iff.mpr (by simp)
  have hact : ∀ v ∈ S, Matrix.toLin' (diagonal ![c, c⁻¹]) v = c • v := by
    intro v hv
    have hv' : v ∈ LinearMap.ker (Matrix.toLin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [ker_E12]; exact hv
    rw [LinearMap.mem_ker] at hv'
    have hv := hv'
    have h1 : v 1 = 0 := by
      have := congrFun hv 0
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    ext i; fin_cases i <;> simp [Matrix.toLin'_apply, mulVec_diagonal, h1]
  have hf : ∀ v ∈ S, Matrix.toLin' (((exactParameter (p := p) c hc).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) v ∈ S := by
    intro v hv; rw [hρ, hact v hv]; exact S.smul_mem c hv
  rw [localFactorPolynomial_eq_of_invariants _ w S hS hf,
    charpoly_restrict_eq S _ hf (Module.Basis.span hli) !![c] (fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [hρ, hact _ (Module.Basis.span hli 0).2, Fin.sum_univ_one]
      rfl)]
  have : (!![c] : Matrix (Fin 1) (Fin 1) ℂ).charpoly = X - C c := by
    simp [Matrix.charpoly, Matrix.det_unique]
  rw [this, LocalParameters.reverse_X_sub_C]

/-! ### Primes `p² ∣ q`: the ramified quadratic parameter -/

/-- `w ↦ χ(w) · 1`, with `χ(σ) = σ(√p)/√p`. -/
noncomputable def ramifiedRho : weilGroup p →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (Units.map ((Matrix.scalar (Fin 2)).comp (Int.castRingHom ℂ)).toMonoidHom).comp
    ((sqrtSign (p := p)).comp (weilGroup p).subtype)

lemma ramifiedRho_val (w : weilGroup p) :
    ((ramifiedRho (p := p) w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.scalar (Fin 2) (((sqrtSign (w : PadicGalois p) : ℤˣ) : ℤ) : ℂ) := rfl

/-- The ramified parameter `w ↦ χ(w) · 1`, `N = 0`. -/
noncomputable def ramifiedParameter : PadicLocalParameter p 2 where
  rho := ramifiedRho
  N := 0
  inertia_image_finite := by
    refine (Set.finite_range (Units.map ((Matrix.scalar (Fin 2)).comp
      (Int.castRingHom ℂ)).toMonoidHom : ℤˣ → Matrix.GeneralLinearGroup (Fin 2) ℂ)).subset ?_
    rintro A ⟨w, -, rfl⟩
    exact ⟨_, rfl⟩
  continuous_inertia := ⟨sqrtStabilizer, fun w _ hU => by
    apply Units.ext
    rw [ramifiedRho_val, sqrtSign_of_mem_sqrtStabilizer hU]
    simp⟩
  frobenius_semisimple w _ := by
    rw [ramifiedRho_val, Matrix.scalar_apply]
    exact isSemisimple_toLin'_diagonal _
  nilpotent := IsNilpotent.zero
  monodromy w n _ := by simp

lemma sqrtSign_cast_sq (σ : PadicGalois p) : ((((sqrtSign σ : ℤˣ) : ℤ) : ℂ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (sqrtSign σ) with h | h <;> simp [h]

lemma det_ramifiedParameter (w : weilGroup p) :
    Matrix.det (((ramifiedParameter (p := p)).rho w :
      Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  change Matrix.det ((ramifiedRho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [ramifiedRho_val, Matrix.scalar_apply, det_diagonal, Fin.prod_univ_two, ← sq,
    sqrtSign_cast_sq]

lemma exists_inertia_weil_neg :
    ∃ w : weilGroup p, IsPadicInertia (w : PadicGalois p) ∧ sqrtSign (w : PadicGalois p) = -1 := by
  obtain ⟨σ, hσ, hs⟩ := exists_inertia_neg_sqrtPL (p := p)
  exact ⟨⟨σ, 0, 0, (isPadicInertia_iff_frobeniusRelation σ).mp hσ⟩, hσ,
    sqrtSign_eq_neg_one_of σ hs⟩

lemma ramifiedParameter_invariants : (ramifiedParameter (p := p)).invariants = ⊥ := by
  obtain ⟨w, hw, hs⟩ := exists_inertia_weil_neg (p := p)
  refine eq_bot_iff.mpr ?_
  refine (inf_le_right.trans (iInf₂_le w hw)).trans ?_
  intro v hv
  rw [LinearMap.mem_ker] at hv
  change Matrix.toLin' ((ramifiedRho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) v - v = 0 at hv
  rw [ramifiedRho_val, hs] at hv
  rw [Submodule.mem_bot]
  have h2 : (2 : ℂ) • v = 0 := by
    rw [← neg_eq_zero, ← hv]
    ext i
    simp [Matrix.toLin'_apply, Matrix.scalar_apply]
    ring
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma localFactorPolynomial_ramifiedParameter (w : weilGroup p) :
    (ramifiedParameter (p := p)).localFactorPolynomial w = 1 := by
  rw [localFactorPolynomial_eq_of_invariants _ w ⊥ ramifiedParameter_invariants
    (fun v hv => by rw [(Submodule.mem_bot ℂ).mp hv, map_zero]; exact Submodule.zero_mem _),
    charpoly_restrict_bot, show (1 : ℂ[X]) = C 1 from C_1.symm, reverse_C]

/-! #### The symmetric square of the ramified parameter -/

/-- The symmetric-square local polynomial of a parameter, once its invariants are known. -/
lemma symSquareLocalPolynomial_eq_of_invariants (ρ : PadicLocalParameter p 2) (w : weilGroup p)
    (S : Submodule ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))) (hS : ρ.symSquareInvariants = S)
    (hf : ∀ v ∈ S, tensorSquareAction (((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) v ∈ S) :
    ρ.symSquareLocalPolynomial w = (LinearMap.charpoly (LinearMap.restrict (tensorSquareAction
      ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
        hf)).reverse := by
  subst hS
  rw [PadicLocalParameter.symSquareLocalPolynomial, dite_eq_left hf]

/-! ### The local data of a primitive form -/

lemma satake_mul_of_not_dvd (g : HolomorphicNewform) {p : ℕ} (h : ¬ p ∣ level g) :
    satakeAlpha g p * satakeBeta g p = 1 := by
  set L : ℂ := ((normalizedHeckeCoeff g p : ℝ) : ℂ)
  set S : ℂ := (L ^ 2 - 4 * (if p ∣ level g then 0 else 1)) ^ (1 / 2 : ℂ) with hSdef
  have hS : S ^ 2 = L ^ 2 - 4 * (if p ∣ level g then 0 else 1) := by
    rw [hSdef, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ (by norm_num)
  have hα : satakeAlpha g p = (L + S) / 2 := rfl
  have hβ : satakeBeta g p = (L - S) / 2 := rfl
  rw [ite_eq_right h] at hS
  rw [hα, hβ]
  linear_combination -hS / 4

/-- At `p ∥ q`, `λ_g(p)² p = 1` (from `|λ_g(p)| = p^{-1/2}`, `NewForms/LocalFactor.lean`). -/
lemma normalizedHeckeCoeff_sq_mul (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (h1 : p ∣ level g) (h2 : ¬ p ^ 2 ∣ level g) :
    (((normalizedHeckeCoeff g p : ℝ) : ℂ)) ^ 2 * p = 1 := by
  have habs := abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd g hp h1 h2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (normalizedHeckeCoeff g p) ^ 2 * p = 1 := by
    rw [← sq_abs, habs, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hp0.ne']
  exact_mod_cast hr

/-! ### The explicit parameter system -/

/-- The parameter of `g` at the prime `p`. -/
noncomputable def primeParameter (g : HolomorphicNewform) (p : ℕ) [hp : Fact p.Prime] :
    PadicLocalParameter p 2 :=
  if h : p ∣ level g then
    if h2 : p ^ 2 ∣ level g then ramifiedParameter
    else exactParameter _ (normalizedHeckeCoeff_sq_mul g hp.out h h2)
  else goodParameter _ _ (satake_mul_of_not_dvd g h)

/-- **The explicit parameter system** `Φ₀`. -/
noncomputable def Φ₀ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2
  | g, .real => realParameter (weight g - 1)
  | g, .prime p hp => haveI : Fact p.Prime := ⟨hp⟩; primeParameter g p

lemma isFormParameter_primeParameter (g : HolomorphicNewform) (p : ℕ) [hp : Fact p.Prime] :
    (∀ w : weilGroup p, Matrix.det ((((primeParameter g p).rho w :
        Matrix.GeneralLinearGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1) ∧
    ∀ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) (-1) →
      (primeParameter g p).localFactorPolynomial w = reciprocalLocalPolynomial g p := by
  unfold primeParameter
  split_ifs with h h2
  · refine ⟨det_ramifiedParameter, fun w _ => ?_⟩
    rw [localFactorPolynomial_ramifiedParameter, reciprocalLocalPolynomial, ite_eq_left h,
      normalizedHeckeCoeff_eq_zero_of_sq_dvd_level g hp.out h2]
    simp
  · refine ⟨det_exactParameter _ _, fun w hw => ?_⟩
    rw [localFactorPolynomial_exactParameter _ _ w ((hasFrobeniusDegree_iff w _).mp hw),
      reciprocalLocalPolynomial, ite_eq_left h]
    simp
  · refine ⟨det_goodParameter _ _ _, fun w hw => ?_⟩
    rw [localFactorPolynomial_goodParameter _ _ _ w ((hasFrobeniusDegree_iff w _).mp hw),
      reciprocalLocalPolynomial, ite_eq_right h, satakeAlpha_add_satakeBeta, satake_mul_of_not_dvd g
          h]
    simp

/-- **`Φ₀` is a parameter system**: `IsFormParameter g v (Φ₀ g v)` for every primitive form `g`
and every place `v`. -/
theorem isFormParameterSystem_Φ₀ : IsFormParameterSystem Φ₀ := by
  intro g v
  cases v with
  | real => exact isFormParameter_realParameter g
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact isFormParameter_primeParameter g p

/-- **The chosen system `formParameterSystem` is a parameter system**: in the branch where no
system with `HasSymSquareProperties` exists, the `Classical.epsilon` choices are parameters, as
`Φ₀ g v` witnesses. -/
theorem isFormParameterSystem_formParameterSystem : IsFormParameterSystem formParameterSystem := by
  unfold formParameterSystem
  split_ifs with h
  · exact h.choose_spec.1
  · intro g v
    exact Classical.epsilon_spec ⟨Φ₀ g v, isFormParameterSystem_Φ₀ g v⟩


end AnalyticRankExpDecay.LocalParameters

end
