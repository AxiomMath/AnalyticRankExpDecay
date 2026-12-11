module

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Coalgebra.CoassocSimps

import AnalyticRankExpDecay.LocalParameters.Explicit
import AnalyticRankExpDecay.NewForms.LocalFactor
import Mathlib.Tactic.TypeStar

/-!
# The symmetric-square local polynomial at primes exactly dividing the level

Let `ρ` be a two-dimensional Weil–Deligne parameter at `p` with `det ρ = 1` whose local polynomial
on `V^{I} ∩ ker N` at an element `w` is `1 - λ X` with `λ ≠ 0`. Then `V^{I} ∩ ker N` is a line
`ℂ ℓ` with `ρ(w) ℓ = λ ℓ` (dimension `0` would give `1`, dimension `2` a nonzero `X²`
coefficient); inertia acts trivially on it (`ρ(u)` fixes `ℓ`, has determinant one and finite
order, hence is `1`); `N ≠ 0`, `N ℓ = 0` and `N v = ℓ` for some `v`, so `(ℓ, v)` is a basis; and
`(Sym² V)^{I} ∩ ker(N ⊗ 1 + 1 ⊗ N)` is the line `ℂ (ℓ ⊗ ℓ)`, on which `ρ(w) ⊗ ρ(w)` acts by
`λ²`. So the symmetric-square local polynomial is `1 - λ² X`.

For a parameter system `Φ` and `p ∥ q_g`, `IsFormParameterSystem` gives exactly these hypotheses
with `λ = λ_g(p)` and `|λ_g(p)| = p^{-1/2}`, so the polynomial has real coefficients and its only
root `λ^{-2} = p` lies outside the unit disc.

## Main results

- `symSquareLocalPolynomial_eq_of_line`: the symmetric-square local polynomial is `1 - λ² X`
  when the local polynomial is `1 - λ X`, `λ ≠ 0` and `det ρ = 1`.
- `symSquareLocalPolynomial_exact`: for a parameter system at `p ∥ q_g` it is `1 - λ_g(p)² X`.
- `symSquareLocalReal_exact`, `symSquareLocalRoots_exact`: its coefficients are real and it has
  no zero in the open unit disc.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Polynomial TensorProduct

/-! ### Linear algebra -/

/-- The characteristic polynomial of a restriction to a line on which the map is `c`. -/
private theorem charpoly_restrict_line {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) {t : V} (ht : t ≠ 0)
    (hS : S = Submodule.span ℂ {t}) (f : V →ₗ[ℂ] V) (c : ℂ) (hft : f t = c • t)
    (hf : ∀ v ∈ S, f v ∈ S) : (f.restrict hf).charpoly = X - C c := by
  have hr : Module.finrank ℂ S = 1 := by rw [hS]; exact finrank_span_singleton ht
  let b := Module.finBasisOfFinrankEq ℂ S hr
  have hb : ∀ v ∈ S, f v = c • v := by
    intro v hv
    rw [hS, Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    rw [map_smul, hft, smul_comm]
  rw [LocalParameters.charpoly_restrict_eq S f hf b (Matrix.of fun _ _ => c) (fun j => by
    rw [hb _ (b j).2, Fin.sum_univ_one, Subsingleton.elim j 0]; simp)]
  unfold Matrix.charpoly
  rw [Matrix.det_unique]
  simp

/-- A `2 × 2` matrix of determinant one and finite order fixing a nonzero vector is the identity. -/
private theorem eq_one_of_det_of_pow {B : Matrix (Fin 2) (Fin 2) ℂ} (hdet : B.det = 1)
    {m : ℕ} (hm : 0 < m) (hpow : B ^ m = 1) {ℓ : Fin 2 → ℂ} (hℓ : ℓ ≠ 0)
    (hfix : B.mulVec ℓ = ℓ) : B = 1 := by
  set E := B - 1 with hE
  have hEℓ : E.mulVec ℓ = 0 := by
    rw [hE, Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hdetE : E.det = 0 := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨ℓ, hℓ, hEℓ⟩
  have htr : E.trace = 0 := by
    have h1 : B = 1 + E := by rw [hE]; abel
    rw [h1, Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two] at hdetE
    rw [Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdet
    linear_combination hdet - hdetE
  have hE2 : E * E = 0 := by
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdetE
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (E 0 0) * htr - hdetE
    · linear_combination (E 0 1) * htr
    · linear_combination (E 1 0) * htr
    · linear_combination (E 1 1) * htr - hdetE
  have hB : B = 1 + E := by rw [hE]; abel
  have hpowE : ∀ n : ℕ, (1 + E) ^ n = 1 + (n : ℂ) • E := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hE2, smul_zero,
        add_zero]
      push_cast
      rw [add_smul, one_smul]
      abel
  rw [hB, hpowE m] at hpow
  have hmE : (m : ℂ) • E = 0 := by
    have := congrArg (fun M => M - 1) hpow
    simpa using this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hE0 : E = 0 := by
    have := congrArg (fun M => (m : ℂ)⁻¹ • M) hmE
    simpa [smul_smul, inv_mul_cancel₀ hm'] using this
  rw [hB, hE0, add_zero]

/-! ### Parameters whose local polynomial is linear -/

section Parameter

variable {p : ℕ} [Fact p.Prime]

/-- Inertia elements are closed under multiplication. -/
private theorem isPadicInertia_mul {σ τ : PadicGalois p} (hσ : IsPadicInertia σ)
    (hτ : IsPadicInertia τ) : IsPadicInertia (σ * τ) := by
  intro x
  have e : galoisOnIntegers (σ * τ) x = galoisOnIntegers σ (galoisOnIntegers τ x) := rfl
  rw [e, hσ, hτ]

private theorem isPadicInertia_pow {σ : PadicGalois p} (hσ : IsPadicInertia σ) (n : ℕ) :
    IsPadicInertia (σ ^ n) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => rw [pow_succ]; exact isPadicInertia_mul ih hσ

/-- The image of an inertia element has finite order. -/
private theorem exists_pow_rho_eq_one (ρ : PadicLocalParameter p 2) (u : weilGroup p)
    (hu : IsPadicInertia (u : PadicGalois p)) :
    ∃ m : ℕ, 0 < m ∧ ((ρ.rho u : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1 := by
  have hmem : ∀ n : ℕ, ρ.rho (u ^ (n + 1)) ∈ {A : Matrix.GeneralLinearGroup (Fin 2) ℂ |
      ∃ w : weilGroup p, IsPadicInertia (w : PadicGalois p) ∧ ρ.rho w = A} := fun n =>
    ⟨u ^ (n + 1), by rw [Subgroup.coe_pow]; exact isPadicInertia_pow hu _, rfl⟩
  obtain ⟨a, b, hab, heq⟩ := ρ.inertia_image_finite.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨b - a, by omega, ?_⟩
  rw [map_pow, map_pow] at heq
  have h1 : ρ.rho u ^ (b + 1) = ρ.rho u ^ (a + 1) * ρ.rho u ^ (b - a) := by
    rw [← pow_add]; congr 1; omega
  rw [h1] at heq
  have h2 : ρ.rho u ^ (b - a) = 1 := by
    have := congrArg (fun A => (ρ.rho u ^ (a + 1))⁻¹ * A) heq
    simpa using this.symm
  rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]

/-- The local-polynomial hypothesis forces the restriction of `ρ(w)` to preserve the invariants. -/
private theorem invariants_preserved {ρ : PadicLocalParameter p 2} {w : weilGroup p} {lam : ℂ}
    (hloc : ρ.localFactorPolynomial w = 1 - C lam * X) :
    ∀ v ∈ ρ.invariants, Matrix.toLin' ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) v ∈ ρ.invariants := by
  classical
  by_contra h
  unfold PadicLocalParameter.localFactorPolynomial at hloc
  rw [dite_eq_right h] at hloc
  have := congrArg (fun q : ℂ[X] => q.coeff 0) hloc
  simp at this

/-- The invariants are a line on which `ρ(w)` acts by `λ`. -/
private theorem invariants_line {ρ : PadicLocalParameter p 2} {w : weilGroup p} {lam : ℂ}
    (hlam : lam ≠ 0) (hloc : ρ.localFactorPolynomial w = 1 - C lam * X)
    (hdet : Matrix.det ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    ∃ ℓ : Fin 2 → ℂ, ℓ ≠ 0 ∧ ρ.invariants = Submodule.span ℂ {ℓ} ∧
      Matrix.toLin' ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) ℓ = lam • ℓ := by
  classical
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hA
  have hpres := invariants_preserved hloc
  have hrev : ((Matrix.toLin' A).restrict hpres).charpoly.reverse = 1 - C lam * X := by
    have h := hloc
    unfold PadicLocalParameter.localFactorPolynomial at h
    rwa [dite_eq_left hpres] at h
  have hle := Submodule.finrank_le ρ.invariants
  rw [Module.finrank_fin_fun] at hle
  have hdeg := LinearMap.charpoly_natDegree ((Matrix.toLin' A).restrict hpres)
  interval_cases hk : Module.finrank ℂ ρ.invariants
  · -- dimension zero: the charpoly is `1`
    exfalso
    have h1 : ((Matrix.toLin' A).restrict hpres).charpoly = 1 :=
      (Polynomial.Monic.natDegree_eq_zero (LinearMap.charpoly_monic _)).mp hdeg
    rw [h1, ← C_1, reverse_C] at hrev
    have := congrArg (fun q : ℂ[X] => q.coeff 1) hrev
    exact hlam (by simpa [coeff_one] using this)
  · -- dimension one
    obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hk
    set ℓ : Fin 2 → ℂ := (v : Fin 2 → ℂ) with hℓ
    have hℓ0 : ℓ ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hspan : ρ.invariants = Submodule.span ℂ {ℓ} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨c, hc⟩ := hvspan ⟨x, hx⟩
        rw [Submodule.mem_span_singleton]
        exact ⟨c, by simpa [hℓ] using congrArg Subtype.val hc⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact v.2
    obtain ⟨μ, hμ⟩ := hvspan ⟨Matrix.toLin' A ℓ, hpres ℓ v.2⟩
    have hAμ : Matrix.toLin' A ℓ = μ • ℓ := by
      simpa [hℓ] using (congrArg Subtype.val hμ).symm
    have hcp := charpoly_restrict_line ρ.invariants hℓ0 hspan (Matrix.toLin' A) μ hAμ hpres
    rw [hcp, LocalParameters.reverse_X_sub_C] at hrev
    have := congrArg (fun q : ℂ[X] => q.coeff 1) hrev
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_one, one_ne_zero,
      ↓reduceIte, coeff_mul_X, coeff_C, zero_sub, neg_inj] at this
    exact ⟨ℓ, hℓ0, hspan, by rw [hAμ, this]⟩
  · -- dimension two: a nonzero `X²` coefficient
    exfalso
    have hI : ρ.invariants = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hk, Module.finrank_fin_fun])
    have hcp : ((Matrix.toLin' A).restrict hpres).charpoly = A.charpoly := by
      have hb := LocalParameters.charpoly_restrict_eq ρ.invariants (Matrix.toLin' A) hpres
        ((Pi.basisFun ℂ (Fin 2)).map (LinearEquiv.ofTop ρ.invariants hI).symm) A (fun j => by
          ext k
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
            Finset.sum_apply])
      exact hb
    rw [hcp] at hrev
    have hnd : A.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    have hc := congrArg (fun q : ℂ[X] => q.coeff 2) hrev
    rw [coeff_reverse, hnd, revAt_le (by norm_num), Matrix.charpoly_fin_two] at hc
    simp [coeff_X, coeff_C, coeff_one, hdet] at hc

/-- **The symmetric-square local polynomial in the case of a line of invariants.** -/
theorem symSquareLocalPolynomial_eq_of_line (ρ : PadicLocalParameter p 2) (w : weilGroup p)
    (lam : ℂ) (hlam : lam ≠ 0) (hloc : ρ.localFactorPolynomial w = 1 - C lam * X)
    (hdet : ∀ u : weilGroup p, Matrix.det ((ρ.rho u : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    ρ.symSquareLocalPolynomial w = 1 - C (lam ^ 2) * X := by
  classical
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    ((ρ.rho w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hA
  obtain ⟨ℓ, hℓ0, hspan, hAℓ⟩ := invariants_line hlam hloc (hdet w)
  have hℓI : ℓ ∈ ρ.invariants := by rw [hspan]; exact Submodule.mem_span_singleton_self ℓ
  have hℓN : Matrix.toLin' ρ.N ℓ = 0 := (Submodule.mem_inf.1 hℓI).1
  -- inertia acts trivially
  have hinert : ∀ u : weilGroup p, IsPadicInertia (u : PadicGalois p) →
      ((ρ.rho u : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    intro u hu
    obtain ⟨m, hm, hpow⟩ := exists_pow_rho_eq_one ρ u hu
    have hfix : ((ρ.rho u : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec ℓ = ℓ := by
      have h1 := (Submodule.mem_inf.1 hℓI).2
      rw [Submodule.mem_iInf] at h1
      have h2 := h1 u
      rw [Submodule.mem_iInf] at h2
      have h3 := h2 hu
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h3
      simpa [Matrix.toLin'_apply] using h3
    exact eq_one_of_det_of_pow (hdet u) hm hpow hℓ0 hfix
  have hinvN : ∀ v : Fin 2 → ℂ, Matrix.toLin' ρ.N v = 0 → v ∈ ρ.invariants := by
    intro v hv
    refine Submodule.mem_inf.2 ⟨hv, ?_⟩
    rw [Submodule.mem_iInf]
    intro u
    rw [Submodule.mem_iInf]
    intro hu
    rw [LinearMap.mem_ker, hinert u hu]
    simp
  -- `N ≠ 0`
  have hN0 : Matrix.toLin' ρ.N ≠ 0 := by
    intro h0
    have hI : ρ.invariants = ⊤ := by
      rw [eq_top_iff]
      intro v _
      exact hinvN v (by rw [h0]; rfl)
    have h1 : Module.finrank ℂ ρ.invariants = 1 := by rw [hspan]; exact finrank_span_singleton hℓ0
    rw [hI, finrank_top, Module.finrank_fin_fun] at h1
    exact absurd h1 (by norm_num)
  -- `N² = 0`
  have hN2 : Matrix.toLin' ρ.N * Matrix.toLin' ρ.N = 0 := by
    have hnil : IsNilpotent (Matrix.toLin' ρ.N) := by
      obtain ⟨k, hk⟩ := ρ.nilpotent
      exact ⟨k, by rw [← Matrix.toLin'_pow, hk, map_zero]⟩
    have hcp := IsNilpotent.charpoly_eq_X_pow_finrank hnil
    rw [Module.finrank_fin_fun] at hcp
    have hCH := LinearMap.aeval_self_charpoly (Matrix.toLin' ρ.N)
    rw [hcp] at hCH
    simpa [sq] using hCH
  -- a vector `v` with `N v = ℓ`
  obtain ⟨v0, hv0⟩ : ∃ v0, Matrix.toLin' ρ.N v0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hN0 (LinearMap.ext h)
  have hNv0 : Matrix.toLin' ρ.N v0 ∈ ρ.invariants := by
    apply hinvN
    have := congrArg (fun F => F v0) hN2
    simpa using this
  rw [hspan, Submodule.mem_span_singleton] at hNv0
  obtain ⟨c, hc⟩ := hNv0
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hv0 hc.symm
  set v : Fin 2 → ℂ := c⁻¹ • v0 with hv
  have hNv : Matrix.toLin' ρ.N v = ℓ := by
    rw [hv, map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hli : LinearIndependent ℂ ![ℓ, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (Matrix.toLin' ρ.N) hst
    rw [map_add, map_smul, map_smul, hℓN, hNv, smul_zero, zero_add, map_zero] at h1
    have ht : t = 0 := by
      rcases smul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hℓ0
    rw [ht, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hℓ0, ht⟩
  let bV : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbV0 : bV 0 = ℓ := by simp [bV]
  have hbV1 : bV 1 = v := by simp [bV]
  let bT := bV.tensorProduct bV
  set t : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) := ℓ ⊗ₜ ℓ with ht
  have ht0 : t ≠ 0 := by
    have : t = bT (0, 0) := by simp [bT, Module.Basis.tensorProduct_apply, hbV0, ht]
    rw [this]; exact bT.ne_zero _
  -- the symmetric-square invariants are the line through `ℓ ⊗ ℓ`
  have hN0' : Matrix.toLin' ρ.N (bV 0) = 0 := by rw [hbV0]; exact hℓN
  have hN1' : Matrix.toLin' ρ.N (bV 1) = bV 0 := by rw [hbV0, hbV1]; exact hNv
  have hcoord : ∀ (a b i j : Fin 2),
      bT.repr (bV a ⊗ₜ bV b) (i, j) = if a = i ∧ b = j then 1 else 0 := by
    intro a b i j
    simp only [bT, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self]
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp
  have htb : t = bV 0 ⊗ₜ bV 0 := by rw [ht, hbV0]
  have hS : ρ.symSquareInvariants = Submodule.span ℂ {t} := by
    apply le_antisymm
    · intro x hx
      have hsym := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).1
      have hker := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).2
      rw [symmetricTensors, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hsym
      have hsym' : TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x = x := by simpa using hsym
      rw [LinearMap.mem_ker] at hker
      have hx' : x = (bT.repr x (0, 0) • (bV 0 ⊗ₜ bV 0) + bT.repr x (0, 1) • (bV 0 ⊗ₜ bV 1)) +
          (bT.repr x (1, 0) • (bV 1 ⊗ₜ bV 0) + bT.repr x (1, 1) • (bV 1 ⊗ₜ bV 1)) := by
        conv_lhs => rw [← bT.sum_repr x]
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, bT, Module.Basis.tensorProduct_apply]
      set c00 := bT.repr x (0, 0)
      set c01 := bT.repr x (0, 1)
      set c10 := bT.repr x (1, 0)
      set c11 := bT.repr x (1, 1)
      have hMx : tensorSquareMonodromy ρ.N x =
          (c01 + c10) • (bV 0 ⊗ₜ bV 0) + c11 • (bV 0 ⊗ₜ bV 1) + c11 • (bV 1 ⊗ₜ bV 0) := by
        rw [hx']
        simp only [tensorSquareMonodromy, map_add, map_smul, LinearMap.add_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, hN0', hN1', TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
          add_smul, smul_add]
        abel
      have hcomm : TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x =
          (c00 • (bV 0 ⊗ₜ bV 0) + c01 • (bV 1 ⊗ₜ bV 0)) +
            (c10 • (bV 0 ⊗ₜ bV 1) + c11 • (bV 1 ⊗ₜ bV 1)) := by
        rw [hx']
        simp only [map_add, map_smul, TensorProduct.comm_tmul]
      have e01 := congrArg (fun y => bT.repr y (0, 1)) hker
      have e00 := congrArg (fun y => bT.repr y (0, 0)) hker
      have es := congrArg (fun y => bT.repr y (0, 1)) hsym'
      simp only [hMx, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, hcoord] at e01 e00
      rw [hcomm] at es
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hcoord] at es
      norm_num at e01 e00 es
      have h10 : c10 = c01 := es
      have h01 : c01 = 0 := by
        have h2 : (2 : ℂ) * c01 = 0 := by linear_combination e00 - h10
        simpa using h2
      rw [hx', e01, h01, h10, h01, Submodule.mem_span_singleton]
      exact ⟨c00, by simp [htb]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · rw [symmetricTensors, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ht]
        simp
      · rw [LinearMap.mem_ker, ht]
        simp [tensorSquareMonodromy, hℓN]
      · rw [Submodule.mem_iInf]
        intro u
        rw [Submodule.mem_iInf]
        intro hu
        rw [LinearMap.mem_ker, hinert u hu]
        simp [tensorSquareAction, TensorProduct.map_id]
  have hAt : tensorSquareAction A t = (lam ^ 2) • t := by
    rw [ht, tensorSquareAction, TensorProduct.map_tmul, hAℓ, TensorProduct.smul_tmul_smul, sq]
  have hpres2 : ∀ x ∈ ρ.symSquareInvariants, tensorSquareAction A x ∈ ρ.symSquareInvariants := by
    intro x hx
    rw [hS, Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a * lam ^ 2, by rw [map_smul, hAt, smul_smul]⟩
  unfold PadicLocalParameter.symSquareLocalPolynomial
  rw [dite_eq_left hpres2,
    charpoly_restrict_line ρ.symSquareInvariants ht0 hS _ (lam ^ 2) hAt hpres2,
    LocalParameters.reverse_X_sub_C]

end Parameter

/-! ### Parameter systems at primes exactly dividing the level -/

/-- The symmetric-square local polynomial of any parameter system at `p ∥ q_g` is
`1 - λ_g(p)² X`. -/
theorem symSquareLocalPolynomial_exact {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : p ∣ level g) (hpq2 : ¬ p ^ 2 ∣ level g) :
    haveI : Fact p.Prime := ⟨hp⟩
    (Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) =
      1 - C (((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2) * X := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hΦ g (.prime p hp) with ⟨hdet, hloc⟩
  have hloc' := hloc _ geometricFrobeniusLift_hasFrobeniusDegree
  have habs := abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd g hp hpq hpq2
  have hlam : ((normalizedHeckeCoeff g p : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero] at h
    rw [h, abs_zero] at habs
    have : (0 : ℝ) < (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    linarith
  refine symSquareLocalPolynomial_eq_of_line _ _ _ hlam ?_ hdet
  rw [hloc', reciprocalLocalPolynomial, ite_eq_left hpq, zero_mul, add_zero]

/-- At `p ∥ q_g`, the symmetric-square local polynomial of every parameter system has real
coefficients. -/
theorem symSquareLocalReal_exact {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : p ∣ level g) (hpq2 : ¬ p ^ 2 ∣ level g) (i : ℕ) :
    haveI : Fact p.Prime := ⟨hp⟩
    (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).coeff i).im = 0 := by
  rw [symSquareLocalPolynomial_exact hΦ g hp hpq hpq2]
  have : (1 - C (((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2) * X : ℂ[X]) =
      (1 - C ((normalizedHeckeCoeff g p) ^ 2) * X : ℝ[X]).map Complex.ofRealHom := by
    simp
  rw [this, Polynomial.coeff_map]
  simp

/-- At `p ∥ q_g`, the symmetric-square local polynomial of every parameter system has no zero in
the open unit disc: its only root is `λ_g(p)^{-2} = p`. -/
theorem symSquareLocalRoots_exact {Φ : HolomorphicNewform → (v : RationalPlace) →
    LocalParameter v 2} (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : p ∣ level g) (hpq2 : ¬ p ^ 2 ∣ level g) (z : ℂ) (hz : ‖z‖ < 1) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0 := by
  rw [symSquareLocalPolynomial_exact hΦ g hp hpq hpq2]
  have habs := abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd g hp hpq hpq2
  have hle : |normalizedHeckeCoeff g p| ≤ 1 := by
    rw [habs]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : ((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * z = 1 := by linear_combination -h
  have : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |normalizedHeckeCoeff g p| ^ 2 * ‖z‖ ≤ 1 * ‖z‖ := by
          gcongr; exact pow_le_one₀ (abs_nonneg _) hle
      _ < 1 := by rw [one_mul]; exact hz
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

end AnalyticRankExpDecay

end
