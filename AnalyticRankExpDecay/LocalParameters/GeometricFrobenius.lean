/- Parts of this file are adapted from ImperialCollegeLondon/FLT
(`FLT/Deformations/RepresentationTheory/{Frobenius,AbsoluteGaloisGroup}.lean`, commit 9b206551,
Apache License 2.0, authors Andrew Yang and Kevin Buzzard). -/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Invariant.Defs

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Tactic.Lemma

/-!
# A geometric Frobenius lift in the Weil group of `ℚ_p`

We prove that the Weil group `weilGroup p` contains an element acting on the residue ring
`𝒪 / 𝔪` of the integers `𝒪` of `ℚ̄_p` as the inverse of the arithmetic Frobenius, i.e. an element
of Frobenius degree `-1`. Hence `geometricFrobeniusLift p` (a `Classical.epsilon` choice) really
is a geometric Frobenius lift.

The proof:
* the spectral norm of `ℚ̄_p / ℚ_p` is multiplicative, and an element of spectral norm `≤ 1` is
  integral over `ℤ_p`; hence `padicMaximalIdeal p = √(p𝒪)` consists exactly of the integers of
  spectral norm `< 1`, and it is a prime ideal lying over `pℤ_p`;
* the absolute Galois group is profinite and acts continuously on `𝒪` (discrete), with invariants
  `ℤ_p`; so Mathlib's `Ideal.Quotient.stabilizerHom_surjective_of_profinite` lifts the arithmetic
  Frobenius of the residue field `𝒪/𝔪` (an algebraic extension of `𝔽_p`, hence perfect);
* the inverse of this lift has Frobenius degree `-1`.

The basic facts on `𝒪` proved here (the Galois action, its invariants, the prime
`padicMaximalIdeal p`, continuity) are also used by `WeilGroup.lean` and `TrivialSymSquare/*`.

The argument is that of the FLT project for the existence of arithmetic Frobenius elements
(`IsArithFrobAt.exists_of_isInvariant_of_profinite`) and for the integrality of elements of
spectral norm `≤ 1`, specialized to `ℤ_p ⊆ ℚ_p`.

## Main results

* `isIntegral_of_norm_le_one`: an element of `ℚ̄_p` of spectral norm `≤ 1` is integral over `ℤ_p`.
* `mem_padicMaximalIdeal_iff`, `padicMaximalIdeal_isPrime`: `padicMaximalIdeal p` is the prime
  ideal of the integers of spectral norm `< 1`.
* `exists_geometricFrobenius`: the Weil group of `ℚ_p` contains a geometric Frobenius lift.
* `geometricFrobeniusLift_hasFrobeniusDegree`: the chosen lift has Frobenius degree `-1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

instance isIntegrallyClosed_padicInt : IsIntegrallyClosed ℤ_[p] := inferInstance

/-! ### The Galois action on the integers of `ℚ̄_p` -/

/-- The action of `Gal(ℚ̄_p/ℚ_p)` on the integers `𝒪` of `ℚ̄_p` (by `galoisOnIntegers`). -/
@[instance_reducible]
noncomputable def galoisActionOnIntegers :
    MulSemiringAction (PadicGalois p) (PadicIntegers p) where
  smul σ x := galoisOnIntegers σ x
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ _ _ := Subtype.ext (map_add σ _ _)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ _ _ := Subtype.ext (map_mul σ _ _)

attribute [local instance] galoisActionOnIntegers

lemma smul_val (σ : PadicGalois p) (x : PadicIntegers p) :
    ((σ • x : PadicIntegers p) : AlgebraicClosure ℚ_[p]) = σ x := rfl

instance smulCommClass_integers :
    SMulCommClass (PadicGalois p) ℤ_[p] (PadicIntegers p) where
  smul_comm σ a x := by
    apply Subtype.ext
    rw [smul_val]
    change σ (a • (x : AlgebraicClosure ℚ_[p])) = a • σ x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (AlgebraicClosure ℚ_[p]), σ.commutes]

instance isGalois_algebraicClosure :
    IsGalois ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, inferInstance⟩

instance isInvariant_integers :
    Algebra.IsInvariant ℤ_[p] (PadicIntegers p) (PadicGalois p) where
  isInvariant x hx := by
    have hfix : (x : AlgebraicClosure ℚ_[p]) ∈
        (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) :=
      (InfiniteGalois.fixedField_fixingSubgroup
        (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))).le
        fun σ => congrArg Subtype.val (hx σ)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hfix
    have hint : IsIntegral ℤ_[p] (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) c) := by
      rw [hc]; exact x.2
    rw [isIntegral_algebraMap_iff] at hint
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p]) (K := ℚ_[p])).mp hint
    refine ⟨z, Subtype.ext ?_⟩
    rw [← hc, ← IsScalarTower.algebraMap_apply]
    rfl

/-! ### The spectral norm and the maximal ideal of `𝒪` -/

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

/-- An element of `ℚ̄_p` of spectral norm at most one is integral over `ℤ_p` (after FLT's
`isIntegral_of_spectralNorm_le_one`). -/
lemma isIntegral_of_norm_le_one {x : AlgebraicClosure ℚ_[p]} (hx : N x ≤ 1) :
    IsIntegral ℤ_[p] x := by
  rw [spectralMulAlgNorm_def] at hx
  have hmon := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).isIntegral
  have hlift : minpoly ℚ_[p] x ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ?_
    have hle : ‖(minpoly ℚ_[p] x).coeff i‖ ≤ 1 := by
      have := (ciSup_le_iff (spectralValueTerms_bddAbove _)).mp hx i
      simp only [spectralValueTerms] at this
      split_ifs at this with h
      · conv_rhs at this =>
          rw [← Real.one_rpow (1 / ((minpoly ℚ_[p] x).natDegree - (i : ℝ)) : ℝ)]
        rwa [Real.rpow_le_rpow_iff (by positivity) (by positivity)] at this
        have : (i : ℝ) < (minpoly ℚ_[p] x).natDegree := by exact_mod_cast h
        have : 0 < (minpoly ℚ_[p] x).natDegree - (i : ℝ) := by linarith
        positivity
      · obtain h | h := (le_of_not_gt h).eq_or_lt
        · rw [← h, hmon.coeff_natDegree, norm_one]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
    exact ⟨⟨_, hle⟩, rfl⟩
  obtain ⟨P, hP, -, hP'⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  refine ⟨P, hP', ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], hP, minpoly.aeval]

lemma norm_natCast_p :
    N ((p : ℕ) : AlgebraicClosure ℚ_[p]) = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])), spectralMulAlgNorm_def,
    spectralNorm_extends, Padic.norm_p]

/-- An integer of `ℚ̄_p` lies in `padicMaximalIdeal p = √(p𝒪)` iff its spectral norm is `< 1`. -/
lemma mem_padicMaximalIdeal_iff (x : PadicIntegers p) :
    x ∈ padicMaximalIdeal p ↔ N (x : AlgebraicClosure ℚ_[p]) < 1 := by
  have hp0 : ((p : ℕ) : AlgebraicClosure ℚ_[p]) ≠ 0 := by
    exact_mod_cast hp.out.ne_zero
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn
    have hyL : (y : AlgebraicClosure ℚ_[p]) * (p : AlgebraicClosure ℚ_[p]) =
        (x : AlgebraicClosure ℚ_[p]) ^ n := by
      have := congrArg Subtype.val hy
      simpa using this
    by_contra hlt
    push Not at hlt
    have hx0 : (x : AlgebraicClosure ℚ_[p]) ≠ 0 := by
      intro h; rw [h, map_zero] at hlt; exact absurd hlt (by norm_num)
    have hinv : N ((x : AlgebraicClosure ℚ_[p])⁻¹) ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt
    have hint := (isIntegral_of_norm_le_one hinv).pow n
    have hprod : IsIntegral ℤ_[p] ((y : AlgebraicClosure ℚ_[p]) *
        ((x : AlgebraicClosure ℚ_[p])⁻¹) ^ n) := y.2.mul hint
    have heq : (y : AlgebraicClosure ℚ_[p]) * ((x : AlgebraicClosure ℚ_[p])⁻¹) ^ n =
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) ((p : ℚ_[p])⁻¹) := by
      have hy0 : (y : AlgebraicClosure ℚ_[p]) ≠ 0 := by
        intro h; rw [h, zero_mul] at hyL; exact pow_ne_zero n hx0 hyL.symm
      rw [map_inv₀, map_natCast, inv_pow, ← hyL]
      field_simp
    rw [heq, isIntegral_algebraMap_iff] at hprod
    obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p]) (K := ℚ_[p])).mp hprod
    have h1 : ‖((p : ℚ_[p])⁻¹)‖ ≤ 1 := by
      rw [← hz]; exact z.norm_le_one
    rw [norm_inv, Padic.norm_p, inv_inv] at h1
    exact absurd h1 (by exact_mod_cast (not_le.mpr hp.out.one_lt))
  · intro hlt
    have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpinv hlt
    have hnorm : N ((x : AlgebraicClosure ℚ_[p]) ^ n * ((p : AlgebraicClosure ℚ_[p]))⁻¹) ≤ 1 := by
      rw [map_mul, map_pow, map_inv₀, norm_natCast_p, inv_inv]
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      calc N (x : AlgebraicClosure ℚ_[p]) ^ n * p ≤ (p : ℝ)⁻¹ * p := by gcongr
        _ = 1 := inv_mul_cancel₀ hp'.ne'
    have hint := isIntegral_of_norm_le_one hnorm
    refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨⟨_, hint⟩, Subtype.ext ?_⟩⟩
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    push_cast
    field_simp

lemma padicMaximalIdeal_isPrime : (padicMaximalIdeal p).IsPrime where
  ne_top' h := by
    have := (mem_padicMaximalIdeal_iff (1 : PadicIntegers p)).mp (h ▸ Submodule.mem_top)
    simp at this
  mem_or_mem' {x y} hxy := by
    rw [mem_padicMaximalIdeal_iff] at hxy ⊢
    rw [mem_padicMaximalIdeal_iff]
    by_contra h
    push Not at h
    simp only [MulMemClass.coe_mul, map_mul] at hxy
    nlinarith [h.1, h.2]

/-! ### Lifting the Frobenius -/

private lemma padicMaximalIdeal_under :
    (padicMaximalIdeal p).under ℤ_[p] = IsLocalRing.maximalIdeal ℤ_[p] := by
  have := padicMaximalIdeal_isPrime (p := p)
  apply le_antisymm
  · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.under ℤ_[p] (padicMaximalIdeal p)).ne_top
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap ℤ_[p] (PadicIntegers p) p ∈ padicMaximalIdeal p
    rw [map_natCast]
    exact Ideal.le_radical (Ideal.subset_span rfl)

/-- The Galois action on the (discrete) integers `𝒪` is continuous: stabilizers are open in the
Krull topology. -/
lemma continuousSMul_integers [TopologicalSpace (PadicIntegers p)]
    [DiscreteTopology (PadicIntegers p)] :
    ContinuousSMul (PadicGalois p) (PadicIntegers p) := by
  refine ⟨continuous_discrete_rng.mpr fun y => ?_⟩
  have : (fun q : PadicGalois p × PadicIntegers p => q.1 • q.2) ⁻¹' {y} =
      ⋃ x : PadicIntegers p, {g : PadicGalois p | g • x = y} ×ˢ {x} := by
    ext ⟨g, x⟩; simp
  rw [this]
  refine isOpen_iUnion fun x => IsOpen.prod ?_ (isOpen_discrete _)
  obtain h | ⟨g, hg⟩ := Set.eq_empty_or_nonempty {g : PadicGalois p | g • x = y}
  · rw [h]; exact isOpen_empty
  · have hstab := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (x : AlgebraicClosure ℚ_[p])
    convert hstab.preimage (Homeomorph.mulLeft g⁻¹).continuous using 1
    ext g'
    simp only [Set.mem_ofPred_eq] at hg
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, Homeomorph.coe_mulLeft]
    rw [← hg, Subtype.ext_iff, smul_val, smul_val, mul_smul, inv_smul_eq_iff]
    rfl

/-- The residue ring `ℤ_p / (𝔪 ∩ ℤ_p)` is `ℤ/p`. -/
private noncomputable def residueEquiv :
    ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p] ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (padicMaximalIdeal_under.trans PadicInt.ker_toZMod.symm)).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

attribute [local instance] Ideal.Quotient.field in
/-- An arithmetic Frobenius lift: `σ(x) ≡ x^p (mod 𝔪)` for all `x ∈ 𝒪` (after FLT's
`IsArithFrobAt.exists_of_isInvariant_of_profinite`). -/
private lemma exists_arithFrob : ∃ σ : PadicGalois p, ∀ x : PadicIntegers p,
    Ideal.Quotient.mk (padicMaximalIdeal p) (σ • x) =
      Ideal.Quotient.mk (padicMaximalIdeal p) x ^ p := by
  let : TopologicalSpace (PadicIntegers p) := ⊥
  have : DiscreteTopology (PadicIntegers p) := ⟨rfl⟩
  have : ContinuousSMul (PadicGalois p) (PadicIntegers p) := continuousSMul_integers
  have := padicMaximalIdeal_isPrime (p := p)
  have hPmax : ((padicMaximalIdeal p).under ℤ_[p]).IsMaximal := by
    rw [padicMaximalIdeal_under]; infer_instance
  have : (padicMaximalIdeal p).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under _ hPmax
  have : CharP (ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p]) p :=
    charP_of_injective_ringHom (f := (residueEquiv (p := p)).symm.toRingHom)
      (residueEquiv (p := p)).symm.injective p
  have : CharP (PadicIntegers p ⧸ padicMaximalIdeal p) p :=
    CharP.of_ringHom_of_ne_zero
      (algebraMap (ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p])
        (PadicIntegers p ⧸ padicMaximalIdeal p)) p hp.out.ne_zero
  have : ExpChar (PadicIntegers p ⧸ padicMaximalIdeal p) p := .prime hp.out
  have : Finite (ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p]) :=
    Finite.of_equiv _ (residueEquiv (p := p)).symm.toEquiv
  have : Algebra.IsIntegral ℤ_[p] (PadicIntegers p) := inferInstance
  have : Algebra.IsIntegral (ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p])
      (PadicIntegers p ⧸ padicMaximalIdeal p) := Algebra.IsIntegral.quotient
  have : Algebra.IsAlgebraic (ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p])
      (PadicIntegers p ⧸ padicMaximalIdeal p) := Algebra.IsIntegral.isAlgebraic
  have : PerfectField (PadicIntegers p ⧸ padicMaximalIdeal p) :=
    Algebra.IsAlgebraic.perfectField (K := ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p])
  let l : (PadicIntegers p ⧸ padicMaximalIdeal p) ≃ₐ[ℤ_[p] ⧸ (padicMaximalIdeal p).under ℤ_[p]]
      (PadicIntegers p ⧸ padicMaximalIdeal p) :=
    { __ := frobeniusEquiv (PadicIntegers p ⧸ padicMaximalIdeal p) p,
      commutes' r := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change frobeniusEquiv (PadicIntegers p ⧸ padicMaximalIdeal p) p
          (algebraMap _ _ (Ideal.Quotient.mk _ a)) = _
        rw [frobeniusEquiv_apply, frobenius_def, ← map_pow]
        congr 1
        rw [← map_pow, Ideal.Quotient.eq, padicMaximalIdeal_under, ← PadicInt.ker_toZMod,
          RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := PadicGalois p)
    ((padicMaximalIdeal p).under ℤ_[p]) (padicMaximalIdeal p) l
  exact ⟨σ, fun x => DFunLike.congr_fun hσ (Ideal.Quotient.mk (padicMaximalIdeal p) x)⟩

/-- **The Weil group of `ℚ_p` contains a geometric Frobenius lift**: an element acting on the
residue ring `𝒪/𝔪` as the inverse of `x ↦ x^p`. -/
theorem exists_geometricFrobenius :
    ∃ w : weilGroup p, HasFrobeniusDegree (w : PadicGalois p) (-1) := by
  obtain ⟨σ, hσ⟩ := exists_arithFrob (p := p)
  have hrel : FrobeniusRelation σ⁻¹ 1 0 := fun x => by
    have := hσ (σ⁻¹ • x)
    rw [smul_inv_smul] at this
    rw [pow_one, pow_zero, pow_one]
    exact this.symm
  exact ⟨⟨σ⁻¹, 1, 0, hrel⟩, 1, 0, by norm_num, hrel⟩

/-- The chosen `geometricFrobeniusLift p` has Frobenius degree `-1`. -/
theorem geometricFrobeniusLift_hasFrobeniusDegree :
    HasFrobeniusDegree (geometricFrobeniusLift p : PadicGalois p) (-1) :=
  Classical.epsilon_spec (exists_geometricFrobenius (p := p))


end AnalyticRankExpDecay

end
