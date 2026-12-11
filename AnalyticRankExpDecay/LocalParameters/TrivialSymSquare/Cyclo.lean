module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.Padics.Complex

public import AnalyticRankExpDecay.LocalParameters.Defs

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Local
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The cyclotomic field `ℚ_p(ζ_p)` inside `ℚ̄_p`

For an odd prime `p` we fix a primitive `p`-th root of unity `ζ ∈ ℚ̄_p`, the cyclotomic character
`ω : Gal(ℚ̄_p/ℚ_p) → (ℤ/p)ˣ` (`σ ζ = ζ^{ω(σ)}`) and the quadratic character `ε = (·/p) ∘ ω` of
`K = ℚ_p(√p*)`. The Gauss sum `d = ∑ (a/p) ζ^a` satisfies `σ d = ε(σ) d` and `d² = ±p`, and is not
in `ℚ_p`. The uniformizer `π = ζ - 1` is a root of `Φ_p(X + 1)` with `N(π)^{p-1} = p⁻¹`, so
`ℚ_p(ζ)` is totally ramified and inertia realizes every Galois action on `ζ`.

## Main results

* `zetaP`, `omegaG`, `epsG`, `quadGaussSum`, `uniformizer`: the objects above.
* `galois_quadGaussSum`: `σ d = ε(σ) d`.
* `not_quadGaussSum_mem_bot`: `d ∉ ℚ_p`.
* `exists_inertia_zetaP`: every Galois element agrees on `ζ` with an inertia element.
* `exists_inertia_epsG_neg`: an inertia element with `ε = -1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

scoped instance neZeroP : NeZero p := ⟨hp.out.ne_zero⟩

/-! ### A primitive `p`-th root of unity -/

lemma exists_zetaP : ∃ z : 𝕃, IsPrimitiveRoot z p := by
  have hdeg : (cyclotomic p 𝕃).degree ≠ 0 := by
    rw [degree_cyclotomic, Nat.cast_ne_zero]
    exact (Nat.totient_pos.mpr hp.out.pos).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨z, (isRoot_cyclotomic_iff_charZero hp.out.pos).mp hz⟩

/-- A primitive `p`-th root of unity `ζ`. -/
noncomputable def zetaP : 𝕃 := (exists_zetaP (p := p)).choose

lemma zetaP_prim : IsPrimitiveRoot (zetaP (p := p)) p := (exists_zetaP (p := p)).choose_spec

lemma zetaP_pow_p : zetaP (p := p) ^ p = 1 := zetaP_prim.pow_eq_one

/-- The cyclotomic character modulo `p`. -/
noncomputable def omegaG : G →* (ZMod p)ˣ := (zetaP_prim (p := p)).autToPow ℚ_[p]

lemma omegaG_spec (σ : G) : σ zetaP = zetaP ^ ((omegaG σ : (ZMod p)ˣ) : ZMod p).val :=
  ((zetaP_prim (p := p)).autToPow_spec ℚ_[p] σ).symm

lemma zetaP_pow_zmod (a b : ZMod p) :
    zetaP (p := p) ^ (a * b).val = (zetaP ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_mul]
  exact (pow_eq_pow_mod _ zetaP_pow_p).symm

/-! ### The quadratic character and the Gauss sum -/

/-- `ε = (·/p) ∘ ω`. -/
noncomputable def epsG : G →* ℤˣ := (quadraticChar (ZMod p)).toUnitHom.comp omegaG

/-- The additive character `a ↦ ζ^a`. -/
noncomputable def psiP : AddChar (ZMod p) 𝕃 := AddChar.zmodChar p (zetaP_pow_p (p := p))

/-- The quadratic character with values in `ℚ̄_p`. -/
noncomputable def chiL : MulChar (ZMod p) 𝕃 :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom 𝕃)

/-- The quadratic Gauss sum `d = ∑ (a/p) ζ^a`. -/
noncomputable def quadGaussSum : 𝕃 := gaussSum (chiL (p := p)) psiP

lemma galois_psiP (σ : G) (a : ZMod p) :
    σ (psiP a) = psiP (((omegaG σ : (ZMod p)ˣ) : ZMod p) * a) := by
  rw [psiP, AddChar.zmodChar_apply, AddChar.zmodChar_apply, map_pow, omegaG_spec,
    zetaP_pow_zmod]

lemma chiL_unit (u : (ZMod p)ˣ) :
    chiL (p := p) (u : ZMod p) = (((quadraticChar (ZMod p)).toUnitHom u : ℤˣ) : ℤ) := by
  simp [chiL, MulChar.ringHomComp_apply]

lemma chiL_isQuadratic : (chiL (p := p)).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma chiL_inv : (chiL (p := p))⁻¹ = chiL := chiL_isQuadratic.inv

/-- `σ d = ε(σ) d`. -/
theorem galois_quadGaussSum (σ : G) : σ (quadGaussSum (p := p)) = (((epsG σ : ℤˣ) : ℤ) : 𝕃) *
    quadGaussSum := by
  have h1 : σ (quadGaussSum (p := p)) = gaussSum chiL
      (psiP.mulShift ((omegaG σ : (ZMod p)ˣ) : ZMod p)) := by
    rw [quadGaussSum, gaussSum, gaussSum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, galois_psiP, AddChar.mulShift_apply]
    congr 1
    -- `σ` fixes the integers
    simp [chiL, MulChar.ringHomComp_apply, map_intCast]
  rw [h1, gaussSum_mulShift_eq, chiL_inv, chiL_unit]
  rfl

lemma chiL_ne_one (hp2 : p ≠ 2) : chiL (p := p) ≠ 1 := by
  have h := quadraticChar_ne_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  intro h1
  apply h
  ext a
  have := congrArg (fun χ : MulChar (ZMod p) 𝕃 => χ a) h1
  simp only [chiL, MulChar.ringHomComp_apply, MulChar.one_apply_coe] at this
  simpa using (Int.cast_injective (α := 𝕃)) (by simpa using this)

lemma quadGaussSum_sq (hp2 : p ≠ 2) : quadGaussSum (p := p) ^ 2 = chiL (p := p) (-1) * (p : 𝕃) := by
  have := gaussSum_sq (chiL_ne_one hp2) chiL_isQuadratic
    (AddChar.zmodChar_primitive_of_primitive_root p (zetaP_prim (p := p)))
  rw [ZMod.card] at this
  exact this

lemma chiL_neg_one_cases : chiL (p := p) (-1) = 1 ∨ chiL (p := p) (-1) = -1 := by
  rcases quadraticChar_dichotomy (F := ZMod p) (a := -1) (neg_ne_zero.mpr one_ne_zero)
    with h | h <;> simp [chiL, MulChar.ringHomComp_apply, h]

lemma quadGaussSum_ne_zero (hp2 : p ≠ 2) : quadGaussSum (p := p) ≠ 0 := by
  intro h
  have := quadGaussSum_sq hp2
  rw [h, zero_pow two_ne_zero] at this
  have hp' : (p : 𝕃) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rcases chiL_neg_one_cases (p := p) with h1 | h1 <;> rw [h1] at this
  · rw [one_mul] at this; exact hp' this.symm
  · rw [neg_one_mul] at this; exact hp' (neg_eq_zero.mp this.symm)

/-- `quadGaussSum ∉ ℚ_p`: `±p` is not a square in `ℚ_p`. -/
lemma not_quadGaussSum_mem_bot (hp2 : p ≠ 2) (c : ℚ_[p]) : algebraMap ℚ_[p] 𝕃 c ≠ quadGaussSum := by
  intro hc
  have h := quadGaussSum_sq hp2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨u, hu, hcu⟩ : ∃ u : ℚ_[p], (u = 1 ∨ u = -1) ∧ c ^ 2 = u * p := by
    rcases chiL_neg_one_cases (p := p) with h1 | h1
    · refine ⟨1, Or.inl rfl, (algebraMap ℚ_[p] 𝕃).injective ?_⟩
      rw [map_pow, hc, h, h1]; simp
    · refine ⟨-1, Or.inr rfl, (algebraMap ℚ_[p] 𝕃).injective ?_⟩
      rw [map_pow, hc, h, h1]; simp
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hcu
    have hp' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rcases hu with rfl | rfl
    · rw [one_mul] at hcu; exact hp' hcu.symm
    · rw [neg_one_mul] at hcu; exact hp' (neg_eq_zero.mp hcu.symm)
  have hn := congrArg (‖·‖) hcu
  simp only [norm_pow, norm_mul] at hn
  have hun : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
  rw [hun, one_mul, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast,
    ← zpow_mul, ← zpow_neg_one] at hn
  have := zpow_right_injective₀ hp0 hp1.ne' hn
  omega

/-- Some Galois element has `ε = -1`. -/
lemma exists_galois_epsG_neg (hp2 : p ≠ 2) : ∃ σ : G, epsG σ = -1 := by
  by_contra h
  push Not at h
  have hfix : ∀ σ : G, σ (quadGaussSum (p := p)) = quadGaussSum := fun σ => by
    rw [galois_quadGaussSum]
    rcases Int.units_eq_one_or (epsG σ) with h1 | h1
    · rw [h1]; simp
    · exact absurd h1 (h σ)
  have hmem : (quadGaussSum (p := p)) ∈ (⊥ : IntermediateField ℚ_[p] 𝕃) :=
    (InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] 𝕃)).le
      fun σ => hfix σ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  exact not_quadGaussSum_mem_bot hp2 c hc

/-! ### `ζ - 1` -/

/-- `π = ζ - 1`. -/
noncomputable def uniformizer : 𝕃 := zetaP (p := p) - 1

lemma spectralMulAlgNorm_le_one_of_pow_eq_one {x : 𝕃} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : N x ≤
    1 := by
  have h := congrArg N hx
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg N x) hn.ne').mp h |>.le

lemma spectralMulAlgNorm_sum_le {ι : Type*} (s : Finset ι) (t : ι → 𝕃) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i ∈ s, N (t i) ≤ B) : N (∑ i ∈ s, t i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isNonarchimedean_spectralMulAlgNorm (p := p) _ _).trans
        (max_le (ht a (Finset.mem_insert_self a s))
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))

lemma spectralMulAlgNorm_one_sub_pow_le {x : 𝕃} (hx : N x ≤ 1) (c : ℕ) : N (1 - x ^ c) ≤ N
    (1 - x) := by
  have h : 1 - x ^ c = (1 - x) * ∑ l ∈ Finset.range c, x ^ l := (mul_neg_geom_sum x c).symm
  rw [h, map_mul]
  have : N (∑ l ∈ Finset.range c, x ^ l) ≤ 1 :=
    spectralMulAlgNorm_sum_le _ _ zero_le_one fun l _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg N x) hx
  calc N (1 - x) * N (∑ l ∈ Finset.range c, x ^ l) ≤ N (1 - x) * 1 :=
        mul_le_mul_of_nonneg_left this (apply_nonneg N _)
    _ = N (1 - x) := mul_one _

lemma spectralMulAlgNorm_zetaP_le : N (zetaP (p := p)) ≤ 1 :=
    spectralMulAlgNorm_le_one_of_pow_eq_one hp.out.pos zetaP_pow_p

lemma spectralMulAlgNorm_one_sub_prim {μ : 𝕃} (hμ : IsPrimitiveRoot μ p) : N (1 - μ) = N
    (1 - zetaP (p := p)) := by
  obtain ⟨c, -, hc⟩ := (zetaP_prim (p := p)).eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨c', -, hc'⟩ := hμ.eq_pow_of_pow_eq_one (zetaP_pow_p (p := p))
  apply le_antisymm
  · rw [← hc]; exact spectralMulAlgNorm_one_sub_pow_le spectralMulAlgNorm_zetaP_le c
  · rw [← hc']; exact spectralMulAlgNorm_one_sub_pow_le
      (spectralMulAlgNorm_le_one_of_pow_eq_one hp.out.pos hμ.pow_eq_one) c'

lemma spectralMulAlgNorm_uniformizer_pow : N (uniformizer (p := p)) ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hprod : (p : 𝕃) = ∏ μ ∈ primitiveRoots p 𝕃, (1 - μ) := by
    have := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots (zetaP_prim (p := p)))
    rw [eval_one_cyclotomic_prime, eval_prod] at this
    simpa using this
  have hN := congrArg N hprod
  rw [map_prod, norm_natCast_p] at hN
  rw [Finset.prod_congr rfl
      (fun μ hμ => spectralMulAlgNorm_one_sub_prim ((mem_primitiveRoots hp.out.pos).mp hμ)),
    Finset.prod_const, (zetaP_prim (p := p)).card_primitiveRoots, Nat.totient_prime hp.out] at hN
  rw [hN, uniformizer, ← neg_sub, spectralMulAlgNorm_neg]

/-- `Φ_p(X + 1)`, of which `π` is a root. -/
noncomputable def cyclotomicShift : ℚ_[p][X] := (cyclotomic p ℚ_[p]).comp (X + 1)

lemma cyclotomicShift_monic : (cyclotomicShift (p := p)).Monic :=
  (cyclotomic.monic p ℚ_[p]).comp (monic_X_add_C 1) (by
    rw [← C_1, natDegree_X_add_C]; exact one_ne_zero)

lemma cyclotomicShift_natDegree : (cyclotomicShift (p := p)).natDegree = p - 1 := by
  rw [cyclotomicShift, natDegree_comp, natDegree_cyclotomic, ← C_1, natDegree_X_add_C, mul_one,
    Nat.totient_prime hp.out]

lemma cyclotomicShift_natDegree_pos : 0 < (cyclotomicShift (p := p)).natDegree := by
  rw [cyclotomicShift_natDegree]; have := hp.out.two_le; omega

lemma aeval_uniformizer_cyclotomicShift : aeval (uniformizer (p := p)) (cyclotomicShift (p := p)) =
    0 := by
  rw [cyclotomicShift, aeval_comp, map_add, aeval_X, map_one, uniformizer, sub_add_cancel,
      aeval_def,
    ← eval_map, map_cyclotomic]
  exact (isRoot_cyclotomic_iff_charZero hp.out.pos).mpr zetaP_prim

lemma isIntegral_zetaP : IsIntegral ℤ_[p] (zetaP (p := p)) :=
  ⟨X ^ p - C 1, monic_X_pow_sub_C 1 hp.out.ne_zero, by rw [← aeval_def]; simp [zetaP_pow_p]⟩

lemma isIntegral_uniformizer : IsIntegral ℤ_[p] (uniformizer (p := p)) :=
    isIntegral_zetaP.sub isIntegral_one

/-- `π` as an integer. -/
noncomputable def integralUniformizer : PadicIntegers p := ⟨uniformizer, isIntegral_uniformizer⟩

/-- `ω` is determined by the action on `ζ`. -/
lemma omegaG_eq_of_apply {σ τ : G} (h : σ zetaP = τ (zetaP (p := p))) : omegaG σ = omegaG τ := by
  rw [omegaG_spec, omegaG_spec] at h
  apply Units.ext
  apply ZMod.val_injective
  exact (zetaP_prim (p := p)).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h

lemma apply_uniformizer_eq {σ τ : G} (h : σ (uniformizer (p := p)) = τ uniformizer) : σ zetaP = τ
    (zetaP (p := p)) := by
  rw [uniformizer, map_sub, map_sub, map_one, map_one] at h
  exact sub_left_injective h

/-- Every Galois element agrees on `ζ` with an inertia element (`ℚ_p(ζ)` is totally ramified). -/
theorem exists_inertia_zetaP (σ₀ : G) :
    ∃ σ : G, IsPadicInertia σ ∧ σ (zetaP (p := p)) = σ₀ zetaP := by
  obtain ⟨σ, hσ, h⟩ := exists_inertia_of_monic (integralUniformizer (p := p)) cyclotomicShift_monic
      cyclotomicShift_natDegree_pos
    aeval_uniformizer_cyclotomicShift
        (by rw [cyclotomicShift_natDegree]; exact spectralMulAlgNorm_uniformizer_pow) σ₀
  exact ⟨σ, hσ, apply_uniformizer_eq h⟩

/-- An inertia element with `ε = -1`. -/
theorem exists_inertia_epsG_neg (hp2 : p ≠ 2) : ∃ σ : G, IsPadicInertia σ ∧ epsG σ = -1 := by
  obtain ⟨σ₀, hσ₀⟩ := exists_galois_epsG_neg (p := p) hp2
  obtain ⟨σ, hσ, h⟩ := exists_inertia_zetaP σ₀
  refine ⟨σ, hσ, ?_⟩
  rw [epsG, MonoidHom.comp_apply, omegaG_eq_of_apply h]
  exact hσ₀


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
