module

public import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Ramify

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Local
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# `ℚ_p(π, β)` is totally ramified (`p ≥ 5`)

Let `π = ζ - 1` and `β = B^{1/p}` (`TrivialSymSquare/Ramify`). Since `β ∉ ℚ_p(π)` and
`N(β - 1)^p = N(π)^k` with `p ∤ k`, the norms of the terms of `∑_{j<p} c_j (β - 1)^j`,
`c_j ∈ ℚ_p(π)`, are pairwise distinct, so `ℚ_p(π, β)` is totally ramified. An inertia lift then
gives an inertia element fixing `ζ` and moving `β`.

## Main results

* `betaL_not_mem`: `β ∉ ℚ_p(π)`.
* `exists_sub_mem_tower`: every integer of `ℚ_p(π, β)` is congruent modulo `𝔪` to an element of
  `ℤ_p`.
* `exists_inertia_moving_beta`: an inertia element fixing `ζ` and moving `β`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters.Cyclo

open Polynomial AnalyticRankExpDecay AnalyticRankExpDecay.LocalParameters

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

local notation "G" => PadicGalois p

local notation "Mπ" => IntermediateField.adjoin ℚ_[p] {uniformizer (p := p)}

/-! ### Elements of `ℚ_p(π)` -/

lemma uniformizer_mem : uniformizer (p := p) ∈ Mπ := IntermediateField.mem_adjoin_simple_self _ _

lemma zetaP_mem : zetaP (p := p) ∈ Mπ := by
  have : zetaP (p := p) = uniformizer + 1 := by rw [uniformizer]; ring
  rw [this]; exact add_mem uniformizer_mem (one_mem _)

lemma kummerUnit_mem (c : ZMod p) : kummerUnit c ∈ Mπ :=
  add_mem (one_mem _) (pow_mem (sub_mem (pow_mem zetaP_mem _) (one_mem _)) _)

lemma belP_mem (s : weilGroup p) : belP s ∈ Mπ :=
  prod_mem fun _q _ => mul_mem (pow_mem (kummerUnit_mem _) _) (pow_mem (kummerUnit_mem _) _)

lemma norm_mem_Mπ {m : 𝕃} (hm : m ∈ Mπ) (hm0 : m ≠ 0) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ i, N m = ‖c‖ * N (uniformizer (p := p)) ^ i := by
  obtain ⟨c, hc, i, -, h⟩ := exists_norm_eq_of_mem_monic cyclotomicShift_monic
      cyclotomicShift_natDegree_pos aeval_uniformizer_cyclotomicShift
    (by rw [cyclotomicShift_natDegree]; exact spectralMulAlgNorm_uniformizer_pow) hm hm0
  exact ⟨c, hc, i, h⟩

/-- `β ∉ ℚ_p(π)`. -/
theorem betaL_not_mem (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    betaL s ∉ Mπ := by
  intro hβ
  have hx : betaL s - 1 ∈ Mπ := sub_mem hβ (one_mem _)
  have hx0 : betaL s - 1 ≠ 0 := by
    intro h
    have := spectralMulAlgNorm_betaL_sub_one hp5 hs
    rw [h, map_zero, zero_pow hp.out.ne_zero] at this
    have := pow_pos (spectralMulAlgNorm_uniformizer_pos (p := p)) (halfUp p)
    linarith
  obtain ⟨c, hc, i, h⟩ := norm_mem_Mπ hx hx0
  have := tower_norm_inj hp5 hs (i := 0) (j := 1) (i' := i) (j' := 0) one_ne_zero hc
    (by have := hp.out.two_le; omega) hp.out.pos
    (by rw [norm_one, pow_zero, pow_one, one_mul, one_mul, pow_zero, mul_one, h])
  omega

/-! ### Decomposition over `ℚ_p(π)` -/

theorem exists_decomp {s : weilGroup p} {a : 𝕃}
    (ha : a ∈ IntermediateField.adjoin ℚ_[p] {uniformizer (p := p), betaL s}) :
    ∃ m : ℕ → 𝕃, (∀ j, m j ∈ Mπ) ∧
      a = ∑ j ∈ Finset.range p, m j * (betaL s - 1) ^ j := by
  have ha' : a ∈ (IntermediateField.adjoin Mπ {betaL s}).restrictScalars ℚ_[p] := by
    rw [IntermediateField.adjoin_adjoin_left]
    convert ha using 2
    ext y; simp [or_comm]
  have halg : IsAlgebraic Mπ (betaL s) := Algebra.IsAlgebraic.isAlgebraic _
  rw [IntermediateField.mem_restrictScalars, ← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨f, hf⟩ := ha'
  obtain ⟨B, hB⟩ : ∃ B : Mπ, (B : 𝕃) = belP s := ⟨⟨belP s, belP_mem s⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Mπ[X], Q = (X + C 1) ^ p - C B := ⟨_, rfl⟩
  have hQm : Q.Monic := by
    rw [hQ]
    refine Monic.sub_of_left ((monic_X_add_C 1).pow p) ?_
    refine degree_C_le.trans_lt ?_
    rw [degree_pow, degree_X_add_C, nsmul_eq_mul, mul_one]
    exact_mod_cast hp.out.pos
  have hQdeg : Q.natDegree = p := by
    rw [hQ, natDegree_sub_C, natDegree_pow, natDegree_X_add_C, mul_one]
  have hQx : aeval (betaL s - 1) Q = 0 := by
    rw [hQ, map_sub, map_pow, map_add, aeval_X, aeval_C, map_one, sub_add_cancel, aeval_C,
      IntermediateField.algebraMap_apply, hB, betaL, kumRoot_pow, sub_self]
  set g := (f.comp (X + C 1)) %ₘ Q
  have hgdeg : g.natDegree < p := by
    have := natDegree_modByMonic_lt (f.comp (X + C 1)) hQm (fun h => by
      rw [h, natDegree_one] at hQdeg; exact hp.out.ne_zero hQdeg.symm)
    rwa [hQdeg] at this
  have hg : aeval (betaL s - 1) g = a := by
    rw [aeval_modByMonic_eq_self_of_root hQx, aeval_comp, map_add, aeval_X, aeval_C, map_one,
      sub_add_cancel]
    exact hf
  refine ⟨fun j => ((g.coeff j : Mπ) : 𝕃), fun j => (g.coeff j).2, ?_⟩
  rw [← hg, aeval_eq_sum_range' hgdeg]
  simp [Algebra.smul_def]

/-! ### Total ramification of `ℚ_p(π, β)` -/

lemma spectralMulAlgNorm_tower_term {s : weilGroup p} {m : 𝕃} (hm : m ∈ Mπ)
    (hm0 : m ≠ 0) (j : ℕ) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ i, N (m * (betaL s - 1) ^ j) =
      ‖c‖ * N (uniformizer (p := p)) ^ i * N (betaL s - 1) ^ j := by
  obtain ⟨c, hc, i, h⟩ := norm_mem_Mπ hm hm0
  exact ⟨c, hc, i, by rw [map_mul, map_pow, h]⟩

/-- **`ℚ_p(π, β)` is totally ramified**: every integer of it is congruent modulo `𝔪` to an element
of `ℤ_p`. -/
theorem exists_sub_mem_tower (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1)
    (a : PadicIntegers p)
    (ha : (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {uniformizer (p := p), betaL s}) :
    ∃ c₀ : ℤ_[p], a - algebraMap ℤ_[p] (PadicIntegers p) c₀ ∈ padicMaximalIdeal p := by
  classical
  obtain ⟨m, hmM, hsum⟩ := exists_decomp ha
  set T : ℕ → 𝕃 := fun j => m j * (betaL s - 1) ^ j
  have hdist : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, T i ≠ 0 → T j ≠ 0 →
      N (T i) = N (T j) → i = j := by
    intro i hi j hj hi0 hj0 h
    have hmi : m i ≠ 0 := fun h0 => hi0 (by simp [T, h0])
    have hmj : m j ≠ 0 := fun h0 => hj0 (by simp [T, h0])
    obtain ⟨c, hc, i₁, h1⟩ := spectralMulAlgNorm_tower_term (hmM i) hmi i
    obtain ⟨c', hc', i₂, h2⟩ := spectralMulAlgNorm_tower_term (hmM j) hmj j
    exact tower_norm_inj hp5 hs hc hc' (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (by rw [← h1, ← h2]; exact h)
  have hle := spectralMulAlgNorm_le_one_of_sum (Finset.range p) T hdist (by
    rw [← hsum]; exact norm_le_one_of_integers a)
  have hne1 : ∀ j ∈ Finset.range p, j ≠ 0 → N (T j) ≠ 1 := by
    intro j hj hj0 h
    by_cases hmj : m j = 0
    · simp only [T, hmj, zero_mul, map_zero] at h; exact zero_ne_one h
    · obtain ⟨c, hc, i, h1⟩ := spectralMulAlgNorm_tower_term (hmM j) hmj j
      exact tower_norm_ne_one hp5 hs hc (Finset.mem_range.mp hj) hj0 (h1 ▸ h)
  have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
  have hm0 : N (m 0) ≤ 1 := by have := hle 0 h0mem; simpa [T] using this
  -- `m 0` is an integer of `ℚ_p(π)`
  set m0 : PadicIntegers p := ⟨m 0, AnalyticRankExpDecay.isIntegral_of_norm_le_one hm0⟩
  obtain ⟨c₀, hc₀⟩ := exists_sub_mem_of_monic cyclotomicShift_monic cyclotomicShift_natDegree_pos
      aeval_uniformizer_cyclotomicShift
    (by rw [cyclotomicShift_natDegree]; exact spectralMulAlgNorm_uniformizer_pow) m0 (hmM 0)
  refine ⟨c₀, (mem_padicMaximalIdeal_iff _).mpr ?_⟩
  have hc₀' := (mem_padicMaximalIdeal_iff _).mp hc₀
  have heq : ((a - algebraMap ℤ_[p] (PadicIntegers p) c₀ : PadicIntegers p) : 𝕃) =
      ((m0 - algebraMap ℤ_[p] (PadicIntegers p) c₀ : PadicIntegers p) : 𝕃) +
        ∑ j ∈ (Finset.range p).erase 0, T j := by
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, hsum, ← Finset.add_sum_erase _ _ h0mem]
    simp only [T, pow_zero, mul_one]
    ring
  rw [heq]
  refine (isNonarchimedean_spectralMulAlgNorm _ _).trans_lt (max_lt hc₀' ?_)
  refine spectralMulAlgNorm_sum_lt _ _ one_pos fun j hj => ?_
  obtain ⟨hj0, hj⟩ := Finset.mem_erase.mp hj
  exact lt_of_le_of_ne (hle j hj) (hne1 j hj hj0)

/-! ### An inertia element fixing `ζ` and moving `β` -/

lemma isIntegral_betaL (hp2 : p ≠ 2) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    IsIntegral ℤ_[p] (betaL s) :=
        AnalyticRankExpDecay.isIntegral_of_norm_le_one (spectralMulAlgNorm_betaL hp2 hs).le

/-- **An inertia element fixing `ζ` and moving `β`.** -/
theorem exists_inertia_moving_beta (hp5 : 5 ≤ p) {s : weilGroup p} (hs : epsG (s : G) = -1) :
    ∃ σ : G, IsPadicInertia σ ∧ σ zetaP = zetaP (p := p) ∧ σ (betaL s) ≠ betaL s := by
  have hp2 : p ≠ 2 := by omega
  -- a Galois element fixing `ℚ_p(π)` and moving `β`
  obtain ⟨σ₀, hσ₀π, hσ₀β⟩ : ∃ σ₀ : G, σ₀ uniformizer = uniformizer (p := p) ∧ σ₀ (betaL s) ≠ betaL
      s := by
    by_contra h
    push Not at h
    apply betaL_not_mem hp5 hs
    rw [← InfiniteGalois.fixedField_fixingSubgroup Mπ]
    intro ⟨g, hg⟩
    exact h g ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ uniformizer_mem)
  set x : PadicIntegers p := integralUniformizer
  set y : PadicIntegers p := ⟨betaL s, isIntegral_betaL hp2 hs⟩
  obtain ⟨σ, hσ, hσx, hσy⟩ := exists_inertia_of_residue_trivial₂ x y σ₀ (fun a ha => by
    obtain ⟨c₀, hc₀⟩ := exists_sub_mem_tower hp5 hs a (mem_adjoin_of_fixed₂ x y a ha)
    exact smul_sub_mem_of_sub_mem σ₀ hc₀)
  refine ⟨σ, hσ, ?_, ?_⟩
  · have h1 : σ uniformizer = σ₀ uniformizer := congrArg Subtype.val hσx
    rw [hσ₀π] at h1
    have := apply_uniformizer_eq (σ := σ) (τ := 1) (by rw [h1]; rfl)
    exact this
  · have h2 : σ (betaL s) = σ₀ (betaL s) := congrArg Subtype.val hσy
    rw [h2]; exact hσ₀β


end AnalyticRankExpDecay.LocalParameters.Cyclo

end
