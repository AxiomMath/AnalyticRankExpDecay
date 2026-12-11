module

public import AnalyticRankExpDecay.LocalParameters.GeometricFrobenius

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import AnalyticRankExpDecay.LocalParameters.WeilGroup
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Totally ramified simple extensions of `ℚ_p`

Complements to `TrivialSymSquare/Common`, for an extension `ℚ_p(π)` by a root `π` of a monic
polynomial of degree `e` (rather than of `X^e - c`). A finite sum whose nonzero terms have
pairwise distinct spectral norms has the norm of its largest term; the terms `c_i π^i`, `i < e`,
have distinct norms when `N(π)^e = p⁻¹`, so every integer of `ℚ_p(π)` is congruent modulo `𝔪` to an
element of `ℤ_p`, and inertia realizes every Galois action on `π`.

## Main results

* `spectralMulAlgNorm_sum_eq_max`, `spectralMulAlgNorm_le_one_of_sum`: sums with pairwise distinct
  norms.
* `exists_norm_eq_of_mem_monic`: the norms of the nonzero elements of `ℚ_p(π)` are `‖c‖ N(π)^i`.
* `exists_sub_mem_of_monic`: `ℚ_p(π)` is totally ramified.
* `exists_inertia_of_residue_trivial₂`: the inertia lift for a pair of elements.
* `exists_inertia_of_monic`: every Galois element agrees on `π` with an inertia element.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

open Polynomial AnalyticRankExpDecay

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

/-! ### Sums with distinct norms -/

/-- A finite sum whose nonzero terms have pairwise distinct norms has the norm of a largest term. -/
theorem spectralMulAlgNorm_sum_eq_max {ι : Type*} (s : Finset ι) (t : ι → 𝕃)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, t i ≠ 0 → t j ≠ 0 → N (t i) = N (t j) → i = j)
    (hne : ∃ i ∈ s, t i ≠ 0) :
    ∃ j ∈ s, N (∑ i ∈ s, t i) = N (t j) ∧ ∀ i ∈ s, N (t i) ≤ N (t j) := by
  classical
  obtain ⟨i₀, hi₀, hi₀0⟩ := hne
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s (fun i => N (t i)) ⟨i₀, hi₀⟩
  have hjpos : 0 < N (t j) := by
    have h1 : 0 < N (t i₀) := by
      rcases (apply_nonneg N (t i₀)).lt_or_eq with h | h
      · exact h
      · exact absurd ((map_eq_zero_iff_eq_zero N).mp h.symm) hi₀0
    exact h1.trans_le (hjmax i₀ hi₀)
  have hj0 : t j ≠ 0 := fun h => by rw [h, map_zero] at hjpos; exact lt_irrefl _ hjpos
  refine ⟨j, hj, ?_, hjmax⟩
  have hrest : N (∑ i ∈ s.erase j, t i) < N (t j) := by
    refine spectralMulAlgNorm_sum_lt _ _ hjpos fun i hi => ?_
    obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
    refine lt_of_le_of_ne (hjmax i hi) fun h => ?_
    by_cases hic : t i = 0
    · rw [hic, map_zero] at h; rw [← h] at hjpos; exact lt_irrefl _ hjpos
    · exact hij (hdist i hi j hj hic hj0 h)
  rw [← Finset.add_sum_erase _ _ hj]
  exact isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt spectralMulAlgNorm_neg hrest

/-- If a sum with distinct norms has norm at most one, so has each term. -/
theorem spectralMulAlgNorm_le_one_of_sum {ι : Type*} (s : Finset ι) (t : ι → 𝕃)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, t i ≠ 0 → t j ≠ 0 → N (t i) = N (t j) → i = j)
    (h : N (∑ i ∈ s, t i) ≤ 1) : ∀ i ∈ s, N (t i) ≤ 1 := by
  intro i hi
  by_cases hne : ∃ i ∈ s, t i ≠ 0
  · obtain ⟨j, -, hj, hjmax⟩ := spectralMulAlgNorm_sum_eq_max s t hdist hne
    exact (hjmax i hi).trans (hj ▸ h)
  · push Not at hne
    rw [hne i hi, map_zero]; exact zero_le_one

/-! ### Simple extensions by a root of a monic polynomial -/

theorem exists_poly_of_mem_adjoin {π : 𝕃} {q : ℚ_[p][X]} (hqm : q.Monic) (hq0 : 0 < q.natDegree)
    (hqπ : aeval π q = 0) {a : 𝕃} (ha : a ∈ IntermediateField.adjoin ℚ_[p] {π}) :
    ∃ g : ℚ_[p][X], g.natDegree < q.natDegree ∧
      a = ∑ i ∈ Finset.range q.natDegree, algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i := by
  have hint : IsAlgebraic ℚ_[p] π := Algebra.IsAlgebraic.isAlgebraic π
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨f, hf⟩ := ha
  refine ⟨f %ₘ q, natDegree_modByMonic_lt f hqm (fun h => by
    rw [h, natDegree_one] at hq0; exact lt_irrefl _ hq0), ?_⟩
  have hg : aeval π (f %ₘ q) = a := by
    rw [aeval_modByMonic_eq_self_of_root hqπ]; exact hf
  rw [← hg, aeval_eq_sum_range' (natDegree_modByMonic_lt f hqm (fun h => by
    rw [h, natDegree_one] at hq0; exact lt_irrefl _ hq0))]
  simp [Algebra.smul_def]

/-- The terms `c_i π^i`, `i < e`, have distinct norms when `N(π)^e = p⁻¹`. -/
lemma monic_terms_dist {π : 𝕃} {e : ℕ} (hr : N π ^ e = (p : ℝ)⁻¹) (g : ℚ_[p][X]) :
    ∀ i ∈ Finset.range e, ∀ j ∈ Finset.range e,
      algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i ≠ 0 → algebraMap ℚ_[p] 𝕃 (g.coeff j) * π ^ j ≠ 0 →
      N (algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i) = N (algebraMap ℚ_[p] 𝕃 (g.coeff j) * π ^ j) →
      i = j := by
  intro i hi j hj hi0 hj0 h
  rw [spectralMulAlgNorm_radical_term, spectralMulAlgNorm_radical_term] at h
  have hci : g.coeff i ≠ 0 := fun h0 => hi0 (by rw [h0, map_zero, zero_mul])
  have hcj : g.coeff j ≠ 0 := fun h0 => hj0 (by rw [h0, map_zero, zero_mul])
  exact radical_norm_inj hr hci hcj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

/-- The norms of the nonzero elements of `ℚ_p(π)` are `‖c‖ N(π)^i`, `c ≠ 0`, `i < e`. -/
theorem exists_norm_eq_of_mem_monic {π : 𝕃} {q : ℚ_[p][X]} (hqm : q.Monic) (hq0 : 0 < q.natDegree)
    (hqπ : aeval π q = 0) (hr : N π ^ q.natDegree = (p : ℝ)⁻¹) {a : 𝕃}
    (ha : a ∈ IntermediateField.adjoin ℚ_[p] {π}) (ha0 : a ≠ 0) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ ∃ i < q.natDegree, N a = ‖c‖ * N π ^ i := by
  obtain ⟨g, -, hg⟩ := exists_poly_of_mem_adjoin hqm hq0 hqπ ha
  have hne : ∃ i ∈ Finset.range q.natDegree, algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0 (by rw [hg]; exact Finset.sum_eq_zero h)
  obtain ⟨j, hj, hNj, -⟩ := spectralMulAlgNorm_sum_eq_max _ _ (monic_terms_dist hr g) hne
  have hNa : N a = N (algebraMap ℚ_[p] 𝕃 (g.coeff j) * π ^ j) := by rw [hg]; exact hNj
  have hcj : g.coeff j ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, map_zero] at hNa
    exact ha0 ((map_eq_zero_iff_eq_zero N).mp hNa)
  exact ⟨g.coeff j, hcj, j, Finset.mem_range.mp hj, by rw [hNa, spectralMulAlgNorm_radical_term]⟩

/-- **Total ramification of `ℚ_p(π)`**, `π` a root of a monic `q` of degree `e` with
`N(π)^e = p⁻¹`: every integer of `ℚ_p(π)` is congruent modulo `𝔪` to an element of `ℤ_p`. -/
theorem exists_sub_mem_of_monic {π : 𝕃} {q : ℚ_[p][X]} (hqm : q.Monic) (hq0 : 0 < q.natDegree)
    (hqπ : aeval π q = 0) (hr : N π ^ q.natDegree = (p : ℝ)⁻¹) (a : PadicIntegers p)
    (ha : (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {π}) :
    ∃ c₀ : ℤ_[p], a - algebraMap ℤ_[p] (PadicIntegers p) c₀ ∈ padicMaximalIdeal p := by
  classical
  obtain ⟨g, -, hg⟩ := exists_poly_of_mem_adjoin hqm hq0 hqπ ha
  set e := q.natDegree
  set t : ℕ → 𝕃 := fun i => algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i
  have hdist := monic_terms_dist hr g
  have hle := spectralMulAlgNorm_le_one_of_sum (Finset.range e) t hdist (by
    rw [← hg]; exact norm_le_one_of_integers a)
  have hne1 : ∀ i ∈ Finset.range e, i ≠ 0 → N (t i) ≠ 1 := by
    intro i hi hi0 h
    by_cases hc0 : g.coeff i = 0
    · simp only [t, hc0, map_zero, zero_mul] at h; exact zero_ne_one h
    · have := radical_norm_inj hr hc0 one_ne_zero (Finset.mem_range.mp hi) hq0
        (by simp only [t, spectralMulAlgNorm_radical_term] at h;
             rw [h, norm_one, pow_zero, mul_one])
      exact hi0 this
  have h0mem : 0 ∈ Finset.range e := Finset.mem_range.mpr hq0
  have hc0 : ‖g.coeff 0‖ ≤ 1 := by
    have := hle 0 h0mem; simpa [t, spectralMulAlgNorm_algebraMap] using this
  refine ⟨⟨g.coeff 0, hc0⟩, (mem_padicMaximalIdeal_iff _).mpr ?_⟩
  have heq : ((a - algebraMap ℤ_[p] (PadicIntegers p) ⟨g.coeff 0, hc0⟩ : PadicIntegers p) : 𝕃) =
      ∑ i ∈ (Finset.range e).erase 0, t i := by
    rw [AddSubgroupClass.coe_sub, hg, ← Finset.add_sum_erase _ _ h0mem]
    simp only [t, pow_zero, mul_one]
    rw [show ((algebraMap ℤ_[p] (PadicIntegers p) ⟨g.coeff 0, hc0⟩ : PadicIntegers p) : 𝕃) =
      algebraMap ℚ_[p] 𝕃 (g.coeff 0) from rfl]
    ring
  rw [heq]
  refine spectralMulAlgNorm_sum_lt _ _ one_pos fun i hi => ?_
  obtain ⟨hi0, hi⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hle i hi) (hne1 i hi hi0)

/-! ### The inertia lift for a pair -/

/-- The inertia lift (`exists_inertia_of_residue_trivial`) for a pair of elements. -/
theorem exists_inertia_of_residue_trivial₂ (x y : PadicIntegers p) (σ₀ : PadicGalois p)
    (hres : ∀ a : PadicIntegers p, (∀ h : PadicGalois p, h • x = x → h • y = y → h • a = a) →
      σ₀ • a - a ∈ padicMaximalIdeal p) :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ • x = σ₀ • x ∧ σ • y = σ₀ • y := by
  let H : Subgroup (PadicGalois p) :=
    MulAction.stabilizer (PadicGalois p) x ⊓ MulAction.stabilizer (PadicGalois p) y
  have hopen : ∀ z : PadicIntegers p,
      IsOpen ((MulAction.stabilizer (PadicGalois p) z : Subgroup _) : Set (PadicGalois p)) := by
    intro z
    have := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (z : AlgebraicClosure ℚ_[p])
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, smul_val]
    rfl
  have hHopen : IsOpen (H : Set (PadicGalois p)) := (hopen x).inter (hopen y)
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hHopen).isCompact
  let : TopologicalSpace (PadicIntegers p) := ⊥
  have : DiscreteTopology (PadicIntegers p) := ⟨rfl⟩
  have : ContinuousSMul (PadicGalois p) (PadicIntegers p) := continuousSMul_integers
  let A := FixedPoints.subalgebra ℤ_[p] (PadicIntegers p) H
  have : Algebra.IsInvariant A (PadicIntegers p) H := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have := padicMaximalIdeal_isPrime (p := p)
  set Q := padicMaximalIdeal p
  have hQ : Q = Q.map (MulSemiringAction.toRingEquiv (PadicGalois p) (PadicIntegers p) σ₀) := by
    apply le_antisymm
    · intro y hy
      rw [← smul_inv_smul σ₀ y]
      exact Ideal.mem_map_of_mem _ (smul_mem_padicMaximalIdeal σ₀⁻¹ hy)
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      exact smul_mem_padicMaximalIdeal σ₀ hy
  let r0 := Ideal.quotientEquiv Q Q
    (MulSemiringAction.toRingEquiv (PadicGalois p) (PadicIntegers p) σ₀) hQ
  have hr0 : ∀ y, r0 (Ideal.Quotient.mk Q y) = Ideal.Quotient.mk Q (σ₀ • y) := fun y => rfl
  let r : (PadicIntegers p ⧸ Q) ≃ₐ[A ⧸ Q.under A] (PadicIntegers p ⧸ Q) :=
    { r0 with
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change r0 (Ideal.Quotient.mk Q (a : PadicIntegers p)) = Ideal.Quotient.mk Q a
        rw [hr0, Ideal.Quotient.eq]
        exact hres a fun h hx hy => a.2 ⟨h, ⟨hx, hy⟩⟩ }
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H)
    (Q.under A) Q r
  have hτx : ((τ : H) : PadicGalois p)⁻¹ • x = x := by
    rw [inv_smul_eq_iff]; exact ((τ : H).2.1 : _).symm
  have hτy : ((τ : H) : PadicGalois p)⁻¹ • y = y := by
    rw [inv_smul_eq_iff]; exact ((τ : H).2.2 : _).symm
  refine ⟨σ₀ * ((τ : H) : PadicGalois p)⁻¹, fun z => ?_, ?_, ?_⟩
  · change Ideal.Quotient.mk Q ((σ₀ * ((τ : H) : PadicGalois p)⁻¹) • z) = Ideal.Quotient.mk Q z
    rw [mul_smul, ← hr0]
    change r (Ideal.Quotient.mk Q _) = _
    rw [← hτ, Ideal.Quotient.stabilizerHom_apply]
    congr 1
    exact smul_inv_smul ((τ : H) : PadicGalois p) z
  · rw [mul_smul, hτx]
  · rw [mul_smul, hτy]

/-! ### Residue-triviality from total ramification -/

lemma mem_adjoin_of_fixed (x a : PadicIntegers p)
    (ha : ∀ g : PadicGalois p, g • x = x → g • a = a) :
    (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {(x : 𝕃)} := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] {(x : 𝕃)})]
  intro ⟨g, hg⟩
  have hgx : g (x : 𝕃) = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
      (IntermediateField.mem_adjoin_simple_self _ _)
  exact congrArg Subtype.val (ha g (Subtype.ext hgx))

lemma mem_adjoin_of_fixed₂ (x y a : PadicIntegers p)
    (ha : ∀ g : PadicGalois p, g • x = x → g • y = y → g • a = a) :
    (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {(x : 𝕃), (y : 𝕃)} := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (IntermediateField.adjoin ℚ_[p] {(x : 𝕃), (y : 𝕃)})]
  intro ⟨g, hg⟩
  have hgx : g (x : 𝕃) = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
  have hgy : g (y : 𝕃) = y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl))
  exact congrArg Subtype.val (ha g (Subtype.ext hgx) (Subtype.ext hgy))

lemma smul_sub_mem_of_sub_mem (σ₀ : PadicGalois p) {a : PadicIntegers p} {c₀ : ℤ_[p]}
    (hc₀ : a - algebraMap ℤ_[p] (PadicIntegers p) c₀ ∈ padicMaximalIdeal p) :
    σ₀ • a - a ∈ padicMaximalIdeal p := by
  have hfix : σ₀ • algebraMap ℤ_[p] (PadicIntegers p) c₀ =
      algebraMap ℤ_[p] (PadicIntegers p) c₀ := by
    apply Subtype.ext
    rw [smul_val]
    change σ₀ (algebraMap ℤ_[p] 𝕃 c₀) = algebraMap ℤ_[p] 𝕃 c₀
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕃, σ₀.commutes]
  have : σ₀ • a - a = σ₀ • (a - algebraMap ℤ_[p] (PadicIntegers p) c₀) -
      (a - algebraMap ℤ_[p] (PadicIntegers p) c₀) := by
    rw [smul_sub, hfix]; abel
  rw [this]
  exact Ideal.sub_mem _ (smul_mem_padicMaximalIdeal σ₀ hc₀) hc₀

/-- **Inertia lift for a root of a monic polynomial** with `N(π)^e = p⁻¹`: every Galois element
agrees on `π` with an inertia element. -/
theorem exists_inertia_of_monic (x : PadicIntegers p) {q : ℚ_[p][X]} (hqm : q.Monic)
    (hq0 : 0 < q.natDegree) (hqπ : aeval (x : 𝕃) q = 0)
    (hr : N (x : 𝕃) ^ q.natDegree = (p : ℝ)⁻¹) (σ₀ : PadicGalois p) :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ (x : 𝕃) = σ₀ x := by
  obtain ⟨σ, hσ, hσx⟩ := exists_inertia_of_residue_trivial x σ₀ (fun a ha => by
    obtain ⟨c₀, hc₀⟩ := exists_sub_mem_of_monic hqm hq0 hqπ hr a (mem_adjoin_of_fixed x a ha)
    exact smul_sub_mem_of_sub_mem σ₀ hc₀)
  exact ⟨σ, hσ, congrArg Subtype.val hσx⟩


end AnalyticRankExpDecay.LocalParameters

end
