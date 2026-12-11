module

public import AnalyticRankExpDecay.LocalParameters.GeometricFrobenius

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Parameter
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Inertia lifts and radical extensions of `ℚ_p`

Tools shared by the constructions of parameters with trivial symmetric square at `p = 2`, `3`
and `p ≥ 5`. Their common shape: an element of `Gal(ℚ̄_p/ℚ_p)` acting trivially on the residue
field of a totally ramified extension can be replaced by an inertia element with the same action
on that extension. Total ramification of `ℚ_p(π)`, `π^e = c` with `‖c‖ = p⁻¹`, is proved from the
spectral norm: the norms `‖x‖ N(π)^i`, `i < e`, are pairwise distinct, so every integer of
`ℚ_p(π)` is congruent modulo `𝔪` to an element of `ℤ_p`. The file also builds the representation
induced from a subgroup of index two (`indMatHom`) and parameters of finite image
(`PadicLocalParameter.ofFinite`).

## Main results

* `exists_inertia_of_residue_trivial`: if `σ₀` acts trivially modulo `𝔪` on the integers fixed
  by the stabilizer of `x`, some inertia element `σ` has `σ x = σ₀ x`.
* `irreducible_X_pow_sub_C_of_norm`: `X^e - c` is irreducible over `ℚ_p` when `‖c‖ = p⁻¹`.
* `exists_inertia_of_radical`: every root of `X^e - c` is `σ π` for an inertia element `σ`.
* `indMatHom`: the induced representation `Ind_H^Γ f` of a character of an index-two subgroup.
* `PadicLocalParameter.ofFinite`: a parameter with `N = 0` from a homomorphism of finite image.
* `I_zpow_mem`: the integer powers of `i` are the fourth roots of unity.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

open Polynomial AnalyticRankExpDecay

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

/-! ### The inertia lift -/

/-- **The inertia lift.** If `σ₀` acts trivially modulo `𝔪` on every integer fixed by the stabilizer
of `x`, then some inertia element `σ` has `σ • x = σ₀ • x`. -/
theorem exists_inertia_of_residue_trivial (x : PadicIntegers p) (σ₀ : PadicGalois p)
    (hres : ∀ a : PadicIntegers p, (∀ h : PadicGalois p, h • x = x → h • a = a) →
      σ₀ • a - a ∈ padicMaximalIdeal p) :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ • x = σ₀ • x := by
  let H : Subgroup (PadicGalois p) := MulAction.stabilizer (PadicGalois p) x
  have hHopen : IsOpen (H : Set (PadicGalois p)) := by
    have := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (x : AlgebraicClosure ℚ_[p])
    convert this using 1
    ext g
    simp only [H, SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff, smul_val]
    rfl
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
        exact hres a fun h hh => a.2 ⟨h, hh⟩ }
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H)
    (Q.under A) Q r
  have hτx : ((τ : H) : PadicGalois p)⁻¹ • x = x := by
    rw [inv_smul_eq_iff]; exact ((τ : H).2 : _).symm
  refine ⟨σ₀ * ((τ : H) : PadicGalois p)⁻¹, fun y => ?_, ?_⟩
  · change Ideal.Quotient.mk Q ((σ₀ * ((τ : H) : PadicGalois p)⁻¹) • y) = Ideal.Quotient.mk Q y
    rw [mul_smul, ← hr0]
    change r (Ideal.Quotient.mk Q _) = _
    rw [← hτ, Ideal.Quotient.stabilizerHom_apply]
    congr 1
    exact smul_inv_smul ((τ : H) : PadicGalois p) y
  · rw [mul_smul, hτx]

/-! ### The spectral norm on integers -/

lemma norm_le_one_of_integers (x : PadicIntegers p) : N (x : AlgebraicClosure ℚ_[p]) ≤ 1 := by
  by_contra h
  push Not at h
  have hx0 : (x : AlgebraicClosure ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; linarith
  have hinv : N ((x : AlgebraicClosure ℚ_[p])⁻¹) < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  let y : PadicIntegers p := ⟨_, AnalyticRankExpDecay.isIntegral_of_norm_le_one hinv.le⟩
  have hy : y ∈ padicMaximalIdeal p := (mem_padicMaximalIdeal_iff y).mpr hinv
  have h1 : x * y = 1 := Subtype.ext (by simp [y, hx0])
  have : (1 : PadicIntegers p) ∈ padicMaximalIdeal p := h1 ▸ Ideal.mul_mem_left _ x hy
  exact one_notMem_padicMaximalIdeal this

lemma isNonarchimedean_spectralMulAlgNorm : IsNonarchimedean
    (fun x : AlgebraicClosure ℚ_[p] => N x) := by
  have := isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := AlgebraicClosure ℚ_[p])
  intro x y
  simp only [spectralMulAlgNorm_def]
  exact this x y

lemma spectralMulAlgNorm_neg (x : AlgebraicClosure ℚ_[p]) : N (-x) = N x := map_neg_eq_map _ x

lemma spectralMulAlgNorm_sum_lt {ι : Type*} (s : Finset ι) (t : ι → AlgebraicClosure ℚ_[p]) {B : ℝ}
    (hB : 0 < B) (ht : ∀ i ∈ s, N (t i) < B) : N (∑ i ∈ s, t i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (isNonarchimedean_spectralMulAlgNorm (p := p) _ _).trans_lt (max_lt ?_ ?_)
    · exact ht a (Finset.mem_insert_self a s)
    · exact ih fun i hi => ht i (Finset.mem_insert_of_mem hi)

lemma spectralMulAlgNorm_algebraMap (c : ℚ_[p]) : N (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) c) =
    ‖c‖ := by
  rw [spectralMulAlgNorm_def, spectralNorm_extends]

/-! ### Radical extensions are totally ramified -/

/-- The arithmetic of the norms `‖x‖ r^i` with `r^e = p⁻¹`: two of them, for `i, j < e` and
`x, y ≠ 0`, agree only if `i = j`. -/
lemma radical_norm_inj {e : ℕ} {r : ℝ} (hr : r ^ e = (p : ℝ)⁻¹) {x y : ℚ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) {i j : ℕ} (hi : i < e) (hj : j < e) (h : ‖x‖ * r ^ i = ‖y‖ * r ^ j) : i = j := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 := congrArg (· ^ e) h
  simp only [mul_pow, ← pow_mul] at h2
  rw [mul_comm i e, mul_comm j e, pow_mul, pow_mul, hr, Padic.norm_eq_zpow_neg_valuation hx,
    Padic.norm_eq_zpow_neg_valuation hy, inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_neg,
    ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne'] at h2
  have h3 := zpow_right_injective₀ hp0 hp1.ne' h2
  have h4 : ((e : ℤ)) ∣ (i : ℤ) - j := ⟨y.valuation - x.valuation, by linarith⟩
  have h5 : |(i : ℤ) - j| < e := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h4 h5
  omega

lemma spectralMulAlgNorm_radical_term {π : AlgebraicClosure ℚ_[p]} (x : ℚ_[p]) (i : ℕ) :
    N (algebraMap ℚ_[p] _ x * π ^ i) = ‖x‖ * N π ^ i := by
  rw [map_mul, map_pow, spectralMulAlgNorm_algebraMap]

/-- **Radical extensions are totally ramified.** If `π^e = c ∈ ℚ_p` with `‖c‖ = p⁻¹`, every
integer of `ℚ̄_p` lying in `ℚ_p(π)` is congruent modulo `𝔪` to an element of `ℤ_p`. -/
local notation "𝕃" => AlgebraicClosure ℚ_[p]

theorem exists_sub_mem_of_radical {e : ℕ} (he : 0 < e) {π : AlgebraicClosure ℚ_[p]} {c : ℚ_[p]}
    (hπ : π ^ e = algebraMap ℚ_[p] _ c) (hc : ‖c‖ = (p : ℝ)⁻¹) (a : PadicIntegers p)
    (ha : (a : AlgebraicClosure ℚ_[p]) ∈ IntermediateField.adjoin ℚ_[p] {π}) :
    ∃ c₀ : ℤ_[p], a - algebraMap ℤ_[p] (PadicIntegers p) c₀ ∈ padicMaximalIdeal p := by
  classical
  have hint : IsAlgebraic ℚ_[p] π := Algebra.IsAlgebraic.isAlgebraic π
  -- the polynomial description
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨f, hf⟩ := ha
  set q : ℚ_[p][X] := X ^ e - C c
  have hqm : q.Monic := monic_X_pow_sub_C c he.ne'
  have hqπ : aeval π q = 0 := by simp [q, hπ]
  set g := f %ₘ q
  have hg : aeval π g = (a : 𝕃) := by
    rw [aeval_modByMonic_eq_self_of_root hqπ]; exact hf
  have hgdeg : g.natDegree < e := by
    have := natDegree_modByMonic_lt f hqm (fun h => by
      have h' := congrArg natDegree h
      rw [show q = X ^ e - C c from rfl, natDegree_X_pow_sub_C, natDegree_one] at h'
      omega)
    rwa [show q = X ^ e - C c from rfl, natDegree_X_pow_sub_C] at this
  set t : ℕ → 𝕃 := fun i => algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i
  have hsum : (a : 𝕃) = ∑ i ∈ Finset.range e, t i := by
    rw [← hg, aeval_eq_sum_range' hgdeg]
    simp [t, Algebra.smul_def]
  -- the norm of `π`
  set r := N π
  have hr : r ^ e = (p : ℝ)⁻¹ := by
    rw [← map_pow, hπ, spectralMulAlgNorm_algebraMap, hc]
  have hr0 : 0 < r := by
    rcases (apply_nonneg N π).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : r = 0 := h.symm
      rw [h0, zero_pow he.ne'] at hr
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
      exact hpos.ne hr
  have hNt : ∀ i, N (t i) = ‖g.coeff i‖ * r ^ i := fun i => spectralMulAlgNorm_radical_term _ _
  -- the norms of the nonzero terms are distinct
  have hdist : ∀ i ∈ Finset.range e, ∀ j ∈ Finset.range e, g.coeff i ≠ 0 → g.coeff j ≠ 0 →
      N (t i) = N (t j) → i = j := by
    intro i hi j hj hi0 hj0 h
    rw [hNt, hNt] at h
    exact radical_norm_inj hr hi0 hj0 (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have hne1 : ∀ i ∈ Finset.range e, i ≠ 0 → N (t i) ≠ 1 := by
    intro i hi hi0 h
    by_cases hc0 : g.coeff i = 0
    · rw [hNt, hc0, norm_zero, zero_mul] at h; exact zero_ne_one h
    · have := radical_norm_inj hr hc0 one_ne_zero (Finset.mem_range.mp hi) he
        (by rw [← hNt, h, norm_one, pow_zero, mul_one])
      exact hi0 this
  -- all terms have norm at most one
  have hle : ∀ i ∈ Finset.range e, N (t i) ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, hi₀, hi₀1⟩ := hcon
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range e) (fun i => N (t i))
      ⟨i₀, hi₀⟩
    have hj1 : 1 < N (t j) := hi₀1.trans_le (hjmax i₀ hi₀)
    have hjc : g.coeff j ≠ 0 := by
      intro h0; rw [hNt, h0, norm_zero, zero_mul] at hj1; linarith
    have hrest : N (∑ i ∈ (Finset.range e).erase j, t i) < N (t j) := by
      refine spectralMulAlgNorm_sum_lt _ _ (by linarith) fun i hi => ?_
      obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
      refine lt_of_le_of_ne (hjmax i hi) fun h => ?_
      by_cases hic : g.coeff i = 0
      · rw [hNt, hic, norm_zero, zero_mul] at h; linarith
      · exact hij (hdist i hi j hj hic hjc h)
    have hNa : N (a : 𝕃) = N (t j) := by
      rw [hsum, ← Finset.add_sum_erase _ _ hj]
      exact isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt spectralMulAlgNorm_neg hrest
    have := norm_le_one_of_integers a
    linarith
  -- the constant term
  have h0mem : 0 ∈ Finset.range e := Finset.mem_range.mpr he
  have hc0 : ‖g.coeff 0‖ ≤ 1 := by
    have := hle 0 h0mem; rwa [hNt, pow_zero, mul_one] at this
  refine ⟨⟨g.coeff 0, hc0⟩, (mem_padicMaximalIdeal_iff _).mpr ?_⟩
  have heq : ((a - algebraMap ℤ_[p] (PadicIntegers p) ⟨g.coeff 0, hc0⟩ : PadicIntegers p) : 𝕃) =
      ∑ i ∈ (Finset.range e).erase 0, t i := by
    rw [AddSubgroupClass.coe_sub, hsum, ← Finset.add_sum_erase _ _ h0mem]
    simp only [t, pow_zero, mul_one]
    rw [show ((algebraMap ℤ_[p] (PadicIntegers p) ⟨g.coeff 0, hc0⟩ : PadicIntegers p) : 𝕃) =
      algebraMap ℚ_[p] 𝕃 (g.coeff 0) from rfl]
    ring
  rw [heq]
  refine spectralMulAlgNorm_sum_lt _ _ one_pos fun i hi => ?_
  obtain ⟨hi0, hi⟩ := Finset.mem_erase.mp hi
  exact lt_of_le_of_ne (hle i hi) (hne1 i hi hi0)

/-! ### Radical conjugates are inertia conjugates -/

/-- `X^e - c` is irreducible over `ℚ_p` when `‖c‖ = p⁻¹` (Eisenstein). -/
theorem irreducible_X_pow_sub_C_of_norm {e : ℕ} (he : 0 < e) {c : ℚ_[p]}
    (hc : ‖c‖ = (p : ℝ)⁻¹) : Irreducible (X ^ e - C c : ℚ_[p][X]) := by
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hc]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  set c' : ℤ_[p] := ⟨c, hc1⟩
  have hmap : (X ^ e - C c' : ℤ_[p][X]).map (algebraMap ℤ_[p] ℚ_[p]) = X ^ e - C c := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl
  rw [← hmap, ← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    (monic_X_pow_sub_C c' he.ne')]
  have hnorm : ‖c'‖ = (p : ℝ)⁻¹ := hc
  refine Polynomial.IsEisensteinAt.irreducible (𝓟 := IsLocalRing.maximalIdeal ℤ_[p]) ?_
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime (monic_X_pow_sub_C c' he.ne').isPrimitive
    (by rw [natDegree_X_pow_sub_C]; exact he)
  refine ⟨?_, fun {n} hn => ?_, ?_⟩
  · rw [(monic_X_pow_sub_C c' he.ne').leadingCoeff]
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
      ((Ideal.eq_top_iff_one _).mpr h)
  · rw [natDegree_X_pow_sub_C] at hn
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hn.ne]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [ite_true, zero_sub, neg_mem_iff]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff, hnorm]
      exact (p_inv_lt_one (p := p)).ne
    · rw [ite_eq_right hn0.ne', sub_zero]; exact Submodule.zero_mem _
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_left rfl, ite_eq_right he.ne, zero_sub,
      neg_mem_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, hnorm]
    intro h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have h2 : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) (by nlinarith)
    have h3 : (p : ℝ) ^ (-((2 : ℕ) : ℤ)) = ((p : ℝ) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h3] at h
    linarith

/-- **Radical conjugates are realized by inertia.** If `π ∈ 𝒪`, `π^e = c`, `‖c‖ = p⁻¹`, and
`y^e = c`, then some inertia element `σ` has `σ π = y`. -/
theorem exists_inertia_of_radical {e : ℕ} (he : 0 < e) (x : PadicIntegers p) {c : ℚ_[p]}
    (hπ : (x : 𝕃) ^ e = algebraMap ℚ_[p] _ c) (hc : ‖c‖ = (p : ℝ)⁻¹) {y : 𝕃}
    (hy : y ^ e = algebraMap ℚ_[p] _ c) :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ (x : 𝕃) = y := by
  have hirr := irreducible_X_pow_sub_C_of_norm (p := p) he hc
  have hmin : minpoly ℚ_[p] (x : 𝕃) = X ^ e - C c :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hπ]) (monic_X_pow_sub_C c he.ne')).symm
  obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[p]) (L := 𝕃)
    (Algebra.IsAlgebraic.isAlgebraic (x : 𝕃)) (x := y) (by rw [hmin]; simp [hy])
  obtain ⟨σ, hσ, hσx⟩ := exists_inertia_of_residue_trivial x σ₀ (fun a ha => by
    have hmem : (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {(x : 𝕃)} := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] {(x : 𝕃)})]
      intro ⟨g, hg⟩
      have hgx : g (x : 𝕃) = x :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
          (IntermediateField.mem_adjoin_simple_self _ _)
      exact congrArg Subtype.val (ha g (Subtype.ext hgx))
    obtain ⟨c₀, hc₀⟩ := exists_sub_mem_of_radical he hπ hc a hmem
    have hfix :
        σ₀ • algebraMap ℤ_[p] (PadicIntegers p) c₀ = algebraMap ℤ_[p] (PadicIntegers p) c₀ := by
      apply Subtype.ext
      rw [smul_val]
      change σ₀ (algebraMap ℤ_[p] 𝕃 c₀) = algebraMap ℤ_[p] 𝕃 c₀
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕃, σ₀.commutes]
    have : σ₀ • a - a = σ₀ • (a - algebraMap ℤ_[p] (PadicIntegers p) c₀) -
        (a - algebraMap ℤ_[p] (PadicIntegers p) c₀) := by
      rw [smul_sub, hfix]; abel
    rw [this]
    exact Ideal.sub_mem _ (smul_mem_padicMaximalIdeal σ₀ hc₀) hc₀)
  exact ⟨σ, hσ, by rw [← hσ₀]; exact congrArg Subtype.val hσx⟩

/-! ### Induction from a subgroup of index two -/

section Induction

variable {G : Type*} [Group G] (ε : G →* ℤˣ) (s : G) (f : G → ℂ)

open Classical in
/-- `f` on `ker ε`, `0` off it. -/
noncomputable def indEntry (g : G) : ℂ := if ε g = 1 then f g else 0

/-- The induced matrix `[[f̃ g, f̃ (gs)], [f̃ (s⁻¹g), f̃ (s⁻¹gs)]]`. -/
noncomputable def indMat (g : G) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![indEntry ε f g, indEntry ε f (g * s); indEntry ε f (s⁻¹ * g), indEntry ε f (s⁻¹ * g * s)]

variable {ε s f}

lemma units_ne_neg_one_one : (-1 : ℤˣ) ≠ 1 := by decide

theorem indMat_mul (hs : ε s = -1)
    (hf : ∀ g h, ε g = 1 → ε h = 1 → f (g * h) = f g * f h) (g h : G) :
    indMat ε s f (g * h) = indMat ε s f g * indMat ε s f h := by
  have hmul : ∀ x y : G, ε x = 1 → ε y = 1 → ∀ z, z = x * y → f z = f x * f y := by
    rintro x y hx hy z rfl; exact hf x y hx hy
  rw [indMat, indMat, indMat]
  ext i j
  rcases Int.units_eq_one_or (ε g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε h) with h2 | h2 <;>
    fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, indEntry, map_mul, map_inv, hs, h1, h2, inv_neg, inv_one,
        mul_neg, mul_one, neg_neg, ite_true, units_ne_neg_one_one, ite_false,
        mul_zero, zero_mul, add_zero, zero_add]) <;>
    refine hmul _ _ ?_ ?_ _ ?_ <;>
    first | (simp [map_mul, map_inv, hs, h1, h2]; done) | group

theorem indMat_one (hs : ε s = -1) (hf1 : f 1 = 1) : indMat ε s f 1 = 1 := by
  rw [indMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [indEntry, hs, hf1, map_inv]

/-- The induced representation as a monoid homomorphism to the matrices. -/
noncomputable def indMatHom (hs : ε s = -1) (hf1 : f 1 = 1)
    (hf : ∀ g h, ε g = 1 → ε h = 1 → f (g * h) = f g * f h) :
    G →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := indMat ε s f
  map_one' := indMat_one hs hf1
  map_mul' := indMat_mul hs hf

theorem indMat_det (hs : ε s = -1) (hf1 : f 1 = 1)
    (hf : ∀ g h, ε g = 1 → ε h = 1 → f (g * h) = f g * f h)
    (hanti : ∀ g, ε g = 1 → f (s⁻¹ * g * s) * f g = 1) (hs2 : f (s * s) = -1) (g : G) :
    (indMat ε s f g).det = 1 := by
  have hss : ε (s⁻¹ * s⁻¹) = 1 := by simp [map_mul, map_inv, hs]
  have hs2' : f (s⁻¹ * s⁻¹) = -1 := by
    have h := hf (s * s) (s⁻¹ * s⁻¹) (by simp [map_mul, hs]) hss
    rw [show s * s * (s⁻¹ * s⁻¹) = 1 by group, hf1, hs2] at h
    linear_combination h
  rw [indMat, Matrix.det_fin_two_of]
  rcases Int.units_eq_one_or (ε g) with h1 | h1
  · have hs' : ε (s⁻¹ * g * s) = 1 := by simp [map_mul, map_inv, hs, h1]
    simp only [indEntry, h1, hs', map_mul, map_inv, hs, ite_true, mul_neg, mul_one, inv_neg,
      inv_one, units_ne_neg_one_one, ite_false, mul_zero, sub_zero]
    rw [mul_comm]; exact hanti g h1
  · have hgs : ε (g * s) = 1 := by simp [map_mul, hs, h1]
    have hsg : ε (s⁻¹ * g) = 1 := by simp [map_mul, map_inv, hs, h1]
    have hconj : ε (s⁻¹ * (g * s) * s) = 1 := by simp [map_mul, map_inv, hs, h1]
    have e1 : f (s⁻¹ * g) = f (s⁻¹ * (g * s) * s) * f (s⁻¹ * s⁻¹) := by
      rw [← hf _ _ hconj hss]; congr 1; group
    simp only [indEntry, h1, hgs, hsg, units_ne_neg_one_one, ite_false, ite_true, zero_mul,
      map_mul, hs, mul_neg, mul_one]
    rw [e1, hs2']
    have := hanti (g * s) hgs
    linear_combination this

end Induction

/-! ### A builder for parameters of finite image -/

/-- A parameter with `N = 0` from a homomorphism of finite image, trivial on the inertia elements
of an open subgroup. -/
noncomputable def PadicLocalParameter.ofFinite
    (ρ : weilGroup p →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (hfin : (Set.range ρ).Finite)
    (U : OpenSubgroup (PadicGalois p))
    (hU : ∀ w : weilGroup p, IsPadicInertia (w : PadicGalois p) → (w : PadicGalois p) ∈ U →
      ρ w = 1) :
    PadicLocalParameter p 2 :=
  ⟨ρ, 0, hfin.subset (by rintro A ⟨w, -, rfl⟩; exact ⟨w, rfl⟩), ⟨U, hU⟩, fun w _ => by
    have : Finite ρ.range := hfin.to_subtype
    have hfo : IsOfFinOrder (⟨ρ w, w, rfl⟩ : ρ.range) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := hfo.exists_pow_eq_one
    have h1 : (ρ w) ^ n = 1 := by
      have := congrArg Subtype.val hpow
      simpa using this
    have h2 : ((ρ w : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    exact isSemisimple_of_pow_eq_one (by omega) h2, IsNilpotent.zero, fun w n _ => by simp⟩

lemma finite_matrices_of_entries {T : Set ℂ} (hT : T.Finite) :
    {M : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, M i j ∈ T}.Finite := by
  have : {M : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, M i j ∈ T} =
      Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 => T)) := by
    ext M
    change (∀ i j, M i j ∈ T) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, M i j ∈ T
    simp
  rw [this]
  exact Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => hT))

/-- The integer powers of `i` are the four fourth roots of unity. -/
lemma I_zpow_mem (n : ℤ) : Complex.I ^ n ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  have h := Int.mul_ediv_add_emod n 4
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
  have hI : Complex.I ^ n = Complex.I ^ (n % 4) := by
    conv_lhs => rw [← h]
    rw [zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, one_mul]
  rw [hI]
  have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 4 < 4 := Int.emod_lt_of_pos n (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = n % 4 := ⟨_, rfl⟩
  rw [← hr] at h0 h1 ⊢
  interval_cases r <;> simp [zpow_ofNat, pow_succ]

local notation "G" => PadicGalois p

/-! ### Elementary identities in `ℚ̄_p` -/

lemma map_sign {u : 𝕃} (hu : u = 1 ∨ u = -1) (σ : G) : σ u = u := by
  rcases hu with rfl | rfl
  · exact map_one σ
  · rw [map_neg, map_one]

lemma inv_apply_eq {σ : G} {x y : 𝕃} (h : σ x = y) : σ⁻¹ y = x := by
  rw [← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

lemma neg_one_zpow_cases (n : ℤ) : (-1 : 𝕃) ^ n = 1 ∨ (-1 : 𝕃) ^ n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

lemma ne_neg_self {x : 𝕃} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have : (2 : 𝕃) * x = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact two_ne_zero h'
  · exact hx h'

lemma sq_eq_sq_cases {x y : 𝕃} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y :=
  sq_eq_sq_iff_eq_or_eq_neg.mp h

end AnalyticRankExpDecay.LocalParameters

end
