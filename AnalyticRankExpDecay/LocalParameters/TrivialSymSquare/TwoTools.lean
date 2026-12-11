module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Polynomial.GaussLemma

import AnalyticRankExpDecay.LocalParameters.TrivialSymSquare.Common
import AnalyticRankExpDecay.LocalParameters.WeilGroup
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# Eisenstein extensions of `ℚ_p`

Generalizations of the radical lemmas of `TrivialSymSquare/Common` from `X^e - c` to a monic
polynomial `q` of degree `e` with a root `π` of spectral norm `p^{-1/e}`, used at `p = 2`.

## Main results

* `exists_sub_mem_of_poly`: every integer of `ℚ_p(π)` is congruent modulo `𝔪` to an element of
  `ℤ_p` (total ramification).
* `irreducible_map_of_isEisensteinAt`: an Eisenstein polynomial over `ℤ_p` is irreducible over
  `ℚ_p`.
* `exists_inertia_of_poly`: if `q` is irreducible, every root of `q` is `σ π` for an inertia
  element `σ`.
* `spectralMulAlgNorm_sq_of_mul_add`: `N(x)² = N(x (x + d))` when `N(d)² < N(x (x + d))`.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LocalParameters

open Polynomial AnalyticRankExpDecay

variable {p : ℕ} [hp : Fact p.Prime]

attribute [local instance] galoisActionOnIntegers

local notation "N" => spectralMulAlgNorm ℚ_[p] (AlgebraicClosure ℚ_[p])

local notation "𝕃" => AlgebraicClosure ℚ_[p]

/-- **Totally ramified extensions from a root of norm `p^{-1/e}`.** If `π` is a root of a monic
`q` of degree `e` with `N(π)^e = p⁻¹`, every integer of `ℚ̄_p` lying in `ℚ_p(π)` is congruent
modulo `𝔪` to an element of `ℤ_p`. -/
theorem exists_sub_mem_of_poly {e : ℕ} (he : 0 < e) {π : 𝕃} (q : ℚ_[p][X]) (hqm : q.Monic)
    (hqd : q.natDegree = e) (hqπ : aeval π q = 0) (hr : N π ^ e = (p : ℝ)⁻¹)
    (a : PadicIntegers p) (ha : (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {π}) :
    ∃ c₀ : ℤ_[p], a - algebraMap ℤ_[p] (PadicIntegers p) c₀ ∈ padicMaximalIdeal p := by
  classical
  have hint : IsAlgebraic ℚ_[p] π := Algebra.IsAlgebraic.isAlgebraic π
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨f, hf⟩ := ha
  set g := f %ₘ q
  have hg : aeval π g = (a : 𝕃) := by
    rw [aeval_modByMonic_eq_self_of_root hqπ]; exact hf
  have hgdeg : g.natDegree < e := by
    have := natDegree_modByMonic_lt f hqm (fun h => by
      have h' := congrArg natDegree h
      rw [hqd, natDegree_one] at h'
      omega)
    rwa [hqd] at this
  set t : ℕ → 𝕃 := fun i => algebraMap ℚ_[p] 𝕃 (g.coeff i) * π ^ i
  have hsum : (a : 𝕃) = ∑ i ∈ Finset.range e, t i := by
    rw [← hg, aeval_eq_sum_range' hgdeg]
    simp [t, Algebra.smul_def]
  set r := N π
  have hr0 : 0 < r := by
    rcases (apply_nonneg N π).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : r = 0 := h.symm
      rw [h0, zero_pow he.ne'] at hr
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
      exact hpos.ne hr
  have hNt : ∀ i, N (t i) = ‖g.coeff i‖ * r ^ i := fun i => spectralMulAlgNorm_radical_term _ _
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

/-- An Eisenstein polynomial over `ℤ_p` is irreducible over `ℚ_p`. -/
theorem irreducible_map_of_isEisensteinAt (q : ℤ_[p][X]) (hm : q.Monic)
    (hE : q.IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p])) (hd : 0 < q.natDegree) :
    Irreducible (q.map (algebraMap ℤ_[p] ℚ_[p])) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hm).mp
    (hE.irreducible (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime hm.isPrimitive hd)

/-- **Conjugates are realized by inertia.** If `x ∈ 𝒪` is a root of an irreducible monic `q` of
degree `e` with `N(x)^e = p⁻¹`, every root `y` of `q` is `σ x` for an inertia element `σ`. -/
theorem exists_inertia_of_poly {e : ℕ} (he : 0 < e) (x : PadicIntegers p) (q : ℚ_[p][X])
    (hqm : q.Monic) (hqd : q.natDegree = e) (hirr : Irreducible q) (hx : aeval (x : 𝕃) q = 0)
    (hr : N (x : 𝕃) ^ e = (p : ℝ)⁻¹) {y : 𝕃} (hy : aeval y q = 0) :
    ∃ σ : PadicGalois p, IsPadicInertia σ ∧ σ (x : 𝕃) = y := by
  have hmin : minpoly ℚ_[p] (x : 𝕃) = q :=
    (minpoly.eq_of_irreducible_of_monic hirr hx hqm).symm
  obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[p]) (L := 𝕃)
    (Algebra.IsAlgebraic.isAlgebraic (x : 𝕃)) (x := y) (by rw [hmin]; exact hy)
  obtain ⟨σ, hσ, hσx⟩ := exists_inertia_of_residue_trivial x σ₀ (fun a ha => by
    have hmem : (a : 𝕃) ∈ IntermediateField.adjoin ℚ_[p] {(x : 𝕃)} := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] {(x : 𝕃)})]
      intro ⟨g, hg⟩
      have hgx : g (x : 𝕃) = x :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
          (IntermediateField.mem_adjoin_simple_self _ _)
      exact congrArg Subtype.val (ha g (Subtype.ext hgx))
    obtain ⟨c₀, hc₀⟩ := exists_sub_mem_of_poly he q hqm hqd hx hr a hmem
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
    exact Ideal.sub_mem _ (smul_mem_padicMaximalIdeal σ₀ hc₀) hc₀)
  exact ⟨σ, hσ, by rw [← hσ₀]; exact congrArg Subtype.val hσx⟩

/-- `N(x)² = ν` when `N(x (x + d)) = ν` and `N(d)² < ν`. -/
lemma spectralMulAlgNorm_sq_of_mul_add {x d : 𝕃} {ν : ℝ} (h : N (x * (x + d)) = ν)
    (hd : N d ^ 2 < ν) :
    N x ^ 2 = ν := by
  have hd0 := apply_nonneg N d
  rw [map_mul] at h
  by_cases hlt : N d < N x
  · have h1 : N (x + d) = N x :=
      isNonarchimedean_spectralMulAlgNorm.add_eq_left_of_lt spectralMulAlgNorm_neg hlt
    rw [h1] at h; rw [← h]; ring
  · push Not at hlt
    have h1 : N (x + d) ≤ N d := (isNonarchimedean_spectralMulAlgNorm x d).trans (max_le hlt le_rfl)
    have := mul_le_mul hlt h1 (apply_nonneg N _) hd0
    nlinarith


end AnalyticRankExpDecay.LocalParameters

end
