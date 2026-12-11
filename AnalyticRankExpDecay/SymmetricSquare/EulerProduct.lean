module

public import AnalyticRankExpDecay.SymmetricSquare.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.SumPrimeReciprocals

import AnalyticRankExpDecay.Analysis.Complex.InfiniteProduct
import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The Euler product of `L(s, sym² g)` for `Re s > 1`

For `Re s > 1` the symmetric-square local factors `L_p(s, sym² g)` are nonzero and
`∑_p ‖L_p(s, sym² g) - 1‖ < ∞`, so the Euler product converges unconditionally to
`L(s, sym² g)`, which is therefore nonzero there.

The local polynomial is the reversed characteristic polynomial of a linear map on a subspace of
`ℂ² ⊗ ℂ²`, so it has degree at most four and constant term one; by the local-roots bound of
`RamanujanPetersson` it has no zero in the open unit disc. Such a polynomial is bounded away from
zero on `‖X‖ ≤ 1/2`, with `P(X)⁻¹ = 1 + O(‖X‖)`, which gives the summability at `X = p^{-s}`.

## Main results

* `AnalyticRankExpDecay.symmetricSquareLocalFactor_summable`: for `Re s > 1` the local factors are nonzero and
  `∑_p ‖L_p(s, sym² g) - 1‖` converges.
* `AnalyticRankExpDecay.symmetricSquareL_hasProd_euler`: `L(s, sym² g) = ∏_p L_p(s, sym² g)` for `Re s > 1`.
* `AnalyticRankExpDecay.symmetricSquareL_ne_zero_of_one_lt_re`: `L(s, sym² g) ≠ 0` for `Re s > 1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

private lemma tprod_ne_zero_of_summable_norm_sub_one {ι : Type*} (f : ι → ℂ) (hf : ∀ i, f i ≠ 0)
    (hs : Summable fun i => ‖f i - 1‖) : ∏' i, f i ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i => f i - 1) (by simpa using hf) hs
  simpa using this

/-- A polynomial with `P(0) = 1`, degree `≤ 4` and no zero in the open unit disc is bounded
away from `0` on `‖X‖ ≤ 1/2`, and `P(X)⁻¹ = 1 + O(‖X‖)` there. -/
private lemma eval_ne_zero_and_norm_inv_sub_one_le {P : Polynomial ℂ} (hdeg : P.natDegree ≤ 4)
    (h0 : P.eval 0 = 1) (hroots : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {X : ℂ}
    (hX : ‖X‖ ≤ 1 / 2) : P.eval X ≠ 0 ∧ ‖(P.eval X)⁻¹ - 1‖ ≤ 144 * ‖X‖ := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  have hcard : Multiset.card P.roots = P.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hr : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    exact hroots r hlt ((Polynomial.mem_roots hP0).mp hr)
  have hev : ∀ Y : ℂ, P.eval Y = P.leadingCoeff * (P.roots.map (fun r => Y - r)).prod := by
    intro Y
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_multiset_prod]
  have hprod : P.eval X = (P.roots.map (fun r => 1 - X / r)).prod := by
    have e0 := hev 0
    have eX := hev X
    rw [h0] at e0
    have hsplit : (P.roots.map (fun r => X - r)).prod =
        (P.roots.map (fun r => 0 - r)).prod * (P.roots.map (fun r => 1 - X / r)).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      apply Multiset.map_congr rfl
      intro r hr0
      have : r ≠ 0 := by
        intro h
        have := hr r hr0
        rw [h, norm_zero] at this
        linarith
      field_simp
      ring
    rw [eX, hsplit, ← mul_assoc, ← e0, one_mul]
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 ≤ ‖r‖) →
      (1 - ‖X‖) ^ (Multiset.card s) ≤ ‖(s.map (fun r => 1 - X / r)).prod‖ ∧
      ‖(s.map (fun r => 1 - X / r)).prod - 1‖ ≤ (1 + ‖X‖) ^ (Multiset.card s) - 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
      obtain ⟨ih1, ih2⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      have hXa : ‖X / a‖ ≤ ‖X‖ := by
        rw [norm_div]
        exact div_le_self (norm_nonneg _) ha
      have hX0 := norm_nonneg X
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      set Q := (s.map (fun r => 1 - X / r)).prod
      have hpow : 1 ≤ (1 + ‖X‖) ^ Multiset.card s := one_le_pow₀ (by linarith)
      constructor
      · rw [norm_mul]
        have h1 : 1 - ‖X‖ ≤ ‖1 - X / a‖ := by
          have := norm_sub_norm_le (1 : ℂ) (X / a)
          rw [norm_one] at this
          linarith
        have hX1 : 0 ≤ 1 - ‖X‖ := by linarith
        rw [mul_comm ‖1 - X / a‖]
        exact mul_le_mul ih1 h1 hX1 (norm_nonneg _)
      · have h2 : ‖1 - X / a‖ ≤ 1 + ‖X‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith
        have he : (1 - X / a) * Q - 1 = (Q - 1) * (1 - X / a) - X / a := by ring
        rw [he]
        calc ‖(Q - 1) * (1 - X / a) - X / a‖ ≤ ‖Q - 1‖ * ‖1 - X / a‖ + ‖X / a‖ := by
              rw [← norm_mul]
              exact norm_sub_le _ _
          _ ≤ ((1 + ‖X‖) ^ Multiset.card s - 1) * (1 + ‖X‖) + ‖X‖ :=
              add_le_add (mul_le_mul ih2 h2 (norm_nonneg _) (by linarith)) hXa
          _ = (1 + ‖X‖) ^ Multiset.card s * (1 + ‖X‖) - 1 := by ring
  obtain ⟨k1, k2⟩ := key P.roots hr
  rw [← hprod, hcard] at k1 k2
  have hX0 := norm_nonneg X
  have hlow : (1 / 16 : ℝ) ≤ ‖P.eval X‖ := by
    have h1 : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ P.natDegree :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg
    have h2 : (1 / 2 : ℝ) ^ P.natDegree ≤ (1 - ‖X‖) ^ P.natDegree :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at h1
    linarith
  have hup : ‖P.eval X - 1‖ ≤ 9 * ‖X‖ := by
    have h1 : (1 + ‖X‖) ^ P.natDegree ≤ (1 + ‖X‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith) hdeg
    nlinarith [pow_two_nonneg ‖X‖, mul_nonneg hX0 (pow_two_nonneg ‖X‖)]
  have hne : P.eval X ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlow
    linarith
  refine ⟨hne, ?_⟩
  have hpos : 0 < ‖P.eval X‖ := norm_pos_iff.mpr hne
  have he : (P.eval X)⁻¹ - 1 = (1 - P.eval X) / P.eval X := by field_simp
  rw [he, norm_div, norm_sub_rev, div_le_iff₀ hpos]
  nlinarith

/-- The symmetric-square local polynomial at a prime: `P(0) = 1`, degree `≤ 4`, no zero in the
open unit disc. -/
lemma symSquareLocalPolynomial_degree_eval_zero_roots (hRP : RamanujanPetersson)
    (h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).natDegree ≤ 4 ∧
    ((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval 0 = 1 ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      ((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hroots : ∀ z : ℂ, ‖z‖ < 1 →
      ((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0 :=
            hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero h p hp
  have h0ne := hroots 0 (by simp)
  refine ⟨?_, ?_, hroots⟩
  · unfold PadicLocalParameter.symSquareLocalPolynomial
    split_ifs with hinv
    · refine (Polynomial.reverse_natDegree_le _).trans ?_
      rw [LinearMap.charpoly_natDegree]
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
    · simp
  · unfold PadicLocalParameter.symSquareLocalPolynomial at h0ne ⊢
    split_ifs with hinv
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
        (LinearMap.charpoly_monic _).leadingCoeff]
    · rw [dite_eq_right hinv] at h0ne
      simp at h0ne

/-- For `Re z > 1`, the symmetric-square local factors are nonzero and `∑_p ‖L_p - 1‖ < ∞`. -/
theorem symmetricSquareLocalFactor_summable (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {z : ℂ}
    (hz : 1 < z.re) :
    (∀ p : Nat.Primes, symmetricSquareLocalFactor h p z ≠ 0) ∧
      Summable (fun p : Nat.Primes => ‖symmetricSquareLocalFactor h p z - 1‖) := by
  have hX : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 2 ∧
      ‖((p : ℕ) : ℂ) ^ (-z)‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
    intro p
    have hp1 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have heq : ‖((p : ℕ) : ℂ) ^ (-z)‖ = ((p : ℕ) : ℝ) ^ (-z.re) := by
      rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    refine ⟨?_, heq⟩
    rw [heq]
    have h1 : ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp1
    linarith
  have hb : ∀ p : Nat.Primes, symmetricSquareLocalFactor h p z ≠ 0 ∧
      ‖symmetricSquareLocalFactor h p z - 1‖ ≤ 144 * ((p : ℕ) : ℝ) ^ (-z.re) := by
    intro p
    obtain ⟨hd, h0, hr⟩ := symSquareLocalPolynomial_degree_eval_zero_roots hRP h p.2
    obtain ⟨hne, hbd⟩ := eval_ne_zero_and_norm_inv_sub_one_le hd h0 hr (hX p).1
    unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
    rw [dite_eq_left p.2]
    refine ⟨inv_ne_zero hne, ?_⟩
    rw [← (hX p).2]
    exact hbd
  refine ⟨fun p => (hb p).1, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (hb p).2) ?_
  exact (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 144

/-- For `Re z > 1`, `L(z, sym² h) = ∏_p L_p(z, sym² h)` (unconditionally convergent). -/
theorem symmetricSquareL_hasProd_euler (hRP : RamanujanPetersson) (h : HolomorphicNewform) {z : ℂ}
    (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => symmetricSquareLocalFactor h p z) (symmetricSquareL h z) := by
  obtain ⟨-, hsm⟩ := symmetricSquareLocalFactor_summable hRP h hz
  have hex : ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf formParameterSystem h f :=
    hRP.exists_isSymmetricSquareContinuation h
  have heq : symmetricSquareL h z = ∏' p : Nat.Primes, symmetricSquareLocalFactor h p z := by
    simp only [symmetricSquareL, symmetricSquareLOf, dite_eq_left hex]
    exact hex.choose_spec.2 z hz
  rw [heq]
  exact hasProd_tprod_of_summable_norm_sub_one _ hsm

/-- `L(z, sym² h) ≠ 0` for `Re z > 1`. -/
theorem symmetricSquareL_ne_zero_of_one_lt_re (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {z : ℂ} (hz : 1 < z.re) : symmetricSquareL h z ≠ 0 := by
  obtain ⟨hne, hsm⟩ := symmetricSquareLocalFactor_summable hRP h hz
  rw [(symmetricSquareL_hasProd_euler hRP h hz).tprod_eq.symm]
  exact tprod_ne_zero_of_summable_norm_sub_one _ hne hsm

end AnalyticRankExpDecay

end
