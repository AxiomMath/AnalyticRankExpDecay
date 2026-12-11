module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Data.Finset.Functor

import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.Basic
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.ModelStates
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.MatchingParity
import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.MonomialSeminorm
import AnalyticRankExpDecay.Detector.MonomialTruncation
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.Mollifier.Expectations
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

/-!
# Smoothness, tails and vanishing of the polynomial profile; model coefficient convergence

The statements about the polynomial detector used by the final count: the profile is
smooth, its Gamma tail and its band tail are small, it vanishes when the twist has high analytic
rank, the band kernel has compact support, and the finite model coefficients converge at every
positive shift. The convergence is an `L²` estimate in the prime model, from the moments of
multiplicative states and the summability of `∑ m^{-σ} n^{-σ}` over pairs with `m n` square off
`S`.

Conventions as in `Interfaces/Basic`.

## Main results

* `contDiffOn_polynomialProfile`: smoothness of the raw polynomial profile.
* `norm_polynomialSmooth_sub_polynomialFinite_le`: the polynomial Gamma-tail error.
* `norm_polynomialShort_sub_sub_sum_le`: the polynomial band tail.
* `polynomialDerivative_eq_zero_of_lt_analyticRank`: the polynomial detector vanishes at high rank.
* `support_bandKernel_subset`: compact support of the band kernel.
* `modelNorm_coefficientSum_sub_le`: model convergence at a positive shift.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.7 (arithmetic seminorm and dyadic
  interfaces).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

open scoped Classical in
/-- The pair moment `𝔼[ξ(m)]` vanishes unless `m` is a `Q`-number, and has modulus at most one. -/
private lemma norm_integral_multiplicativeState_le (S : Finset ℕ) (η : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → (fun p : ℕ => 1 / (p : ℝ)) p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ)) (m : ℕ) :
    ‖∫ ω, multiplicativeState (decodePrimeState ω) m
        ∂(primeModelMeasure (fun p : ℕ => 1 / (p : ℝ)) S η hnu heta)‖ ≤
      if IsSquareOffSet S m then 1 else 0 := by
  classical
  rw [integral_primeModelMeasure_eq_finitePrimeExpectation _ S η hnu heta m.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun ξ => multiplicativeState ξ m)
    (fun ξ ξ' h => by
      show multiplicativeState ξ m = multiplicativeState ξ' m
      rw [multiplicativeState_eq_prod, multiplicativeState_eq_prod]
      exact Finset.prod_congr rfl fun p hp => by rw [h p hp])]
  have hfun : (fun ξ => multiplicativeState ξ m) =
      (fun ξ => ∏ p ∈ m.primeFactors, ξ p ^ m.factorization p) := by
    funext ξ; exact multiplicativeState_eq_prod ξ m
  rw [hfun, finitePrimeExpectation_prod_pow]
  have hη : ∀ p ∈ S, ‖η p‖ ≤ 1 := by
    intro p hp
    have := heta p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> simp [h]
  split_ifs with hQ
  · rw [norm_mul, norm_prod, norm_prod]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_)).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hη p (Finset.mem_inter.mp hp).2)
    · have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      split_ifs
      · simp
      · have : ‖(1 : ℂ) - ((1 / (p : ℝ) : ℝ) : ℂ)‖ = 1 - 1 / (p : ℝ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg]
          have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
          linarith
        rw [this]
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      · simp
  · unfold IsSquareOffSet at hQ
    push Not at hQ
    obtain ⟨p, hp, hpS, hodd⟩ := hQ
    have h0 : m.factorization p ≠ 0 := by
      intro h; rw [h] at hodd; simp at hodd
    have hne : ¬ Even (m.factorization p) := Nat.not_even_iff_odd.mpr hodd
    have hz : (if m.factorization p = 0 then (1 : ℂ) else if Even (m.factorization p) then
        (1 - (((fun p : ℕ => 1 / (p : ℝ)) p : ℝ) : ℂ)) else 0) = 0 := by
      simp [h0, hne]
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hp, hpS⟩) hz, mul_zero, norm_zero]

open scoped Classical in
/-- **Pair-correlation `L²` bound** in the integer model. -/
private lemma integral_norm_sum_multiplicativeState_sq (S : Finset ℕ) (η : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → (fun p : ℕ => 1 / (p : ℝ)) p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ)) (I : Finset ℕ) (hI : ∀ n ∈ I, n ≠ 0)
    (b : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ I, b n * multiplicativeState (decodePrimeState ω) n‖ ^ 2
        ∂(primeModelMeasure (fun p : ℕ => 1 / (p : ℝ)) S η hnu heta) ≤
      ∑ n ∈ I, ∑ n' ∈ I, ‖b n‖ * ‖b n'‖ * (if IsSquareOffSet S (n * n') then 1 else 0) := by
  set μ := primeModelMeasure (fun p : ℕ => 1 / (p : ℝ)) S η hnu heta with hμ
  set X : ℕ → (ℕ → Fin 3) → ℂ := fun n ω => multiplicativeState (decodePrimeState ω) n with hX
  have hXint : ∀ m, Integrable (X m) μ := fun m =>
    Integrable.of_bound (measurable_multiplicativeState_decodePrimeState m).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => norm_multiplicativeState_decodePrimeState_le ω m)
  have hid : ∀ ω, (((‖∑ n ∈ I, b n * X n ω‖ ^ 2 : ℝ)) : ℂ) =
      ∑ n ∈ I, ∑ n' ∈ I, b n * (starRingEnd ℂ) (b n') * X (n * n') ω := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun n' hn' => ?_
    simp only [hX]
    rw [map_mul, conj_multiplicativeState_decodePrimeState,
      multiplicativeState_mul _ (hI n hn) (hI n' hn')]
    ring
  have hint : ∫ ω, ‖∑ n ∈ I, b n * X n ω‖ ^ 2 ∂μ =
      ‖∫ ω, (((‖∑ n ∈ I, b n * X n ω‖ ^ 2 : ℝ)) : ℂ) ∂μ‖ := by
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun ω => by positivity)]
  rw [hint]
  simp_rw [hid]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun n' _ =>
    (hXint (n * n')).const_mul _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [integral_finsetSum _ (fun n' _ => (hXint (n * n')).const_mul _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' _ => ?_)
  rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_integral_multiplicativeState_le S η hnu heta (n * n'))
      (by positivity)

open scoped Classical in
/-- The pair series `∑_{n n' ∈ Q} (n n')^{-σ}` converges for `σ > 1/2`. -/
private lemma summable_pair_isSquareOffSet (S : Finset ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun q : ℕ × ℕ => if q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ IsSquareOffSet S (q.1 * q.2) then
      (q.1 : ℝ) ^ (-σ) * (q.2 : ℝ) ^ (-σ) else 0) := by
  set δ := (σ - 1 / 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨Cd, hCd1, hCd⟩ := exists_card_divisors_le_rpow δ hδ0
  have hτ : 1 / 2 < σ - δ := by rw [hδ]; linarith
  obtain ⟨Z, hZ0, hZ⟩ := exists_sum_rpow_neg_le_of_isSquareOffSet S hτ
  refine summable_of_sum_le (c := Cd * Z) (fun q => by split_ifs <;> positivity) fun T => ?_
  set T' := T.filter (fun q : ℕ × ℕ => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ IsSquareOffSet S (q.1 * q.2)) with hT'
  rw [← Finset.sum_filter]
  have hmul : ∀ q ∈ T', (q.1 : ℝ) ^ (-σ) * (q.2 : ℝ) ^ (-σ) = ((q.1 * q.2 : ℕ) : ℝ) ^ (-σ) := by
    intro q _
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [Finset.sum_congr rfl hmul,
    ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 * q.2)
      (t := T'.image (fun q : ℕ × ℕ => q.1 * q.2)) (fun q hq => Finset.mem_image_of_mem _ hq)]
  have hfib : ∀ m ∈ T'.image (fun q : ℕ × ℕ => q.1 * q.2),
      ∑ q ∈ T'.filter (fun q => q.1 * q.2 = m), ((q.1 * q.2 : ℕ) : ℝ) ^ (-σ) ≤
        Cd * (m : ℝ) ^ (-(σ - δ)) := by
    intro m hm
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hm
    have hq0' := (Finset.mem_filter.mp hq0).2
    set m := q0.1 * q0.2
    have hm0 : m ≠ 0 := Nat.mul_ne_zero hq0'.1 hq0'.2.1
    have hcard : (T'.filter (fun q => q.1 * q.2 = m)).card ≤ m.divisors.card := by
      apply Finset.card_le_card_of_injOn (fun q => q.1)
      · intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [Finset.mem_coe, Nat.mem_divisors]
        exact ⟨⟨q.2, hq'.symm⟩, hm0⟩
      · intro q hq q' hq' h
        have e1 := (Finset.mem_filter.mp hq).2
        have e2 := (Finset.mem_filter.mp hq').2
        have hq1 : q.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
        simp only at h
        have : q.2 = q'.2 := by
          have : q.1 * q.2 = q.1 * q'.2 := by rw [e1]; rw [h]; exact e2.symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq1) this
        exact Prod.ext h this
    rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
      Finset.sum_const, nsmul_eq_mul]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    calc ((T'.filter (fun q => q.1 * q.2 = m)).card : ℝ) * (m : ℝ) ^ (-σ)
        ≤ (m.divisors.card : ℝ) * (m : ℝ) ^ (-σ) := by
          gcongr
      _ ≤ (Cd * (m : ℝ) ^ δ) * (m : ℝ) ^ (-σ) := by
          gcongr
          exact hCd m hm0
      _ = Cd * (m : ℝ) ^ (-(σ - δ)) := by
          rw [mul_assoc, ← Real.rpow_add hmpos]
          congr 2
          ring
  calc _ ≤ ∑ m ∈ T'.image (fun q : ℕ × ℕ => q.1 * q.2), Cd * (m : ℝ) ^ (-(σ - δ)) :=
        Finset.sum_le_sum hfib
    _ = Cd * ∑ m ∈ T'.image (fun q : ℕ × ℕ => q.1 * q.2), (m : ℝ) ^ (-(σ - δ)) := by
        rw [Finset.mul_sum]
    _ ≤ Cd * Z := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply hZ
        intro m hm
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
        have hq' := (Finset.mem_filter.mp hq).2
        exact ⟨Nat.mul_ne_zero hq'.1 hq'.2.1, hq'.2.2⟩

open scoped Classical in
/-- Tails of the pair series are small. -/
private lemma pair_tail_small (S : Finset ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) (C0 : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ I : Finset ℕ, (∀ n ∈ I, N₀ < n) →
      ∑ n ∈ I, ∑ n' ∈ I, (C0 * (n : ℝ) ^ (-σ)) * (C0 * (n' : ℝ) ^ (-σ)) *
        (if IsSquareOffSet S (n * n') then 1 else 0) ≤ ε := by
  intro ε hε
  set F : ℕ × ℕ → ℝ := fun q => if q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ IsSquareOffSet S (q.1 * q.2) then
      (q.1 : ℝ) ^ (-σ) * (q.2 : ℝ) ^ (-σ) else 0 with hF
  have hFs : Summable F := summable_pair_isSquareOffSet S hσ
  have hF0 : ∀ q, 0 ≤ F q := fun q => by simp only [hF]; split_ifs <;> positivity
  set ε' := ε / (C0 ^ 2 + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hev := hFs.hasSum.eventually (Ioi_mem_nhds (show ∑' q, F q - ε' < ∑' q, F q by linarith))
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hev
  have hs0' : ∑' q, F q - ε' < ∑ q ∈ s0, F q := hs0 s0 le_rfl
  refine ⟨s0.sup (fun q => max q.1 q.2), fun I hI => ?_⟩
  have hdisj : Disjoint (I ×ˢ I) s0 := by
    rw [Finset.disjoint_left]
    intro q hq hqs
    obtain ⟨h1, _⟩ := Finset.mem_product.mp hq
    have := hI q.1 h1
    have : max q.1 q.2 ≤ s0.sup (fun q => max q.1 q.2) :=
        Finset.le_sup (f := fun q => max q.1 q.2) hqs
    omega
  have htail : ∑ q ∈ I ×ˢ I, F q ≤ ε' := by
    have h1 := hFs.sum_le_tsum (I ×ˢ I ∪ s0) (fun q _ => hF0 q)
    rw [Finset.sum_union hdisj] at h1
    linarith
  have hrw : ∑ n ∈ I, ∑ n' ∈ I, (C0 * (n : ℝ) ^ (-σ)) * (C0 * (n' : ℝ) ^ (-σ)) *
      (if IsSquareOffSet S (n * n') then 1 else 0) = C0 ^ 2 * ∑ q ∈ I ×ˢ I, F q := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' hn' => ?_
    have h1 : n ≠ 0 := by have := hI n hn; omega
    have h2 : n' ≠ 0 := by have := hI n' hn'; omega
    simp only [hF, h1, h2, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> ring
  rw [hrw]
  calc C0 ^ 2 * ∑ q ∈ I ×ˢ I, F q ≤ C0 ^ 2 * ε' := by gcongr
    _ ≤ ε := by
        rw [hε', mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

private lemma divisorFunction_two_le_card_sq (n : ℕ) :
    (divisorFunction 2 n : ℝ) ≤ (n.divisors.card : ℝ) := by
  have h : divisorFunction 2 n ≤ n.divisors.card := by
    unfold divisorFunction
    split_ifs with hn
    · exact Nat.zero_le _
    · apply Finset.card_le_card_of_injOn (fun a => a 0)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha
        simp only [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨⟨a 1, ?_⟩, hn⟩
        rw [← ha.2, Fin.prod_univ_two]
      · intro a ha a' ha' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset,
          Finset.mem_Icc] at ha ha'
        simp only at h
        have h1 : a 0 * a 1 = a' 0 * a' 1 := by
          rw [← Fin.prod_univ_two, ← Fin.prod_univ_two (f := a'), ha.2, ha'.2]
        have h0 : 0 < a 0 := (ha.1 0).1
        have h2 : a 1 = a' 1 := by
          rw [h] at h1
          exact Nat.eq_of_mul_eq_mul_left (by rw [← h]; exact h0) h1
        funext i
        fin_cases i
        · exact h
        · exact h2
  exact_mod_cast h

/-- Smoothness of the raw polynomial profile: for `ρ, D, κ, c₋, v > 0` and `j ∈ ℕ`,
`(c, n) ↦ W^P_{v,j}(c, n)` is smooth on `{c > 0, n > 0}`. -/
theorem contDiffOn_polynomialProfile (ρ D κ cmin v : ℝ) (hκ : 0 < κ)
    (hcmin : 0 < cmin) (hv : 0 < v) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => polynomialProfile ρ D κ p.1 cmin v p.2 j)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (p.1 : ℂ) - (j : ℂ)) *
          ((monomialProfile κ p.1 cmin v (j + 2 * a) p.2 : ℝ) : ℂ))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.mul
    · have h1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => ((modelShift D j : ℝ) : ℂ) * (p.1 : ℂ) - (j : ℂ)) :=
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).sub contDiff_const
      exact ((contDiff_detectorMonomialCoeff_real ρ j a).comp h1).contDiffOn
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        (monomialProfile_contDiffOn hκ hcmin hv (j + 2 * a))
  refine hsm.congr fun p hp => ?_
  exact polynomialProfile_eq_sum_of_pos ρ D κ p.1 cmin v p.2 j hκ hp.1 hcmin hv hp.2

/-- Polynomial Gamma-tail error: for `D` above a fixed threshold, `0 < ρ ≤ ϱ`, `0 < v ≤ 1/2`,
`J₀ ≤ j ≤ L/32` and every twist `Δ` with `|Δ|/D ∈ I^ext`,
`|S^{P,sm}_{v,j}(Δ) - S^{P,fin}_{v,j}(Δ)| ≪_{f,ρ} e^{a_ρ j} D^{C_f} e^{-L²/4}`. -/
theorem norm_polynomialSmooth_sub_polynomialFinite_le (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ A : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → ∀ Δ : ℤ, ae * D ≤ |(Δ : ℝ)| → |(Δ : ℝ)| ≤ af * D →
        ‖polynomialSmooth f ρ D a₀ v j Δ - polynomialFinite f ρ D a₀ ae af v j Δ‖ ≤
          C * Real.exp (coefficientCost ρ * j) * D ^ A * Real.exp (-(logScale D) ^ 2 / 4) := by
  obtain ⟨D1, C1, hC1pos, hT⟩ := monomial_truncation_error_le hRP f hae hea (ha.trans haf)
  obtain ⟨D2, hEnv⟩ := sum_coefficientEnvelope_le f hae (by linarith : ae ≤ af)
  refine ⟨max (max D1 D2) (2 * Real.pi / ae + 1), C1, fun ρ hρ hρ' => ?_⟩
  obtain ⟨C2, hC2pos, hE⟩ := hEnv 0 hρ hρ'
  refine ⟨C2 * C1, fun D hD j hj hjL v hv hv2 Δ hΔ1 hΔ2 => ?_⟩
  have hD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD3 : 2 * Real.pi / ae + 1 ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨hDpos, hC1', hcmin⟩ := pos_and_one_lt_nativeTwistScale f hae hea hD3 hΔ1
  rw [polynomialSmooth_sub_polynomialFinite hRP f ρ D a₀ ae af v j Δ hC1' hcmin hv]
  have hy : |(Δ : ℝ)| / D ∈ Icc ae af :=
    ⟨(le_div_iff₀ hDpos).mpr (by linarith), (div_le_iff₀ hDpos).mpr (by linarith)⟩
  have hJ0 : 268 ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    have : (268 : ℕ) ≤ 2 ^ 40 := by norm_num
    omega
  set B := C1 * D ^ C1 * Real.exp (-(logScale D ^ 2 / 4)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hTa : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖(∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
              quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
                (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af v),
              ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) v
                  (j + 2 * a) (n : ℝ) : ℝ) : ℂ) *
                ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af v : ℝ)) : ℝ) : ℂ)‖ ≤
        B := by
    intro a ha
    have hm1 : 268 ≤ j + 2 * a := by omega
    have hm2 := monomialDegree_le_logScale hρ hρ' hjL ha
    have h := hT D hD1 (j + 2 * a) hm1 hm2 v hv hv2 (|(Δ : ℝ)| / D) hy
      (fun n => quadraticCharacter Δ (n : ℤ)) (fun n => norm_quadraticCharacter_le_one _ _)
    rw [logConductor_abs_div_eq_nativeTwistLog f hDpos Δ] at h
    exact h
  calc _ ≤ ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        coefficientEnvelope f ρ D ae af j a 0 * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul]
        have hU := norm_detectorMonomialCoeff_twist_le_envelope f ρ hDpos hae j a Δ hy
        exact mul_le_mul hU (hTa a ha) (norm_nonneg _) ((norm_nonneg _).trans hU)
    _ = (∑ a ∈ Finset.range (degreeCutoff ρ j + 1), coefficientEnvelope f ρ D ae af j a 0) * B := by
        rw [Finset.sum_mul]
    _ ≤ (C2 * Real.exp (coefficientCost ρ * j)) * B :=
        mul_le_mul_of_nonneg_right (hE D hD2 j hj hjL) hB0
    _ = C2 * C1 * Real.exp (coefficientCost ρ * j) * D ^ C1 * Real.exp (-(logScale D) ^ 2 / 4) := by
        rw [hB, show -(logScale D) ^ 2 / 4 = -(logScale D ^ 2 / 4) by ring]
        ring

/-- Polynomial homogeneous (band) tail: for `D` above a fixed threshold, `0 < ρ ≤ ϱ`,
`J₀ ≤ j ≤ L/32`, `0 < u/2 ≤ w < u ≤ b` and every twist `Δ` with `|Δ|/D ∈ I^ext`, the truncation
of `R^P_{u,j}(Δ) - R^P_{w,j}(Δ)` at the common length `Y_w`, namely
`∑_{n=1}^{2Y_w} λ_f(n) χ_Δ(n) n^{-1/2} (W^P_{w,j}(c_Δ, n) - W^P_{u,j}(c_Δ, n)) ψ_num(n/Y_w)`,
has error `O_{f,ρ}(e^{a_ρ j} u^j D^{C_f} e^{-L²/4})`. -/
theorem norm_polynomialShort_sub_sub_sum_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (hea : ae < a₀) (ha : a₀ < a₁) (haf : a₁ < af) :
    ∃ D₀ A : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ orderFraction → ∃ C : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ j : ℕ, initialDerivativeOrder f ≤ j → (j : ℝ) ≤ logScale D / 32 →
      ∀ u w : ℝ, 0 < u / 2 → u / 2 ≤ w → w < u → u ≤ bandTop →
      ∀ Δ : ℤ, ae * D ≤ |(Δ : ℝ)| → |(Δ : ℝ)| ≤ af * D →
        ‖(polynomialShort f ρ D a₀ u j Δ - polynomialShort f ρ D a₀ w j Δ) -
            ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
              ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
                    (lowerLogScale f D a₀) w (n : ℝ) j -
                  polynomialProfile ρ D (halfWeight f) (nativeTwistLog f Δ)
                    (lowerLogScale f D a₀) u (n : ℝ) j) *
                ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)‖ ≤
          C * Real.exp (coefficientCost ρ * j) * u ^ j * D ^ A *
            Real.exp (-(logScale D) ^ 2 / 4) := by
  obtain ⟨D1, C1, hC1pos, hT⟩ := monomial_band_truncation_error_le hRP f hae hea (ha.trans haf)
  obtain ⟨D2, hEnv⟩ := sum_coefficientEnvelope_le f hae (by linarith : ae ≤ af)
  refine ⟨max (max D1 D2) (2 * Real.pi / ae + 1), C1, fun ρ hρ hρ' => ?_⟩
  obtain ⟨C2, hC2pos, hE⟩ := hEnv 0 hρ hρ'
  refine ⟨C2 * C1, fun D hD j hj hjL u w hu huw hwu hub Δ hΔ1 hΔ2 => ?_⟩
  have hD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD3 : 2 * Real.pi / ae + 1 ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨hDpos, hC1', hcmin⟩ := pos_and_one_lt_nativeTwistScale f hae hea hD3 hΔ1
  have hu0 : 0 < u := by linarith
  have hw0 : 0 < w := by linarith
  have hu1 : u ≤ 1 := by
    have : bandTop ≤ 1 := by norm_num [bandTop]
    linarith
  rw [polynomialShort_sub_eq_sum hRP f ρ D a₀ ae af u w j Δ hC1' hcmin hu0 hw0]
  have hy : |(Δ : ℝ)| / D ∈ Icc ae af :=
    ⟨(le_div_iff₀ hDpos).mpr (by linarith), (div_le_iff₀ hDpos).mpr (by linarith)⟩
  have hJ0 : 268 ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    have : (268 : ℕ) ≤ 2 ^ 40 := by norm_num
    omega
  set B := C1 * u ^ j * D ^ C1 * Real.exp (-(logScale D ^ 2 / 4)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hTa : ∀ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ‖(∑' n : ℕ, ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
              quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w
                  (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
                ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u
                  (j + 2 * a) ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) -
            ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
              ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) w
                    (j + 2 * a) (n : ℝ) : ℝ) : ℂ) -
                  ((monomialProfile (halfWeight f) (nativeTwistLog f Δ) (lowerLogScale f D a₀) u
                    (j + 2 * a) (n : ℝ) : ℝ) : ℂ)) *
                ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)‖ ≤
        B := by
    intro a ha
    have hm1 : 268 ≤ j + 2 * a := by omega
    have hm2 := monomialDegree_le_logScale hρ hρ' hjL ha
    have h := hT D hD1 (j + 2 * a) hm1 hm2 u w hu huw hwu hub (|(Δ : ℝ)| / D) hy
      (fun n => quadraticCharacter Δ (n : ℤ)) (fun n => norm_quadraticCharacter_le_one _ _)
    rw [logConductor_abs_div_eq_nativeTwistLog f hDpos Δ] at h
    refine h.trans ?_
    rw [hB]
    have hpow : u ^ (j + 2 * a) ≤ u ^ j := pow_le_pow_of_le_one hu0.le hu1 (by omega)
    have : 0 ≤ D ^ C1 * Real.exp (-(logScale D ^ 2 / 4)) := by positivity
    calc C1 * u ^ (j + 2 * a) * D ^ C1 * Real.exp (-(logScale D ^ 2 / 4))
        = C1 * u ^ (j + 2 * a) * (D ^ C1 * Real.exp (-(logScale D ^ 2 / 4))) := by ring
      _ ≤ C1 * u ^ j * (D ^ C1 * Real.exp (-(logScale D ^ 2 / 4))) := by gcongr
      _ = C1 * u ^ j * D ^ C1 * Real.exp (-(logScale D ^ 2 / 4)) := by ring
  calc _ ≤ ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        coefficientEnvelope f ρ D ae af j a 0 * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul]
        have hU := norm_detectorMonomialCoeff_twist_le_envelope f ρ hDpos hae j a Δ hy
        exact mul_le_mul hU (hTa a ha) (norm_nonneg _) ((norm_nonneg _).trans hU)
    _ = (∑ a ∈ Finset.range (degreeCutoff ρ j + 1), coefficientEnvelope f ρ D ae af j a 0) * B := by
        rw [Finset.sum_mul]
    _ ≤ (C2 * Real.exp (coefficientCost ρ * j)) * B :=
        mul_le_mul_of_nonneg_right (hE D hD2 j hj hjL) hB0
    _ = C2 * C1 * Real.exp (coefficientCost ρ * j) * u ^ j * D ^ C1 *
          Real.exp (-(logScale D) ^ 2 / 4) := by
        rw [hB, show -(logScale D) ^ 2 / 4 = -(logScale D ^ 2 / 4) by ring]
        ring

/-- The polynomial detector vanishes at high rank: for a twist `Δ` in a native coprime class
`𝒞_{f,s,a}` (`s = ±1`, `(a, Q_f) = 1`, `s a ≡ 1 mod 4`), if `r_{f,Δ} > j + 2 H_ρ(j)` and the
root number is `ε_Δ = (-1)^j`, then `𝒟^P_{Δ,j} = 0`. -/
theorem polynomialDerivative_eq_zero_of_lt_analyticRank (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (s a : ℤ)
    (hs : s = 1 ∨ s = -1) (ha : IsCoprime a (classModulus f : ℤ)) (hsa : s * a ≡ 1 [ZMOD 4])
    (ρ D : ℝ) (j : ℕ) (Δ : ℤ) (hΔ : Δ ∈ localClass f s a)
    (hr : j + 2 * degreeCutoff ρ j < analyticRank f Δ)
    (hε : primitiveRootNumber f Δ = (-1 : ℂ) ^ j) :
    polynomialDerivative f ρ D j Δ = 0 := by
  unfold polynomialDerivative
  have hexp : ∀ w : ℝ, detectorPolynomial ρ D j (nativeTwistLog f Δ : ℂ)
        ((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) * heatSum f Δ w / (w : ℂ) =
      ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a (((modelShift D j : ℝ) : ℂ) * (nativeTwistLog f Δ : ℂ) -
            (j : ℂ)) *
          ((((Real.log w / nativeTwistLog f Δ : ℝ) : ℂ) ^ (j + 2 * a) * heatSum f Δ w) /
            (w : ℂ)) := by
    intro w
    rw [detectorPolynomial_eq_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hexp]
  have hpar : ∀ a : ℕ, primitiveRootNumber f Δ = (-1 : ℂ) ^ (j + 2 * a) := by
    intro a
    rw [hε, pow_add, pow_mul]
    norm_num
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [integral_const_mul]
    have hra : j + 2 * b < analyticRank f Δ := by
      have := Finset.mem_range.mp hb
      omega
    have h0 := positiveDerivativeIntegral_eq_zero hRP f hs.symm ha hsa hΔ (j + 2 * b)
      (hpar b) hra
    unfold positiveDerivativeIntegral at h0
    rw [h0, mul_zero]
  · intro b _
    have hm : primitiveRootNumber f Δ = 1 ∨ (primitiveRootNumber f Δ = -1 ∧ 1 ≤ j + 2 * b) := by
      rcases Nat.even_or_odd j with he | ho
      · left
        rw [hε, he.neg_one_pow]
      · right
        refine ⟨by rw [hε, ho.neg_one_pow], ?_⟩
        obtain ⟨k, hk⟩ := ho
        omega
    exact (monomial_heat_integrableOn hRP f hs ha hsa hΔ (j + 2 * b) hm).const_mul _

/-- Compact band support: for `c₋ > 0` and `0 < u/2 ≤ w < u ≤ b`, the support of the band kernel
`k_c` is contained in `[w c₋ / 2, u c₋]`. -/
theorem support_bandKernel_subset (ρ D c cmin u w : ℝ) (j : ℕ) (hcmin : 0 < cmin)
    (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u) :
    Function.support (bandKernel ρ D c cmin u w j) ⊆ Icc (w * cmin / 2) (u * cmin) := by
  intro x hx
  have hneq : bandKernel ρ D c cmin u w j x ≠ 0 := hx
  have hu0 : 0 < u := (div_pos_iff_of_pos_right two_pos).mp hu
  constructor
  · by_contra hge
    have hxlt : x < w * cmin / 2 := lt_of_not_ge hge
    have hx0 : 0 ≤ x := by
      by_contra hneg
      exact hneq (by simp [bandKernel, hneg])
    have hsu : shortCutoff (x / (u * cmin)) = 1 := by
      unfold shortCutoff
      have hcut : detectorCutoff (2 * |x / (u * cmin)| - 1) = 0 := detectorCutoff_eq_zero (by
        have hden : 0 < u * cmin := mul_pos hu0 hcmin
        have hnn : 0 ≤ x / (u * cmin) := div_nonneg hx0 hden.le
        rw [abs_of_nonneg hnn]
        have hle1 : x ≤ u * cmin / 2 := by
          nlinarith [mul_lt_mul_of_pos_right hwu hcmin, hxlt]
        have hle2 : x / (u * cmin) ≤ 1 / 2 := by
          rw [div_le_iff₀ hden]
          nlinarith [hle1]
        linarith)
      rw [hcut]
      norm_num
    have hsw : shortCutoff (x / (w * cmin)) = 1 := by
      unfold shortCutoff
      have hcut : detectorCutoff (2 * |x / (w * cmin)| - 1) = 0 := detectorCutoff_eq_zero (by
        have hw0 : 0 < w := by linarith [huw, hu]
        have hden : 0 < w * cmin := mul_pos hw0 hcmin
        have hnn : 0 ≤ x / (w * cmin) := div_nonneg hx0 hden.le
        rw [abs_of_nonneg hnn]
        have hle : x / (w * cmin) ≤ 1 / 2 := by
          rw [div_le_iff₀ hden]
          nlinarith [hxlt]
        linarith)
      rw [hcut]
      norm_num
    exact hneq (by
      unfold bandKernel
      simp [hx0, hsu, hsw])
  · by_contra hle
    have hxg : u * cmin < x := lt_of_not_ge hle
    have hx0 : 0 ≤ x := le_of_lt (lt_of_lt_of_le (mul_pos hu0 hcmin) (le_of_lt hxg))
    have hsu : shortCutoff (x / (u * cmin)) = 0 := by
      unfold shortCutoff
      have hcut : detectorCutoff (2 * |x / (u * cmin)| - 1) = 1 := detectorCutoff_eq_one (by
        have hden : 0 < u * cmin := mul_pos hu0 hcmin
        have hnn : 0 ≤ x / (u * cmin) := div_nonneg hx0 hden.le
        rw [abs_of_nonneg hnn]
        have hle1 : 1 ≤ x / (u * cmin) := by
          rw [le_div_iff₀ hden]
          simpa using le_of_lt hxg
        linarith)
      rw [hcut]
      norm_num
    have hsw : shortCutoff (x / (w * cmin)) = 0 := by
      unfold shortCutoff
      have hcut : detectorCutoff (2 * |x / (w * cmin)| - 1) = 1 := detectorCutoff_eq_one (by
        have hw0 : 0 < w := by linarith [huw, hu]
        have hden : 0 < w * cmin := mul_pos hw0 hcmin
        have hnn : 0 ≤ x / (w * cmin) := div_nonneg hx0 hden.le
        rw [abs_of_nonneg hnn]
        have hxw : w * cmin ≤ x := le_of_lt (lt_trans (mul_lt_mul_of_pos_right hwu hcmin) hxg)
        have hle1 : 1 ≤ x / (w * cmin) := by
          rw [le_div_iff₀ hden]
          simpa using hxw
        linarith)
      rw [hcut]
      norm_num
    exact hneq (by
      unfold bandKernel
      simp [hx0, hsu, hsw])

/-- Model convergence at a positive shift: for every fixed `x > 0`, every fixed finite
mollifier `k` and every fixed prime set `S` with states `η`, the finite coefficient sums
`K(ξ) ∑_{n ≤ N} λ_f(n) ξ(n) n^{-(1/2 + x + i t)}` are Cauchy in the integer-model `L²` norm
(`ν_p = 1/p`), uniformly in `t ∈ ℝ`. -/
theorem modelNorm_coefficientSum_sub_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (η : ℕ → ℂ) (hη : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ))
    (k : ℕ →₀ ℂ) (x : ℝ) (hx : 0 < x) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N N' : ℕ, N₀ ≤ N → N₀ ≤ N' → ∀ t : ℝ,
      modelNorm (fun p : ℕ => 1 / (p : ℝ)) S η
        (fun p hp _ => ⟨by positivity,
          (div_le_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt.le)⟩)
        hη 2
        (fun ξ =>
          finitePolynomialEval k (multiplicativeState ξ) *
            (∑ n ∈ Finset.Icc 1 N,
                ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
                  (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
              ∑ n ∈ Finset.Icc 1 N',
                ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
                  (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) ≤ ε := by
  classical
  intro ε hε
  set hnu : ∀ p, Nat.Prime p → p ∉ S → (fun p : ℕ => 1 / (p : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 :=
    (fun p hp _ => ⟨by positivity,
      (div_le_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt.le)⟩) with hnudef
  set σ : ℝ := 1 / 2 + x / 2 with hσdef
  have hσ : 1 / 2 < σ := by rw [hσdef]; linarith
  obtain ⟨Cd, hCd1, hCd⟩ := exists_card_divisors_le_rpow (x / 2) (by linarith)
  set Kk : ℝ := ∑ n ∈ k.support, ‖k n‖ with hKk
  have hKk0 : 0 ≤ Kk := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set ε₀ : ℝ := (ε / (Kk + 1)) ^ 2 with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := pair_tail_small S hσ Cd ε₀ hε₀0
  refine ⟨N₀, fun N N' hN hN' t => ?_⟩
  set s : ℂ := ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
  set b : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) * (n : ℂ) ^ (-s) with hb
  -- coefficient bound
  have hbn : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ Cd * (n : ℝ) ^ (-σ) := by
    intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    simp only [hb]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hnpos]
    have hre : (-s).re = -(1 / 2 + x) := by simp [hs]
    rw [hre]
    have hlam := (abs_normalizedHeckeCoeff_le_divisorFunction hRP f n hnpos).trans
      ((divisorFunction_two_le_card_sq n).trans (hCd n hn))
    calc |normalizedHeckeCoeff f n| * (n : ℝ) ^ (-(1 / 2 + x))
        ≤ (Cd * (n : ℝ) ^ (x / 2)) * (n : ℝ) ^ (-(1 / 2 + x)) :=
          mul_le_mul_of_nonneg_right hlam (by positivity)
      _ = Cd * (n : ℝ) ^ (-σ) := by
          rw [mul_assoc, ← Real.rpow_add hnR, hσdef]
          congr 2
          ring
  -- the difference as a single sum over `I`
  set I : Finset ℕ := Finset.Icc 1 (max N N') \ Finset.Icc 1 (min N N') with hI
  have hIpos : ∀ n ∈ I, N₀ < n := by
    intro n hn
    simp only [hI, Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
    have := hn.2 hn.1.1
    omega
  have hI0 : ∀ n ∈ I, n ≠ 0 := fun n hn => by have := hIpos n hn; omega
  have hdiff : ∀ ξ : ℕ → ℂ,
      ‖(∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))) -
        ∑ n ∈ Finset.Icc 1 N', ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ =
        ‖∑ n ∈ I, b n * multiplicativeState ξ n‖ := by
    intro ξ
    have hterm : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
        multiplicativeState ξ n * (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 M, b n * multiplicativeState ξ n := by
      intro M
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hb, hs]
      ring
    rw [hterm, hterm]
    rcases le_total N' N with hle | hle
    · have hsub : Finset.Icc 1 N' ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hle
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      simp only [hI, max_eq_left hle, min_eq_right hle]
    · have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 N' := Finset.Icc_subset_Icc le_rfl hle
      rw [← Finset.sum_sdiff hsub, sub_add_cancel_right, norm_neg]
      simp only [hI, max_eq_right hle, min_eq_left hle]
  -- the `L²` bound
  set μ := primeModelMeasure (fun p : ℕ => 1 / (p : ℝ)) S η hnu hη with hμ
  have hL2 := integral_norm_sum_multiplicativeState_sq S η hnu hη I hI0 b
  have hpair := hN₀ I hIpos
  have hpair' : ∑ n ∈ I, ∑ n' ∈ I, ‖b n‖ * ‖b n'‖ * (if IsSquareOffSet S (n * n') then 1 else 0) ≤
      ε₀ := by
    refine le_trans (Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun n' hn' => ?_) hpair
    apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> norm_num)
    exact mul_le_mul (hbn n (hI0 n hn)) (hbn n' (hI0 n' hn')) (norm_nonneg _)
      (by have := hCd1; positivity)
  have hmeasB : Measurable (fun ω : ℕ → Fin 3 =>
      ∑ n ∈ I, b n * multiplicativeState (decodePrimeState ω) n) :=
    Finset.measurable_sum _ fun n _ => (measurable_multiplicativeState_decodePrimeState
        n).const_mul _
  have hgint : Integrable (fun ω => Kk ^ 2 *
      ‖∑ n ∈ I, b n * multiplicativeState (decodePrimeState ω) n‖ ^ 2) μ := by
    refine Integrable.of_bound ((hmeasB.norm.pow_const 2).const_mul _).aestronglyMeasurable
      (Kk ^ 2 * (∑ n ∈ I, ‖b n‖) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_multiplicativeState_decodePrimeState_le _ n)
  unfold modelNorm
  have hint_le : ∫ ω, ‖finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
        ((∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
            multiplicativeState (decodePrimeState ω) n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))) -
          ∑ n ∈ Finset.Icc 1 N', ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
            multiplicativeState (decodePrimeState ω) n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ^ (2 : ℝ) ∂μ ≤
      Kk ^ 2 * ε₀ := by
    calc _ ≤ ∫ ω, Kk ^ 2 * ‖∑ n ∈ I, b n * multiplicativeState (decodePrimeState ω) n‖ ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
            hgint (Filter.Eventually.of_forall fun ω => ?_)
          simp only
          rw [Real.rpow_two, norm_mul, hdiff, mul_pow]
          gcongr
          exact norm_finitePolynomialEval_decodePrimeState_le k ω
      _ = Kk ^ 2 * ∫ ω, ‖∑ n ∈ I, b n * multiplicativeState (decodePrimeState ω) n‖ ^ 2 ∂μ :=
          integral_const_mul _ _
      _ ≤ Kk ^ 2 * ε₀ := by
          gcongr
          exact hL2.trans hpair'
  have hnn : 0 ≤ ∫ ω, ‖finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
        ((∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
            multiplicativeState (decodePrimeState ω) n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))) -
          ∑ n ∈ Finset.Icc 1 N', ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
            multiplicativeState (decodePrimeState ω) n *
            (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun ω => by positivity
  calc _ ≤ (Kk ^ 2 * ε₀) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow hnn hint_le (by norm_num)
    _ = Kk * (ε / (Kk + 1)) := by
        rw [hε₀, ← mul_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end AnalyticRankExpDecay

end
