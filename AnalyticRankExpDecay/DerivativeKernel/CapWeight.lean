module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.DerivativeKernel.CenteredDetector
import AnalyticRankExpDecay.DerivativeKernel.FamilySums
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.Detector.HeatReflection
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.FullSquare.Centering
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.FullSquare.SecondMoment
import AnalyticRankExpDecay.Mollifier.PrimitiveClass
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The centered actual sum, the tiny good sum and the cap weight

The three family estimates of the derivative kernel. The class transfer of `FamilySums` applied to
the integer-model bound of `CenteredDetector` gives the centered detector in the actual family.
On the members with small mollifier and the right root number, Cauchy–Schwarz with the shortest
polynomial interval norm bounds the tiny good sum; the full-square cap bound of the mollifier
bounds the weight of the cap event `M_full(χ_Δ) > L³ e^{j/100}`.

## Main results

* `centeredDetector_actual_le`:
  `∑_Δ Φ(|Δ|/D) |(M_full(χ_Δ)/G_f(D,j)) S^{P,fin}_{b,j}(Δ) - 1|² ≤ C D e^{-ϱ j}`.
* `sum_norm_polynomialShort_outside_cap_le`: the shortest interval outside the cap.
* `sum_weight_cap_le`: the weight of the single cap event.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.1 (the centered derivative
  estimate) and §12.3 (the shortest interval and the single cap event).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-- `∑_{u ∈ supp M_full} |M_full(u)| ≤ C D³`: the absolute coefficient mass of the full
mollifier square is polynomial in `D`. -/
private lemma fullSquare_coefficient_mass_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 1 < D → ∀ j : ℕ, 1 / 2 ≤ modelSigma D j → modelSigma D j ≤ 1 →
      ∑ n ∈ (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j).support,
        ‖fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j n‖ ≤ C * D ^ 3 := by
  obtain ⟨C₀, hFSb⟩ := exists_norm_fullSquare_le hRP f (badPrimes f) (fixedClassState f s₀ r₀)
    (fun _ => f.prime_of_mem_badPrimes)
  refine ⟨max C₀ 0, le_max_right _ _, fun D hD j hσ1 hσ2 => ?_⟩
  set FS := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hFS
  have hD0 : 0 < D := by linarith
  have hsupp : ∀ n ∈ FS.support, 1 ≤ n ∧ (n : ℝ) ≤ D := by
    intro n hn
    obtain ⟨h1, h2⟩ := fullSquare_support_subset f _ _ D j hD n hn
    refine ⟨h1, h2.trans ?_⟩
    calc D ^ (1 / 128 : ℝ) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num)
      _ = D := Real.rpow_one D
  have hterm : ∀ n ∈ FS.support, ‖FS n‖ ≤ max C₀ 0 * D ^ 2 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hsupp n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have hd : (divisorFunction 2 n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : divisorFunction 2 n ≤ n ^ 2 := by
        unfold divisorFunction
        rw [ite_eq_right (by omega)]
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Fintype.card_piFinset]
        simp
      exact_mod_cast this
    have hp : (n : ℝ) ^ (-(modelSigma D j)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    calc ‖FS n‖ ≤ C₀ * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-(modelSigma D j)) :=
          hFSb D j hσ1 hσ2 n
      _ ≤ max C₀ 0 * (n : ℝ) ^ 2 * 1 := by
          gcongr
          · exact le_max_left _ _
      _ ≤ max C₀ 0 * D ^ 2 := by
          rw [mul_one]; gcongr
  have hcard : (FS.support.card : ℝ) ≤ D := by
    have hsub : FS.support ⊆ Finset.Icc 1 ⌊D⌋₊ := by
      intro n hn
      obtain ⟨h1, h2⟩ := hsupp n hn
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
    calc (FS.support.card : ℝ) ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊D⌋₊ : ℝ) := by simp
      _ ≤ D := Nat.floor_le hD0.le
  calc ∑ n ∈ FS.support, ‖FS n‖ ≤ ∑ n ∈ FS.support, max C₀ 0 * D ^ 2 := Finset.sum_le_sum hterm
    _ = (FS.support.card : ℝ) * (max C₀ 0 * D ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (max C₀ 0 * D ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = max C₀ 0 * D ^ 3 := by ring

open scoped Classical in
private theorem centered_actual_main (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) (J : ℕ) (hJ : initialDerivativeOrder f ≤ J) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ - 1‖ ^ 2 ≤
        C * D * Real.exp (-(orderFraction * j)) := by
  have haf : ae ≤ af := by linarith
  have hϱ : 0 < orderFraction := by unfold orderFraction; positivity
  have hΦc : HasCompactSupport Φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport Φ) hΦI
  have hΦI' : tsupport Φ ⊆ Set.Icc ae af := hΦI.trans (Set.Icc_subset_Icc hea₀.le ha₁f.le)
  obtain ⟨Cad, Dad, hCad, hadm⟩ := transferAdmissible_family hRP f s₀ r₀ ae a₀ a₁ af hae hea₀
      ha₀₁ ha₁f
  obtain ⟨C', hRP', hclass⟩ :=
    primitiveClass_centered_le hRP f Cad (Set.Icc ae af) (fun _ => 1) Φ hΦ hΦc hΦI' hΦ0
  obtain ⟨Dm, Cmod, Cm', Am, hCmod, hCm', hmodel⟩ :=
    exists_modelNorm_centeredDetector_le hRP f s₀ r₀ ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f
  obtain ⟨Ds, Cs, hCs, hsemi⟩ :=
    transferSeminorm_polynomialTransferProfile_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f orderFraction hϱ
        le_rfl
  obtain ⟨Dn, Cn, hCn, hnum⟩ := two_mul_numeratorLength_le f hae hea₀ (lt_trans ha₀₁ ha₁f)
  obtain ⟨Dt, htn⟩ := transferError_mul_sq_le Cn Cs hCn hCs
  obtain ⟨C₃, hC₃, hG⟩ := gammaNormalizer_bounds f
  obtain ⟨Cmass, hCmass0, hmass⟩ := fullSquare_coefficient_mass_le hRP f s₀ r₀
  obtain ⟨Dg, hDg1, hgauss⟩ := exists_mul_rpow_exp_neg_log_sq_le_inv (C₃ * Cmass * Cm') (Am + 4)
  set IΦ := ∫ t, Φ t with hIΦ
  have hIΦ0 : 0 ≤ IΦ := integral_nonneg hΦ0
  refine ⟨max (max (max Dad Dm) (max Ds Dn)) (max (max Dt Dg) (Real.exp 16)),
    (Cmod + 1) ^ 2 * IΦ / 2 + C' + 1, by positivity, ?_⟩
  intro D hD j hJj hjL
  have hDad : Dad ≤ D := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hD
  have hDm : Dm ≤ D := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hD
  have hDs : Ds ≤ D := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hD
  have hDn : Dn ≤ D := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) hD
  have hDt : Dt ≤ D := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hD
  have hDg : Dg ≤ D := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hD
  have hD16 : Real.exp 16 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
  have hD1 : 1 < D := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (16 : ℝ)]) hD16
  have hD0 : 0 < D := by linarith
  have hL16 : 16 ≤ logScale D := by
    unfold logScale; exact (Real.le_log_iff_exp_le hD0).mpr hD16
  have hL : 0 < logScale D := by linarith
  have hj : initialDerivativeOrder f ≤ j := le_trans hJ hJj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjL32 : (j : ℝ) ≤ logScale D / 32 := by linarith
  have hGb := hG D j (by unfold modelShift; positivity)
    (by unfold modelShift; rw [div_le_iff₀ hL]; linarith)
  have hGpos : 0 < gammaNormalizer f D j := lt_of_lt_of_le (inv_pos.mpr hC₃) hGb.1
  have hGinv : (gammaNormalizer f D j)⁻¹ ≤ C₃ := inv_le_of_inv_le₀ hC₃ hGb.1
  have hσ1 : 1 / 2 ≤ modelSigma D j := by
    unfold modelSigma modelShift; have : 0 ≤ (j : ℝ) / logScale D := by positivity
    linarith
  have hσ2 : modelSigma D j ≤ 1 := by
    unfold modelSigma modelShift
    have : (j : ℝ) / logScale D ≤ 1 / 64 := by rw [div_le_iff₀ hL]; linarith
    linarith
  set G := gammaNormalizer f D j with hGdef
  set FS := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hFS
  set Y := numeratorLength f D a₀ ae af bandTop with hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := numeratorLength_one_le f hD1 hae haf
  have hY0 : 0 < Y := by exact_mod_cast (lt_of_lt_of_le one_pos hY1)
  set k : ℕ →₀ ℂ := ((G : ℝ) : ℂ)⁻¹ • FS with hk
  set H := polynomialTransferProfile f orderFraction D ae a₀ a₁ af bandTop j with hH
  set U : ℝ := D ^ (1 / 128 : ℝ) with hU
  have hA := hadm D hDad j hj hjL
  have hA' := hA
  unfold TransferAdmissible at hA'
  obtain ⟨-, -, -, -, -, -, -, -, hUY, -⟩ := hA'
  have hcl := hclass s₀ r₀ D U (Y : ℝ) (1 / 2048) k H hs hr hsr hA
  -- the actual side is the class-transfer left side
  have hLHS : (∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((G : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ - 1‖ ^ 2) =
      ∑' r : ℕ, if s₀ * (r : ℤ) ∈ localClass f s₀ r₀ then
          Φ ((r : ℝ) / D) *
            ‖fixedLocalMollifier (badPrimes f) (fun _ => 1) k
                  (fun p : ℕ => quadraticCharacter (s₀ * (r : ℤ)) (p : ℤ)) *
                fullClassNumerator f D (Y : ℝ) H s₀ (r : ℤ) - 1‖ ^ 2
        else 0 := by
    rw [tsum_localClass_eq_sum_family f s₀ r₀ hs hD0 Φ hΦI
        (fun r => ‖fixedLocalMollifier (badPrimes f)
      (fun _ => 1) k (fun p : ℕ => quadraticCharacter (s₀ * (r : ℤ)) (p : ℤ)) *
        fullClassNumerator f D (Y : ℝ) H s₀ (r : ℤ) - 1‖ ^ 2)]
    refine Finset.sum_congr rfl fun Δ hΔ => ?_
    rw [fixedLocalMollifier_mul_fullClassNumerator_eq f s₀ r₀ hs hea₀ ha₁f hD1 j hGpos hΔ]
  rw [hLHS]
  refine hcl.trans ?_
  -- the model side
  set ε := Real.exp (-(orderFraction * j / 2)) with hε
  set B := (Cmod + 1) ^ 2 * Real.exp (-(orderFraction * j)) with hB
  set M := max ⌊2 * (Y : ℝ)⌋₊ ⌊U⌋₊ with hM
  set F : ℝ → (ℕ → ℂ) → ℂ := fun t xi => fixedLocalMollifier (badPrimes f) (fun _ => 1) k xi *
    fullModelNumerator f (Y : ℝ) t H xi - 1 with hF
  have hdep : ∀ t, ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ξ p = ξ' p) →
      F t ξ = F t ξ' := by
    intro t ξ ξ' h
    simp only [hF]
    unfold fixedLocalMollifier finitePolynomialEval fullModelNumerator
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ∈ FS.support := by
        rw [hk, Finsupp.support_smul_eq (inv_ne_zero (by exact_mod_cast hGpos.ne'))] at hn
        exact hn
      have hnU := (fullSquare_support_subset f _ _ D j hD1 n hn').2
      rw [multiplicativeState_congr_of_le M h (le_trans (Nat.le_floor hnU) (le_max_right _ _))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [multiplicativeState_congr_of_le M h (le_trans (Finset.mem_Icc.mp hn).2 (le_max_left _ _))]
  have hE : ∀ t, integerPrimeExpectation (badPrimes f) ((Finset.range (M + 1)).filter Nat.Prime)
      (progressionState (classModulus f) s₀ r₀) (fun xi => ((‖F t xi‖ ^ 2 : ℝ) : ℂ)) =
      ((modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
        (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) 2 (F t) ^ 2 : ℝ) : ℂ) :=
    fun t => expectation_eq_modelNorm_sq f s₀ r₀ M (F t) (hdep t)
  set mN : ℝ → ℝ := fun t => modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
    (integerZeroMass_mem_Icc f) (fixedClassState_mem f s₀ r₀) 2 (F t) with hmN
  have hint : (∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
        integerPrimeExpectation (badPrimes f) ((Finset.range (M + 1)).filter Nat.Prime)
          (progressionState (classModulus f) s₀ r₀) (fun xi => ((‖F t xi‖ ^ 2 : ℝ) : ℂ))) =
      ((∫ t : ℝ, Φ t * mN t ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hE, hmN]
    push_cast
    ring
  -- pointwise model bound
  have hptw : ∀ t ∈ Set.Icc a₀ a₁, mN t ≤ (Cmod + 1) * ε := by
    intro t ht
    have h := hmodel D hDm j hj hjL t ht
    have htail : G⁻¹ * (∑ n ∈ FS.support, ‖FS n‖) *
        (Cm' * Real.exp (coefficientCost orderFraction * j) * D ^ Am *
          Real.exp (-(logScale D ^ 2 / 4))) ≤ ε := by
      have hcost : Real.exp (coefficientCost orderFraction * j) ≤ D := by
        rw [← Real.exp_log hD0]
        apply Real.exp_le_exp.mpr
        have := coefficientCost_le
        have h1 : coefficientCost orderFraction * j ≤ 1 / 320 * (logScale D / 64) := by
          have ha0 : 0 ≤ coefficientCost orderFraction := by
            unfold coefficientCost
            have : 0 ≤ Real.log (2 / Real.sqrt orderFraction) := by
              apply Real.log_nonneg
              rw [le_div_iff₀ (Real.sqrt_pos.mpr hϱ)]
              have : Real.sqrt orderFraction ≤ 1 :=
                Real.sqrt_le_one.mpr (by unfold orderFraction; norm_num)
              linarith
            positivity
          gcongr
        unfold logScale at h1 hL16; linarith
      have hmassD := hmass D hD1 j hσ1 hσ2
      have hDpow : D ^ 3 * D * D ^ Am = D ^ (Am + 4) := by
        rw [Real.rpow_add hD0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hg := hgauss D hDg
      have hDinv : D⁻¹ ≤ ε := by
        rw [hε, ← Real.exp_log hD0, ← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        unfold logScale at hjL
        have : orderFraction * j / 2 ≤ Real.log D := by
          have : orderFraction ≤ 1 := by unfold orderFraction; norm_num
          nlinarith
        linarith
      calc G⁻¹ * (∑ n ∈ FS.support, ‖FS n‖) *
            (Cm' * Real.exp (coefficientCost orderFraction * j) * D ^ Am *
              Real.exp (-(logScale D ^ 2 / 4)))
          ≤ C₃ * (Cmass * D ^ 3) * (Cm' * D * D ^ Am * Real.exp (-(logScale D ^ 2 / 4))) := by
            gcongr
        _ = C₃ * Cmass * Cm' * (D ^ 3 * D * D ^ Am) * Real.exp (-(Real.log D ^ 2 / 4)) := by
            unfold logScale; ring
        _ = C₃ * Cmass * Cm' * D ^ (Am + 4) * Real.exp (-(Real.log D ^ 2 / 4)) := by rw [hDpow]
        _ ≤ D⁻¹ := hg
        _ ≤ ε := hDinv
    calc mN t ≤ Cmod * ε + G⁻¹ * (∑ n ∈ FS.support, ‖FS n‖) *
          (Cm' * Real.exp (coefficientCost orderFraction * j) * D ^ Am *
            Real.exp (-(logScale D ^ 2 / 4))) := h
      _ ≤ Cmod * ε + ε := by linarith
      _ = (Cmod + 1) * ε := by ring
  have hε2 : ε ^ 2 = Real.exp (-(orderFraction * j)) := by
    rw [hε, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hintle : (∫ t : ℝ, Φ t * mN t ^ 2) ≤ ∫ t : ℝ, Φ t * B := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => ?_)
      ((hΦ.continuous.integrable_of_hasCompactSupport hΦc).mul_const B)
      (Filter.Eventually.of_forall fun t => ?_)
    · exact mul_nonneg (hΦ0 t) (sq_nonneg _)
    · by_cases hΦt : Φ t = 0
      · simp [hΦt]
      · have ht : t ∈ Set.Icc a₀ a₁ := hΦI (subset_tsupport _ hΦt)
        have h1 := hptw t ht
        have h0 : 0 ≤ mN t := modelNorm_nonneg _ _
        have h2 : mN t ^ 2 ≤ B := by
          calc mN t ^ 2 ≤ ((Cmod + 1) * ε) ^ 2 := pow_le_pow_left₀ h0 h1 2
            _ = B := by rw [hB, mul_pow, hε2]
        exact mul_le_mul_of_nonneg_left h2 (hΦ0 t)
  have hintB : (∫ t : ℝ, Φ t * B) = IΦ * B := by rw [integral_mul_const]
  have hmain : ((((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation (badPrimes f) ((Finset.range (M + 1)).filter Nat.Prime)
            (progressionState (classModulus f) s₀ r₀)
            (fun xi => ((‖F t xi‖ ^ 2 : ℝ) : ℂ))).re) ≤ D / 2 * (IΦ * B) := by
    rw [hint, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (hintle.trans hintB.le) (by positivity)
  -- the transfer error
  have h2Y := hnum D hDn bandTop (by unfold bandTop; norm_num) (by unfold bandTop; norm_num)
  have hband : 1 - bandTop / 2 = 31 / 32 := by unfold bandTop; norm_num
  rw [hband] at h2Y
  have hTE := htn D hDt j hjL (Y : ℝ) (transferSeminorm H) hY1 hUY h2Y
    (hsemi D hDs j hj hjL32).2
  have hsecond : C' * transferError D U (Y : ℝ) (1 / 2048) * (max 1 (transferSeminorm H)) ^ 2 ≤
      C' * (D * Real.exp (-(orderFraction * j))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTE hRP'.le
  have hmain' := hmain
  simp only [hF] at hmain'
  calc _ ≤ D / 2 * (IΦ * B) + C' * (D * Real.exp (-(orderFraction * j))) :=
        add_le_add hmain' hsecond
    _ = ((Cmod + 1) ^ 2 * IΦ / 2 + C') * D * Real.exp (-(orderFraction * j)) := by
        rw [hB]; ring
    _ ≤ ((Cmod + 1) ^ 2 * IΦ / 2 + C' + 1) * D * Real.exp (-(orderFraction * j)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hD0.le)
          (Real.exp_pos _).le

/-- Centered detector in the actual family.

Fix `f`, an admissible class `(s₀, r₀)`, `0 < a_e < a₀ < a₁ < a_f`, and a smooth weight `Φ ≥ 0` with
support in `[a₀, a₁]`; take `ρ = ϱ`, `b = 1/16`, `S = S_f`, `η = η_{f,s₀,r₀}`. For every fixed
`J ≥ J₀(f)` there are `D₀` and `C > 0` such that for `D ≥ D₀` and `J ≤ j ≤ L/64`,
`∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D)} Φ(|Δ|/D) |(M_full(χ_Δ)/G_f(D,j)) S^{P,fin}_{b,j}(Δ) - 1|²
  ≤ C D e^{-ϱ j}`. -/
theorem centeredDetector_actual_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) (J : ℕ) (hJ : initialDerivativeOrder f ≤ J) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ - 1‖ ^ 2 ≤
        C * D * Real.exp (-(orderFraction * j)) :=
  centered_actual_main hRP f s₀ r₀ hs hr hsr ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f Φ hΦ hΦ0 hΦI J hJ

/-- The rate comparison behind `sum_norm_polynomialShort_outside_cap_le`: for `ℓ = log L` large
compared with `J`,
`L⁴ (1+j)³ e^{a j} (L^{-8/J})^j ≤ e^{-ϱ j}` for all `j ≥ J`. -/
private lemma tiny_rate_aux (a ϱ : ℝ) (hϱ : 0 ≤ ϱ) (J j : ℕ) (hJ : 1 ≤ J) (hjJ : J ≤ j)
    (L : ℝ) (hL : 0 < L) (hℓ : (J : ℝ) * (|a| + ϱ + 3) ≤ Real.log L) :
    L ^ 4 * (1 + (j : ℝ)) ^ 3 * Real.exp (a * j) *
        Real.exp (Real.log L * (-8 / (J : ℝ))) ^ j ≤ Real.exp (-(ϱ * j)) := by
  set ℓ := Real.log L with hℓdef
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hjJr : (J : ℝ) ≤ j := by exact_mod_cast hjJ
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hL4 : L ^ 4 = Real.exp (4 * ℓ) := by
    rw [show 4 * ℓ = (4 : ℕ) * ℓ by norm_num, Real.exp_nat_mul, hℓdef, Real.exp_log hL]
  have hj3 : (1 + (j : ℝ)) ^ 3 ≤ Real.exp (3 * j) := by
    rw [show (3 : ℝ) * j = (3 : ℕ) * (j : ℝ) by norm_num, Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp (j : ℝ)]
  have hv : Real.exp (ℓ * (-8 / (J : ℝ))) ^ j = Real.exp (j * (ℓ * (-8 / (J : ℝ)))) := by
    rw [Real.exp_nat_mul]
  rw [hL4, hv]
  calc Real.exp (4 * ℓ) * (1 + (j : ℝ)) ^ 3 * Real.exp (a * j) *
        Real.exp (j * (ℓ * (-8 / (J : ℝ))))
      ≤ Real.exp (4 * ℓ) * Real.exp (3 * j) * Real.exp (a * j) *
        Real.exp (j * (ℓ * (-8 / (J : ℝ)))) := by gcongr
    _ = Real.exp (4 * ℓ + 3 * j + a * j + j * (ℓ * (-8 / (J : ℝ)))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(ϱ * j)) := by
        apply Real.exp_le_exp.mpr
        set q := ℓ / J with hq
        have hℓq : ℓ = q * J := by rw [hq]; field_simp
        have hq0 : |a| + ϱ + 3 ≤ q := by
          rw [hq, le_div_iff₀ hJpos]; linarith
        have h8 : j * (ℓ * (-8 / (J : ℝ))) = -8 * q * j := by
          rw [hℓq]; field_simp
        rw [h8, hℓq]
        have ha : a ≤ |a| := le_abs_self a
        have h1 : q * J ≤ q * j := mul_le_mul_of_nonneg_left hjJr (by linarith [abs_nonneg a])
        have h2 : (3 + a + ϱ) * j ≤ q * j := mul_le_mul_of_nonneg_right (by linarith) hj0
        have h3 : 0 ≤ q * j := mul_nonneg (by linarith [abs_nonneg a]) hj0
        linarith

open scoped Classical in
/-- Shortest interval outside the cap.

Fix `f`, an admissible class `(s₀, r₀)`, `0 < a₀ < a₁`, a smooth weight `Φ ≥ 0` with support in
`[a₀, a₁]`; take `ρ = ϱ`, `S = S_f`, `η = η_{f,s₀,r₀}`. For every fixed `J ≥ J₀(f)` (`J` plays
the role of the fixed sufficiently large `J`) there are `D₀` and `C > 0` such that for `D ≥ D₀` and
`J ≤ j ≤ L/64`, with `v_* = L^{-8/J}` (`bandBottom D J`),
`∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D), M_full(χ_Δ) ≤ L³ e^{j/100}, ε_Δ = (-1)^j}
  Φ(|Δ|/D) |(M_full(χ_Δ)/G_f(D,j)) R^P_{v_*,j}(Δ)| ≤ C D e^{-ϱ j}`. -/
theorem sum_norm_polynomialShort_outside_cap_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    (a₀ a₁ : ℝ) (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) (J : ℕ)
    (hJ : initialDerivativeOrder f ≤ J) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter (fun Δ =>
          fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
              (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j),
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialShort f orderFraction D a₀ (bandBottom D J) j Δ‖ ≤
        C * D * Real.exp (-(orderFraction * j)) := by
  classical
  have hgcd : Int.gcd r₀ (classModulus f : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hr
  have hJ256 : 256 ≤ J := by
    have h0 : 256 ≤ initialDerivativeOrder f := by
      unfold initialDerivativeOrder
      have h1 : 256 ≤ (2 : ℕ) ^ 40 := by norm_num
      omega
    exact le_trans h0 hJ
  have hJr : (256 : ℝ) ≤ J := by exact_mod_cast hJ256
  have hJpos : (0 : ℝ) < J := by linarith
  let c : ℝ := a₁ + 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hΦs : HasCompactSupport Φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport Φ) hΦI
  have hΦpos : tsupport Φ ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le ha₀ (hΦI hx).1
  obtain ⟨D₁, C₁, hC₁, hT⟩ :=
    weightedNorm_polynomialShort_le hRP f s₀ r₀ hs hr hsr a₀ a₁ ha₀ ha₀₁ Φ hΦ hΦ0 hΦI
  obtain ⟨C₂, D₂, hM⟩ :=
    full_actual_second_moment hRP f s₀ r₀ hs hgcd hsr c Φ hΦ0 hΦ hΦs hΦpos
  obtain ⟨C₃, hC₃, hG⟩ := gammaNormalizer_bounds f
  obtain ⟨D₄, C₄, hS⟩ := logConductor_sub_logScale_le f (ae := a₀) (af := a₀) ha₀
  set a := coefficientCost orderFraction with ha
  have hϱ0 : 0 ≤ orderFraction := by unfold orderFraction; positivity
  set ℓ₀ : ℝ := (J : ℝ) * (|a| + orderFraction + 3) + 2 with hℓ₀
  set C₂' := max C₂ 0 with hC₂'
  refine ⟨max (max (max D₁ D₂) (max D₄ 1))
      (max (Real.exp (2 * |C₄| + 2)) (Real.exp (Real.exp ℓ₀))),
    C₃ * Real.sqrt C₂' * C₁ + 1, by positivity, ?_⟩
  intro D hD j hJj hjL
  have hD₁ : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hD)
  have hD₂ : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hD)
  have hD₄ : D₄ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hD)
  have hD1 : 1 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hD)
  have hDC : Real.exp (2 * |C₄| + 2) ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)
  have hDℓ : Real.exp (Real.exp ℓ₀) ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
  have hDpos : 0 < D := by linarith
  set L := logScale D with hLdef
  have hLC : 2 * |C₄| + 2 ≤ L := by
    rw [hLdef, logScale]; exact (Real.le_log_iff_exp_le hDpos).mpr hDC
  have hLexp : Real.exp ℓ₀ ≤ L := by
    rw [hLdef, logScale]; exact (Real.le_log_iff_exp_le hDpos).mpr hDℓ
  have hLpos : 0 < L := by linarith [abs_nonneg C₄]
  have hℓ : ℓ₀ ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr hLexp
  set ℓ := Real.log L with hℓdef
  have hℓJ : (J : ℝ) * (|a| + orderFraction + 3) ≤ ℓ := by linarith
  have hℓJ' : (J : ℝ) ≤ ℓ := by nlinarith [abs_nonneg a]
  have hℓ2 : 2 ≤ ℓ := by nlinarith [abs_nonneg a]
  -- the lower conductor scale
  have hcm : L / 2 ≤ lowerLogScale f D a₀ := by
    have h := hS D hD₄ a₀ ⟨le_rfl, le_rfl⟩
    have h' := (abs_le.mp h).1
    unfold lowerLogScale
    linarith [le_abs_self C₄]
  -- the band bottom
  have hvdef : bandBottom D J = Real.exp (ℓ * (-8 / (J : ℝ))) := by
    unfold bandBottom
    exact Real.rpow_def_of_pos hLpos _
  have hvpos : 0 < bandBottom D J := by rw [hvdef]; positivity
  have hvtop : bandBottom D J ≤ bandTop := by
    rw [hvdef, bandTop]
    have h8 : ℓ * (-8 / (J : ℝ)) ≤ -8 := by
      rw [mul_div_assoc', div_le_iff₀ hJpos]; nlinarith
    have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have he8 : Real.exp (-8) * Real.exp 8 = 1 := by rw [← Real.exp_add]; norm_num
    have he8' : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have : Real.exp (-8) ≤ 1 / 16 := by
      have hp : 0 < Real.exp (-8) := Real.exp_pos _
      nlinarith
    exact le_trans (Real.exp_le_exp.mpr h8) this
  have hvc : 1 ≤ bandBottom D J * lowerLogScale f D a₀ := by
    have hLe : L = Real.exp ℓ := (Real.exp_log hLpos).symm
    have hprod : bandBottom D J * (L / 2) = Real.exp (ℓ * (1 - 8 / (J : ℝ))) / 2 := by
      rw [hvdef, hLe, mul_div_assoc', ← Real.exp_add]; ring_nf
    have hx : 1 ≤ ℓ * (1 - 8 / (J : ℝ)) := by
      have h8J : 8 / (J : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hJpos]; linarith
      nlinarith
    have hex : 2 ≤ Real.exp (ℓ * (1 - 8 / (J : ℝ))) := by
      linarith [Real.add_one_le_exp (ℓ * (1 - 8 / (J : ℝ)))]
    calc (1 : ℝ) ≤ bandBottom D J * (L / 2) := by rw [hprod]; linarith
      _ ≤ bandBottom D J * lowerLogScale f D a₀ := by gcongr
  have hJ₀j : initialDerivativeOrder f ≤ j := hJ.trans hJj
  have hjL32 : (j : ℝ) ≤ L / 32 := by linarith
  have hTb := hT D hD₁ j hJ₀j hjL32 (bandBottom D J) hvpos hvtop hvc
  have hMb := hM D hD₂ j hjL
  have hGb := hG D j (by unfold modelShift; positivity)
    (by unfold modelShift; rw [div_le_iff₀ hLpos]; linarith)
  have hGpos : 0 < gammaNormalizer f D j := lt_of_lt_of_le (inv_pos.mpr hC₃) hGb.1
  have hGinv : (gammaNormalizer f D j)⁻¹ ≤ C₃ := by
    rw [inv_le_comm₀ hGpos hC₃]; exact hGb.1
  -- notation
  set M : ℤ → ℝ := fun Δ =>
    fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ with hMdef
  set R : ℤ → ℂ := fun Δ => polynomialShort f orderFraction D a₀ (bandBottom D J) j Δ with hRdef
  set G := gammaNormalizer f D j with hGdef
  set S' := (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter (fun Δ =>
          M Δ ≤ L ^ 3 * Real.exp ((j : ℝ) / 100) ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j) with hS'
  set S'' := (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
                (fun Δ => primitiveRootNumber f Δ = (-1 : ℂ) ^ j) with hS''
  have hsub'' : S' ⊆ S'' := by
    intro Δ hΔ
    simp only [hS', hS'', Finset.mem_filter] at hΔ ⊢
    exact ⟨hΔ.1, hΔ.2.2⟩
  have hsubW : S' ⊆ fixedWeightedClass f s₀ r₀ D c := by
    intro Δ hΔ
    have hΔnat : Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁ := (Finset.mem_filter.mp hΔ).1
    rw [fixedWeightedClass, Finset.mem_filter]
    simp only [nativeAveragingFamily] at hΔnat
    rcases Finset.mem_filter.mp hΔnat with ⟨_, hΔlocal, _, hΔup⟩
    refine ⟨?_, hΔlocal⟩
    rw [Finset.mem_Icc]
    have hlt : a₁ * D < c * D := mul_lt_mul_of_pos_right (by dsimp [c]; linarith) hDpos
    constructor
    · have hΔLt : -(a₁ * D) ≤ (Δ : ℝ) := (abs_le.mp hΔup).1
      have hm : -Δ ≤ Int.floor (c * D) := by
        rw [Int.le_floor]
        exact_mod_cast (by linarith : -((Δ : ℝ)) ≤ c * D)
      omega
    · exact Int.le_floor.mpr (le_trans (abs_le.mp hΔup).2 (le_of_lt hlt))
  -- termwise rewriting
  have hterm : ∀ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * ‖((M Δ : ℂ) / (G : ℂ)) * R Δ‖ =
      G⁻¹ * ((Real.sqrt (Φ (|(Δ : ℝ)| / D)) * |M Δ|) *
        (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖R Δ‖)) := by
    intro Δ _
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hGpos]
    have hs := Real.mul_self_sqrt (hΦ0 (|(Δ : ℝ)| / D))
    conv_lhs => rw [← hs]
    ring
  have hsum_eq : ∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * ‖((M Δ : ℂ) / (G : ℂ)) * R Δ‖ =
      G⁻¹ * ∑ Δ ∈ S', (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * |M Δ|) *
        (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖R Δ‖) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt S'
    (fun Δ => Real.sqrt (Φ (|(Δ : ℝ)| / D)) * |M Δ|)
    (fun Δ => Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖R Δ‖)
  have hsqM : ∀ Δ : ℤ, (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * |M Δ|) ^ 2 = Φ (|(Δ : ℝ)| / D) *
      M Δ ^ 2 := by
    intro Δ; rw [mul_pow, Real.sq_sqrt (hΦ0 _), sq_abs]
  have hsqR : ∀ Δ : ℤ, (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖R Δ‖) ^ 2 =
      Φ (|(Δ : ℝ)| / D) * ‖R Δ‖ ^ 2 := by
    intro Δ; rw [mul_pow, Real.sq_sqrt (hΦ0 _)]
  simp only [hsqM, hsqR] at hCS
  -- the M factor
  have hMsum : ∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * M Δ ^ 2 ≤ C₂' * D * L ^ 6 := by
    calc ∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * M Δ ^ 2
        ≤ ∑ Δ ∈ fixedWeightedClass f s₀ r₀ D c, Φ (|(Δ : ℝ)| / D) * M Δ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubW
            (fun Δ _ _ => mul_nonneg (hΦ0 _) (sq_nonneg _))
      _ ≤ C₂ * D * L ^ 6 := hMb
      _ ≤ C₂' * D * L ^ 6 := by
          gcongr
          exact le_max_left _ _
  have hMsqrt : Real.sqrt (∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * M Δ ^ 2) ≤
      Real.sqrt C₂' * Real.sqrt D * L ^ 3 := by
    calc Real.sqrt (∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * M Δ ^ 2) ≤ Real.sqrt (C₂' * D * L ^ 6) :=
          Real.sqrt_le_sqrt hMsum
      _ = Real.sqrt C₂' * Real.sqrt D * L ^ 3 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (le_max_right _ _),
            show L ^ 6 = (L ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- the R factor
  have hRsqrt : Real.sqrt (∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * ‖R Δ‖ ^ 2) ≤
      weightedNorm S'' Φ D R := by
    unfold weightedNorm
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub''
      (fun Δ _ _ => mul_nonneg (hΦ0 _) (sq_nonneg _)))
  have hrate := tiny_rate_aux a orderFraction hϱ0 J j (by omega) hJj L hLpos hℓJ
  rw [← hvdef] at hrate
  have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hK0 : 0 ≤ C₃ * Real.sqrt C₂' * C₁ := by positivity
  calc ∑ Δ ∈ S', Φ (|(Δ : ℝ)| / D) * ‖((M Δ : ℂ) / (G : ℂ)) * R Δ‖
      = G⁻¹ * ∑ Δ ∈ S', (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * |M Δ|) *
        (Real.sqrt (Φ (|(Δ : ℝ)| / D)) * ‖R Δ‖) := hsum_eq
    _ ≤ C₃ * ((Real.sqrt C₂' * Real.sqrt D * L ^ 3) *
          (C₁ * Real.sqrt D * L * (1 + (j : ℝ)) ^ 3 * Real.exp (a * j) * bandBottom D J ^ j)) := by
        apply mul_le_mul hGinv _ (by positivity) hC₃.le
        refine le_trans hCS (mul_le_mul hMsqrt (le_trans hRsqrt hTb) (Real.sqrt_nonneg _)
          (by positivity))
    _ = (C₃ * Real.sqrt C₂' * C₁) * D *
          (L ^ 4 * (1 + (j : ℝ)) ^ 3 * Real.exp (a * j) * bandBottom D J ^ j) := by
        rw [show (C₃ * Real.sqrt C₂' * C₁) * D =
          (C₃ * Real.sqrt C₂' * C₁) * (Real.sqrt D * Real.sqrt D) by rw [hsqD]]
        ring
    _ ≤ (C₃ * Real.sqrt C₂' * C₁) * D * Real.exp (-(orderFraction * j)) := by gcongr
    _ ≤ (C₃ * Real.sqrt C₂' * C₁ + 1) * D * Real.exp (-(orderFraction * j)) := by
        gcongr; linarith

open scoped Classical in
/-- Weight of the single cap event.

Fix `f`, an admissible class `(s₀, r₀)`, `0 < a₀ < a₁`, a smooth weight `Φ ≥ 0` with support in
`[a₀, a₁]`; `S = S_f`, `η = η_{f,s₀,r₀}`. For every fixed `J ≥ J₀(f)` there are `D₀` and `C > 0`
such that for `D ≥ D₀` and `J ≤ j ≤ L/64`,
`∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D), M_full(χ_Δ) > L³ e^{j/100}} Φ(|Δ|/D) ≤ C D e^{-ϱ j}`. -/
theorem sum_weight_cap_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    (a₀ a₁ : ℝ) (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) (J : ℕ)
    (hJ : initialDerivativeOrder f ≤ J) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter (fun Δ =>
          (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
            fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ),
          Φ (|(Δ : ℝ)| / D) ≤ C * D * Real.exp (-(orderFraction * j)) := by
  let c : ℝ := a₁ + 1
  have hc : 0 < c := by
    dsimp [c]
    nlinarith
  have hΦI0 : tsupport Φ ⊆ Set.Ioo (0 : ℝ) c := by
    intro x hx
    have hxcc := hΦI hx
    exact ⟨lt_of_lt_of_le ha₀ hxcc.1, lt_of_le_of_lt hxcc.2 (by dsimp [c]; linarith)⟩
  have hΦs : HasCompactSupport Φ := by
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport Φ) hΦI
  have hgcd : Int.gcd r₀ (classModulus f : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hr
  have hJ256 : 256 ≤ J := by
    have h0 : 256 ≤ initialDerivativeOrder f := by
      unfold initialDerivativeOrder
      have h1 : 256 ≤ (2 : ℕ) ^ 40 := by norm_num
      omega
    exact le_trans h0 hJ
  obtain ⟨C, hCpos, D0, hD0⟩ := full_square_cap_le hRP f s₀ r₀ hs hgcd hsr c Φ hΦ hΦ0 hΦs
      hΦI0 J
  refine ⟨max D0 1, C, hCpos, ?_⟩
  intro D hD j hj hjL
  have hD0' : D0 ≤ D := le_of_max_le_left hD
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hDpos : 0 < D := by linarith
  have hsum := hD0 D hD0' j hj hjL
  have hlexp : Real.exp (-(j : ℝ) / 50) ≤ Real.exp (-(orderFraction * (j : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hϱ : orderFraction ≤ 1 / 50 := by unfold orderFraction; norm_num
    have hle50 : orderFraction * (j : ℝ) ≤ (j : ℝ) / 50 := by
      calc
        orderFraction * (j : ℝ) ≤ (1 / 50 : ℝ) * (j : ℝ) :=
          mul_le_mul_of_nonneg_right hϱ (by positivity : 0 ≤ (j : ℝ))
        _ = (j : ℝ) / 50 := by ring
    linarith
  have hsub : (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
        (fun Δ => (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
          fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ) ⊆
      fullCapSet f (badPrimes f) (fixedClassState f s₀ r₀) s₀ r₀ D c j := by
    intro Δ hΔ
    rw [fullCapSet]
    simp only [Finset.mem_filter] at hΔ ⊢
    rcases hΔ with ⟨hΔnat, hΔcap⟩
    constructor
    · rw [fixedWeightedClass]
      simp only [Finset.mem_filter]
      constructor
      · rw [Finset.mem_Icc]
        simp only [nativeAveragingFamily] at hΔnat
        rcases Finset.mem_filter.mp hΔnat with ⟨hΔicc, hΔrest⟩
        rw [Finset.mem_Icc] at hΔicc
        rcases hΔrest with ⟨hΔlocal, hΔlow, hΔup⟩
        constructor
        · have hΔLt : -(a₁ * D) ≤ (Δ : ℝ) := (abs_le.mp hΔup).1
          have hlt : a₁ * D < c * D := mul_lt_mul_of_pos_right (by dsimp [c]; linarith) hDpos
          have hm : -Δ ≤ Int.floor (c * D) := by
            rw [Int.le_floor]
            exact_mod_cast (by linarith : -((Δ : ℝ)) ≤ c * D)
          omega
        · have hlt : a₁ * D < c * D := mul_lt_mul_of_pos_right (by dsimp [c]; linarith) hDpos
          exact Int.le_floor.mpr (by
            exact le_trans (abs_le.mp hΔup).2 (le_of_lt hlt))
      · exact (Finset.mem_filter.mp hΔnat).2.1
    · exact hΔcap
  have hred : (∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
        (fun Δ => (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
          fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ),
        Φ (|(Δ : ℝ)| / D)) ≤
      ∑ Δ ∈ fullCapSet f (badPrimes f) (fixedClassState f s₀ r₀) s₀ r₀ D c j,
        Φ (|(Δ : ℝ)| / D) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro Δ _ _; exact hΦ0 _)
  have htot : C * D * Real.exp (-(j : ℝ) / 50) ≤
      C * D * Real.exp (-(orderFraction * (j : ℝ))) := by
    exact mul_le_mul_of_nonneg_left hlexp (mul_nonneg (le_of_lt hCpos) (by positivity : 0 ≤ D))
  exact hred.trans (hsum.trans htot)

end AnalyticRankExpDecay

end
