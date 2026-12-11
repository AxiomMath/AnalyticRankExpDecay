module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.Bilinear.Identity
import AnalyticRankExpDecay.Mollifier.Expectations
import Mathlib.Tactic.Lemma

/-!
# The homogeneous finite-mollifier transfer

For admissible data `𝖠_{g,C,I}(D, U, N, ε; k, H)` and a smooth weight `Φ` supported in `I`, the
odd-modulus mean square `∑_{r odd} Φ(r/D) |K_r T_r(H)|²` of the mollified numerator is
`(D/2) ∫ Φ(t) 𝔼_int |K(ξ) T(t, ξ; H)|² dt` up to `O(𝓔 𝓜(H)²)`. This is the bilinear identity
`transfer_bilinear` with both factors equal, once the finite prime set of the bilinear identity
(the primes `≤ max(U, 2N)`) is enlarged to the primes `≤ ⌊U⌋ + ⌊2N⌋`, on which the observable does
not depend further (`finitePrimeExpectation_eq_of_subset`).

## Main results

* `transferError_nonneg`: the transfer error `𝓔(D, U, N, ε)` is nonnegative for admissible data.
* `transfer_uncentered`: the homogeneous transfer.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set

/-- The transfer error `𝓔(D, U, N, ε)` is nonnegative under admissibility. -/
theorem transferError_nonneg {g : HolomorphicNewform} {C : ℝ} {I : Set ℝ}
    {D U N eps : ℝ} {k : ℕ →₀ ℂ} {H : ℝ → ℝ → ℂ}
    (hA : TransferAdmissible g C I D U N eps k H) :
    0 ≤ transferError D U N eps := by
  rcases hA with ⟨_, _, _, hD, hU1, hN1, _, _, _, heps, _, _, _, _, _, _, _⟩
  have hlog : 0 ≤ Real.log D := by
    have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
    have hlog16 := Real.log_le_log (Real.exp_pos 16) hD
    have : (16 : ℝ) ≤ Real.log D := by simpa using hlog16
    linarith
  have hU0 : 0 ≤ U := le_trans zero_le_one hU1
  have hN0 : 0 ≤ N := le_trans zero_le_one hN1
  have heps0 : 0 ≤ eps := le_of_lt heps
  have h1 : 0 ≤ eps ^ (-(73 : ℤ)) := by
    rw [zpow_neg]
    positivity
  have h2 : 0 ≤ (Real.log D) ^ 70000 := pow_nonneg hlog 70000
  have h3 : 0 ≤ U ^ 2 := sq_nonneg U
  have h4 : 0 ≤ N := hN0
  have h5 : 0 ≤ (U * N) ^ (2 * eps) :=
    Real.rpow_nonneg (mul_nonneg hU0 hN0) (2 * eps)
  unfold transferError
  positivity

/-- The mollifier depends only on the primes dividing elements of the support of `k`. -/
private lemma finitePolynomialEval_dependsOn {k : ℕ →₀ ℂ} {Q : Finset ℕ}
    (hQ : ∀ u ∈ k.support, u.primeFactors ⊆ Q)
    (ξ ζ : ℕ → ℂ) (hξζ : ∀ p ∈ Q, ξ p = ζ p) :
    finitePolynomialEval k (multiplicativeState ξ) =
      finitePolynomialEval k (multiplicativeState ζ) := by
  unfold finitePolynomialEval
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  unfold multiplicativeState
  apply Finset.prod_congr rfl
  intro p hp
  exact congrArg (fun c : ℂ => c ^ u.factorization p) (hξζ p (hQ u hu hp))

/-- **Homogeneous uncentered transfer.** Let `g` be a newform, `C > 0`, `I ⊂ (0,∞)` compact, and
`Φ` smooth with compact support in `I`. There is a constant `B > 0`, depending only on
`g, C, I, Φ`, such that for all `D, U, N, ε, k, H` satisfying the admissibility conditions
`𝖠_{g,C,I}(D,U,N,ε;k,H)`,
`∑_{r odd} Φ(r/D) |K_r T_r(H)|² = (D/2) ∫ Φ(t) 𝔼_int |K(ξ) T(t,ξ;H)|² dt + O(B · 𝓔 · 𝓜(H)²)`.
The finite expectation `𝔼_int` (no fixed states, `S = ∅`) is taken over the primes
`p ≤ ⌊U⌋ + ⌊2N⌋`, which contain every coordinate on which `K` and `T` depend. -/
theorem transfer_uncentered (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ) (I : Set ℝ)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D U N eps : ℝ) (k : ℕ →₀ ℂ) (H : ℝ → ℝ → ℂ),
      TransferAdmissible g C I D U N eps k H →
        ‖(∑' r : ℤ, if Odd r then
              ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
                ((‖transferMollifier k r * transferNumerator g D N H r‖ ^ 2 : ℝ) : ℂ)
            else 0) -
          ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
            integerPrimeExpectation ∅
              ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
              (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                  modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))‖ ≤
          B * (transferError D U N eps * transferSeminorm H ^ 2) := by
  classical
  obtain ⟨K, hK⟩ := transfer_bilinear hRP g C I Φ hΦ hΦc
  refine ⟨max K 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  · intro D U N eps k H hAdm
    let P : Finset ℕ := (Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime
    let P' : Finset ℕ := (Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime
    have hmax : ⌊max U (2 * N)⌋₊ ≤ ⌊U⌋₊ + ⌊2 * N⌋₊ := by
      rcases le_total (2 * N) U with h | h
      · rw [max_eq_left h]
        exact Nat.le_add_right (⌊U⌋₊) (⌊2 * N⌋₊)
      · rw [max_eq_right h]
        exact Nat.le_add_left (⌊2 * N⌋₊) (⌊U⌋₊)
    have hPsub : P' ⊆ P := by
      dsimp [P, P']
      exact Finset.filter_subset_filter Nat.Prime
        (fun x hx => Finset.mem_range.mpr
            (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hmax)))
    -- coordinates of the bilinear observable lie in P'
    have hdep (t : ℝ) : ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ P', ξ p = ζ p) →
        (fun xi => finitePolynomialEval k (multiplicativeState xi) *
            modelNumerator g N t H xi *
          (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
            modelNumerator g N t H xi)) ξ =
        (fun xi => finitePolynomialEval k (multiplicativeState xi) *
            modelNumerator g N t H xi *
          (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
            modelNumerator g N t H xi)) ζ := by
      intro ξ ζ hξζ
      rcases hAdm with ⟨_, _, _, _, hU1, _, _, _, _, _, _, _, hk, _, _, _, _⟩
      have hU0 : 0 ≤ U := le_trans zero_le_one hU1
      have hmax0 : 0 ≤ max U (2 * N) := le_trans hU0 (le_max_left _ _)
      have hkU (u : ℕ) (hu : u ∈ k.support) : (u : ℝ) ≤ U := (hk u hu).2.1
      have hkpos (u : ℕ) (hu : u ∈ k.support) : 0 < u := (hk u hu).1
      have hNmemb (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊2 * N⌋₊) : (n : ℝ) ≤ 2 * N := by
        exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
          (Nat.floor_le (by positivity : 0 ≤ 2 * N))
      have hmemP' (u : ℕ) (h0 : 0 < u) (hu : (u : ℝ) ≤ U) (p : ℕ)
          (hp : p ∈ u.primeFactors) : p ∈ P' := by
        have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpu : p ≤ u := Nat.le_of_dvd h0 (Nat.mem_primeFactors.mp hp).2.1
        have hpuR : (p : ℝ) ≤ max U (2 * N) := by
          calc
            (p : ℝ) ≤ (u : ℝ) := by exact_mod_cast hpu
            _ ≤ U := hu
            _ ≤ max U (2 * N) := le_max_left _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpP⟩
        exact Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hmax0).mpr hpuR)
      have hmemP'_n (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊2 * N⌋₊) (p : ℕ)
          (hp : p ∈ n.primeFactors) : p ∈ P' := by
        have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpn : p ≤ n := Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.mem_primeFactors.mp hp).2.1
        have hpnR : (p : ℝ) ≤ max U (2 * N) := by
          calc
            (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
            _ ≤ 2 * N := hNmemb n hn
            _ ≤ max U (2 * N) := le_max_right U (2 * N)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpP⟩
        exact Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hmax0).mpr hpnR)
      have hpoly : finitePolynomialEval k (multiplicativeState ξ) =
          finitePolynomialEval k (multiplicativeState ζ) := by
        exact finitePolynomialEval_dependsOn (k := k) (Q := P')
          (by intro u hu p hp; exact hmemP' u (hkpos u hu) (hkU u hu) p hp) ξ ζ hξζ
      have hnum : modelNumerator g N t H ξ = modelNumerator g N t H ζ := by
        unfold modelNumerator
        apply Finset.sum_congr rfl
        intro n hn
        have hm : multiplicativeState ξ n = multiplicativeState ζ n := by
          unfold multiplicativeState
          apply Finset.prod_congr rfl
          intro p hp
          exact congrArg (fun c : ℂ => c ^ n.factorization p) (hξζ p (hmemP'_n n hn p hp))
        by_cases hc : Nat.Coprime n (badProduct g) <;> simp [hc, hm]
      simp [hpoly, hnum]
    -- the two RHS integrands agree pointwise
    have hRHS (t : ℝ) :
        ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅ P' (fun _ => 0)
            (fun xi => finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi *
              (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi)) =
        ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅ P 0
            (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ)) := by
      congr 1
      dsimp [P, P']
      change finitePrimeExpectation (fun p : ℕ => 1 / (p : ℝ)) ∅ (fun _ => 0) P'
          (fun xi => finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi *
            (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi)) =
          finitePrimeExpectation (fun p : ℕ => 1 / (p : ℝ)) ∅ 0 P
          (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))
      have hset : finitePrimeExpectation (fun p : ℕ => 1 / (p : ℝ)) ∅ (fun _ => 0) P
          (fun xi => finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi *
            (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi)) =
          finitePrimeExpectation (fun p : ℕ => 1 / (p : ℝ)) ∅ (fun _ => 0) P'
          (fun xi => finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi *
            (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
              modelNumerator g N t H xi)) := by
        exact finitePrimeExpectation_eq_of_subset _ ∅ P' P _ _
          (fun ξ ζ h => hdep t ξ ζ fun p hp => h p (Finset.mem_union_left _ hp)) hPsub
      rw [← hset]
      congr 1
      funext xi
      simpa [Complex.ofReal_pow] using Complex.mul_conj'
          (finitePolynomialEval k (multiplicativeState xi) *
        modelNumerator g N t H xi)
    -- the two LHS sums agree pointwise
    have hLHS :
        (∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              (transferMollifier k r * transferNumerator g D N H r *
                (starRingEnd ℂ) (transferMollifier k r * transferNumerator g D N H r))
          else 0) =
        (∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier k r * transferNumerator g D N H r‖ ^ 2 : ℝ) : ℂ)
          else 0) := by
      apply tsum_congr
      intro r
      by_cases hodd : Odd r
      · simp only [hodd, ite_true]
        congr 1
        simpa [Complex.ofReal_pow] using Complex.mul_conj' (transferMollifier k r *
          transferNumerator g D N H r)
      · simp only [hodd, ite_false]
    have hRHSint :
        ((D / 2 : ℝ) : ℂ) *
          ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
            integerPrimeExpectation ∅ P' (fun _ => 0)
              (fun xi => finitePolynomialEval k (multiplicativeState xi) *
                  modelNumerator g N t H xi *
                (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
                  modelNumerator g N t H xi)) =
        ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
            integerPrimeExpectation ∅ P 0
              (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                  modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ)) := by
      congr 1
      have hpt : (fun t : ℝ => ((Φ t : ℝ) : ℂ) * integerPrimeExpectation ∅ P' (fun _ => 0)
            (fun xi => finitePolynomialEval k (multiplicativeState xi) * modelNumerator g N t H xi *
              (starRingEnd ℂ) (finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi))) =ᵐ[MeasureTheory.volume]
          (fun t : ℝ => ((Φ t : ℝ) : ℂ) * integerPrimeExpectation ∅ P 0
            (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))) := by
        filter_upwards [] with t
        exact hRHS t
      exact MeasureTheory.integral_congr_ae hpt
    specialize hK D U N eps k k H H hAdm hAdm
    have hmain : ‖(∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier k r * transferNumerator g D N H r‖ ^ 2 : ℝ) : ℂ)
          else 0) -
        ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅ P 0
            (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))‖ ≤
        K * transferError D U N eps * transferSeminorm H * transferSeminorm H := by
      rw [← hLHS, ← hRHSint]
      exact hK
    have hnonneg : 0 ≤ transferError D U N eps * transferSeminorm H ^ 2 := by
      exact mul_nonneg (transferError_nonneg hAdm) (sq_nonneg _)
    calc
      ‖(∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier k r * transferNumerator g D N H r‖ ^ 2 : ℝ) : ℂ)
          else 0) -
        ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅ P 0
            (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))‖ ≤
          (max K 1) * (transferError D U N eps * transferSeminorm H ^ 2) := by
        calc
          ‖(∑' r : ℤ, if Odd r then
              ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
                ((‖transferMollifier k r * transferNumerator g D N H r‖ ^ 2 : ℝ) : ℂ)
            else 0) -
            ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
              integerPrimeExpectation ∅ P 0
                (fun xi => ((‖finitePolynomialEval k (multiplicativeState xi) *
                    modelNumerator g N t H xi‖ ^ 2 : ℝ) : ℂ))‖ ≤
              K * transferError D U N eps * transferSeminorm H * transferSeminorm H := hmain
          _ = K * (transferError D U N eps * transferSeminorm H ^ 2) := by ring
          _ ≤ (max K 1) * (transferError D U N eps * transferSeminorm H ^ 2) := by
            exact mul_le_mul_of_nonneg_right (le_max_left K 1) hnonneg


end AnalyticRankExpDecay

end
