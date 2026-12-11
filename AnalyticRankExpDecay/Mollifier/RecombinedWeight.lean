module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Mollifier.AveragingWeight
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma

/-!
# The transfer seminorm of the recombined weight

For a newform `g`, `N ≥ 1` and states `η_p` on the bad primes `S_g`, the recombined weight
`H^η(t, x) = ∑_b λ_g(b) η(b) b^{-1/2} ρ(x) H(t, b x)` (`recombinedWeight`; the sum over
`b ≤ 2N` composed of primes of `S_g`, `ρ(x) = smoothTransition(2x - 1)`) has transfer seminorm
`𝓜(H^η) ≤ C_g 𝓜(H)` with `C_g` independent of `N`, `H` and `η`
(`transferSeminorm_recombinedWeight_le`). By the Leibniz rule and the scaling
`𝒟_x (H(t, b x)) = (𝒟 H)(t, b x)` of the logarithmic derivative, each dilated term costs `𝓜(H)`
times a jet of `ρ`, and `∑_b |λ_g(b)| b^{-1/2}` over `S_g`-smooth `b` converges by the divisor
bound `|λ_g(b)| ≤ d(b)`.

## Main results

* `transferSeminorm_recombinedWeight_le`: `𝓜(H^η) ≤ C_g 𝓜(H)`, uniformly in `N` and `η`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.4 (restriction to a fixed
  congruence class).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The lower cutoff and the coefficient sum -/

/-- The cutoff `x ↦ smoothTransition(2x - 1)`, as a complex function. -/
private noncomputable def rhoCut (x : ℝ) : ℂ := ((Real.smoothTransition (2 * x - 1) : ℝ) : ℂ)

private lemma rhoCut_contDiff : ContDiff ℝ (⊤ : ℕ∞) rhoCut :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma rhoCut_jet_bounded (k : ℕ) :
    ∃ C > 0, ∀ x, ‖(logarithmicDerivative^[k] rhoCut) x‖ ≤ C :=
  LogJet.logarithmicDerivative_iterate_bounded rhoCut_contDiff (l := 1 / 2) (u := 1)
    (a := 0) (b := 1)
    (fun x hx => by
      simp only [rhoCut]
      rw [Real.smoothTransition.zero_of_nonpos (by have := hx.out; linarith)]
      simp)
    (fun x hx => by
      simp only [rhoCut]
      rw [Real.smoothTransition.one_of_one_le (by have := hx.out; linarith)]
      simp) k

private lemma rhoCut_jets_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ 12, ∀ x, ‖(logarithmicDerivative^[k] rhoCut) x‖ ≤ K := by
  choose Kf hKpos hK using rhoCut_jet_bounded
  refine ⟨∑ k ∈ Finset.range 13, Kf k, Finset.sum_nonneg (fun k _ => (hKpos k).le), ?_⟩
  intro k hk x
  refine (hK k x).trans ?_
  exact Finset.single_le_sum (f := Kf) (fun i _ => (hKpos i).le)
    (Finset.mem_range.mpr (by omega))

/-- `∑_{b ≤ 2N, p ∣ b ⇒ p ∈ S_g} |λ_g(b) η(b) b^{-1/2}| ≤ A_g` uniformly in `N` and `η`. -/
private lemma recombined_coeff_sum_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℝ) (η : ℕ → ℂ), (∀ p ∈ badPrimes g, ‖η p‖ ≤ 1) →
      ∑ b ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g),
        ‖((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
          (b : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ A := by
  classical
  let P : ℕ → Prop := fun b => 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
  let F : ℕ → ℝ := fun b =>
    (divisorFunction 2 b : ℝ) * (1 + Real.log (b : ℝ)) ^ (0 : ℝ) * (b : ℝ) ^ (-(1 / 2 : ℝ))
  let f : {b : ℕ // P b} → ℝ := fun b => F b.1
  have hsum : Summable f := summable_divisorFunction_smooth (badPrimes g) (A := 0) le_rfl
  have hf0 : ∀ b, 0 ≤ f b := fun b => by
    simp only [f, F]; positivity
  refine ⟨∑' b, f b, tsum_nonneg hf0, ?_⟩
  intro N η hη
  set B := (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g)
  have hP : ∀ b ∈ B, P b := by
    intro b hb
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hb
    refine ⟨by omega, fun p hp hpb => hb.2 ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩
  have hterm : ∀ b ∈ B, ‖((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
      (b : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (divisorFunction 2 b : ℝ) * (1 + Real.log (b : ℝ)) ^ (0 : ℝ) *
          (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro b hb
    have hb1 : 1 ≤ b := (hP b hb).1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_zero, mul_one]
    have hl := abs_normalizedHeckeCoeff_le_divisorFunction hRP g b hb1
    have hs : ‖multiplicativeState η b‖ ≤ 1 := by
      unfold multiplicativeState
      rw [Finsupp.prod, norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro p hp
      rw [norm_pow]
      apply pow_le_one₀ (norm_nonneg _)
      apply hη
      simp only [B, Finset.mem_filter] at hb
      exact hb.2 (by simpa [Nat.support_factorization] using hp)
    have hc : ‖(b : ℂ) ^ (-(1 / 2 : ℂ))‖ = (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      simp
    rw [hc]
    have hpos : 0 ≤ (b : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc |normalizedHeckeCoeff g b| * ‖multiplicativeState η b‖ * (b : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (divisorFunction 2 b : ℝ) * 1 * (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ ∑ b ∈ B, (divisorFunction 2 b : ℝ) * (1 + Real.log (b : ℝ)) ^ (0 : ℝ) *
          (b : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hterm
    _ = ∑ b ∈ B.subtype P, f b := by
        rw [show (∑ b ∈ B.subtype P, f b) = ∑ b ∈ B.subtype P, F b.1 from rfl,
          Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hP]
    _ ≤ ∑' b, f b := hsum.sum_le_tsum _ (fun b _ => hf0 b)

/-- The logarithmic jets of the recombined weight, expanded by Leibniz and dilation. -/
private lemma recombinedWeight_jet (g : HolomorphicNewform) (N : ℝ) (η : ℕ → ℂ)
    {H : ℝ → ℝ → ℂ} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (m : ℕ) (s x : ℝ) :
    (logarithmicDerivative^[m] (fun y : ℝ => recombinedWeight g N η H s y)) x =
      ∑ b ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g),
        (((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
          (b : ℂ) ^ (-(1 / 2 : ℂ))) *
        ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * (logarithmicDerivative^[k] rhoCut) x) *
          (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x) := by
  classical
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (fun y => H s y) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hHb (b : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => H s ((b : ℝ) * y)) :=
    hHs.comp (contDiff_const.mul contDiff_id)
  have hfun : (fun y : ℝ => recombinedWeight g N η H s y) = fun y =>
      ∑ b ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g),
        (((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
          (b : ℂ) ^ (-(1 / 2 : ℂ))) * (rhoCut y * H s ((b : ℝ) * y)) := by
    funext y
    unfold recombinedWeight fixedPrimeNumeratorWeight rhoCut
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hfun, LogJet.logarithmicDerivative_iterate_finset_sum _
    (fun b _ => contDiff_const.mul (rhoCut_contDiff.mul (hHb b)))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [LogJet.logarithmicDerivative_iterate_const_mul (rhoCut_contDiff.mul (hHb b)),
    LogJet.logarithmicDerivative_iterate_mul rhoCut_contDiff (hHb b)]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [LogJet.logarithmicDerivative_iterate_scale hHs]

/-- For `N ≥ 1`, a smooth `H : ℝ² → ℂ` with finite `𝓜(H)`, and fixed states `|η_p| ≤ 1` on `S_g`,
the recombined weight `H^η` has finite `𝓜(H^η)` and `𝓜(H^η) ≤ C_g 𝓜(H)`, with `C_g` depending
only on `g` (not on `N`, `H`, `η`). -/
theorem transferSeminorm_recombinedWeight_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (H : ℝ → ℝ → ℂ) (η : ℕ → ℂ),
      1 ≤ N → ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) →
      BddAbove (transferSeminormValues H) → (∀ p ∈ badPrimes g, ‖η p‖ ≤ 1) →
        BddAbove (transferSeminormValues (recombinedWeight g N η H)) ∧
        transferSeminorm (recombinedWeight g N η H) ≤ C * transferSeminorm H := by
  classical
  obtain ⟨A, hA0, hA⟩ := recombined_coeff_sum_le hRP g
  obtain ⟨K, hK0, hK⟩ := rhoCut_jets_uniform
  refine ⟨A * (2 ^ 12 * K), by positivity, ?_⟩
  intro N H η _ hH hbdd hη
  set M := transferSeminorm H with hMdef
  have hctrl : ∀ h ≤ 32, ∀ j ≤ 12, ∀ t y : ℝ,
      ‖iteratedDeriv h (fun s : ℝ => (logarithmicDerivative^[j] (fun y : ℝ => H s y)) y) t‖ ≤ M :=
    fun h hh j hj t y => le_csSup hbdd ⟨h, hh, j, hj, t, y, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hctrl 0 (by omega) 0 (by omega) 0 0)
  have hjet (j : ℕ) (y : ℝ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ => (logarithmicDerivative^[j] (fun y : ℝ => H s y)) y) :=
    Mollifier.contDiff_logPartial_iterate_slice hH j y
  have key : ∀ h ≤ 32, ∀ m ≤ 12, ∀ t x : ℝ,
      ‖iteratedDeriv h (fun s : ℝ =>
        (logarithmicDerivative^[m] (fun y : ℝ => recombinedWeight g N η H s y)) x) t‖ ≤
        A * (2 ^ 12 * K) * M := by
    intro h hh m hm t x
    set B := (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g)
    set c : ℕ → ℂ := fun b => ((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
      (b : ℂ) ^ (-(1 / 2 : ℂ))
    set d : ℕ → ℂ := fun k => (m.choose k : ℂ) * (logarithmicDerivative^[k] rhoCut) x
    have hfun : (fun s : ℝ =>
        (logarithmicDerivative^[m] (fun y : ℝ => recombinedWeight g N η H s y)) x) =
        fun s => ∑ b ∈ B, c b * ∑ k ∈ Finset.range (m + 1), d k *
          (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x) := by
      funext s
      exact recombinedWeight_jet g N η hH m s x
    have hinner (b : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun s => ∑ k ∈ Finset.range (m + 1), d k *
        (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) :=
      ContDiff.sum (fun k _ => contDiff_const.mul (hjet (m - k) _))
    rw [hfun, LogJet.iteratedDeriv_finset_sum_const_mul B c (fun b _ => hinner b) h]
    simp only
    have hinner' (b : ℕ) : iteratedDeriv h (fun s => ∑ k ∈ Finset.range (m + 1), d k *
        (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) t =
        ∑ k ∈ Finset.range (m + 1), d k * iteratedDeriv h (fun s =>
          (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) t := by
      rw [LogJet.iteratedDeriv_finset_sum_const_mul _ d
        (fun k _ => hjet (m - k) ((b : ℝ) * x)) h]
    simp_rw [hinner']
    have hdsum : ∑ k ∈ Finset.range (m + 1), ‖d k‖ ≤ 2 ^ 12 * K := by
      calc ∑ k ∈ Finset.range (m + 1), ‖d k‖
          ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * K := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            simp only [d, norm_mul, Complex.norm_natCast]
            gcongr
            exact hK k (by have := Finset.mem_range.mp hk; omega) x
        _ = 2 ^ m * K := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose m
        _ ≤ 2 ^ 12 * K := by
            gcongr
            · norm_num
    have hb_le : ∀ b ∈ B, ‖c b * ∑ k ∈ Finset.range (m + 1), d k * iteratedDeriv h (fun s =>
          (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) t‖ ≤
          ‖c b‖ * (2 ^ 12 * K * M) := by
      intro b _
      rw [norm_mul]
      gcongr
      calc _ ≤ ∑ k ∈ Finset.range (m + 1), ‖d k * iteratedDeriv h (fun s =>
            (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), ‖d k‖ * M := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            rw [norm_mul]
            gcongr
            exact hctrl h hh (m - k) (by omega) t _
        _ = (∑ k ∈ Finset.range (m + 1), ‖d k‖) * M := by rw [Finset.sum_mul]
        _ ≤ 2 ^ 12 * K * M := by gcongr
    calc _ ≤ ∑ b ∈ B, ‖c b * ∑ k ∈ Finset.range (m + 1), d k * iteratedDeriv h (fun s =>
            (logarithmicDerivative^[m - k] (fun y : ℝ => H s y)) ((b : ℝ) * x)) t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b ∈ B, ‖c b‖ * (2 ^ 12 * K * M) := Finset.sum_le_sum hb_le
      _ = (∑ b ∈ B, ‖c b‖) * (2 ^ 12 * K * M) := by rw [Finset.sum_mul]
      _ ≤ A * (2 ^ 12 * K * M) := by gcongr; exact hA N η hη
      _ = A * (2 ^ 12 * K) * M := by ring
  have hbdd' : BddAbove (transferSeminormValues (recombinedWeight g N η H)) := by
    refine ⟨A * (2 ^ 12 * K) * M, ?_⟩
    rintro r ⟨h, hh, m, hm, t, x, rfl⟩
    exact key h hh m hm t x
  refine ⟨hbdd', ?_⟩
  apply csSup_le
  · exact ⟨_, 0, by omega, 0, by omega, 0, 0, rfl⟩
  rintro r ⟨h, hh, m, hm, t, x, rfl⟩
  exact key h hh m hm t x


end AnalyticRankExpDecay

end
