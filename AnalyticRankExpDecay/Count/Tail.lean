module

public import AnalyticRankExpDecay.PrimeModel.Defs

import AnalyticRankExpDecay.Count.LogarithmicRange
import AnalyticRankExpDecay.Count.MatchingParityCount
import AnalyticRankExpDecay.Count.Multiplicity.Conductor
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The rank tail at all thresholds

This file assembles the tail bound `F_f(D, R) ≪_f D e^{-c_rank R}`, `c_rank = 2⁻³¹ 3⁻²`, from the
count in the logarithmic range (`exists_rankCountGE_le_of_le_log`) and, beyond it, the pointwise
bound `r_{f,Δ} ≪ log D` (`analyticRank_le_log`); on bounded scales it is trivial. It also proves
the layer-cake formulas that turn tail bounds into bounds for exponential and power moments.

## Main results

* `twistFamily_card_le`: `|𝓕(D)| ≤ 3 D`.
* `analytic_rank_exp_decay_large_scale`, `analytic_rank_exp_decay_bounded_scale`: the tail bound for `D ≥ D₀` and for
  `3 ≤ D < D₀`.
* `exponential_layercake`, `power_layercake`: the moments `∑ e^{c r/2}` and `∑ r^p` as integrals
  against the tail count.
* `gamma_laplace_moment`: `p ∫₀^∞ t^{p-1} e^{-ct} dt = Γ(p + 1) c^{-p}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.4 (the end of the proof of
  Theorem 1.1) and the proof of Corollary 1.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-- For real `R ≤ S`, `F_f(D,S) ≤ F_f(D,R)`. -/
theorem rankCountGE_antitone (f : HolomorphicNewform) (D : ℝ) {R S : ℝ} (hRS : R ≤ S) :
    rankCountGE f D S ≤ rankCountGE f D R := by
  classical
  unfold rankCountGE
  apply Finset.card_le_card
  intro Δ hΔ
  simp only [Finset.mem_filter] at hΔ ⊢
  exact ⟨hΔ.1, le_trans hRS hΔ.2⟩

/-- For every real `R ≥ 0`, `F_f(D,R) = F_f(D,⌈R⌉)`. -/
theorem rankCountGE_eq_ceil (f : HolomorphicNewform) (D R : ℝ) :
    rankCountGE f D R = rankCountGE f D (⌈R⌉ : ℤ) := by
  classical
  unfold rankCountGE
  congr 1
  ext Δ
  simp only [Finset.mem_filter]
  rw [← Int.cast_natCast (analyticRank f Δ), Int.cast_le, Int.ceil_le]

/-- For an integer `J ≥ 0` and `D > 1` with `log D ≥ max {256, 128 (4J+21)}`,
`⌊log D / 128⌋ ≥ max {4J+20, log D / 256}`. -/
theorem max_le_floor_logScale_div (J : ℕ) (D : ℝ)
    (hL : max (256 : ℝ) (128 * (4 * (J : ℝ) + 21)) ≤ logScale D) :
    max (4 * (J : ℝ) + 20) (logScale D / 256) ≤ ((⌊logScale D / 128⌋ : ℤ) : ℝ) := by
  set L : ℝ := logScale D
  have hf : L / 128 < ((⌊L / 128⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (L / 128)
  have h1 : 256 ≤ L := (le_max_left _ _).trans hL
  have h2 : 128 * (4 * (J : ℝ) + 21) ≤ L := (le_max_right _ _).trans hL
  apply max_le
  · linarith
  · linarith

/-- For `a ≤ b + 1`, the finite interval `[⌈a⌉, ⌊b⌋]` of integers contains at most
`b - a + 1` elements. -/
lemma card_integer_interval_le (a b : ℝ) (hab : a ≤ b + 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  by_cases h : (⌈a⌉ : ℤ) ≤ ⌊b⌋ + 1
  · have hc := Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ h
    have hcr : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) =
        (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by exact_mod_cast hc
    rw [hcr]
    linarith [Int.floor_le b, Int.le_ceil a]
  · have he : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith

/-- For `D ≥ 3`, `|𝓕(D)| ≤ 3D`. -/
theorem twistFamily_card_le {D : ℝ} (hD : 3 ≤ D) :
    ((twistFamily D).card : ℝ) ≤ 3 * D := by
  classical
  have hpos : ((Finset.Icc ⌈D⌉ ⌊2 * D⌋).card : ℝ) ≤ 2 * D - D + 1 :=
    card_integer_interval_le D (2 * D) (by linarith)
  have hneg : ((Finset.Icc ⌈-2 * D⌉ ⌊-D⌋).card : ℝ) ≤ -D - (-2 * D) + 1 :=
    card_integer_interval_le (-2 * D) (-D) (by linarith)
  have hsub : twistFamily D ⊆ (Finset.Icc ⌈D⌉ ⌊2 * D⌋) ∪ (Finset.Icc ⌈-2 * D⌉ ⌊-D⌋) := by
    intro Δ hΔ
    simp only [twistFamily] at hΔ
    rw [Finset.mem_filter] at hΔ
    rcases hΔ with ⟨hI, hf⟩
    rcases hf with ⟨hfund, hle, hge⟩
    rw [Finset.mem_union]
    by_cases hposΔ : 0 ≤ (Δ : ℝ)
    · left
      rw [Finset.mem_Icc]
      have hle' : (D : ℝ) ≤ (Δ : ℝ) := by rwa [abs_of_nonneg hposΔ] at hle
      have hge' : (Δ : ℝ) ≤ 2 * D := by rwa [abs_of_nonneg hposΔ] at hge
      exact ⟨Int.ceil_le.mpr hle', Int.le_floor.mpr hge'⟩
    · right
      rw [Finset.mem_Icc]
      have habs : |(Δ : ℝ)| = -((Δ : ℝ)) := abs_of_nonpos (le_of_lt (not_le.mp hposΔ))
      have hle' : (Δ : ℝ) ≤ -D := by
        have : (D : ℝ) ≤ -((Δ : ℝ)) := by rwa [habs] at hle
        linarith
      have hge' : -2 * D ≤ (Δ : ℝ) := by
        have : -((Δ : ℝ)) ≤ 2 * D := by rwa [habs] at hge
        linarith
      exact ⟨Int.ceil_le.mpr (by exact hge'), Int.le_floor.mpr (by exact hle')⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc : ((twistFamily D).card : ℝ) ≤
      ((Finset.Icc ⌈D⌉ ⌊2 * D⌋).card : ℝ) +
        ((Finset.Icc ⌈-2 * D⌉ ⌊-D⌋).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

/-- Finite layer cake for the tail count `F_f(D,t)`: an integral against the tail equals
a sum over the family of interval integrals. -/
lemma rankCountGE_finite_layercake (f : HolomorphicNewform) (D : ℝ) (g : ℝ → ℝ)
    (hg : ∀ Δ ∈ twistFamily D, IntegrableOn g (Ioc 0 (analyticRank f Δ : ℝ))) :
    (∫ t in Ioi 0, g t * (rankCountGE f D t : ℝ)) =
      ∑ Δ ∈ twistFamily D, ∫ t in (0 : ℝ)..(analyticRank f Δ : ℝ), g t := by
  classical
  let F : ℤ → ℝ → ℝ := fun Δ => (Iic (analyticRank f Δ : ℝ)).indicator g
  have hf (Δ) (hΔ : Δ ∈ twistFamily D) : IntegrableOn (F Δ) (Ioi 0) := by
    have hnm : NullMeasurableSet (Iic (analyticRank f Δ : ℝ)) volume :=
      (measurableSet_Iic : MeasurableSet (Iic (analyticRank f Δ : ℝ))).nullMeasurableSet
    rw [integrableOn_indicator_iff hnm]
    have hs : Iic (analyticRank f Δ : ℝ) ∩ Ioi 0 = Ioc 0 (analyticRank f Δ : ℝ) := by
      ext t
      simp [and_comm]
    rw [hs]
    exact hg Δ hΔ
  have heq (t : ℝ) :
      g t * (rankCountGE f D t : ℝ) = ∑ Δ ∈ twistFamily D, F Δ t := by
    simp only [rankCountGE]
    rw [← Finset.sum_boole]
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    change (∑ Δ ∈ twistFamily D, if t ≤ (analyticRank f Δ : ℝ) then g t else 0) =
      ∑ Δ ∈ twistFamily D, F Δ t
    apply Finset.sum_congr rfl
    intro Δ _
    rfl
  simp_rw [heq]
  rw [integral_finsetSum (twistFamily D) hf]
  apply Finset.sum_congr rfl
  intro Δ hΔ
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  change (∫ t in Ioi 0, (Iic (analyticRank f Δ : ℝ)).indicator g t) = _
  rw [integral_indicator (measurableSet_Iic : MeasurableSet (Iic (analyticRank f Δ : ℝ)))]
  rw [Measure.restrict_restrict' measurableSet_Ioi]
  have hs : Iic (analyticRank f Δ : ℝ) ∩ Ioi 0 = Ioc 0 (analyticRank f Δ : ℝ) := by
    ext t
    simp [and_comm]
  rw [hs]

/-- For `D ≥ 3` and `c > 0`,
`∑_{Δ ∈ 𝓕(D)} e^{c r_{f,Δ}/2} = |𝓕(D)| + (c/2) ∫_0^∞ e^{ct/2} F_f(D,t) dt`. -/
theorem exponential_layercake (f : HolomorphicNewform) (D c : ℝ) :
    ∑ Δ ∈ twistFamily D, Real.exp (c * (analyticRank f Δ : ℝ) / 2) =
      (twistFamily D).card +
        (c / 2) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (c * t / 2) * (rankCountGE f D t : ℝ) := by
  classical
  have hg : ∀ Δ ∈ twistFamily D, IntegrableOn (fun t : ℝ => Real.exp (c * t / 2))
      (Ioc 0 (analyticRank f Δ : ℝ)) := by
    intro Δ hΔ
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (c * t / 2))).continuousOn
      |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self
  rw [rankCountGE_finite_layercake f D (fun t => Real.exp (c * t / 2)) hg, Finset.mul_sum]
  have heq (Δ : ℤ) :
      (c / 2) * (∫ t in (0 : ℝ)..(analyticRank f Δ : ℝ), Real.exp (c * t / 2)) =
        Real.exp (c * (analyticRank f Δ : ℝ) / 2) - 1 := by
    have harg : (fun t : ℝ => Real.exp (c * t / 2)) = fun t => Real.exp ((c / 2) * t) := by
      funext t
      congr 1
      ring
    rw [harg]
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_exp]
    simp [mul_div_assoc, div_mul_eq_mul_div]
  simp_rw [heq]
  simp [Finset.sum_sub_distrib]

private lemma rankDecayRate_pos : 0 < rankDecayRate := by
  norm_num [rankDecayRate]

private lemma orderFraction_div_three_eq : orderFraction / 3 = rankDecayRate * 384 := by
  norm_num [orderFraction, rankDecayRate]

private lemma rankDecayRate_mul_three_halves : rankDecayRate * (3 / 2) = orderFraction / 768 := by
  norm_num [rankDecayRate, orderFraction]

/-- Tail at all thresholds on large scales: there are `D₀ ≥ 3` and `C_f > 0` such that for every
`D ≥ D₀` and every real `R ≥ 1`, `F_f(D,R) ≤ C_f D e^{-c_rank R}`. -/
theorem analytic_rank_exp_decay_large_scale (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ D₀ : ℝ, 3 ≤ D₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ D R : ℝ, D₀ ≤ D → 1 ≤ R →
      (rankCountGE f D R : ℝ) ≤ C * D * Real.exp (-rankDecayRate * R) := by
  classical
  rcases exists_rankCountGE_le_of_le_log hRP f with ⟨J, hJ, D₁, hD₁, C_core, hCcore, hcore⟩
  let M : ℝ := max (256 : ℝ) (128 * (4 * (J : ℝ) + 21))
  let D₀ : ℝ := max (Real.exp M) D₁
  let n₀ : ℝ := 4 * (J : ℝ) + 20
  let C_bb : ℝ := C_core * Real.exp (rankDecayRate * rankOffset f)
  let C_small : ℝ := 3 * Real.exp (rankDecayRate * n₀)
  let C : ℝ := max (max C_core C_bb) C_small
  have hD₀ge : 3 ≤ D₀ := by
    dsimp [D₀]
    exact le_trans hD₁ (le_max_right _ _)
  have hCpos : 0 < C := by
    have h1 : 0 < max C_core C_bb := lt_max_of_lt_left hCcore
    dsimp [C]
    exact lt_max_of_lt_left h1
  refine ⟨D₀, hD₀ge, C, hCpos, ?_⟩
  intro D R hD₀le hR1
  have hDexp : Real.exp M ≤ D := le_trans (le_max_left _ _) hD₀le
  have hD₁le : D₁ ≤ D := le_trans (le_max_right _ _) hD₀le
  have hD : 3 ≤ D := le_trans hD₀ge hD₀le
  have hDgt1 : 1 < D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hLogM : M ≤ Real.log D := by
    simpa using (Real.log_le_log (Real.exp_pos M) hDexp)
  let K : ℤ := ⌊Real.log D / 128⌋
  have hend := max_le_floor_logScale_div J D (by simpa [M, logScale] using hLogM)
  have hKn : 4 * (J : ℝ) + 20 ≤ (K : ℝ) := by
    have h := (le_max_left (4 * (J : ℝ) + 20) (logScale D / 256)).trans hend
    simpa [K, logScale] using h
  have hKlog : Real.log D / 256 ≤ (K : ℝ) := by
    have h := (le_max_right (4 * (J : ℝ) + 20) (logScale D / 256)).trans hend
    simpa [K, logScale] using h
  by_cases hsmall : R < n₀
  · -- case 1: 1 ≤ R < n₀, bound by the cardinality of the family
    have hcard : (rankCountGE f D R : ℝ) ≤ 3 * D := by
      calc
        (rankCountGE f D R : ℝ) ≤ ((twistFamily D).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (twistFamily D) (fun Δ => R ≤ (analyticRank f Δ : ℝ))
        _ ≤ 3 * D := twistFamily_card_le hD
    have hExpn : Real.exp (-rankDecayRate * n₀) ≤ Real.exp (-rankDecayRate * R) := by
      exact Real.exp_le_exp_of_le (by nlinarith [rankDecayRate_pos])
    have dfact : Real.exp (rankDecayRate * n₀) * Real.exp (-rankDecayRate * n₀) = 1 := by
      rw [← Real.exp_add]
      simp
    have hX : (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * n₀) = 3 * D := by
      calc
        (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * n₀)
            = 3 * D * (Real.exp (rankDecayRate * n₀) * Real.exp (-rankDecayRate * n₀)) := by ring
        _ = 3 * D * 1 := by rw [dfact]
        _ = 3 * D := by ring
    have h3 : 3 * D ≤ (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * n₀) := by
      exact le_of_eq hX.symm
    have hposA : 0 ≤ (3 * Real.exp (rankDecayRate * n₀)) * D := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hD0
    have h4 : (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * n₀) ≤
              (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * R) :=
      mul_le_mul_of_nonneg_left hExpn hposA
    have hposB : 0 ≤ D * Real.exp (-rankDecayRate * R) := by
      exact mul_nonneg hD0 (Real.exp_pos _).le
    have hCsmall : 3 * Real.exp (rankDecayRate * n₀) ≤ C := by
      dsimp [C, C_small]
      exact le_max_right _ _
    have h5 : (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * R) ≤
              C * D * Real.exp (-rankDecayRate * R) := by
      have : (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * R) =
          (3 * Real.exp (rankDecayRate * n₀)) * (D * Real.exp (-rankDecayRate * R)) := by ring
      rw [this]
      have : C * D * Real.exp (-rankDecayRate * R) = C *
          (D * Real.exp (-rankDecayRate * R)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hCsmall hposB
    calc
      (rankCountGE f D R : ℝ) ≤ 3 * D := hcard
      _ ≤ (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * n₀) := h3
      _ ≤ (3 * Real.exp (rankDecayRate * n₀)) * D * Real.exp (-rankDecayRate * R) := h4
      _ ≤ C * D * Real.exp (-rankDecayRate * R) := h5
  · by_cases h2 : R ≤ (K : ℝ)
    · -- case 2: n₀ ≤ R ≤ K, use the core count at ⌈R⌉
      let n : ℤ := ⌈R⌉
      have hR0 : 0 ≤ R := by linarith
      have hceq : rankCountGE f D R = rankCountGE f D (n : ℝ) := by
        simpa [n] using (rankCountGE_eq_ceil f D R)
      have hJint : (4 * (J : ℤ) + 20 : ℤ) ≤ n := by
        have : (4 * (J : ℝ) + 20) ≤ (n : ℝ) := by
          calc
            (4 * (J : ℝ) + 20) = n₀ := by rfl
            _ ≤ R := by exact not_lt.mp hsmall
            _ ≤ (n : ℝ) := Int.le_ceil R
        exact_mod_cast this
      have hnK : n ≤ ⌊Real.log D / 128⌋ := by
        have hnk : n ≤ K := Int.ceil_le.mpr h2
        simpa [K] using hnk
      have hcore' := hcore D hD₁le n hJint hnK
      have hnR : R ≤ (n : ℝ) := Int.le_ceil R
      have h384n : R ≤ 384 * (n : ℝ) := by
        calc
          R ≤ (n : ℝ) := Int.le_ceil R
          _ ≤ 384 * (n : ℝ) := by nlinarith [Int.le_ceil R, hR1]
      have hcc : rankDecayRate * R ≤ rankDecayRate * (384 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h384n rankDecayRate_pos.le
      have hE1 : Real.exp (-(orderFraction * (n : ℝ) / 3)) ≤ Real.exp (-rankDecayRate * R) := by
        apply Real.exp_le_exp_of_le
        calc
          -(orderFraction * (n : ℝ) / 3) = -(orderFraction / 3 * (n : ℝ)) := by ring
          _ = -(rankDecayRate * 384 * (n : ℝ)) := by rw [orderFraction_div_three_eq]
          _ = -(rankDecayRate * (384 * (n : ℝ))) := by ring
          _ ≤ -(rankDecayRate * R) := by linarith [hcc]
          _ = -rankDecayRate * R := by ring
      have hposCD : 0 ≤ C_core * D := mul_nonneg (le_of_lt hCcore) hD0
      have hCcore_le : C_core ≤ C := by
        dsimp [C]
        exact le_max_of_le_left (le_max_left _ _)
      have hposBD : 0 ≤ D * Real.exp (-rankDecayRate * R) := by
        exact mul_nonneg hD0 (Real.exp_pos _).le
      have hstep : C_core * D * Real.exp (-(orderFraction * (n : ℝ) / 3)) ≤
          C * D * Real.exp (-rankDecayRate * R) := by
        have h1e : C_core * D * Real.exp (-(orderFraction * (n : ℝ) / 3)) ≤
            C_core * D * Real.exp (-rankDecayRate * R) :=
          mul_le_mul_of_nonneg_left hE1 hposCD
        have h2e : C_core * D * Real.exp (-rankDecayRate * R) ≤
            C * D * Real.exp (-rankDecayRate * R) := by
          have : C_core * D * Real.exp (-rankDecayRate * R) =
              C_core * (D * Real.exp (-rankDecayRate * R)) := by ring
          rw [this]
          have : C * D * Real.exp (-rankDecayRate * R) =
              C * (D * Real.exp (-rankDecayRate * R)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hCcore_le hposBD
        exact h1e.trans h2e
      calc
        (rankCountGE f D R : ℝ) = (rankCountGE f D (n : ℝ) : ℝ) := by rw [hceq]
        _ ≤ C_core * D * Real.exp (-(orderFraction * (n : ℝ) / 3)) := hcore'
        _ ≤ C * D * Real.exp (-rankDecayRate * R) := hstep
    · -- case 3: K < R
      have hKR : (K : ℝ) < R := lt_of_not_ge h2
      by_cases hpt : (3 / 2) * Real.log D + rankOffset f < R
      · -- 3a: the pointwise bound forces the count to zero
        have hzero : rankCountGE f D R = 0 := by
          unfold rankCountGE
          rw [Finset.filter_false_of_mem]
          · simp
          · intro Δ hΔ hRΔ
            have hrRaw := analyticRank_le_log hRP f hD hΔ
            have hr' : (analyticRank f Δ : ℝ) ≤ (3 / 2) * Real.log D + rankOffset f := by
              dsimp [rankOffset] at hrRaw ⊢
              linarith
            linarith [hRΔ, hr', hpt]
        rw [hzero]
        norm_num
        positivity
      · -- 3b: K < R ≤ (3/2) log D + rankOffset f, monotonicity and the rate identity
        have hpt_abs : R ≤ (3 / 2) * Real.log D + rankOffset f := by linarith
        have hmono : (rankCountGE f D R : ℝ) ≤ (rankCountGE f D (K : ℝ) : ℝ) := by
          exact_mod_cast (rankCountGE_antitone f D (le_of_lt hKR))
        have hJintK : (4 * (J : ℤ) + 20 : ℤ) ≤ K := by
          exact_mod_cast hKn
        have hKK : K ≤ ⌊Real.log D / 128⌋ := by rfl
        have hcoreK := hcore D hD₁le K hJintK hKK
        -- exponent bound: exp(-(ϱK/3)) ≤ exp(c b_f) exp(-c R)
        have hE2 : Real.exp (-(orderFraction * (K : ℝ) / 3)) ≤
            Real.exp (-(orderFraction * Real.log D / 768)) := by
          apply Real.exp_le_exp_of_le
          have hfrac : Real.log D / 768 ≤ (K : ℝ) / 3 := by linarith [hKlog]
          have hord : orderFraction * Real.log D / 768 ≤ orderFraction * (K : ℝ) / 3 := by
            have hmul : orderFraction * (Real.log D / 768) ≤ orderFraction * ((K : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hfrac orderFraction_pos.le
            nlinarith [hmul]
          linarith [hord]
        have hEqCore : -(orderFraction * Real.log D / 768) = -rankDecayRate *
            ((3 / 2) * Real.log D) := by
          calc
            -(orderFraction * Real.log D / 768) = -((orderFraction / 768) * Real.log D) := by ring
            _ = -((rankDecayRate * (3 / 2)) * Real.log D) := by rw [rankDecayRate_mul_three_halves]
            _ = -(rankDecayRate * ((3 / 2) * Real.log D)) := by ring
            _ = -rankDecayRate * ((3 / 2) * Real.log D) := by ring
        have hE3 : Real.exp (-(orderFraction * Real.log D / 768)) ≤
            Real.exp (-rankDecayRate * ((3 / 2) * Real.log D)) := by
          rw [hEqCore]
        have hE4 : Real.exp (-rankDecayRate * ((3 / 2) * Real.log D)) ≤
            Real.exp (-rankDecayRate * R + rankDecayRate * rankOffset f) := by
          apply Real.exp_le_exp_of_le
          have h32 : R - rankOffset f ≤ (3 / 2) * Real.log D := by linarith
          have hcc : rankDecayRate * (R - rankOffset f) ≤ rankDecayRate * ((3 / 2) * Real.log D) :=
            mul_le_mul_of_nonneg_left h32 rankDecayRate_pos.le
          nlinarith [hcc]
        have hE5 : Real.exp (-rankDecayRate * R + rankDecayRate * rankOffset f) =
            Real.exp (rankDecayRate * rankOffset f) * Real.exp (-rankDecayRate * R) := by
          rw [Real.exp_add]
          rw [mul_comm]
        have htail_exp : Real.exp (-(orderFraction * (K : ℝ) / 3)) ≤
            Real.exp (rankDecayRate * rankOffset f) * Real.exp (-rankDecayRate * R) := by
          exact (hE2.trans hE3).trans (hE4.trans_eq hE5)
        have hposCD : 0 ≤ C_core * D := mul_nonneg (le_of_lt hCcore) hD0
        have hposBD : 0 ≤ D * Real.exp (-rankDecayRate * R) := by
          exact mul_nonneg hD0 (Real.exp_pos _).le
        have hCbb : C_core * Real.exp (rankDecayRate * rankOffset f) ≤ C := by
          dsimp [C, C_bb]
          exact le_max_of_le_left (le_max_right _ _)
        have hstep : C_core * D * Real.exp (-(orderFraction * (K : ℝ) / 3)) ≤
            C * D * Real.exp (-rankDecayRate * R) := by
          calc
            C_core * D * Real.exp (-(orderFraction * (K : ℝ) / 3))
                ≤ C_core * D * (Real.exp (rankDecayRate * rankOffset f) *
                    Real.exp (-rankDecayRate * R)) :=
              mul_le_mul_of_nonneg_left htail_exp hposCD
            _ = (C_core * Real.exp (rankDecayRate * rankOffset f)) * D *
                Real.exp (-rankDecayRate * R) := by ring
            _ ≤ C * D * Real.exp (-rankDecayRate * R) := by
              have : (C_core * Real.exp (rankDecayRate * rankOffset f)) * D *
                  Real.exp (-rankDecayRate * R) =
                  (C_core * Real.exp (rankDecayRate * rankOffset f)) *
                      (D * Real.exp (-rankDecayRate * R)) := by ring
              rw [this]
              have : C * D * Real.exp (-rankDecayRate * R) = C *
                  (D * Real.exp (-rankDecayRate * R)) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hCbb hposBD
        calc
          (rankCountGE f D R : ℝ) ≤ (rankCountGE f D (K : ℝ) : ℝ) := hmono
          _ ≤ C_core * D * Real.exp (-(orderFraction * (K : ℝ) / 3)) := hcoreK
          _ ≤ C * D * Real.exp (-rankDecayRate * R) := hstep

/-- Tail on the remaining bounded scales: for every fixed `D₀ ≥ 3` there is `C_f > 0` such that
for `3 ≤ D < D₀` and `R ≥ 1`, `F_f(D,R) ≤ C_f D e^{-c_rank R}`. -/
theorem analytic_rank_exp_decay_bounded_scale (hRP : RamanujanPetersson) (f : HolomorphicNewform) (D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D R : ℝ, 3 ≤ D → D < D₀ → 1 ≤ R →
      (rankCountGE f D R : ℝ) ≤ C * D * Real.exp (-rankDecayRate * R) := by
  classical
  let T : ℝ := (3 / 2) * Real.log D₀ + rankOffset f
  let C : ℝ := 3 * Real.exp (rankDecayRate * T)
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨C, hCpos, ?_⟩
  intro D R hD hDlt hR1
  have hD0 : 0 ≤ D := by linarith
  by_cases hpt : (3 / 2) * Real.log D + rankOffset f < R
  · -- pointwise bound makes the count zero
    have hzero : rankCountGE f D R = 0 := by
      unfold rankCountGE
      rw [Finset.filter_false_of_mem]
      · simp
      · intro Δ hΔ hRΔ
        have hrRaw := analyticRank_le_log hRP f hD hΔ
        have hr' : (analyticRank f Δ : ℝ) ≤ (3 / 2) * Real.log D + rankOffset f := by
          dsimp [rankOffset] at hrRaw ⊢
          linarith
        linarith [hRΔ, hr', hpt]
    rw [hzero]
    norm_num
    positivity
  · have hpt_abs : R ≤ (3 / 2) * Real.log D + rankOffset f := by linarith
    have hD₀pos : 0 < D₀ := by linarith
    have hDleD₀ : Real.log D ≤ Real.log D₀ :=
      Real.log_le_log (by linarith : 0 < D) (le_of_lt hDlt)
    have hlogT : (3 / 2) * Real.log D ≤ (3 / 2) * Real.log D₀ := by
      exact mul_le_mul_of_nonneg_left hDleD₀ (by norm_num)
    have hRT : R ≤ T := by
      dsimp [T]
      linarith
    have hcard : (rankCountGE f D R : ℝ) ≤ 3 * D := by
      calc
        (rankCountGE f D R : ℝ) ≤ ((twistFamily D).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (twistFamily D) (fun Δ => R ≤ (analyticRank f Δ : ℝ))
        _ ≤ 3 * D := twistFamily_card_le hD
    have hExp : Real.exp (-rankDecayRate * T) ≤ Real.exp (-rankDecayRate * R) := by
      exact Real.exp_le_exp_of_le (by nlinarith [rankDecayRate_pos])
    have dfact : Real.exp (rankDecayRate * T) * Real.exp (-rankDecayRate * T) = 1 := by
      rw [← Real.exp_add]
      simp
    have hX : (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * T) = 3 * D := by
      calc
        (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * T)
            = 3 * D * (Real.exp (rankDecayRate * T) * Real.exp (-rankDecayRate * T)) := by ring
        _ = 3 * D * 1 := by rw [dfact]
        _ = 3 * D := by ring
    have h3 : 3 * D ≤ (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * T) := by
      exact le_of_eq hX.symm
    have hposA : 0 ≤ (3 * Real.exp (rankDecayRate * T)) * D := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hD0
    have h4 : (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * T) ≤
              (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * R) :=
      mul_le_mul_of_nonneg_left hExp hposA
    have hposB : 0 ≤ D * Real.exp (-rankDecayRate * R) := by
      exact mul_nonneg hD0 (Real.exp_pos _).le
    have hCeq : (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * R) =
        C * D * Real.exp (-rankDecayRate * R) := by
      rfl
    calc
      (rankCountGE f D R : ℝ) ≤ 3 * D := hcard
      _ ≤ (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * T) := h3
      _ ≤ (3 * Real.exp (rankDecayRate * T)) * D * Real.exp (-rankDecayRate * R) := h4
      _ = C * D * Real.exp (-rankDecayRate * R) := hCeq

/-- Power finite-family integral: for `D ≥ 3` and real `p ≥ 1`,
`∑_{Δ ∈ 𝓕(D)} r_{f,Δ}^p = p ∫_0^∞ t^{p-1} F_f(D,t) dt` (real powers with nonnegative base). -/
theorem power_layercake (f : HolomorphicNewform) (D : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∑ Δ ∈ twistFamily D, (analyticRank f Δ : ℝ) ^ p =
      p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (rankCountGE f D t : ℝ) := by
  have hg : ∀ Δ ∈ twistFamily D, IntegrableOn (fun t : ℝ => t ^ (p - 1))
      (Ioc 0 (analyticRank f Δ : ℝ)) := by
    intro Δ hΔ
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousOn
      |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self
  rw [rankCountGE_finite_layercake f D (fun t : ℝ => t ^ (p - 1)) hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Δ hΔ
  rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp only [sub_add_cancel, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
  field_simp

/-- Exact gamma integral for moments: for `p ≥ 1` and `c > 0`,
`p ∫_0^∞ t^{p-1} e^{-ct} dt = Γ(p+1) c^{-p}`. -/
theorem gamma_laplace_moment {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) :
    p * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-c * t) = Real.Gamma (p + 1) * c ^ (-p) := by
  simp_rw [neg_mul]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p) hc]
  rw [Real.Gamma_add_one (by linarith : p ≠ 0)]
  have h1 : (1 / c : ℝ) ^ p = c ^ (-p) := by
    rw [one_div, Real.inv_rpow hc.le p, Real.rpow_neg hc.le p]
  rw [h1]
  ring

end AnalyticRankExpDecay

end
