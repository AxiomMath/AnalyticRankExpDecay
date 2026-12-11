module -- shake: keep-all

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import AnalyticRankExpDecay.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import AnalyticRankExpDecay.Count.Tail

/-!
# Exponential tails for analytic ranks of quadratic twists

The main theorems. For a holomorphic newform `f` of even weight, any level and trivial
nebentypus, let `𝓕(D)` be the fundamental discriminants with `D ≤ |Δ| ≤ 2D` and
`F_f(D, R)` the number of `Δ ∈ 𝓕(D)` whose quadratic twist has analytic rank `r_{f,Δ} ≥ R`.
Assuming the Ramanujan–Petersson bound, `F_f(D, R) ≪_f D e^{-c_rank R}` with
`c_rank = 2⁻³¹ 3⁻²`; by the layer-cake formulas of `Count.Tail` this gives a uniform exponential
moment and all real power moments of the rank.

## Main results

* `analytic_rank_exp_decay`: `F_f(D, R) ≤ C_f D e^{-c_rank R}` for `D ≥ 3`, `R ≥ 1`.
* `exponential_rank_moment`: `∑_{Δ ∈ 𝓕(D)} e^{c_rank r_{f,Δ} / 2} ≤ C_f D`.
* `rank_moments`: `∑_{Δ ∈ 𝓕(D)} r_{f,Δ}^p ≤ C_f D Γ(p + 1) c_rank^{-p}` for real `p ≥ 1`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Theorem 1.1 and Corollary 1.2.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-- **Exponential rank tail.** Assuming the Ramanujan–Petersson bound, for every normalized
primitive holomorphic newform `f` of even weight `k ≥ 2`, level `q ≥ 1` and trivial nebentypus
there is `C_f > 0` such that for all real `D ≥ 3` and `R ≥ 1`,
`F_f(D,R) ≤ C_f D exp(-2⁻³¹ 3⁻² R)`. This is Theorem 1.1 of
*Exponential tails for analytic ranks of quadratic twists*. -/
theorem analytic_rank_exp_decay (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ D R : ℝ, 3 ≤ D → 1 ≤ R →
      (rankCountGE f D R : ℝ) ≤ C * D * Real.exp (-rankDecayRate * R) := by
  classical
  rcases analytic_rank_exp_decay_large_scale hRP f with ⟨D₀, hD₀, C₁, hC₁, hlarge⟩
  rcases analytic_rank_exp_decay_bounded_scale hRP f D₀ with ⟨C₂, hC₂, hbounded⟩
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro D R hD hR1
  have hD0 : 0 ≤ D := by linarith
  have hed : 0 ≤ Real.exp (-rankDecayRate * R) := le_of_lt (Real.exp_pos _)
  have hp1 : 0 ≤ D * Real.exp (-rankDecayRate * R) := mul_nonneg hD0 hed
  by_cases h : D₀ ≤ D
  · have := hlarge D R h hR1
    have hC1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
    calc
      (rankCountGE f D R : ℝ) ≤ C₁ * D * Real.exp (-rankDecayRate * R) := hlarge D R h hR1
      _ ≤ (max C₁ C₂) * D * Real.exp (-rankDecayRate * R) := by
        have : C₁ * D * Real.exp (-rankDecayRate * R) =
            C₁ * (D * Real.exp (-rankDecayRate * R)) := by ring
        rw [this]
        have : (max C₁ C₂) * D * Real.exp (-rankDecayRate * R) =
            (max C₁ C₂) * (D * Real.exp (-rankDecayRate * R)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp1
  · have hlt : D < D₀ := lt_of_not_ge h
    have hD3 : 3 ≤ D := hD
    calc
      (rankCountGE f D R : ℝ) ≤ C₂ * D * Real.exp (-rankDecayRate * R) := hbounded D R hD3 hlt hR1
      _ ≤ (max C₁ C₂) * D * Real.exp (-rankDecayRate * R) := by
        have : C₂ * D * Real.exp (-rankDecayRate * R) =
            C₂ * (D * Real.exp (-rankDecayRate * R)) := by ring
        rw [this]
        have : (max C₁ C₂) * D * Real.exp (-rankDecayRate * R) =
            (max C₁ C₂) * (D * Real.exp (-rankDecayRate * R)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp1

/-- The tail bound extended to threshold zero: there is `A_f > 0` such that for all `D ≥ 3` and
`t ≥ 0`, `F_f(D,t) ≤ A_f D e^{-c_rank t}`. -/
theorem analytic_rank_exp_decay_of_nonneg (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ A : ℝ, 0 < A ∧ ∀ D t : ℝ, 3 ≤ D → 0 ≤ t →
      (rankCountGE f D t : ℝ) ≤ A * D * Real.exp (-rankDecayRate * t) := by
  classical
  rcases analytic_rank_exp_decay hRP f with ⟨C, hC0, hCt⟩
  refine ⟨max C (3 * Real.exp rankDecayRate), lt_of_lt_of_le hC0 (le_max_left _ _), ?_⟩
  intro D t hD ht
  by_cases ht1 : 1 ≤ t
  · calc
      (rankCountGE f D t : ℝ) ≤ C * D * Real.exp (-rankDecayRate * t) := hCt D t hD ht1
      _ ≤ max C (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate * t) := by
        have hAC : C ≤ max C (3 * Real.exp rankDecayRate) := le_max_left _ _
        have hD0 : 0 ≤ D := by linarith
        have he0 : 0 ≤ Real.exp (-rankDecayRate * t) := Real.exp_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hD0) he0
  · have htlt : t < 1 := lt_of_not_ge ht1
    have htail : (rankCountGE f D t : ℝ) ≤ 3 * D := by
      have h1 : (rankCountGE f D t : ℝ) ≤ ((twistFamily D).card : ℝ) := by
        unfold rankCountGE
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact h1.trans (twistFamily_card_le hD)
    have hsmall : 3 * D ≤ max C (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate * t) := by
      have hcpos : 0 < rankDecayRate := by
        rw [rankDecayRate]
        norm_num
      have hct : rankDecayRate * t ≤ rankDecayRate := by
        simpa using mul_le_mul_of_nonneg_left (le_of_lt htlt) hcpos.le
      have he_lower : Real.exp (-rankDecayRate) ≤ Real.exp (-rankDecayRate * t) := by
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod : (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate) = 3 * D := by
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero rankDecayRate]
      have h3e0 : 0 ≤ 3 * Real.exp rankDecayRate := by positivity
      have hD0 : 0 ≤ D := by linarith
      have hA : 3 * Real.exp rankDecayRate ≤ max C (3 * Real.exp rankDecayRate) := le_max_right _ _
      calc
        3 * D = (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate) := hprod.symm
        _ ≤ (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate * t) := by
          exact mul_le_mul_of_nonneg_left he_lower (mul_nonneg h3e0 hD0)
        _ ≤ max C (3 * Real.exp rankDecayRate) * D * Real.exp (-rankDecayRate * t) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hD0) (Real.exp_nonneg _)
    exact le_trans htail hsmall

/-- **Uniform exponential rank moment.** Assuming the Ramanujan–Petersson bound, for every newform
`f` as in `analytic_rank_exp_decay` there is `C_f > 0` such that for every `D ≥ 3`,
`∑_{Δ ∈ 𝓕(D)} e^{2⁻³² 3⁻² r_{f,Δ}} ≤ C_f D` (note `2⁻³² 3⁻² = c_rank / 2`). This is the first
bound, (2), of Corollary 1.2 of *Exponential tails for analytic ranks of quadratic twists*. -/
theorem exponential_rank_moment (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 3 ≤ D →
      (∑ Δ ∈ twistFamily D, Real.exp (rankDecayRate * (analyticRank f Δ : ℝ) / 2)) ≤ C * D := by
  classical
  rcases analytic_rank_exp_decay_of_nonneg hRP f with ⟨A, hA0, hAt⟩
  refine ⟨3 + A, by linarith, ?_⟩
  intro D hD
  have hc : 0 < rankDecayRate := by
    rw [rankDecayRate]
    norm_num
  have hlay := exponential_layercake f D rankDecayRate
  rw [hlay]
  have hc2 : 0 < rankDecayRate / 2 := div_pos hc (by norm_num)
  have hJ : (∫ t in Ioi (0 : ℝ), Real.exp (-(rankDecayRate / 2) * t)) = 2 / rankDecayRate := by
    have he := integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := rankDecayRate / 2)
      (by norm_num) hc2
    norm_num at he
    simpa [Real.Gamma_two, Real.rpow_one, Real.rpow_neg_one, inv_div] using he
  have hG : IntegrableOn
      (fun t : ℝ => A * D * Real.exp (-(rankDecayRate / 2) * t)) (Ioi (0 : ℝ)) := by
    have hExpsrc : IntegrableOn (fun t : ℝ => Real.exp (-(rankDecayRate / 2) * t)) (Ioi (0 : ℝ)) :=
      exp_neg_integrableOn_Ioi (0 : ℝ) hc2
    rw [show (fun t : ℝ => A * D * Real.exp (-(rankDecayRate / 2) * t)) =
               fun t : ℝ => Real.exp (-(rankDecayRate / 2) * t) * (A * D) by
          funext t
          ring]
    exact hExpsrc.mul_const (A * D)
  have hL : (∫ t in Ioi (0 : ℝ), Real.exp (rankDecayRate * t / 2) * (rankCountGE f D t : ℝ)) ≤
      (∫ t in Ioi (0 : ℝ), A * D * Real.exp (-(rankDecayRate / 2) * t)) := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hG ?_
    · change ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), (0 : ℝ) ≤
          Real.exp (rankDecayRate * t / 2) * (rankCountGE f D t : ℝ)
      filter_upwards with t
      exact mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    · change ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
          Real.exp (rankDecayRate * t / 2) * (rankCountGE f D t : ℝ) ≤
            A * D * Real.exp (-(rankDecayRate / 2) * t)
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t
      intro ht
      calc
        Real.exp (rankDecayRate * t / 2) * (rankCountGE f D t : ℝ)
            ≤ Real.exp (rankDecayRate * t / 2) * (A * D * Real.exp (-rankDecayRate * t)) := by
              exact mul_le_mul_of_nonneg_left (hAt D t hD (le_of_lt ht)) (Real.exp_pos _).le
        _ = A * D * Real.exp (-(rankDecayRate / 2) * t) := by
              have hmul : Real.exp (rankDecayRate * t / 2) * Real.exp (-rankDecayRate * t) =
                  Real.exp (-(rankDecayRate / 2) * t) := by
                rw [← Real.exp_add]
                congr 1
                ring
              have hcomm : Real.exp (rankDecayRate * t / 2) *
                   (A * D * Real.exp (-rankDecayRate * t)) =
                  A * D * (Real.exp (rankDecayRate * t / 2) * Real.exp (-rankDecayRate * t)) := by
                ring
              rw [hcomm, hmul]
  have hJG : (∫ t in Ioi (0 : ℝ), A * D * Real.exp (-(rankDecayRate / 2) * t)) =
      A * D * (2 / rankDecayRate) := by
    calc
      (∫ t in Ioi (0 : ℝ), A * D * Real.exp (-(rankDecayRate / 2) * t))
          = A * D * (∫ t in Ioi (0 : ℝ), Real.exp (-(rankDecayRate / 2) * t)) := by
            rw [MeasureTheory.integral_const_mul]
      _ = A * D * (2 / rankDecayRate) := by rw [hJ]
  have hLle : (∫ t in Ioi (0 : ℝ), Real.exp (rankDecayRate * t / 2) * (rankCountGE f D t : ℝ)) ≤
      A * D * (2 / rankDecayRate) := hL.trans (le_of_eq hJG)
  have hInt : (rankDecayRate / 2) * (∫ t in Ioi (0 : ℝ), Real.exp (rankDecayRate * t / 2) *
      (rankCountGE f D t : ℝ)) ≤ A * D := by
    calc
      (rankDecayRate / 2) * (∫ t in Ioi (0 : ℝ), Real.exp (rankDecayRate * t / 2) *
          (rankCountGE f D t : ℝ))
          ≤ (rankDecayRate / 2) * (A * D * (2 / rankDecayRate)) := by
            exact mul_le_mul_of_nonneg_left hLle hc2.le
      _ = A * D := by field_simp [hc.ne']
  have hcard : ((twistFamily D).card : ℝ) ≤ 3 * D := twistFamily_card_le hD
  nlinarith [hcard, hInt]

/-- **Power moments of the rank.** Assuming the Ramanujan–Petersson bound, for every newform `f`
as in `analytic_rank_exp_decay` there is `C_f > 0`, independent of `p`, such that for all `D ≥ 3` and all
real `p ≥ 1`, `∑_{Δ ∈ 𝓕(D)} r_{f,Δ}^p ≤ C_f D Γ(p+1) (2⁻³¹ 3⁻²)^{-p}`. This is the second bound
(3) of Corollary 1.2 of *Exponential tails for analytic ranks of quadratic twists*. -/
theorem rank_moments (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ D p : ℝ, 3 ≤ D → 1 ≤ p →
      (∑ Δ ∈ twistFamily D, Real.rpow (analyticRank f Δ : ℝ) p) ≤
        C * D * Real.Gamma (p+1) * Real.rpow rankDecayRate (-p) := by
  classical
  rcases analytic_rank_exp_decay_of_nonneg hRP f with ⟨A, hA0, hAt⟩
  refine ⟨A, hA0, ?_⟩
  intro D p hD hp
  have hc : 0 < rankDecayRate := by
    rw [rankDecayRate]
    norm_num
  have hlay := power_layercake f D hp
  have hEq : (∑ Δ ∈ twistFamily D, Real.rpow (analyticRank f Δ : ℝ) p) =
      p * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (rankCountGE f D t : ℝ)) := by
    simpa using hlay
  rw [hEq]
  have hp' : 0 < p := by linarith
  have hm0 : -1 < p - 1 := by linarith
  have hG0 : IntegrableOn
      (fun t : ℝ => t ^ (p - 1) * Real.exp (-rankDecayRate * t)) (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p - 1) (b := rankDecayRate)
        hm0 (by norm_num) hc)
  have hG : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t)))
      (Ioi (0 : ℝ)) := by
    rw [show (fun t : ℝ => t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t))) =
               fun t : ℝ => t ^ (p - 1) * Real.exp (-rankDecayRate * t) * (A * D) by
          funext t
          ring]
    exact hG0.mul_const (A * D)
  have hL : (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (rankCountGE f D t : ℝ)) ≤
      (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t))) := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hG ?_
    · change ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), (0 : ℝ) ≤
          t ^ (p - 1) * (rankCountGE f D t : ℝ)
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t
      intro ht
      exact mul_nonneg (Real.rpow_pos_of_pos ht (p - 1)).le (Nat.cast_nonneg _)
    · change ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
          t ^ (p - 1) * (rankCountGE f D t : ℝ) ≤
            t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t))
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t
      intro ht
      exact mul_le_mul_of_nonneg_left (hAt D t hD (le_of_lt ht))
        (Real.rpow_pos_of_pos ht (p - 1)).le
  have hJG : (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t))) =
      A * D * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-rankDecayRate * t)) := by
    calc
      (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t)))
          = (∫ t in Ioi (0 : ℝ), A * D * (t ^ (p - 1) * Real.exp (-rankDecayRate * t))) := by
            congr 1
            funext t
            ring
      _ = A * D * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-rankDecayRate * t)) := by
            rw [MeasureTheory.integral_const_mul]
  have hLle : p * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (rankCountGE f D t : ℝ)) ≤
      A * D * Real.Gamma (p + 1) * Real.rpow rankDecayRate (-p) := by
    calc
      p * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (rankCountGE f D t : ℝ))
          ≤ p * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (A * D * Real.exp (-rankDecayRate * t))) := by
            exact mul_le_mul_of_nonneg_left hL hp'.le
      _ = p * (A * D * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-rankDecayRate * t))) := by
            rw [hJG]
      _ = A * D * (p * (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-rankDecayRate * t))) := by ring
      _ = A * D * (Real.Gamma (p + 1) * Real.rpow rankDecayRate (-p)) := by
            rw [gamma_laplace_moment (p := p) (c := rankDecayRate) hp hc]
            rfl
      _ = A * D * Real.Gamma (p + 1) * Real.rpow rankDecayRate (-p) := by ring
  exact hLle

end AnalyticRankExpDecay

end
