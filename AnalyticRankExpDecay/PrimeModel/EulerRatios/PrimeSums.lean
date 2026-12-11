module

public import AnalyticRankExpDecay.PrimeModel.Defs

import PrimeNumberTheoremAnd.IEANTN.Mertens

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.PrimeModel.BlockMoments.LocalRatio
import AnalyticRankExpDecay.PrimeModel.BlockMoments.PrimeDifferences
import AnalyticRankExpDecay.PrimeModel.EulerRatios.BlockPolynomials
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import AnalyticRankExpDecay.PrimeModel.Norms

/-!
# Ratios of finite Euler products in the prime model

This file bounds the model norms of ratios of finite Euler products at two nearby points. The
local factor ratio `L_p(s₁)/L_p(s₂)` is close to `1` with an error controlled by
`p^{-1/2-κ} min(1, |s₁ - s₂| log p)`; taking the product over a finite set of primes, the model
expectation factorizes over the coordinates and the resulting prime sums are estimated by
Mertens' theorems with absolute constants (prime tails beyond `e^{1/δ}`,
`∑_p p^{-1-δ} min(1, h log p) ≤ K + log(1 + h/δ)`).

## Main results

* `finiteEuler_ratio_modelNorm_le`: `‖L_H(s₁)/L_H(s₂)‖_{r,ν} ≤ C (1 + |s₁ - s₂|/κ)^{4+16r}` for
  `Re s₁, Re s₂ ≥ 1/2 + κ`, every finite set `H` of good primes and either law `ν`.
* `smallReciprocalProduct_ratio_modelNorm_le`: the fourth model norm of the auxiliary ratio
  `Q_{≤z}(1/2 + δ)/Q_{≤z}(1/2 + δ/2 + it)` is `≤ C (1 + |t|/δ)^{34}`.
-/
@[expose] public section

open Filter Topology MeasureTheory

namespace AnalyticRankExpDecay

/-! ### Prime sums with absolute constants -/

/-- The primes `p ≤ x`, in the indexing of the Mertens estimates. -/
private noncomputable def primesUpTo (x : ℝ) : Finset ℕ := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime

private theorem mem_primesUpTo {x : ℝ} {p : ℕ} (hp : p.Prime) (hpx : (p : ℝ) ≤ x) :
    p ∈ primesUpTo x := by
  unfold primesUpTo
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hpx⟩, hp⟩

private theorem le_of_mem_primesUpTo {x : ℝ} {p : ℕ} (hp : p ∈ primesUpTo x) :
    p.Prime ∧ (p : ℝ) ≤ x := by
  unfold primesUpTo at hp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
  refine ⟨h2, ?_⟩
  have h3 := (Finset.mem_Ioc.mp h1).2
  have hx : 0 ≤ x := by
    by_contra hx
    push Not at hx
    rw [Nat.floor_eq_zero.mpr (by linarith)] at h3
    exact absurd (Finset.mem_Ioc.mp h1).1 (by omega)
  exact (Nat.cast_le.mpr h3).trans (Nat.floor_le hx)

private theorem mertens_first_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ primesUpTo x, Real.log p / p ≤ Real.log x + (Real.log 4 + 4) := by
  have := Mertens.sum_log_prime_div_eq_log hx
  unfold primesUpTo
  linarith [(abs_le.mp this).2]

private theorem mertens_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ primesUpTo x, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans (le_abs_self _)⟩

/-- Sums over a finite set of primes below `x` are dominated by sums over all primes below `x`. -/
private theorem sum_le_primesUpTo (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {x : ℝ}
    (hPx : ∀ p ∈ P, (p : ℝ) ≤ x) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ P, g p ≤ ∑ p ∈ primesUpTo x, g p :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => mem_primesUpTo (hP p hp) (hPx p hp))
    (fun p _ _ => hg p)

/-- Tail of `∑ p^{-1-δ}` beyond `e^{1/δ}`, with an absolute bound. -/
private theorem prime_tail_finite : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) →
      ∑ p ∈ P.filter (fun p : ℕ => Real.exp (1 / δ) < (p : ℝ)), (p : ℝ) ^ (-1 - δ) ≤ K := by
  classical
  obtain ⟨C, hC⟩ := exists_tsum_prime_rpow_le
  refine ⟨2 + Real.log 2 + |C|, by positivity, fun δ hδ P hP => ?_⟩
  set D := Real.exp (1 / δ)
  set θ := max 1 (δ * Real.log 3)
  have hD : 1 < D := by
    have := Real.add_one_le_exp (1 / δ); have : 0 < 1 / δ := by positivity
    simp only [D]; linarith
  have hθ1 : 1 ≤ θ := le_max_left _ _
  have hDθ : D ^ θ = Real.exp (θ / δ) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hθδ3 : Real.log 3 ≤ θ / δ := by
    rw [le_div_iff₀ hδ]; nlinarith [le_max_right 1 (δ * Real.log 3)]
  have h3 : 3 ≤ D ^ θ := by
    rw [hDθ]; calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hθδ3
  obtain ⟨hsum, hbound⟩ := hC D 1 θ hD le_rfl (by linarith) h3
  have hlog : logScale D = 1 / δ := by unfold logScale D; rw [Real.log_exp]
  have hexp : -1 - 1 / logScale D = -1 - δ := by rw [hlog]; field_simp
  rw [hexp] at hsum hbound
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => p ≤ 3)]
  set Pf := P.filter (fun p : ℕ => Real.exp (1 / δ) < (p : ℝ))
  have hsmall : ∑ p ∈ Pf.filter (fun p : ℕ => p ≤ 3), (p : ℝ) ^ (-1 - δ) ≤ 2 := by
    have hsub : Pf.filter (fun p : ℕ => p ≤ 3) ⊆ {2, 3} := by
      intro p hp
      simp only [Pf, Finset.mem_filter] at hp
      have := (hP p hp.1.1).two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc _ ≤ ∑ p ∈ Pf.filter (fun p : ℕ => p ≤ 3), (1 : ℝ) :=
          Finset.sum_le_sum fun p hp => by
            have hp1 : (1 : ℝ) ≤ p := by
              simp only [Pf, Finset.mem_filter] at hp
              exact_mod_cast (hP p hp.1.1).one_lt.le
            exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      _ = (Pf.filter (fun p : ℕ => p ≤ 3)).card := by simp
      _ ≤ 2 := by
          have h := Finset.card_le_card hsub
          rw [Finset.card_pair (by norm_num)] at h
          exact_mod_cast h
  have hbig : ∑ p ∈ Pf.filter (fun p : ℕ => ¬ p ≤ 3), (p : ℝ) ^ (-1 - δ) ≤ Real.log 2 + C := by
    set Q := Pf.filter (fun p : ℕ => ¬ p ≤ 3)
    have hQ : ∀ p ∈ Q, p.Prime ∧ D ^ θ < (p : ℝ) := by
      intro p hp
      simp only [Q, Pf, Finset.mem_filter] at hp
      refine ⟨hP p hp.1.1, ?_⟩
      have hp3 : (3 : ℝ) < p := by exact_mod_cast (show 3 < p by omega)
      rcases le_total 1 (δ * Real.log 3) with h1 | h1
      · have : θ = δ * Real.log 3 := max_eq_right h1
        rw [hDθ, this, mul_div_cancel_left₀ _ hδ.ne', Real.exp_log (by norm_num)]
        exact hp3
      · have : θ = 1 := max_eq_left h1
        rw [this, Real.rpow_one]
        exact hp.1.2
    calc ∑ p ∈ Q, (p : ℝ) ^ (-1 - δ)
        = ∑ q ∈ Q.subtype (fun p : ℕ => p.Prime ∧ D ^ θ < (p : ℝ)), ((q : ℕ) : ℝ) ^ (-1 - δ) :=
          (Finset.sum_subtype_of_mem (f := fun p : ℕ => (p : ℝ) ^ (-1 - δ)) hQ).symm
      _ ≤ ∑' q : {p : ℕ // p.Prime ∧ D ^ θ < (p : ℝ)}, ((q : ℕ) : ℝ) ^ (-1 - δ) :=
          hsum.sum_le_tsum _ (fun q _ => by positivity)
      _ ≤ Real.log (1 + (1 * θ)⁻¹) + C := hbound
      _ ≤ Real.log 2 + C := by
          gcongr
          rw [one_mul]
          have : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθ1
          linarith
  linarith [le_abs_self C]

/-- `δ ∑_{p ≤ e^{1/δ}} log p / p` is bounded by an absolute constant. -/
private theorem small_range_log_sum_le {δ : ℝ} (hδ : 0 < δ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPx : ∀ p ∈ P, (p : ℝ) ≤ Real.exp (1 / δ)) :
    δ * ∑ p ∈ P, Real.log p / p ≤ 1 + (Real.log 4 + 4) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ (Real.log 4 + 4) / Real.log 2 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  rcases P.eq_empty_or_nonempty with hPe | ⟨p₀, hp₀⟩
  · simp only [hPe, Finset.sum_empty, mul_zero]; linarith
  have hY2 : (2 : ℝ) ≤ Real.exp (1 / δ) :=
    le_trans (by exact_mod_cast (hP p₀ hp₀).two_le) (hPx p₀ hp₀)
  have hδ2 : δ ≤ 1 / Real.log 2 := by
    have := Real.log_le_log (by norm_num) hY2
    rw [Real.log_exp] at this
    rw [le_div_iff₀ hl2]
    rw [le_div_iff₀ hδ] at this
    linarith
  have hsum := (sum_le_primesUpTo P hP hPx (fun p => Real.log p / p)
    (fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))).trans
    (mertens_first_le (le_trans (by norm_num) hY2))
  rw [Real.log_exp] at hsum
  have hs0 : 0 ≤ ∑ p ∈ P, Real.log p / p :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  calc δ * ∑ p ∈ P, Real.log p / p ≤ δ * (1 / δ + (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_left hsum hδ.le
    _ = 1 + δ * (Real.log 4 + 4) := by field_simp
    _ ≤ 1 + (1 / Real.log 2) * (Real.log 4 + 4) := by
        have : 0 < Real.log 4 + 4 := by have := Real.log_pos (show (1:ℝ) < 4 by norm_num); linarith
        nlinarith
    _ = 1 + (Real.log 4 + 4) / Real.log 2 := by ring

/-- `∑_p p^{-1} (p^{-δ} - p^{-2δ})` is bounded by an absolute constant. -/
private theorem prime_sum_diff_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) →
      ∑ p ∈ P, (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) ≤ K := by
  classical
  obtain ⟨KT, hKT0, hKT⟩ := prime_tail_finite
  have hK : 0 ≤ (Real.log 4 + 4) / Real.log 2 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨1 + (Real.log 4 + 4) / Real.log 2 + KT, by positivity, fun δ hδ P hP => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => Real.exp (1 / δ) < (p : ℝ))]
  have hterm : ∀ p ∈ P, (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) ≤ (p : ℝ) ^ (-1 - δ) ∧
      (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) ≤ δ * (Real.log p / p) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have h2 : (p : ℝ) ^ (-(2 * δ)) = (p : ℝ) ^ (-δ) * (p : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hp0]; ring_nf
    have ha0 : 0 ≤ (p : ℝ) ^ (-δ) := by positivity
    have ha1 : (p : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hP p hp).one_lt.le) (by linarith)
    have hlow : 1 - δ * Real.log p ≤ (p : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos hp0]
      have := Real.add_one_le_exp (Real.log p * -δ); linarith
    constructor
    · rw [show (-1 - δ) = -1 + -δ by ring, Real.rpow_add hp0, Real.rpow_neg_one, h2]
      have : (p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ) * (p : ℝ) ^ (-δ) ≤ (p : ℝ) ^ (-δ) := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · rw [h2, div_eq_mul_inv]
      have : (p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ) * (p : ℝ) ^ (-δ) ≤ δ * Real.log p := by nlinarith
      nlinarith [inv_pos.mpr hp0]
  have hbig := hKT δ hδ P hP
  have h1 : ∑ p ∈ P.filter (fun p : ℕ => Real.exp (1 / δ) < (p : ℝ)),
      (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) ≤ KT :=
    (Finset.sum_le_sum fun p hp => (hterm p (Finset.mem_filter.mp hp).1).1).trans hbig
  have h2 : ∑ p ∈ P.filter (fun p : ℕ => ¬ Real.exp (1 / δ) < (p : ℝ)),
      (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) ≤ 1 + (Real.log 4 + 4) / Real.log 2 := by
    refine (Finset.sum_le_sum fun p hp => (hterm p (Finset.mem_filter.mp hp).1).2).trans ?_
    rw [← Finset.mul_sum]
    exact small_range_log_sum_le hδ _ (fun p hp => hP p (Finset.mem_filter.mp hp).1)
      (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  linarith

/-- `∑_p p^{-1-δ} min(1, h log p) ≤ K + log(1 + h/δ)`, with an absolute `K`. -/
private theorem prime_sum_min_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ h : ℝ, 0 < δ → 0 ≤ h →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ p ∈ P, (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ K + Real.log (1 + h / δ) := by
  classical
  obtain ⟨KT, hKT0, hKT⟩ := prime_tail_finite
  obtain ⟨C₂, hC₂0, hC₂⟩ := mertens_second
  have hK : 0 ≤ (Real.log 4 + 4) / Real.log 2 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨1 + (Real.log 4 + 4) / Real.log 2 + KT + 2 * C₂, by positivity,
    fun δ h hδ hh P hP => ?_⟩
  have hlog1 : 0 ≤ Real.log (1 + h / δ) :=
    Real.log_nonneg (by have := div_nonneg hh hδ.le; linarith)
  have hg0 : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) := fun p =>
    mul_nonneg (by positivity) (le_min zero_le_one (mul_nonneg hh (Real.log_natCast_nonneg p)))
  rcases hh.eq_or_lt with hh0 | hhpos
  · subst hh0
    simp only [zero_mul, min_eq_right (zero_le_one : (0:ℝ) ≤ 1), mul_zero, Finset.sum_const_zero]
    positivity
  set X := Real.exp (1 / h)
  set Y := Real.exp (1 / δ)
  have hp1 : ∀ p ∈ P, (1 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hP p hp).one_lt.le
  -- split into p ≤ X, X < p ≤ Y and p > max X Y
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ X)]
  rw [← Finset.sum_filter_add_sum_filter_not (P.filter fun p : ℕ => ¬ (p : ℝ) ≤ X)
    (fun p : ℕ => (p : ℝ) ≤ Y)]
  -- the first range
  have hA : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ X), (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p)
      ≤ 1 + (Real.log 4 + 4) / Real.log 2 := by
    have hle : ∀ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ X),
        (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ h * (Real.log p / p) := by
      intro p hp
      have hpp := hp1 p (Finset.mem_filter.mp hp).1
      have hp0 : (0 : ℝ) < p := by linarith
      have hpow : (p : ℝ) ^ (-1 - δ) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hpp (by linarith)
      have hm : min 1 (h * Real.log p) ≤ h * Real.log p := min_le_right _ _
      have hm0 : 0 ≤ min 1 (h * Real.log p) := le_min zero_le_one
        (mul_nonneg hh (Real.log_nonneg hpp))
      calc (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ (p : ℝ)⁻¹ * (h * Real.log p) :=
            mul_le_mul hpow hm hm0 (by positivity)
        _ = h * (Real.log p / p) := by ring
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    exact small_range_log_sum_le hhpos _ (fun p hp => hP p (Finset.mem_filter.mp hp).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  -- the last range
  have hC : ∑ p ∈ (P.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y),
      (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ KT := by
    set Q := (P.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y)
    have hQ : ∀ p ∈ Q, p ∈ P.filter (fun p : ℕ => Real.exp (1 / δ) < (p : ℝ)) := by
      intro p hp
      simp only [Q, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, lt_of_not_ge hp.2⟩
    refine le_trans ?_ (hKT δ hδ P hP)
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hQ
      (fun p _ _ => by positivity))
    have hm : min 1 (h * Real.log p) ≤ 1 := min_le_left _ _
    have : (0 : ℝ) ≤ (p : ℝ) ^ (-1 - δ) := by positivity
    nlinarith
  -- the middle range
  have hB : ∑ p ∈ (P.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).filter (fun p : ℕ => (p : ℝ) ≤ Y),
      (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ 2 * C₂ + Real.log (1 + h / δ) := by
    set Q := (P.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).filter (fun p : ℕ => (p : ℝ) ≤ Y)
    have hle : ∀ p ∈ Q, (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ 1 / p := by
      intro p hp
      have hpp := hp1 p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hpow : (p : ℝ) ^ (-1 - δ) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hpp (by linarith)
      have hm : min 1 (h * Real.log p) ≤ 1 := min_le_left _ _
      have hm0 : 0 ≤ min 1 (h * Real.log p) := le_min zero_le_one
        (mul_nonneg hh (Real.log_nonneg hpp))
      calc (p : ℝ) ^ (-1 - δ) * min 1 (h * Real.log p) ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul hpow hm hm0 (by positivity)
        _ = 1 / p := by ring
    refine (Finset.sum_le_sum hle).trans ?_
    rcases Q.eq_empty_or_nonempty with hQe | ⟨p₀, hp₀⟩
    · rw [hQe, Finset.sum_empty]; linarith
    have hp₀' := Finset.mem_filter.mp hp₀
    have hY2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (hP p₀
      (Finset.mem_filter.mp hp₀'.1).1).two_le) hp₀'.2
    have hlY : Real.log (Real.log Y) = Real.log (1 / δ) := by simp only [Y, Real.log_exp]
    have hQP : Q ⊆ primesUpTo Y := fun p hp => mem_primesUpTo
      (hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) (Finset.mem_filter.mp hp).2
    have hupper := (hC₂ Y hY2)
    rw [hlY] at hupper
    by_cases hX2 : (2 : ℝ) ≤ X
    · -- both thresholds at least two
      have hQdiff : Q ⊆ primesUpTo Y \ primesUpTo X := by
        intro p hp
        refine Finset.mem_sdiff.mpr ⟨hQP hp, fun hpX => ?_⟩
        have := (le_of_mem_primesUpTo hpX).2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 this
      have hXY : primesUpTo X ⊆ primesUpTo Y := by
        intro p hp
        have hpX := le_of_mem_primesUpTo hp
        refine mem_primesUpTo hpX.1 (hpX.2.trans ?_)
        have hq := Finset.mem_filter.mp hp₀
        have hq1 := Finset.mem_filter.mp hq.1
        linarith [lt_of_not_ge hq1.2]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hQdiff
        (fun p _ _ => by positivity : ∀ p ∈ primesUpTo Y \ primesUpTo X, p ∉ Q → (0:ℝ) ≤ 1 / p)
      rw [Finset.sum_sdiff_eq_sub hXY] at hsub
      have hlower := hC₂ X hX2
      have hlX : Real.log (Real.log X) = Real.log (1 / h) := by simp only [X, Real.log_exp]
      rw [hlX] at hlower
      have hlog_eq : Real.log (1 / δ) - Real.log (1 / h) = Real.log (h / δ) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      have hmono : Real.log (h / δ) ≤ Real.log (1 + h / δ) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith [(abs_le.mp hupper).2, (abs_le.mp hlower).1]
    · -- `X < 2`: every prime exceeds `X`
      push Not at hX2
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hQP
        (fun p _ _ => by positivity : ∀ p ∈ primesUpTo Y, p ∉ Q → (0:ℝ) ≤ 1 / p)
      have hh2 : 1 / h < Real.log 2 := by
        have := Real.log_lt_log (Real.exp_pos _) hX2
        rwa [Real.log_exp] at this
      have hmono : Real.log (1 / δ) ≤ Real.log (1 + h / δ) := by
        apply Real.log_le_log (by positivity)
        have hl2 : Real.log 2 < 1 := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
          have h2 : Real.log 2 ≠ 1 := by
            intro he
            have := Real.exp_log (show (0:ℝ) < 2 by norm_num)
            rw [he] at this
            have := Real.exp_one_gt_d9
            linarith
          exact lt_of_le_of_ne (by linarith) h2
        have : 1 / δ = (h / δ) * (1 / h) := by field_simp
        rw [this]
        have hhd : 0 ≤ h / δ := by positivity
        nlinarith
      linarith [(abs_le.mp hupper).2]
  linarith

/-! ### The local estimate of the auxiliary ratio -/

private theorem norm_exp_I_sub_one_le (φ : ℝ) :
    ‖Complex.exp (((φ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ min 2 |φ| := by
  have h := exp_neg_mul_sub_le (L := 1) (c := 0) zero_le_one (s₁ := ((-φ : ℝ) : ℂ) * Complex.I)
    (s₂ := 0) (by simp) (by simp)
  simp only [Complex.ofReal_one, neg_mul, one_mul, mul_zero, Complex.exp_zero,
    Real.exp_zero, sub_zero] at h
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h
  simpa [Complex.ofReal_neg] using h

/-- The pointwise local estimate of the auxiliary ratio. -/
private theorem aux_local_bound {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖((p : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I))) ^ 2 -
        ((p : ℂ) ^ (-(((1 / 2 + δ : ℝ)) : ℂ))) ^ 2‖ +
      8 * ‖(p : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) -
        (p : ℂ) ^ (-(((1 / 2 + δ : ℝ)) : ℂ))‖ ^ 2 ≤
      9 * ((p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ)))) +
        34 * ((p : ℝ) ^ (-1 - δ) * min 1 (|t| * Real.log p)) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set L := Real.log p
  have hL : 0 ≤ L := Real.log_nonneg hp1
  set φ := L * t
  set q := (p : ℝ) ^ (-(δ / 2))
  set P2 := (p : ℝ) ^ (-(1 / 2 + δ / 2))
  set e := Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hP20 : 0 < P2 := by positivity
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  have hx : (p : ℂ) ^ (-(((1 / 2 + δ : ℝ)) : ℂ)) = ((P2 * q : ℝ) : ℂ) := by
    rw [hcast, show -(((1 / 2 + δ : ℝ)) : ℂ) = (((-(1 / 2 + δ)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpR.le]
    congr 1
    simp only [P2, q]
    rw [← Real.rpow_add hpR]; congr 1; ring
  have hy : (p : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) = (P2 : ℂ) * e := by
    rw [show -((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) =
      (((-(1 / 2 + δ / 2)) : ℝ) : ℂ) + (-(t : ℂ) * Complex.I) by push_cast; ring,
      Complex.cpow_add _ _ hpC]
    congr 1
    · rw [hcast, ← Complex.ofReal_cpow hpR.le]
    · rw [natCast_cpow_eq_exp hp0]
      congr 1
      push_cast
      simp only [φ, L]
      push_cast
      ring
  have hP2sq : P2 ^ 2 = (p : ℝ) ^ (-1 - δ) := by
    simp only [P2]; rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]; congr 1; push_cast; ring
  have hqsq : q ^ 2 = (p : ℝ) ^ (-δ) := by
    simp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]; congr 1; push_cast; ring
  have hdiff : (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ))) =
      (p : ℝ) ^ (-1 - δ) * (1 - q ^ 2) := by
    rw [hqsq, mul_sub, mul_sub, mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hpR,
      ← Real.rpow_add hpR, ← Real.rpow_add hpR]
    ring_nf
  have he1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- the square difference
  have hA : ‖((P2 : ℂ) * e) ^ 2 - ((P2 * q : ℝ) : ℂ) ^ 2‖ ≤
      (p : ℝ) ^ (-1 - δ) * (min 2 (2 * |φ|) + (1 - q ^ 2)) := by
    have hfac : ((P2 : ℂ) * e) ^ 2 - ((P2 * q : ℝ) : ℂ) ^ 2 =
        ((P2 ^ 2 : ℝ) : ℂ) * ((e ^ 2 - 1) + ((1 - q ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hP2sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_add_le _ _).trans ?_
    have he2 : e ^ 2 = Complex.exp ((((-2 * φ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h1 := norm_exp_I_sub_one_le (-2 * φ)
    rw [← he2] at h1
    rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    have : |(-2 * φ)| = 2 * |φ| := by rw [abs_mul]; norm_num
    rw [this] at h1
    linarith
  -- the squared difference
  have hB : ‖(P2 : ℂ) * e - ((P2 * q : ℝ) : ℂ)‖ ^ 2 ≤
      (p : ℝ) ^ (-1 - δ) * ((1 - q ^ 2) + 2 * (1 - Real.cos φ)) := by
    have hfac : (P2 : ℂ) * e - ((P2 * q : ℝ) : ℂ) = (P2 : ℂ) * (e - (q : ℂ)) := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP20.le, mul_pow, hP2sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (e - (q : ℂ)).re = Real.cos φ - q := by
      simp only [e, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Real.cos_neg]
    have him : (e - (q : ℂ)).im = -Real.sin φ := by
      simp only [e, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, Real.sin_neg,
        sub_zero]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq φ
    have hcos1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    nlinarith
  rw [hx, hy, hdiff]
  have hcos : 2 * (1 - Real.cos φ) ≤ min 4 (φ ^ 2) := by
    refine le_min ?_ ?_
    · linarith [Real.neg_one_le_cos φ]
    · linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
  have hφ : |φ| = |t| * L := by
    simp only [φ]; rw [abs_mul, abs_of_nonneg hL, mul_comm]
  have hmin : min 2 (2 * |φ|) + 8 * min 4 (φ ^ 2) ≤ 34 * min 1 (|t| * Real.log p) := by
    rw [← hφ]
    have hφ0 := abs_nonneg φ
    have hsq : φ ^ 2 = |φ| ^ 2 := (sq_abs φ).symm
    rw [hsq]
    rcases le_total |φ| 1 with h1 | h1
    · rw [min_eq_right h1]
      have : min 2 (2 * |φ|) ≤ 2 * |φ| := min_le_right _ _
      have : min 4 (|φ| ^ 2) ≤ |φ| ^ 2 := min_le_right _ _
      nlinarith
    · rw [min_eq_left h1]
      have : min 2 (2 * |φ|) ≤ 2 := min_le_left _ _
      have : min 4 (|φ| ^ 2) ≤ 4 := min_le_left _ _
      linarith
  have hpow0 : 0 ≤ (p : ℝ) ^ (-1 - δ) := by positivity
  have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcos hpow0, mul_le_mul_of_nonneg_left hmin hpow0]

/-! ### Ratios of finite Euler products -/

/-- Finite full-ratio norm: for fixed `f`, class state `eta` and `r ≥ 1` there is `C = C_{f,r}`
such that for `κ ∈ (0, 1/4]`, complex `s₁, s₂` with `Re s₁, Re s₂ ≥ 1/2 + κ`, every
finite set `H` of primes outside `S` and either law `ν`,
`‖L_H(s₁)/L_H(s₂)‖_{r,ν} ≤ C (1 + |s₁ - s₂|/κ)^{4 + 16 r}`. -/
theorem finiteEuler_ratio_modelNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Finset ℕ), (∀ p ∈ H, p.Prime ∧ p ∉ badPrimes f) →
      ∀ (κ : ℝ) (s₁ s₂ : ℂ), 0 < κ → κ ≤ 1 / 4 → 1 / 2 + κ ≤ s₁.re → 1 / 2 + κ ≤ s₂.re →
        ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
          ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
            modelNorm nu (badPrimes f) eta hnu heta r
                (fun xi : ℕ → ℂ =>
                  finiteEuler f (badPrimes f) H eta xi s₁ / finiteEuler f (badPrimes
                      f) H eta xi s₂) ≤
              C * (1 + ‖s₁ - s₂‖ / κ) ^ (4 + 16 * r) := by
  classical
  obtain ⟨Cl, hCl0, hCl⟩ := localRatio_log_moment_le hRP f hr
  have hr0 : 0 < r := by linarith
  have hSp : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set S := badPrimes f
  set ζ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hζs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨(64 : ℝ) ^ (S.card + 2) * Real.exp (Cl / r * ζ) *
      Real.exp ((2 + 8 * r) * (2 * Real.log (3 / 2))), by positivity,
    fun H hH κ s₁ s₂ hκ hκ' h₁ h₂ nu hν hnu => ?_⟩
  have h₁' : 1 / 2 ≤ s₁.re := by linarith
  have h₂' : 1 / 2 ≤ s₂.re := by linarith
  set g : ℕ → (ℕ → ℂ) → ℂ := fun p ξ =>
    (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s₂)) /
      (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s₁)) with hgdef
  set cS := fixedEulerFactor f S eta s₁ / fixedEulerFactor f S eta s₂
  have hF : (fun xi : ℕ → ℂ =>
      finiteEuler f S H eta xi s₁ / finiteEuler f S H eta xi s₂) =
      fun ξ => cS * ∏ p ∈ H, g p ξ := by
    funext ξ
    simp only [finiteEuler, finiteGoodEuler, cS, hgdef]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun p _ => inv_div_inv _ _
  rw [hF, modelNorm_const_mul hr0.ne']
  -- the fixed factor
  have hcS : ‖cS‖ ≤ (64 : ℝ) ^ S.card := by
    have : cS = ∏ p ∈ S, (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s₂)) /
        (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s₁)) := by
      simp only [cS, fixedEulerFactor]
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p _ => inv_div_inv _ _
    rw [this, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hη : ‖eta p‖ ≤ 1 := by
      rcases heta p hp with h | h | h <;> rw [h] <;> simp
    exact norm_eval_div_eval_reciprocalLocalPolynomial_le hRP f (hSp p hp)
        (norm_state_mul_cpow_le (hSp p hp) hη h₂')
      (norm_state_mul_cpow_le (hSp p hp) hη h₁')
  -- the good primes
  have hgdep : ∀ p, DependsOnFin {p} (g p) := fun p ξ ξ' hξ => by
    simp only [hgdef, hξ p (Finset.mem_singleton_self p)]
  rw [modelNorm_prod_single H g hgdep r,
    ← Finset.prod_filter_mul_prod_filter_not H (fun p => p < 5)]
  set m : ℕ → ℝ := fun p => modelNorm nu S eta hnu heta r (g p)
  have hm0 : ∀ p, 0 ≤ m p := fun p => modelNorm_nonneg _ _
  -- small primes
  have hsmall : ∏ p ∈ H.filter (fun p => p < 5), m p ≤ (64 : ℝ) ^ 2 := by
    have hle : ∀ p ∈ H.filter (fun p => p < 5), m p ≤ 64 := by
      intro p hp
      have hpH := (Finset.mem_filter.mp hp).1
      have hpp := (hH p hpH).1
      calc m p ≤ modelNorm nu S eta hnu heta r (fun _ => (64 : ℂ)) := by
            refine modelNorm_mono_ae hr0.le (integrable_const _)
              (Filter.Eventually.of_forall fun ω => ?_)
            have hb := norm_eval_div_eval_reciprocalLocalPolynomial_le hRP f hpp
              (norm_state_mul_cpow_le hpp (norm_decodePrimeState_le_one ω p) h₂')
              (norm_state_mul_cpow_le hpp (norm_decodePrimeState_le_one ω p) h₁')
            simpa [hgdef] using hb
        _ = 64 := by rw [modelNorm_const hr0.ne']; norm_num
    have hcard : (H.filter (fun p => p < 5)).card ≤ 2 := by
      have hsub : H.filter (fun p => p < 5) ⊆ {2, 3} := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpp := (hH p hp'.1).1
        have h2 := hpp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (by decide)
    calc ∏ p ∈ H.filter (fun p => p < 5), m p
        ≤ ∏ p ∈ H.filter (fun p => p < 5), (64 : ℝ) := Finset.prod_le_prod₀ (fun p _ => hm0 p) hle
      _ = (64 : ℝ) ^ (H.filter (fun p => p < 5)).card := Finset.prod_const _
      _ ≤ (64 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
  -- large primes
  set h := ‖s₁ - s₂‖
  set w : ℕ → ℝ := fun p => (p : ℝ) ^ (-1 - 2 * κ) * min 1 (h * Real.log p)
  set B := H.filter (fun p => ¬ p < 5)
  have hbig : ∀ p ∈ B, m p ≤ Real.exp ((2 + 8 * r) * w p + Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have hpH := (Finset.mem_filter.mp hp).1
    have hp5 : 5 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
    have hpp := (hH p hpH).1
    have hlog := hCl nu hν eta hnu heta p hpp hp5 (hH p hpH).2 s₁ s₂ _ _ h₁' h₂' rfl rfl
    obtain ⟨hd1, hd2⟩ := local_difference_bounds hpp h₁ h₂
    set I := ∫ ω, ‖(reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s₂)) /
        (reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s₁))‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta)
    have hmI : m p = I ^ (1 / r) := rfl
    have hI0 : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hexp_bound : r * ‖((p : ℂ) ^ (-s₁)) ^ 2 - ((p : ℂ) ^ (-s₂)) ^ 2‖ +
        2 * r ^ 2 * ‖(p : ℂ) ^ (-s₁) - (p : ℂ) ^ (-s₂)‖ ^ 2 + Cl * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        r * ((2 + 8 * r) * w p + Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have : r * (Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ))) = Cl * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        field_simp
      nlinarith
    rw [hmI]
    rcases hI0.eq_or_lt with hI | hI
    · rw [← hI, Real.zero_rpow (by positivity)]; exact (Real.exp_pos _).le
    · have hIle : I ≤ Real.exp (r * ((2 + 8 * r) * w p + Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        rw [← Real.log_le_iff_le_exp hI]; exact hlog.trans hexp_bound
      calc I ^ (1 / r)
          ≤ (Real.exp (r * ((2 + 8 * r) * w p + Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ))))) ^ (1 / r) :=
            Real.rpow_le_rpow hI0 hIle (by positivity)
        _ = _ := by rw [← Real.exp_mul]; congr 1; field_simp
  have hBprod : ∏ p ∈ B, m p ≤
      Real.exp ((2 + 8 * r) * ∑ p ∈ B, w p + Cl / r * ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc ∏ p ∈ B, m p ≤ ∏ p ∈ B,
          Real.exp ((2 + 8 * r) * w p + Cl / r * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun p _ => hm0 p) hbig
      _ = _ := by rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  -- the two prime sums
  have hwsum : ∑ p ∈ B, w p ≤ 2 * Real.log (3 / 2) + 2 * Real.log (1 + h / κ) := by
    have hw0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-1 - 2 * κ) * min 1 (h * Real.log n) := by
      intro n
      refine mul_nonneg (by positivity) (le_min zero_le_one (mul_nonneg (norm_nonneg _) ?_))
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast h0)
    have hsumm : Summable (fun q : {p : ℕ // p.Prime} =>
        ((q : ℕ) : ℝ) ^ (-1 - 2 * κ) * min 1 (h * Real.log (q : ℕ))) := by
      have hN : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - 2 * κ)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      refine Summable.of_nonneg_of_le (fun q => hw0 q) (fun q => ?_)
        (hN.comp_injective Subtype.val_injective)
      have : min 1 (h * Real.log (q : ℕ)) ≤ 1 := min_le_left _ _
      have h0 : (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (-1 - 2 * κ) := by positivity
      simp only [Function.comp]
      nlinarith
    have hbound := primeDifference_sum_le (a := 2 * κ) (h := h) (by linarith) (by linarith)
      (norm_nonneg _)
    have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hH p (Finset.mem_filter.mp hp).1).1
    calc ∑ p ∈ B, w p = ∑ q ∈ B.subtype Nat.Prime,
          ((q : ℕ) : ℝ) ^ (-1 - 2 * κ) * min 1 (h * Real.log (q : ℕ)) :=
          (Finset.sum_subtype_of_mem (f := w) hBp).symm
      _ ≤ ∑' q : {p : ℕ // p.Prime},
          ((q : ℕ) : ℝ) ^ (-1 - 2 * κ) * min 1 (h * Real.log (q : ℕ)) :=
          hsumm.sum_le_tsum _ (fun q _ => hw0 q)
      _ ≤ 2 * Real.log (3 / 2) + 2 * Real.log (1 + 2 * h / (2 * κ)) := hbound
      _ = _ := by rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hζB : ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ζ :=
    hζs.sum_le_tsum _ (fun n _ => by positivity)
  have hhk : 0 < 1 + h / κ := by have := div_nonneg (norm_nonneg (s₁ - s₂)) hκ.le; linarith
  have hpow : Real.exp ((2 + 8 * r) * (2 * Real.log (1 + h / κ))) = (1 + h / κ) ^ (4 + 16 * r) := by
    rw [Real.rpow_def_of_pos hhk]; congr 1; ring
  have hCr : 0 ≤ Cl / r := by positivity
  calc ‖cS‖ * ((∏ p ∈ H.filter (fun p => p < 5), m p) * ∏ p ∈ B, m p)
      ≤ (64 : ℝ) ^ S.card * ((64 : ℝ) ^ 2 *
          Real.exp ((2 + 8 * r) * ∑ p ∈ B, w p + Cl / r * ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul hcS (mul_le_mul hsmall hBprod (Finset.prod_nonneg fun p _ => hm0 p)
          (by positivity))
          (mul_nonneg (Finset.prod_nonneg fun p _ => hm0 p) (Finset.prod_nonneg fun p _ => hm0 p))
          (by positivity)
    _ ≤ (64 : ℝ) ^ S.card * ((64 : ℝ) ^ 2 *
          Real.exp ((2 + 8 * r) * (2 * Real.log (3 / 2) + 2 * Real.log (1 + h / κ)) +
            Cl / r * ζ)) := by
        gcongr
    _ = (64 : ℝ) ^ (S.card + 2) * Real.exp (Cl / r * ζ) *
          Real.exp ((2 + 8 * r) * (2 * Real.log (3 / 2))) *
          Real.exp ((2 + 8 * r) * (2 * Real.log (1 + h / κ))) := by
        rw [mul_add, Real.exp_add, Real.exp_add, pow_add]
        ring
    _ = _ := by rw [hpow]

/-- Fourth norm for the auxiliary ratio: for fixed `f` and class state `eta` there is `C = C_f`
such that for every `δ > 0`, real `t`, every prefix bound `z` (the prefix is the set of primes
`p ≤ z`, `p ∉ S`) and either law `ν`,
`‖Q_{≤z}(σ) / Q_{≤z}(1/2 + δ/2 + it)‖_{4,ν} ≤ C (1 + |t|/δ)^{34}`, with `σ = 1/2 + δ`. -/
theorem smallReciprocalProduct_ratio_modelNorm_le (hRP : RamanujanPetersson)
    (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ t z : ℝ), 0 < δ →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
          modelNorm nu (badPrimes f) eta hnu heta 4
              (fun xi : ℕ → ℂ =>
                smallReciprocalProduct f (badPrimes f) xi (((1 / 2 + δ : ℝ)) : ℂ) z /
                  smallReciprocalProduct f (badPrimes f) xi
                    ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) z) ≤
            C * (1 + |t| / δ) ^ (34 : ℕ) := by
  classical
  obtain ⟨Cl, hCl0, hCl⟩ := localRatio_log_moment_le hRP f (r := 4) (by norm_num)
  obtain ⟨KF, hKF0, hKF⟩ := prime_sum_diff_le
  obtain ⟨KE, hKE0, hKE⟩ := prime_sum_min_le
  set S := badPrimes f
  set ζ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hζs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨(64 : ℝ) ^ 2 * Real.exp (9 * KF + 34 * KE + Cl / 4 * ζ), by positivity,
    fun δ t z hδ nu hν hnu => ?_⟩
  set s₁ : ℂ := (((1 / 2 + δ : ℝ)) : ℂ)
  set s₂ : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I
  have hs₁ : 1 / 2 ≤ s₁.re := by simp only [s₁, Complex.ofReal_re]; linarith
  have hs₂ : 1 / 2 ≤ s₂.re := by
    simp only [s₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, add_zero]
    linarith
  set P := (Finset.range (Nat.floor z + 1)).filter (fun p => p.Prime ∧ p ∉ S ∧ (p : ℝ) ≤ z)
  have hPp : ∀ p ∈ P, p.Prime ∧ p ∉ S := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩
  set g : ℕ → (ℕ → ℂ) → ℂ := fun p ξ =>
    (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s₁)) /
      (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s₂)) with hgdef
  have hF : (fun xi : ℕ → ℂ => smallReciprocalProduct f S xi s₁ z /
      smallReciprocalProduct f S xi s₂ z) = fun ξ => ∏ p ∈ P, g p ξ := by
    funext ξ
    simp only [smallReciprocalProduct, hgdef]
    rw [← Finset.prod_div_distrib]
  rw [hF]
  have hgdep : ∀ p, DependsOnFin {p} (g p) := fun p ξ ξ' hξ => by
    simp only [hgdef, hξ p (Finset.mem_singleton_self p)]
  rw [modelNorm_prod_single P g hgdep 4, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p <
      5)]
  set m : ℕ → ℝ := fun p => modelNorm nu S eta hnu heta 4 (g p)
  have hm0 : ∀ p, 0 ≤ m p := fun p => modelNorm_nonneg _ _
  -- small primes
  have hsmall : ∏ p ∈ P.filter (fun p => p < 5), m p ≤ (64 : ℝ) ^ 2 := by
    have hle : ∀ p ∈ P.filter (fun p => p < 5), m p ≤ 64 := by
      intro p hp
      have hpp := (hPp p (Finset.mem_filter.mp hp).1).1
      calc m p ≤ modelNorm nu S eta hnu heta 4 (fun _ => (64 : ℂ)) := by
            refine modelNorm_mono_ae (by norm_num) (integrable_const _)
              (Filter.Eventually.of_forall fun ω => ?_)
            have hb := norm_eval_div_eval_reciprocalLocalPolynomial_le hRP f hpp
              (norm_state_mul_cpow_le hpp (norm_decodePrimeState_le_one ω p) hs₁)
              (norm_state_mul_cpow_le hpp (norm_decodePrimeState_le_one ω p) hs₂)
            simpa [hgdef] using hb
        _ = 64 := by rw [modelNorm_const (by norm_num)]; norm_num
    have hcard : (P.filter (fun p => p < 5)).card ≤ 2 := by
      have hsub : P.filter (fun p => p < 5) ⊆ {2, 3} := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpp := (hPp p hp'.1).1
        have h2 := hpp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h := Finset.card_le_card hsub
      rw [Finset.card_pair (by norm_num)] at h
      exact h
    calc ∏ p ∈ P.filter (fun p => p < 5), m p
        ≤ ∏ p ∈ P.filter (fun p => p < 5), (64 : ℝ) := Finset.prod_le_prod₀ (fun p _ => hm0 p) hle
      _ = (64 : ℝ) ^ (P.filter (fun p => p < 5)).card := Finset.prod_const _
      _ ≤ (64 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
  -- large primes
  set B := P.filter (fun p => ¬ p < 5)
  set d : ℕ → ℝ := fun p => (p : ℝ)⁻¹ * ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-(2 * δ)))
  set w : ℕ → ℝ := fun p => (p : ℝ) ^ (-1 - δ) * min 1 (|t| * Real.log p)
  have hbig : ∀ p ∈ B, m p ≤ Real.exp (9 * d p + 34 * w p + Cl / 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have hpB := Finset.mem_filter.mp hp
    have hp5 : 5 ≤ p := by omega
    have hpp := (hPp p hpB.1).1
    have hlog := hCl nu hν eta hnu heta p hpp hp5 (hPp p hpB.1).2 s₂ s₁ _ _ hs₂ hs₁ rfl rfl
    have hloc := aux_local_bound hpp hδ t
    set I := ∫ ω, ‖(reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s₁)) /
        (reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s₂))‖ ^ (4 : ℝ)
        ∂(primeModelMeasure nu S eta hnu heta)
    have hmI : m p = I ^ (1 / (4 : ℝ)) := rfl
    have hI0 : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hexp_bound : (4 : ℝ) * ‖((p : ℂ) ^ (-s₂)) ^ 2 - ((p : ℂ) ^ (-s₁)) ^ 2‖ +
        2 * (4 : ℝ) ^ 2 * ‖(p : ℂ) ^ (-s₂) - (p : ℂ) ^ (-s₁)‖ ^ 2 +
          Cl * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        4 * (9 * d p + 34 * w p + Cl / 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
      simp only [s₁, s₂, d, w] at hloc ⊢
      nlinarith
    rw [hmI]
    rcases hI0.eq_or_lt with hI | hI
    · rw [← hI, Real.zero_rpow (by norm_num)]; exact (Real.exp_pos _).le
    · have hIle : I ≤ Real.exp (4 * (9 * d p + 34 * w p + Cl / 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        rw [← Real.log_le_iff_le_exp hI]; exact hlog.trans hexp_bound
      calc I ^ (1 / (4 : ℝ))
          ≤ (Real.exp (4 * (9 * d p + 34 * w p + Cl / 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))))) ^
              (1 / (4 : ℝ)) := Real.rpow_le_rpow hI0 hIle (by norm_num)
        _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hPp p (Finset.mem_filter.mp hp).1).1
  have hBprod : ∏ p ∈ B, m p ≤ Real.exp (9 * ∑ p ∈ B, d p + 34 * ∑ p ∈ B, w p +
      Cl / 4 * ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc ∏ p ∈ B, m p ≤ ∏ p ∈ B,
          Real.exp (9 * d p + 34 * w p + Cl / 4 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun p _ => hm0 p) hbig
      _ = _ := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum]
  have hdsum := hKF δ hδ B hBp
  have hwsum := hKE δ |t| hδ (abs_nonneg t) B hBp
  have hζB : ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ζ :=
    hζs.sum_le_tsum _ (fun n _ => by positivity)
  have hu : 0 < 1 + |t| / δ := by have := div_nonneg (abs_nonneg t) hδ.le; linarith
  have hpow : Real.exp (34 * Real.log (1 + |t| / δ)) = (1 + |t| / δ) ^ (34 : ℕ) := by
    rw [show (34 : ℝ) * Real.log (1 + |t| / δ) = ((34 : ℕ) : ℝ) * Real.log (1 + |t| / δ) by
      norm_num, Real.exp_nat_mul, Real.exp_log hu]
  have hCl4 : 0 ≤ Cl / 4 := by positivity
  calc (∏ p ∈ P.filter (fun p => p < 5), m p) * ∏ p ∈ B, m p
      ≤ (64 : ℝ) ^ 2 * Real.exp (9 * ∑ p ∈ B, d p + 34 * ∑ p ∈ B, w p +
          Cl / 4 * ∑ p ∈ B, (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul hsmall hBprod (Finset.prod_nonneg fun p _ => hm0 p) (by positivity)
    _ ≤ (64 : ℝ) ^ 2 * Real.exp (9 * KF + 34 * (KE + Real.log (1 + |t| / δ)) + Cl / 4 * ζ) := by
        gcongr
    _ = (64 : ℝ) ^ 2 * Real.exp (9 * KF + 34 * KE + Cl / 4 * ζ) *
          Real.exp (34 * Real.log (1 + |t| / δ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = _ := by rw [hpow]


end AnalyticRankExpDecay

end
