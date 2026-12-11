module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.PrimeModel.BandControls
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block moments: the block variance budget and the one-block Taylor error

The two estimates on a single block of primes of the prime model that the block polynomials
of `PrimeModel.EulerRatios` need. The variance budget bounds the prime-harmonic sum
`∑ λ_f(p)² / p` over a retained block `(z_{s-1}, z_s]` by `k_s / 1000`; it follows from Mertens'
theorem with a `1 / log` remainder, Ramanujan–Petersson (`λ_f(p)² ≤ 4`) and the growth of the
first block endpoint. The Taylor error compares `e^{bY}` with its degree-`k` Taylor polynomial for
the real linear form `Y = ∑_{p ∈ H} c_p Re ξ_p`, by the Lagrange remainder of `exp` and a
moment bound for `e^{|Y|}` under the product law of the coordinates.

## Main results

* `blockVariance_le`: the block variance budget `∑_{z_{s-1} < p ≤ z_s} λ_f(p)² / p ≤ k_s / 1000`
  for every retained block, once `D` is large.
* `oneBlock_taylor_error_le`: `𝔼 |e^{bY} E_k(-bY) - 1|^r ≤ 2 e^{-rk/2} b^{r(k+1)}` for
  `0 < b ≤ 1` and `r ∈ {2, 4, 8, 16}`, when `∑ c_p² ≤ k / 1000`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### The block variance budget -/

private lemma normalizedHeckeCoeff_sq_le_four (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p
    : ℕ}
    (hp : p.Prime) : (normalizedHeckeCoeff f p) ^ 2 ≤ 4 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have h := satakeAlpha_add_satakeBeta_eq f p
  have h2 : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ ≤ 2 := by
    rw [← h]; exact (norm_add_le _ _).trans (by linarith)
  have habs : |normalizedHeckeCoeff f p| ≤ 2 := by simpa using h2
  nlinarith [abs_nonneg (normalizedHeckeCoeff f p), sq_abs (normalizedHeckeCoeff f p)]

private lemma primeBudget_le_one : primeBudget ≤ 1 := by
  unfold primeBudget
  have h : Real.exp (-(minDegree : ℝ) / degreeGrowth) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    unfold degreeGrowth minDegree
    norm_num
  linarith

/-- `log z_s = ε₀ w_i L / k_s²`. -/
private lemma log_blockEndpoint {D : ℝ} (hD : 0 < D) (J i s : ℕ) :
    Real.log (blockEndpoint D J i s) =
      primeBudget * bandLower D J i / (blockDegree D s : ℝ) ^ 2 * logScale D := by
  unfold blockEndpoint logScale
  exact Real.log_rpow hD _

/-- For large `L`, the first block endpoint has `log z₀ ≥ M`, uniformly in the band data. -/
private lemma log_blockEndpoint_zero_large (M : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (D : ℝ) (J j i : ℕ), ModelBandData D J j i → L₀ ≤ logScale D →
      M ≤ Real.log (blockEndpoint D J i 0) := by
  set a : ℝ := degreeGrowth with ha
  have ha0 : 0 < a := by rw [ha]; unfold degreeGrowth; norm_num
  set c : ℝ := primeBudget / (4 * (8 * a + 1) ^ 2) with hc
  have hc0 : 0 < c := by rw [hc]; have := primeBudget_pos; positivity
  set T₀ : ℝ := max 1 (M / c) with hT₀
  refine ⟨T₀ ^ 8, one_le_pow₀ (le_max_left _ _), ?_⟩
  intro D J j i hband hL
  have hT1 : 1 ≤ T₀ := le_max_left _ _
  have hL1 : 1 ≤ logScale D := le_trans (one_le_pow₀ hT1) hL
  set L := logScale D with hLdef
  have hD0 : 0 < D := lt_trans (Real.exp_pos _) hband.1
  set t : ℝ := L ^ (1 / 8 : ℝ) with ht
  have ht8 : t ^ 8 = L := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have ht1 : 1 ≤ t := Real.one_le_rpow hL1 (by norm_num)
  have htT : T₀ ≤ t := by
    by_contra h
    push Not at h
    have : t ^ 8 < T₀ ^ 8 := pow_lt_pow_left₀ h (by linarith) (by norm_num)
    linarith
  -- the degree bound
  set ℓ := logLogScale D with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hL1
  have hℓt : ℓ ≤ 8 * t := by
    have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ L) (by norm_num : (0 : ℝ) < 1 / 8)
    change Real.log L ≤ 8 * t
    rw [← ht] at h
    linarith
  have hk0 : (blockDegree D 0 : ℝ) ≤ 2 * (8 * a + 1) * t := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * ℓ)
    have e : (blockDegree D 0 : ℝ) = 2 * (Nat.ceil (a * ℓ) : ℝ) := by
      simp [blockDegree, ha, hℓ]
    rw [e]
    nlinarith
  have hk0pos : (0 : ℝ) < blockDegree D 0 := by
    have hℓ1 : 1 < ℓ := by
      rw [hℓ, logLogScale]
      have h1 : Real.exp 1 < L := by
        rw [hLdef, logScale]
        have := Real.log_lt_log (Real.exp_pos _) hband.1
        rwa [Real.log_exp] at this
      have := Real.log_lt_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    have : 0 < Nat.ceil (a * ℓ) := Nat.ceil_pos.mpr (by positivity)
    have e : (blockDegree D 0 : ℝ) = 2 * (Nat.ceil (a * ℓ) : ℝ) := by
      simp [blockDegree, ha, hℓ]
    rw [e]
    have : (0 : ℝ) < (Nat.ceil (a * ℓ) : ℝ) := by exact_mod_cast this
    linarith
  -- the band bound
  have hw : L ^ (-8 / (J : ℝ)) ≤ bandLower D J i := by
    have h := band_lower_control D J j i hband
    have : bandBottom D J = L ^ (-8 / (J : ℝ)) := rfl
    rw [← this]
    exact (le_max_left _ _).trans h
  have hJ : (16 : ℝ) ≤ J := by
    have h := hband.2.1
    have : 256 ≤ J := le_trans (le_max_left _ _) h
    exact_mod_cast (by omega : 16 ≤ J)
  have hLw : t ^ 4 ≤ L ^ (-8 / (J : ℝ)) * L := by
    have h1 : L ^ (-8 / (J : ℝ)) * L = L ^ (1 - 8 / (J : ℝ)) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]
      rw [neg_div, Real.rpow_neg (by linarith)]
      field_simp
    rw [h1]
    have h2 : t ^ 4 = L ^ (1 / 2 : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    have : 8 / (J : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rw [log_blockEndpoint hD0]
  have hε := primeBudget_pos
  have hwpos : 0 < bandLower D J i := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hw
  have hstep1 : primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2 * L ≥
      primeBudget * t ^ 4 / (2 * (8 * a + 1) * t) ^ 2 := by
    have hnum : primeBudget * t ^ 4 ≤ primeBudget * bandLower D J i * L := by
      have := mul_le_mul_of_nonneg_right hw (by linarith : (0 : ℝ) ≤ L)
      nlinarith
    have hden : (blockDegree D 0 : ℝ) ^ 2 ≤ (2 * (8 * a + 1) * t) ^ 2 :=
      pow_le_pow_left₀ hk0pos.le hk0 2
    rw [ge_iff_le, div_mul_eq_mul_div]
    calc primeBudget * t ^ 4 / (2 * (8 * a + 1) * t) ^ 2
        ≤ primeBudget * bandLower D J i * L / (2 * (8 * a + 1) * t) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ primeBudget * bandLower D J i * L / (blockDegree D 0 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hstep2 : primeBudget * t ^ 4 / (2 * (8 * a + 1) * t) ^ 2 = c * t ^ 2 := by
    rw [hc]
    field_simp
    ring
  have hstep3 : M ≤ c * t ^ 2 := by
    have h1 : M / c ≤ t := (le_max_right _ _).trans htT
    have h2 : M ≤ c * t := by rwa [div_le_iff₀ hc0, mul_comm] at h1
    have h3 : 0 ≤ c * t * (t - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  linarith

/-- The prime-harmonic sum over a block of primes, as a subset of the primes up to `⌊z⌋`. -/
private lemma block_sum_le_Iic (lower z : ℝ) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ z), g p ≤
      ∑ p ∈ (Finset.Iic ⌊z⌋₊).filter Nat.Prime, g p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic] at hp ⊢
    exact ⟨by omega, hp.2.1⟩
  · intro p _ _; exact hg p

private lemma block_sum_add_le_Iic {w z : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) (g : ℕ → ℝ)
    (hg : ∀ p, 0 ≤ g p) :
    (∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z), g p) +
      ∑ p ∈ (Finset.Iic ⌊w⌋₊).filter Nat.Prime, g p ≤
      ∑ p ∈ (Finset.Iic ⌊z⌋₊).filter Nat.Prime, g p := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Iic] at hp ⊢
      rcases hp with hp | hp
      · exact ⟨by omega, hp.2.1⟩
      · exact ⟨hp.1.trans (Nat.floor_mono hwz), hp.2⟩
    · intro p _ _; exact hg p
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic] at hp hq
    have : (p : ℝ) ≤ w := (Nat.le_floor_iff hw).mp hq.1
    linarith [hp.2.2.1]

/-- Block variance budget. For a fixed newform `f` and fixed `J` there is a threshold `D₀` such
that for every `D ≥ D₀` and all admissible band data `Band(D, J, j, i)`, every retained block
`s < R_i` satisfies `∑_{z_{s-1} < p ≤ z_s} λ_f(p)² / p ≤ k_s / 1000`, where `z_{-1} = 1`
(`blockLowerEndpoint`). The sum is over *all* primes of the block; this is stronger than the
sum over the support of the block polynomial `P_s` (which also omits `p ∈ S` and `p ≤ y`). -/
theorem blockVariance_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ s : ℕ, s < retainedCount D j i →
        ∑ p ∈ (Finset.range (⌊blockEndpoint D J i s⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ blockLowerEndpoint D J i s < (p : ℝ) ∧
              (p : ℝ) ≤ blockEndpoint D J i s),
          (normalizedHeckeCoeff f p) ^ 2 / (p : ℝ) ≤ (blockDegree D s : ℝ) / 1000 := by
  obtain ⟨B, C₂, hC₂, hrem⟩ := prime_harmonic_remainder
  obtain ⟨C₁, hC₁, hmert⟩ := mertens_prime_harmonic
  obtain ⟨L₁, hL₁1, hL₁⟩ := log_blockEndpoint_zero_large (max (8 * C₂) 1)
  refine ⟨Real.exp (max L₁ (Real.exp (C₁ / 9))), ?_⟩
  intro D hD j i hband s hs
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hL : max L₁ (Real.exp (C₁ / 9)) ≤ logScale D := by
    rw [logScale]
    have := Real.log_le_log (Real.exp_pos _) hD
    rwa [Real.log_exp] at this
  have hlogz0 := hL₁ D J j i hband ((le_max_left _ _).trans hL)
  have hM1 : (1 : ℝ) ≤ max (8 * C₂) 1 := le_max_right _ _
  have hM8 : 8 * C₂ ≤ max (8 * C₂) 1 := le_max_left _ _
  set a : ℝ := degreeGrowth with ha
  have ha0 : a = 20000 := by rw [ha]; rfl
  -- the summand is at most `4/p`
  have hsum4 : ∀ lower z : ℝ,
      ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ z),
        (normalizedHeckeCoeff f p) ^ 2 / (p : ℝ) ≤
      4 * ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ z), (1 : ℝ) / p := by
    intro lower z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
    have h4 := normalizedHeckeCoeff_sq_le_four hRP f hpP
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    rw [div_le_iff₀ hp0]
    field_simp
    linarith
  -- endpoints at least `2`
  have htwo : ∀ z : ℝ, 0 < z → 1 ≤ Real.log z → 2 ≤ z := by
    intro z hz hlz
    have h := Real.exp_le_exp.mpr hlz
    rw [Real.exp_log hz] at h
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hzpos : ∀ t, 0 < blockEndpoint D J i t := fun t => Real.rpow_pos_of_pos hD0 _
  have hks : ∀ t, t < retainedCount D j i → (minDegree : ℝ) < blockDegree D t := by
    intro t ht
    have h1 := stopDegree_lt_blockDegree ht
    have h2 := minDegree_le_stopDegree j i
    exact_mod_cast lt_of_le_of_lt h2 h1
  have hmin : (minDegree : ℝ) = 1600000000 := by unfold minDegree; norm_num
  have hL1 : 1 < logScale D := by
    have := Real.log_lt_log (Real.exp_pos _) hband.1
    rw [Real.log_exp] at this
    rw [logScale]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases Nat.eq_zero_or_pos s with hs0 | hs1
  · -- the first block
    subst hs0
    have hlow : blockLowerEndpoint D J i 0 = 1 := by simp [blockLowerEndpoint]
    rw [hlow]
    refine (hsum4 1 _).trans ?_
    have hz2 := htwo _ (hzpos 0) (hM1.trans hlogz0)
    have hsub := block_sum_le_Iic 1 (blockEndpoint D J i 0) (fun p : ℕ => (1 : ℝ) / p)
      (fun p => by positivity)
    have hm := (abs_le.mp (hmert _ hz2)).2
    -- `log log z₀ ≤ ℓ`
    have hlz0 : Real.log (blockEndpoint D J i 0) ≤ logScale D := by
      rw [log_blockEndpoint hD0]
      have hw1 : bandLower D J i ≤ 1 := by
        have := band_upper_control D J j i hband
        have := bandUpper_le i
        linarith
      have hw0 : 0 ≤ bandLower D J i := by
        have h := band_lower_control D J j i hband
        have : 0 ≤ bandBottom D J := Real.rpow_nonneg (by linarith) _
        linarith [le_max_left (bandBottom D J) (bandUpper i / 2)]
      have hk1 : (1 : ℝ) ≤ (blockDegree D 0 : ℝ) := by
        have := hks 0 hs; rw [hmin] at this; linarith
      have hk2 : (1 : ℝ) ≤ (blockDegree D 0 : ℝ) ^ 2 := one_le_pow₀ hk1
      have hfrac : primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by linarith)]
        have := primeBudget_le_one
        have := primeBudget_pos
        nlinarith
      have hfrac0 : 0 ≤ primeBudget * bandLower D J i / (blockDegree D 0 : ℝ) ^ 2 := by
        have := primeBudget_pos; positivity
      nlinarith
    have hll : Real.log (Real.log (blockEndpoint D J i 0)) ≤ logLogScale D :=
      Real.log_le_log (by linarith) hlz0
    have hℓ : C₁ / 9 ≤ logLogScale D := by
      rw [logLogScale]
      have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL)
      rwa [Real.log_exp] at h
    have hk0 : 2 * a * logLogScale D ≤ (blockDegree D 0 : ℝ) := by
      have e : (blockDegree D 0 : ℝ) = 2 * (Nat.ceil (a * logLogScale D) : ℝ) := by
        simp [blockDegree, ha]
      rw [e]
      have := Nat.le_ceil (a * logLogScale D)
      linarith
    rw [ha0] at hk0
    linarith
  · -- later blocks
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hlow : blockLowerEndpoint D J i (t + 1) = blockEndpoint D J i t := by
      simp [blockLowerEndpoint]
    rw [hlow]
    refine (hsum4 _ _).trans ?_
    have htR : t < retainedCount D j i := by omega
    have hzt : Real.log (blockEndpoint D J i 0) ≤ Real.log (blockEndpoint D J i t) := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]
      · exact Real.log_le_log (hzpos 0) (block_endpoints_strict D J j i hband 0 t h htR).le
    have hts := block_endpoints_strict D J j i hband t (t + 1) (by omega) hs
    have hlzt : max (8 * C₂) 1 ≤ Real.log (blockEndpoint D J i t) := hlogz0.trans hzt
    have hlzs : Real.log (blockEndpoint D J i t) ≤ Real.log (blockEndpoint D J i (t + 1)) :=
      Real.log_le_log (hzpos t) hts.le
    have hzt2 := htwo _ (hzpos t) (hM1.trans hlzt)
    have hzs2 := htwo _ (hzpos (t + 1)) ((hM1.trans hlzt).trans hlzs)
    have hadd := block_sum_add_le_Iic (hzpos t).le hts.le (fun p : ℕ => (1 : ℝ) / p)
      (fun p => by positivity)
    have hrs := (abs_le.mp (hrem _ hzs2)).2
    have hrt := (abs_le.mp (hrem _ hzt2)).1
    have hlt0 : 0 < Real.log (blockEndpoint D J i t) := by linarith
    have hls0 : 0 < Real.log (blockEndpoint D J i (t + 1)) := by linarith
    have hq1 : C₂ / Real.log (blockEndpoint D J i t) ≤ 1 / 8 := by
      rw [div_le_iff₀ hlt0]; linarith
    have hq2 : C₂ / Real.log (blockEndpoint D J i (t + 1)) ≤ 1 / 8 := by
      rw [div_le_iff₀ hls0]; linarith
    -- the endpoint ratio
    have hkt : (minDegree : ℝ) < blockDegree D t := hks t htR
    have hks' : (minDegree : ℝ) < blockDegree D (t + 1) := hks (t + 1) hs
    have hkt0 : (0 : ℝ) < blockDegree D t := by rw [hmin] at hkt; linarith
    have hks0 : (0 : ℝ) < blockDegree D (t + 1) := by rw [hmin] at hks'; linarith
    have hratio : Real.log (Real.log (blockEndpoint D J i (t + 1))) =
        Real.log (Real.log (blockEndpoint D J i t)) + 2 * Real.log (blockDegree D t) -
          2 * Real.log (blockDegree D (t + 1)) := by
      have e : Real.log (blockEndpoint D J i (t + 1)) =
          Real.log (blockEndpoint D J i t) *
            ((blockDegree D t : ℝ) ^ 2 / (blockDegree D (t + 1) : ℝ) ^ 2) := by
        rw [log_blockEndpoint hD0, log_blockEndpoint hD0]
        field_simp
      rw [e, Real.log_mul hlt0.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hlogks : 0 ≤ Real.log (blockDegree D (t + 1)) := Real.log_nonneg (by
      rw [hmin] at hks'; linarith)
    have hgrow : 2 * a * Real.log (blockDegree D t) ≤ (blockDegree D (t + 1) : ℝ) := by
      have e : (blockDegree D (t + 1) : ℝ) =
          2 * (Nat.ceil (a * Real.log (blockDegree D t)) : ℝ) := by
        simp [blockDegree, ha]
      rw [e]
      have := Nat.le_ceil (a * Real.log (blockDegree D t))
      linarith
    rw [ha0] at hgrow
    rw [hmin] at hks'
    have hblock : ∑ p ∈ (Finset.range (⌊blockEndpoint D J i (t + 1)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ blockEndpoint D J i t < (p : ℝ) ∧
            (p : ℝ) ≤ blockEndpoint D J i (t + 1)), (1 : ℝ) / p ≤
        2 * Real.log (blockDegree D t) + 1 / 4 := by
      linarith
    linarith

/-! ### The one-block Taylor error -/

/-- The Taylor polynomial of `exp` at `0`, within `[0, x]`, is `∑_{i ≤ n} x^i / i!`. -/
private lemma taylorWithinEval_exp (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    taylorWithinEval Real.exp n (Set.uIcc 0 x) 0 x = taylorSum n x := by
  rw [taylor_within_apply]
  unfold taylorSum
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
    (Real.contDiff_exp.contDiffAt) (Set.left_mem_uIcc), iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The exponential Taylor remainder with the full factorial denominator. -/
private lemma exp_sub_taylorSum_abs_le (n : ℕ) (x : ℝ) :
    |Real.exp x - taylorSum n x| ≤
      Real.exp |x| * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, taylorSum, Finset.sum_range_succ']
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := n) (x₀ := 0) (x := x) (Ne.symm hx) Real.contDiff_exp.contDiffOn
  rw [taylorWithinEval_exp n hx, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    sub_zero] at he
  have hyx : y ≤ |x| := by
    have h := hy.2
    change y < max 0 x at h
    exact h.le.trans (max_le (abs_nonneg x) (le_abs_self x))
  rw [he, abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos y),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyx) (by positivity)) (by positivity)

/-- The relative Taylor error `|e^x E_n(-x) - 1|`. -/
private lemma exp_mul_taylorSum_neg_sub_one_abs_le (n : ℕ) (x : ℝ) :
    |Real.exp x * taylorSum n (-x) - 1| ≤
      Real.exp (2 * |x|) * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have he : Real.exp x * taylorSum n (-x) - 1 =
      Real.exp x * (taylorSum n (-x) - Real.exp (-x)) := by
    rw [mul_sub, ← Real.exp_add]
    simp
  rw [he, abs_mul, abs_of_pos (Real.exp_pos x), abs_sub_comm]
  have hh := mul_le_mul_of_nonneg_left (exp_sub_taylorSum_abs_le n (-x))
    (Real.exp_pos x).le
  simp only [abs_neg] at hh
  apply hh.trans
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [le_abs_self x]))
      (by positivity)) (by positivity)

/-- Counting ordered equal-size groups never exceeds all assignments to groups. -/
private lemma factorial_mul_le (r k : ℕ) :
    (r * k).factorial ≤ r ^ (r * k) * k.factorial ^ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.factorial_mul_ascFactorial]
    calc
      (r * k).factorial * (r * k + 1).ascFactorial r
          ≤ (r ^ (r * k) * k.factorial ^ r) * (r * k + r) ^ r :=
        Nat.mul_le_mul ih (Nat.ascFactorial_le_pow_add (r * k) r)
      _ = r ^ (r * (k + 1)) * (k + 1).factorial ^ r := by
        rw [Nat.factorial_succ, mul_pow]
        rw [show r * k + r = r * (k + 1) by ring, mul_pow]
        rw [Nat.mul_succ, pow_add]
        ring

private lemma factorial_ratio_le (r k : ℕ) :
    ((r * k).factorial : ℝ) / (k.factorial : ℝ) ^ r ≤ (r : ℝ) ^ (r * k) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ r)).mpr
  exact_mod_cast factorial_mul_le r k

private lemma pow_div_factorial_le_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
  exact (Finset.single_le_sum
    (f := fun a : ℕ => x ^ a / (a.factorial : ℝ))
    (fun a (_ : a ∈ Finset.range (m + 1)) => by positivity)
    (show m ∈ Finset.range (m + 1) by simp)).trans
      (Real.sum_le_exp_of_nonneg hx (m + 1))

/-- Exponential-weighted absolute moments are bounded by two shifted exponentials. -/
private lemma exp_abs_mul_pow_le (m : ℕ) (a y : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (a * |y|) * |y| ^ m ≤ (m.factorial : ℝ) / t ^ m *
      (Real.exp ((a + t) * y) + Real.exp (-((a + t) * y))) := by
  have h := pow_div_factorial_le_exp m (mul_nonneg ht.le (abs_nonneg y))
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at h
  have hpow : |y| ^ m ≤ (m.factorial : ℝ) / t ^ m * Real.exp (t * |y|) := by
    have hh : |y| ^ m ≤ (Real.exp (t * |y|) * (m.factorial : ℝ)) / t ^ m :=
      (le_div_iff₀ (pow_pos ht m)).mpr (by nlinarith [h])
    convert hh using 1
    ring
  have hh := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (a * |y|)).le
  have he : Real.exp ((a + t) * |y|) ≤
      Real.exp ((a + t) * y) + Real.exp (-((a + t) * y)) := by
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-((a + t) * y))]
    · rw [abs_of_neg (lt_of_not_ge hy)]
      have heq : (a + t) * (-y) = -((a + t) * y) := by ring
      rw [heq]
      linarith [Real.exp_pos ((a + t) * y)]
  calc
    Real.exp (a * |y|) * |y| ^ m
        ≤ (m.factorial : ℝ) / t ^ m * Real.exp ((a + t) * |y|) := by
      convert hh using 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have h := Real.exp_bound' (x := (2 : ℝ) / 3) (by norm_num) (by norm_num)
    (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp ((2 : ℝ) / 3) < Real.exp (Real.log 2) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  exact Real.exp_lt_exp.mp he

private lemma relative_taylor_error_pow_le (k r : ℕ) {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    |Real.exp (b * y) * taylorSum k (-(b * y)) - 1| ^ r ≤
      Real.exp (2 * (r : ℝ) * b * |y|) * b ^ (r * (k + 1)) * |y| ^ (r * (k + 1)) /
        ((k + 1).factorial : ℝ) ^ r := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (exp_mul_taylorSum_neg_sub_one_abs_le k (b * y)) r
  apply h.trans_eq
  simp only [div_pow, mul_pow, ← Real.exp_nat_mul, abs_mul, abs_of_nonneg hb, ← pow_mul]
  rw [show (k + 1) * r = r * (k + 1) by ring]
  rw [show (r : ℝ) * (2 * (b * |y|)) = 2 * (r : ℝ) * b * |y| by ring]
  ring

private lemma finite_exp_abs_moment_le {Ω : Type*} [Fintype Ω]
    (w Y : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (V : ℝ)
    (hmgf : ∀ t : ℝ, (∑ ω, w ω * Real.exp (t * Y ω)) ≤ Real.exp (t ^ 2 * V / 2))
    (m : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑ ω, w ω * (Real.exp (a * |Y ω|) * |Y ω| ^ m)) ≤
      2 * ((m.factorial : ℝ) / t ^ m) * Real.exp ((a + t) ^ 2 * V / 2) := by
  have hp := hmgf (a + t)
  have hn := hmgf (-(a + t))
  simp only [neg_sq] at hn
  calc
    (∑ ω, w ω * (Real.exp (a * |Y ω|) * |Y ω| ^ m))
        ≤ ∑ ω, w ω * ((m.factorial : ℝ) / t ^ m *
          (Real.exp ((a + t) * Y ω) + Real.exp (-((a + t) * Y ω)))) := by
      exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
        (exp_abs_mul_pow_le m a (Y ω) ht) (hw ω))
    _ = ((m.factorial : ℝ) / t ^ m) *
        ((∑ ω, w ω * Real.exp ((a + t) * Y ω)) +
         (∑ ω, w ω * Real.exp ((-(a + t)) * Y ω))) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, neg_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ ≤ ((m.factorial : ℝ) / t ^ m) *
        (Real.exp ((a + t) ^ 2 * V / 2) + Real.exp ((a + t) ^ 2 * V / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = _ := by ring

private lemma half_pow_mul_exp_le (r k : ℕ) (hr : r ≤ 16) :
    (1 / 2 : ℝ) ^ (r * (k + 1)) * Real.exp (8 * (r : ℝ) ^ 2 * k / 1000) ≤
      Real.exp (-(r : ℝ) * k / 2) := by
  have he : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hr' : (r : ℝ) ≤ 16 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hlog := log_two_gt_two_thirds.le
  have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hr0 (by positivity : (0 : ℝ) ≤ k + 1))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hr0) hk0
  nlinarith

/-- Finite subgaussian variables satisfy the one-block bound. -/
private lemma finite_one_block_taylor {Ω : Type*} [Fintype Ω]
    (w Y : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (V : ℝ) (hV0 : 0 ≤ V)
    (hmgf : ∀ t : ℝ, (∑ ω, w ω * Real.exp (t * Y ω)) ≤ Real.exp (t ^ 2 * V / 2))
    (k r : ℕ) (hr0 : 0 < r) (hr : r ≤ 16) (hV : V ≤ (k : ℝ) / 1000)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∑ ω, w ω * |Real.exp (b * Y ω) * taylorSum k (-(b * Y ω)) - 1| ^ r) ≤
      2 * Real.exp (-(r : ℝ) * k / 2) * b ^ (r * (k + 1)) := by
  let m := r * (k + 1)
  let a : ℝ := 2 * r * b
  let t : ℝ := 2 * r
  let F : ℝ := ((k + 1).factorial : ℝ) ^ r
  have hF : 0 < F := by dsimp [F]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hmoment := finite_exp_abs_moment_le w Y hw V hmgf m a ht
  have hratio : ((m.factorial : ℝ) / t ^ m) / F ≤ (1 / 2 : ℝ) ^ m := by
    have hh := div_le_div_of_nonneg_right (factorial_ratio_le r (k + 1))
      (pow_nonneg ht.le m)
    have he : (r : ℝ) ^ m / t ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← div_pow]
      congr 1
      dsimp [t]
      have hrne : (r : ℝ) ≠ 0 := by positivity
      field_simp
    rw [he] at hh
    convert hh using 1
    dsimp [F, m]
    ring
  have hexp : Real.exp ((a + t) ^ 2 * V / 2) ≤ Real.exp (8 * (r : ℝ) ^ 2 * k / 1000) := by
    apply Real.exp_le_exp.mpr
    have hrnonneg : (0 : ℝ) ≤ r := by positivity
    have hat : 0 ≤ a + t := by dsimp [a, t]; positivity
    have hat' : a + t ≤ 4 * (r : ℝ) := by dsimp [a, t]; nlinarith
    have hs : (a + t) ^ 2 ≤ (4 * (r : ℝ)) ^ 2 := pow_le_pow_left₀ hat hat' 2
    have hm1 := mul_le_mul_of_nonneg_right hs hV0
    have hm2 := mul_le_mul_of_nonneg_left hV (sq_nonneg (4 * (r : ℝ)))
    nlinarith
  calc
    (∑ ω, w ω * |Real.exp (b * Y ω) * taylorSum k (-(b * Y ω)) - 1| ^ r)
        ≤ ∑ ω, w ω * (Real.exp (a * |Y ω|) * b ^ m * |Y ω| ^ m / F) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (relative_taylor_error_pow_le k r hb0 (Y ω)) (hw ω)
    _ = b ^ m / F * (∑ ω, w ω * (Real.exp (a * |Y ω|) * |Y ω| ^ m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ ≤ b ^ m / F * (2 * ((m.factorial : ℝ) / t ^ m) * Real.exp ((a + t) ^ 2 * V / 2)) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = 2 * b ^ m * (((m.factorial : ℝ) / t ^ m) / F) * Real.exp ((a + t) ^ 2 * V / 2) := by
      ring
    _ ≤ 2 * b ^ m * (1 / 2 : ℝ) ^ m * Real.exp (8 * (r : ℝ) ^ 2 * k / 1000) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hratio (by positivity)
      · exact hexp
      · exact (Real.exp_pos _).le
      · positivity
    _ = 2 * b ^ m * ((1 / 2 : ℝ) ^ m * Real.exp (8 * (r : ℝ) ^ 2 * k / 1000)) := by ring
    _ ≤ 2 * b ^ m * Real.exp (-(r : ℝ) * k / 2) :=
      mul_le_mul_of_nonneg_left (half_pow_mul_exp_le r k hr) (by positivity)
    _ = _ := by ring

private lemma primeStateLaw_exp (ν : ℕ → ℝ) (p : ℕ) (u : ℝ) :
    (∑ i : Fin 3, primeStateLaw ν p i * Real.exp (u * ((i : ℕ) - 1 : ℝ))) =
      ν p + (1 - ν p) * Real.cosh u := by
  simp [primeStateLaw, Fin.sum_univ_succ, Real.cosh_eq]
  ring

private lemma primeStateLaw_block_exp_le (ν : ℕ → ℝ) (P : Finset ℕ) (c : ℕ → ℝ)
    (h0 : ∀ p ∈ P, 0 ≤ ν p) (h1 : ∀ p ∈ P, ν p ≤ 1) (t : ℝ) :
    (∑ ξ : ↥P → Fin 3, (∏ p : ↥P, primeStateLaw ν p (ξ p)) *
      Real.exp (t * ∑ p : ↥P, c p * ((ξ p : ℕ) - 1 : ℝ))) ≤
      Real.exp (t ^ 2 * (∑ p ∈ P, (c p) ^ 2) / 2) := by
  classical
  have hfac : (∑ ξ : ↥P → Fin 3, (∏ p : ↥P, primeStateLaw ν p (ξ p)) *
      Real.exp (t * ∑ p : ↥P, c p * ((ξ p : ℕ) - 1 : ℝ))) =
      ∏ p : ↥P, (ν p + (1 - ν p) * Real.cosh (t * c p)) := by
    simp only [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    have he (p : ↥P) (i : Fin 3) :
        t * (c p * ((i : ℕ) - 1 : ℝ)) = (t * c p) * ((i : ℕ) - 1 : ℝ) := by ring
    simp_rw [he]
    rw [← Fintype.prod_sum (fun (p : ↥P) (i : Fin 3) =>
      primeStateLaw ν p i * Real.exp ((t * c p) * ((i : ℕ) - 1 : ℝ)))]
    simp_rw [primeStateLaw_exp]
  rw [hfac]
  calc
    (∏ p : ↥P, (ν p + (1 - ν p) * Real.cosh (t * c p)))
        ≤ ∏ p : ↥P, Real.exp ((t * c p) ^ 2 / 2) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact add_nonneg (h0 p p.property)
          (mul_nonneg (sub_nonneg.mpr (h1 p p.property)) (Real.cosh_pos _).le)
      · intro p _
        have he : 1 ≤ Real.exp ((t * c p) ^ 2 / 2) := Real.one_le_exp (by positivity)
        have hc := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (t * c p))
          (by linarith [h1 p p.property] : 0 ≤ 1 - ν p)
        nlinarith [mul_nonneg (h0 p p.property) (sub_nonneg.mpr he)]
    _ = Real.exp (t ^ 2 * (∑ p ∈ P, (c p) ^ 2) / 2) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort P (fun p => (c p) ^ 2)]

/-- The expectation of a real function of the coordinates in a finite set `P` of unfixed primes
is the finite sum over the states on `P`, weighted by the product of the coordinate laws. -/
private lemma integral_restrict_primeModelMeasure (nu : ℕ → ℝ) (S : Finset ℕ)
    (eta : ℕ → ℂ) (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ∉ S) (A : (↥P → Fin 3) → ℝ) :
    (∫ ω, A (P.restrict ω) ∂primeModelMeasure nu S eta hnu heta) =
      ∑ ξ : ↥P → Fin 3, (∏ p : ↥P, primeStateLaw nu p (ξ p)) * A ξ := by
  classical
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  change (∫ ω, A (P.restrict ω) ∂Measure.infinitePi (primeModelCoordinate nu S eta)) = _
  rw [integral_restrict_infinitePi _ (Measurable.of_discrete (f := A)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hP p p.property
  have hν := hnu p hp.1 hp.2
  have hcoord : primeModelCoordinate nu S eta p = primeStateMeasure nu p := by
    simp [primeModelCoordinate, hp.2, hp.1]
  rw [hcoord]
  have : primeStateMeasure nu p {ξ p} = ENNReal.ofReal (primeStateLaw nu p (ξ p)) := by
    generalize ξ p = j
    fin_cases j <;> simp [primeStateMeasure, Fin.sum_univ_three, Measure.dirac_apply']
  rw [this, ENNReal.toReal_ofReal]
  generalize ξ p = j
  fin_cases j <;> simp [primeStateLaw] <;> linarith [hν.1, hν.2]

/-- One-block Taylor error. Let `H` be a finite set of primes outside `S`, `c : ℕ → ℝ` real
coefficients, `Y = ∑_{p ∈ H} c_p ξ_p` (the real part of the coordinates `ξ_ω(p)` of the product
model measure, for any coordinate law `ν` with values in `[0, 1]`), and
`∑_{p ∈ H} c_p² ≤ k / 1000`. If `0 < b ≤ 1` and `r ∈ {2, 4, 8, 16}`, then
`𝔼 |e^{bY} E_k(-bY) - 1|^r ≤ 2 e^{-rk/2} b^{r(k+1)}`. -/
theorem oneBlock_taylor_error_le (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (H : Finset ℕ) (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) (c : ℕ → ℝ) (k : ℕ)
    (hc : ∑ p ∈ H, c p ^ 2 ≤ (k : ℝ) / 1000) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {r : ℕ}
    (hr : r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) :
    ∫ ω, |Real.exp (b * ∑ p ∈ H, c p * (decodePrimeState ω p).re) *
        taylorSum k (-(b * ∑ p ∈ H, c p * (decodePrimeState ω p).re)) - 1| ^ r
      ∂(primeModelMeasure nu S eta hnu heta) ≤
      2 * Real.exp (-((r : ℝ) * k / 2)) * b ^ (r * (k + 1)) := by
  classical
  have hr0 : 0 < r := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hr16 : r ≤ 16 := by rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hνH (p : ℕ) (hp : p ∈ H) : nu p ∈ Set.Icc (0 : ℝ) 1 := hnu p (hH p hp).1 (hH p hp).2
  have he (ω : ℕ → Fin 3) :
      (∑ p ∈ H, c p * (decodePrimeState ω p).re) =
        ∑ p : ↥H, c p * (((H.restrict ω) p : ℕ) - 1 : ℝ) := by
    simp only [Finset.restrict]
    rw [Finset.sum_coe_sort H (fun p => c p * ((ω p : ℕ) - 1 : ℝ))]
    simp [decodePrimeState]
  have hfun : (fun ω : ℕ → Fin 3 =>
      |Real.exp (b * ∑ p ∈ H, c p * (decodePrimeState ω p).re) *
        taylorSum k (-(b * ∑ p ∈ H, c p * (decodePrimeState ω p).re)) - 1| ^ r) =
      fun ω => (fun ξ : ↥H → Fin 3 =>
        |Real.exp (b * ∑ p : ↥H, c p * ((ξ p : ℕ) - 1 : ℝ)) *
          taylorSum k (-(b * ∑ p : ↥H, c p * ((ξ p : ℕ) - 1 : ℝ))) - 1| ^ r) (H.restrict ω) := by
    funext ω
    rw [he ω]
  rw [hfun, integral_restrict_primeModelMeasure nu S eta hnu heta H hH
    (fun ξ : ↥H → Fin 3 =>
        |Real.exp (b * ∑ p : ↥H, c p * ((ξ p : ℕ) - 1 : ℝ)) *
          taylorSum k (-(b * ∑ p : ↥H, c p * ((ξ p : ℕ) - 1 : ℝ))) - 1| ^ r)]
  have hfin := finite_one_block_taylor
    (fun ξ : ↥H → Fin 3 => ∏ p : ↥H, primeStateLaw nu p (ξ p))
    (fun ξ : ↥H → Fin 3 => ∑ p : ↥H, c p * ((ξ p : ℕ) - 1 : ℝ))
    (fun ξ => Finset.prod_nonneg fun p _ => by
      have h := hνH p p.property
      generalize ξ p = j
      fin_cases j <;> simp [primeStateLaw] <;> linarith [h.1, h.2])
    (∑ p ∈ H, (c p) ^ 2) (Finset.sum_nonneg fun p _ => sq_nonneg (c p))
    (primeStateLaw_block_exp_le nu H c (fun p hp => (hνH p hp).1)
      (fun p hp => (hνH p hp).2)) k r hr0 hr16 hc hb0.le hb1
  convert hfin using 2
  ring_nf


end AnalyticRankExpDecay

end
