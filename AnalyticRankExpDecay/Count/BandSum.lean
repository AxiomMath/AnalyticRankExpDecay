module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

import AnalyticRankExpDecay.Count.BandFirstMoment
import AnalyticRankExpDecay.PrimeModel.BandControls
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The sum of all band first moments

`detectorBandSum_le` sums the first moments `detectorBandFirstMoment_le` over the bands `i < M`
of the band decomposition. For `j ≥ J` the factors `u_i^{j-64} [1 + (j θ_i)⁻¹]^{21}` form a
convergent geometric series in `i`, and the polynomial factors in `j` are absorbed by a small
exponential, which leaves `≪ D e^{-j}` for every `J ≤ j ≤ log D / 64`.

## Main results

* `detectorBandSum_le`: the sum of all band first moments.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2, bound (117).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Exponential absorption, constants and band geometry -/

/-- For any fixed `k` and `b > 0`, `(j : ℝ)^k ≤ e^{b·j}` eventually in `j`. -/
private lemma exists_pow_le_exp (k : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → (j : ℝ) ^ k ≤ Real.exp (b * (j : ℝ)) := by
  have ho := isLittleO_pow_exp_pos_mul_atTop k hb
  have hev := ho.def zero_lt_one
  rcases (Filter.mem_atTop_sets.mp hev) with ⟨N, hN⟩
  refine ⟨Nat.ceil N, fun j hj => ?_⟩
  have hN' : N ≤ (j : ℝ) := (Nat.ceil_le.mp hj)
  have hx : 0 ≤ (j : ℝ) := by positivity
  have h := hN (j : ℝ) hN'
  simpa [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg (Real.exp_pos _).le] using h

/-- `a_ϱ = coefficientCost ϱ ≤ 1/2`. -/
private lemma coefficientCost_orderFraction_le_half : coefficientCost orderFraction ≤ 1 / 2 := by
  unfold coefficientCost orderFraction
  let ρ : ℝ := (2 : ℝ) ^ (-(24 : ℤ))
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hρle : ρ ≤ 1 := by
    dsimp [ρ]
    rw [zpow_neg]
    norm_num
  have hρsq : ρ ^ 2 ≤ ρ := by
    nlinarith [mul_nonneg hρpos.le (sub_nonneg.mpr hρle)]
  have hsq : ρ ≤ Real.sqrt ρ := (Real.le_sqrt hρpos.le hρpos.le).2 hρsq
  have hlog : Real.log (2 / Real.sqrt ρ) ≤ 25 := by
    have h₁ : 2 / Real.sqrt ρ ≤ 2 / ρ := by
      have hle : (Real.sqrt ρ)⁻¹ ≤ ρ⁻¹ := (inv_le_inv₀ (Real.sqrt_pos.2 hρpos) hρpos).2 hsq
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
    have h₂ : 2 / ρ = (2 : ℝ) ^ 25 := by
      dsimp [ρ]
      rw [div_eq_mul_inv, zpow_neg]
      norm_num
    have hle2 : 2 / Real.sqrt ρ ≤ (2 : ℝ) ^ 25 := h₁.trans_eq h₂
    have hpos : 0 < 2 / Real.sqrt ρ := by positivity
    have hlog_le : Real.log (2 / Real.sqrt ρ) ≤ Real.log ((2 : ℝ) ^ 25) :=
      Real.log_le_log hpos hle2
    have hlog25 : Real.log ((2 : ℝ) ^ 25) = 25 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    calc
      Real.log (2 / Real.sqrt ρ) ≤ Real.log ((2 : ℝ) ^ 25) := hlog_le
      _ = 25 * Real.log 2 := hlog25
      _ ≤ 25 := by nlinarith
  have h₁ : 1 / 2 + Real.log (2 / Real.sqrt ρ) ≤ 51 / 2 := by nlinarith
  calc
    ρ * (1 / 2 + Real.log (2 / Real.sqrt ρ))
        ≤ ρ * (51 / 2) := mul_le_mul_of_nonneg_left h₁ hρpos.le
    _ ≤ 1 / 2 := by
        dsimp [ρ]
        rw [zpow_neg]
        norm_num

/-- `log 16 ≥ 5/2` (so `log 16 - 1/2 - a_ϱ ≥ 3/2`, comfortably above `95/64`). -/
private lemma log_16_ge : (5 / 2 : ℝ) ≤ Real.log 16 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    have h : Real.log (2 ^ 4) = 4 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    convert h using 1
    norm_num
  rw [h16]
  nlinarith

/-- `endpointConstant > 0`. -/
private lemma endpointConstant_pos : 0 < endpointConstant := by
  unfold endpointConstant primeBudget
  positivity

/-- `logScale D ≥ c` for all `D ≥ exp c`. -/
private lemma logScale_ge_of_exp_le {c D : ℝ} (hD : Real.exp c ≤ D) : c ≤ logScale D := by
  unfold logScale
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos c) hD
  exact (Real.log_exp c).symm.trans_le (Real.log_le_log (Real.exp_pos c) hD)

/-- For fixed `J > 0`, `v_* = L^{-8/J} < 1/16 = b` for all sufficiently large `D`. -/
private lemma bandBottom_lt_bandTop_of_large (J : ℕ) (hJ : 0 < J) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → bandBottom D J < bandTop := by
  let x : ℝ := Real.rpow 16 ((J : ℝ) / 8)
  refine ⟨Real.exp (x + 1), fun D hD => ?_⟩
  have hL : x + 1 ≤ logScale D := logScale_ge_of_exp_le hD
  have hLpos : 0 < logScale D := by
    have hxpos : 0 < x := by
      dsimp [x]
      exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 16) _
    linarith
  have hxlt : x < logScale D := by linarith
  have hpowlt : (16 : ℝ) < logScale D ^ (8 / (J : ℝ)) := by
    have hleft : ((16 : ℝ) ^ ((J : ℝ) / 8)) ^ (8 / (J : ℝ)) = 16 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
      have h : ((J : ℝ) / 8) * (8 / (J : ℝ)) = 1 := by
        field_simp [show (J : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hJ)]
      rw [h]
      norm_num
    rw [← hleft]
    exact Real.rpow_lt_rpow (by positivity) hxlt (by positivity)
  have hinv : (logScale D ^ (8 / (J : ℝ)))⁻¹ < (16 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)).2 hpowlt
  unfold bandBottom bandTop
  rw [show -8 / (J : ℝ) = -(8 / (J : ℝ)) by ring]
  have hneg : Real.rpow (logScale D) (-(8 / (J : ℝ))) =
      (Real.rpow (logScale D) (8 / (J : ℝ)))⁻¹ := by
    exact Real.rpow_neg hLpos.le (8 / (J : ℝ))
  rw [hneg]
  exact hinv.trans_eq (by norm_num : (16 : ℝ)⁻¹ = 1 / 16)

/-- `i + 1 ≤ 2^i` for every `i`. -/
private lemma succ_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
      have h₁ : 1 ≤ 2 ^ i := by
        exact Nat.succ_le_of_lt (pow_pos (by norm_num : (0 : ℕ) < 2) i)
      have hstep : i + 2 ≤ 2 ^ i + 2 ^ i := by nlinarith
      have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by
        rw [pow_succ]
        ring
      rwa [hpow]

/-- The geometric majorant: for `m ≥ 4`, `∑_{i<M} (i+1)³·2^{-i·m} ≤ 2`. -/
private lemma band_series_bound (m M : ℕ) (hm : 4 ≤ m) :
    ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (i * m) ≤ 2 := by
  have hgeom : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hsum : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ M := by
      induction M with
      | zero => norm_num
      | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          have hp : (1 / 2 : ℝ) ^ (M + 1) = (1 / 2 : ℝ) ^ M * (1 / 2) := by
            rw [pow_succ]
          rw [hp]
          ring
    rw [hsum]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) M]
  have hm' : 3 ≤ m := by omega
  calc
    ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (i * m)
        ≤ ∑ i ∈ Finset.range M, (2 : ℝ) ^ (3 * i) * (1 / 2 : ℝ) ^ (i * m) := by
            apply Finset.sum_le_sum
            intro i hi
            have hle : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ i := by
              exact_mod_cast (succ_le_two_pow i)
            have hle3 : ((i + 1 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * i) := by
              calc
                ((i + 1 : ℕ) : ℝ) ^ 3 ≤ ((2 : ℝ) ^ i) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
                _ = (2 : ℝ) ^ (3 * i) := by
                    rw [← pow_mul]
                    congr 1
                    ring
            exact mul_le_mul_of_nonneg_right hle3 (by positivity)
    _ = ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i * (m - 3)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hsplit : i * m = i * 3 + i * (m - 3) := by
              have h₃ : 3 + (m - 3) = m := by omega
              calc
                i * m = i * (3 + (m - 3)) := by rw [h₃]
                _ = i * 3 + i * (m - 3) := by rw [Nat.mul_add]
            calc
              (2 : ℝ) ^ (3 * i) * (1 / 2 : ℝ) ^ (i * m)
                  = (2 : ℝ) ^ (3 * i) * (1 / 2 : ℝ) ^ (i * 3 + i * (m - 3)) := by rw [hsplit]
              _ = (2 : ℝ) ^ (3 * i) * ((1 / 2 : ℝ) ^ (i * 3) * (1 / 2 : ℝ) ^ (i * (m - 3))) := by
                  rw [pow_add]
              _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (3 * i) * (1 / 2 : ℝ) ^ (i * (m - 3)) := by
                  rw [mul_pow]
                  ring
              _ = (1 / 2 : ℝ) ^ (i * (m - 3)) := by norm_num
    _ ≤ ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i := by
            apply Finset.sum_le_sum
            intro i hi
            have hle : i ≤ i * (m - 3) := by
              have h₁ : 1 ≤ m - 3 := by omega
              simpa using (Nat.mul_le_mul_left i h₁)
            exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
              (by norm_num : (1 / 2 : ℝ) ≤ 1) hle
    _ ≤ 2 := hgeom

/-- Per-band reduction of the tail loss and band geometry: for an admissible band `i` with a
nonempty retained list, `u_i^{j-64} t_i^{21} ≤ 2^{42}·27·c₀^{-21}·j³(i+1)³·16^{-m}·2^{-im}` with
`m = j - 85`. -/
private lemma band_tail_reduction (D : ℝ) (J j i : ℕ) (hband_i : ModelBandData D J j i)
    (hR : 1 ≤ retainedCount D j i) (hj89 : 89 ≤ j) :
    bandUpper i ^ ((j : ℤ) - 64) * tailLoss D J j i ^ 21 ≤
      (2 : ℝ) ^ 42 * 27 * (endpointConstant⁻¹ ^ 21) * (j : ℝ) ^ 3 *
        ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ (j - 85) * (1 / 2 : ℝ) ^ (i * (j - 85)) := by
  have hjpos' : 0 < (j : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 89) hj89)
  have hjge1 : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 89) hj89)
  have hm85 : 85 ≤ j := by omega
  let m : ℕ := j - 85
  let n64 : ℤ := (j : ℤ) - 64
  let u : ℕ → ℝ := bandUpper
  let t : ℕ → ℝ := fun i => tailLoss D J j i
  let θ : ℕ → ℝ := fun i => endpointExponent D J j i
  let N : ℕ → ℝ := fun i => (bandWork j i : ℝ)
  change u i ^ n64 * t i ^ 21 ≤
      (2 : ℝ) ^ 42 * 27 * (endpointConstant⁻¹ ^ 21) * (j : ℝ) ^ 3 *
        ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m)
  have hθpos : 0 < θ i := by
    dsimp [θ]
    exact endpointExponent_pos D J j i hband_i hR
  have hθlt1 : θ i ≤ 1 := by
    have h := endpointExponent_lt D J j i hband_i hR
    dsimp [θ]
    linarith
  have hwge : bandUpper i / 2 ≤ bandLower D J i :=
    le_trans (le_max_right (bandBottom D J) (bandUpper i / 2)) (band_lower_control D J j i hband_i)
  have hupos : 0 < bandUpper i := by
    dsimp [bandUpper, bandTop]
    positivity
  have hunn : 0 ≤ u i ^ n64 := (zpow_pos hupos n64).le
  have hwpos : 0 < bandLower D J i := lt_of_lt_of_le (by
    dsimp [bandUpper, bandTop]
    positivity) hwge
  have hNnonneg : 0 ≤ N i := by
    dsimp [N]
    positivity
  have hNge1 : 1 ≤ 2 + N i := by linarith [hNnonneg]
  have hjmulpos : 0 < (j : ℝ) * θ i := mul_pos hjpos' hθpos
  have hθinvge1 : 1 ≤ (θ i)⁻¹ := by
    simpa using ((inv_le_inv₀ (by norm_num) hθpos).2 hθlt1)
  have ht : t i ≤ 2 * (θ i)⁻¹ := by
    have h₁ : ((j : ℝ) * θ i)⁻¹ ≤ (θ i)⁻¹ := by
      have hjmul : θ i ≤ (j : ℝ) * θ i := by
        nlinarith
      exact (inv_le_inv₀ hjmulpos hθpos).2 hjmul
    dsimp [t, θ]
    unfold tailLoss
    nlinarith
  have htpos : 0 ≤ t i := by
    have h₂ : 0 < ((j : ℝ) * θ i)⁻¹ := inv_pos.mpr hjmulpos
    dsimp [t, θ]
    unfold tailLoss
    nlinarith
  have ht21 : t i ^ 21 ≤ (2 : ℝ) ^ 21 * (θ i)⁻¹ ^ 21 := by
    calc
      t i ^ 21 ≤ (2 * (θ i)⁻¹) ^ 21 := pow_le_pow_left₀ htpos ht 21
      _ = (2 : ℝ) ^ 21 * (θ i)⁻¹ ^ 21 := by rw [mul_pow]
  -- endpoint lower bound inverted and raised
  have hlow := endpoint_lower D J j i hband_i hR
  -- θ ≥ c₀·w·(2+N)^{-1/10}
  have hlowpos : 0 < endpointConstant * bandLower D J i * (2 + N i) ^ (-(1 / 10 : ℝ)) := by
    have h₁ : 0 < (2 + N i) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith [hNnonneg]) _
    exact mul_pos (mul_pos endpointConstant_pos hwpos) h₁
  have hinv' : (θ i)⁻¹ ≤
      (endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * (2 + N i) ^ (1 / 10 : ℝ) := by
    -- invert the endpoint lower bound and expand the inverse of the product
    have h₀ : (θ i)⁻¹ ≤ (endpointConstant * bandLower D J i * (2 + N i) ^ (-(1 / 10 : ℝ)))⁻¹ := by
      dsimp [θ]
      exact (inv_le_inv₀ hθpos hlowpos).mpr hlow
    have h₁ : (endpointConstant * bandLower D J i * (2 + N i) ^ (-(1 / 10 : ℝ)))⁻¹ =
        (endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * (2 + N i) ^ (1 / 10 : ℝ) := by
      -- (a·b·c)⁻¹ = a⁻¹·b⁻¹·c⁻¹ with c⁻¹ = (2+N)^{1/10}
      have h₂ : ((2 + N i) ^ (-(1 / 10 : ℝ)))⁻¹ = (2 + N i) ^ (1 / 10 : ℝ) := by
        rw [Real.rpow_neg (by linarith [hNnonneg] : (0 : ℝ) ≤ 2 + N i)]
        simp
      calc
        (endpointConstant * bandLower D J i * (2 + N i) ^ (-(1 / 10 : ℝ)))⁻¹
            = (endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * ((2 + N i) ^ (-(1 / 10 : ℝ)))⁻¹ := by
                rw [mul_inv_rev, mul_inv_rev]
                ring
        _ = (endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * (2 + N i) ^ (1 / 10 : ℝ) := by
                rw [h₂]
    exact h₀.trans_eq h₁
  have hinv21 : (θ i)⁻¹ ^ 21 ≤
      (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 * (2 + N i) ^ 3 := by
    have h₁ : (θ i)⁻¹ ^ 21 ≤
        ((endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * (2 + N i) ^ (1 / 10 : ℝ)) ^ 21 :=
      pow_le_pow_left₀ (by positivity) hinv' 21
    calc
      (θ i)⁻¹ ^ 21 ≤
          ((endpointConstant)⁻¹ * (bandLower D J i)⁻¹ * (2 + N i) ^ (1 / 10 : ℝ)) ^ 21 := h₁
      _ = (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
          ((2 + N i) ^ (1 / 10 : ℝ)) ^ 21 := by
          simp [mul_pow]
      _ ≤ (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 * (2 + N i) ^ 3 := by
          have h₂ : ((2 + N i) ^ (1 / 10 : ℝ)) ^ 21 ≤ (2 + N i) ^ 3 := by
            have hbase : 1 ≤ 2 + N i := by linarith [hNnonneg]
            have hexp : (21 : ℝ) / 10 ≤ (3 : ℝ) := by norm_num
            have h₀ : ((2 + N i) ^ (1 / 10 : ℝ)) ^ 21 = (2 + N i) ^ ((21 : ℝ) / 10) := by
              rw [← Real.rpow_mul_natCast (by linarith [hNnonneg] : (0 : ℝ) ≤ 2 + N i)]
              congr 1
              norm_num
            rw [h₀]
            have h₃ : (2 + N i) ^ (3 : ℝ) = (2 + N i) ^ 3 := Real.rpow_natCast (2 + N i) 3
            rw [← h₃]
            exact Real.rpow_le_rpow_of_exponent_le hbase hexp
          have hnn : 0 ≤ (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 := by
            exact mul_nonneg (pow_nonneg (inv_nonneg.mpr endpointConstant_pos.le) 21)
              (pow_nonneg (inv_nonneg.mpr hwpos.le) 21)
          exact mul_le_mul_of_nonneg_left h₂ hnn
  -- (2+N)^3 ≤ (3j(i+1))^3 and w⁻²¹ ≤ 2²¹·u⁻²¹
  have hN3 : (2 + N i) ^ 3 ≤ (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 := by
    have h₁ : 2 + N i ≤ 3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ) := by
      dsimp [N, bandWork]
      rw [Nat.cast_mul]
      -- N = j(i+1); 2 + j(i+1) ≤ 3j(i+1) since 1 ≤ j(i+1)
      have h₂ : (1 : ℝ) ≤ (j : ℝ) * ((i + 1 : ℕ) : ℝ) := by
        have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (1 : ℕ) ≤ i + 1)
        exact (by ring : (1 : ℝ) = 1 * 1).trans_le
          (mul_le_mul hjge1 hi1 (by norm_num : (0 : ℝ) ≤ 1) hjpos'.le)
      nlinarith
    exact pow_le_pow_left₀ (by positivity) h₁ 3
  have hwinv : (bandLower D J i)⁻¹ ^ 21 ≤ (2 : ℝ) ^ 21 * (bandUpper i)⁻¹ ^ 21 := by
    have h₁ : (bandLower D J i)⁻¹ ≤ 2 * (bandUpper i)⁻¹ := by
      have h₂ : (bandLower D J i)⁻¹ ≤ (bandUpper i / 2)⁻¹ :=
        (inv_le_inv₀ hwpos (div_pos hupos (by norm_num))).2 hwge
      calc
        (bandLower D J i)⁻¹ ≤ (bandUpper i / 2)⁻¹ := h₂
        _ = 2 * (bandUpper i)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv_rev]
            norm_num
    have h₁' : 0 ≤ (bandLower D J i)⁻¹ := (inv_nonneg.mpr hwpos.le)
    calc
      (bandLower D J i)⁻¹ ^ 21 ≤ (2 * (bandUpper i)⁻¹) ^ 21 := pow_le_pow_left₀ h₁' h₁ 21
      _ = (2 : ℝ) ^ 21 * (bandUpper i)⁻¹ ^ 21 := by rw [mul_pow]
  -- assemble: u^n64·t^21 ≤ ...
  have hpowu : u i ^ n64 * u i ^ (-21 : ℤ) = u i ^ ((j : ℤ) - 85) := by
    dsimp [n64, u]
    rw [← zpow_add₀ (ne_of_gt hupos)]
    congr 1
    ring
  have huw : u i ^ n64 * (bandUpper i)⁻¹ ^ 21 ≤ u i ^ ((j : ℤ) - 85) := by
    -- u^n64·(u⁻¹)^21 = u^(n64 - 21) = u^{(j:ℤ)-85}
    have h₁ : u i ^ n64 * (bandUpper i)⁻¹ ^ 21 = u i ^ ((j : ℤ) - 85) := by
      calc
        u i ^ n64 * (bandUpper i)⁻¹ ^ 21 = u i ^ n64 * (bandUpper i ^ 21)⁻¹ := by rw [inv_pow]
        _ = u i ^ n64 * (u i ^ 21)⁻¹ := rfl
        _ = u i ^ n64 * u i ^ (-21 : ℤ) := by
            -- (u^21)⁻¹ = u^{-21}
            have h₂ : (u i ^ 21)⁻¹ = u i ^ (-21 : ℤ) := by
              rw [show (u i ^ 21)⁻¹ = ((u i) ^ (21 : ℤ))⁻¹ by rfl]
              rw [← zpow_neg (u i) (21 : ℤ)]
            rw [h₂]
        _ = u i ^ ((j : ℤ) - 85) := hpowu
    exact h₁.le
  have hupow : u i ^ ((j : ℤ) - 85) =
      (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m) := by
    -- u = bandTop/2^i = (1/16)/2^i; u^{(j:ℤ)-85} = u^m = (1/16)^m·(1/2)^{im}
    have hu : u i = (1 / 16 : ℝ) * ((2 : ℝ) ^ i)⁻¹ := by
      dsimp [u]
      unfold bandUpper bandTop
      field_simp
    have hn : (u i) ^ ((j : ℤ) - 85) = (u i) ^ (m : ℤ) := by
      congr 1
      exact (Nat.cast_sub hm85).symm
    calc
      u i ^ ((j : ℤ) - 85) = (u i) ^ (m : ℤ) := hn
      _ = (u i) ^ m := by
          rw [← zpow_natCast]
      _ = ((1 / 16 : ℝ) * ((2 : ℝ) ^ i)⁻¹) ^ m := by rw [hu]
      _ = (1 / 16 : ℝ) ^ m * (((2 : ℝ) ^ i)⁻¹) ^ m := by rw [mul_pow]
      _ = (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m) := by
          have h₁ : (((2 : ℝ) ^ i)⁻¹) ^ m = ((2 : ℝ) ^ (i * m))⁻¹ := by
            rw [inv_pow]
            rw [pow_mul]
          rw [h₁]
          have h₂ : ((2 : ℝ) ^ (i * m))⁻¹ = (1 / 2 : ℝ) ^ (i * m) := by
            calc
              ((2 : ℝ) ^ (i * m))⁻¹ = ((2 : ℝ)⁻¹) ^ (i * m) := by rw [inv_pow]
              _ = (1 / 2 : ℝ) ^ (i * m) := by norm_num
          rw [h₂]
  calc
    u i ^ n64 * t i ^ 21
        ≤ u i ^ n64 * ((2 : ℝ) ^ 21 * (θ i)⁻¹ ^ 21) :=
            mul_le_mul_of_nonneg_left ht21 (by positivity)
    _ = (2 : ℝ) ^ 21 * (u i ^ n64 * (θ i)⁻¹ ^ 21) := by ring
    _ ≤ (2 : ℝ) ^ 21 * (u i ^ n64 *
          ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 * (2 + N i) ^ 3)) := by
        have hstep : u i ^ n64 * (θ i)⁻¹ ^ 21 ≤
            u i ^ n64 * ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 * (2 + N i) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv21 hunn
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ ≤ (2 : ℝ) ^ 21 * (u i ^ n64 *
          ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
              (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3)) := by
        have hc : 0 ≤ (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 := by
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr endpointConstant_pos.le) 21)
            (pow_nonneg (inv_nonneg.mpr hwpos.le) 21)
        have hstep : (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 * (2 + N i) ^ 3 ≤
            (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
                (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hN3 hc
        have hstep2 : u i ^ n64 * ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
            (2 + N i) ^ 3) ≤
            u i ^ n64 * ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
                (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hstep hunn
        exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (2 : ℝ) ^ 42 * (endpointConstant)⁻¹ ^ 21 * (u i ^ ((j : ℤ) - 85)) *
          (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 := by
        -- combine u^n64·w⁻²¹ ≤ 2²¹·u^{(j:ℤ)-85}
        have h₁ : u i ^ n64 * (bandLower D J i)⁻¹ ^ 21 ≤ (2 : ℝ) ^ 21 * u i ^ ((j : ℤ) - 85) := by
          calc
            u i ^ n64 * (bandLower D J i)⁻¹ ^ 21 ≤ u i ^ n64 *
                ((2 : ℝ) ^ 21 * (bandUpper i)⁻¹ ^ 21) :=
              mul_le_mul_of_nonneg_left hwinv (by positivity)
            _ = (2 : ℝ) ^ 21 * (u i ^ n64 * (bandUpper i)⁻¹ ^ 21) := by ring
            _ ≤ (2 : ℝ) ^ 21 * u i ^ ((j : ℤ) - 85) :=
              mul_le_mul_of_nonneg_left huw (by positivity)
        -- rearrange the previous bound
        have h₂ : (2 : ℝ) ^ 21 * (u i ^ n64 * (endpointConstant)⁻¹ ^ 21 *
            (bandLower D J i)⁻¹ ^ 21) ≤
            (2 : ℝ) ^ 42 * (endpointConstant)⁻¹ ^ 21 * u i ^ ((j : ℤ) - 85) := by
          calc
            (2 : ℝ) ^ 21 * (u i ^ n64 * (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21)
                = (2 : ℝ) ^ 21 * (endpointConstant)⁻¹ ^ 21 *
                    (u i ^ n64 * (bandLower D J i)⁻¹ ^ 21) := by ring
            _ ≤ (2 : ℝ) ^ 21 * (endpointConstant)⁻¹ ^ 21 *
                ((2 : ℝ) ^ 21 * u i ^ ((j : ℤ) - 85)) := by
                exact mul_le_mul_of_nonneg_left h₁
                  (mul_nonneg (by positivity)
                      (pow_nonneg (inv_nonneg.mpr endpointConstant_pos.le) 21))
            _ = (2 : ℝ) ^ 42 * (endpointConstant)⁻¹ ^ 21 * u i ^ ((j : ℤ) - 85) := by ring
        -- now the full chain with the (2+N)^3 factor
        calc
          (2 : ℝ) ^ 21 * (u i ^ n64 *
              ((endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21 *
                  (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3))
              = (2 : ℝ) ^ 21 * (u i ^ n64 * (endpointConstant)⁻¹ ^ 21 * (bandLower D J i)⁻¹ ^ 21) *
                  (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 := by ring
          _ ≤ (2 : ℝ) ^ 42 * (endpointConstant)⁻¹ ^ 21 * u i ^ ((j : ℤ) - 85) *
                  (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 := by
              exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3 *
          ((i + 1 : ℕ) : ℝ) ^ 3 * u i ^ ((j : ℤ) - 85) := by
        -- (3j(i+1))^3 = 27·j³·(i+1)³
        have h₃ : (3 * (j : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 3 =
            27 * (j : ℝ) ^ 3 * ((i + 1 : ℕ) : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow]
          norm_num
        rw [h₃]
        ring
    _ = (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3 *
          ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m) := by
        rw [hupow]
        ring

/-- **Sum of all band first moments.** Fix a newform `f`, a local class `(s₀, r₀)`,
`0 < aₑ < a₀ < a₁ < a_f` and a smooth nonnegative weight `Φ` with support in `[a₀, a₁]`. For
sufficiently large `J` (with a constant `C > 0` independent of `J`), for all sufficiently large `D`
(depending on `J`) and every `J ≤ j ≤ L / 64` (`L = log D`), with `ρ = ϱ`,
`∑_{i=0}^{M-1} ∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D)} Φ(|Δ|/D) |(M_full / G_f(D, j)) (R^P_{u_i,j} - R^P_{w_i,j})|
  ≤ C D e^{-j}`,
where `M = bandCount D J` and `M_full` is evaluated at the character values `χ_Δ(n)`. -/
theorem detectorBandSum_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hr₀ : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦn : ∀ x, 0 ≤ Φ x) (hΦt : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ,
      J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ i ∈ Finset.range (bandCount D J), ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ)‖
        ≤ C * D * Real.exp (-(j : ℝ)) := by
  -- exponential absorption: j⁴ ≤ e^{(31/64)j} for j ≥ N₄
  rcases (exists_pow_le_exp 4 (31 / 64) (by norm_num)) with ⟨N₄, hN₄⟩
  let J₀ : ℕ := max (max (max 256 (2 * minDegree)) (max 89 N₄)) (initialDerivativeOrder f)
  refine ⟨J₀, ?_⟩
  intro J hJ₀'
  have hJinit : initialDerivativeOrder f ≤ J := le_trans (le_max_right _ _) hJ₀'
  have hJ₀ : max (max 256 (2 * minDegree)) (max 89 N₄) ≤ J := le_trans (le_max_left _ _) hJ₀'
  have hJbig : max 256 (2 * minDegree) ≤ J := le_trans (le_max_left _ _) hJ₀
  have hJ89 : 89 ≤ J := le_trans (le_max_left 89 N₄) (le_trans (le_max_right _ _) hJ₀)
  have hJN : N₄ ≤ J := le_trans (le_max_right 89 N₄) (le_trans (le_max_right _ _) hJ₀)
  have hJpos : 0 < J := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 89) hJ89
  -- the first moment bound for this J
  rcases (detectorBandFirstMoment_le hRP f s₀ r₀ hs₀ hr₀ hsr ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f Φ hΦs
      hΦn hΦt J hJinit) with ⟨C₁, hC₁pos, D₀₁, hfirst'⟩
  -- retained-list nonemptiness, and the band bottom
  rcases (retainedCount_pos_of_large J) with ⟨D₀₂, hret'⟩
  rcases (bandBottom_lt_bandTop_of_large J hJpos) with ⟨D₀₃, hbb'⟩
  let D₀ : ℝ := max (max D₀₁ D₀₂) (max D₀₃ (Real.exp (Real.exp 1) + 1))
  let C : ℝ := C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant⁻¹ ^ 21) * 2 * Real.exp (85 * Real.log 16)
  refine ⟨C, ?_, D₀, ?_⟩
  · dsimp [C]
    have hE : 0 < endpointConstant := endpointConstant_pos
    positivity
  · intro D hD j hj₁ hj₂
    have hD₁ : D₀₁ ≤ D := le_trans (le_max_left D₀₁ D₀₂) (le_trans (le_max_left _ _) hD)
    have hD₂ : D₀₂ ≤ D := le_trans (le_max_right D₀₁ D₀₂) (le_trans (le_max_left _ _) hD)
    have hD₃ : D₀₃ ≤ D :=
      le_trans (le_max_left D₀₃ _) (le_trans (le_max_right _ _) hD)
    have hDexp : Real.exp (Real.exp 1) + 1 ≤ D :=
      le_trans (le_max_right D₀₃ _) (le_trans (le_max_right _ _) hD)
    have hDgt1 : 1 < D := by nlinarith [Real.exp_pos (Real.exp 1), hDexp]
    have hDpos : 0 < D := lt_trans (by norm_num : (0 : ℝ) < 1) hDgt1
    have hj89 : 89 ≤ j := le_trans hJ89 hj₁
    have hjN : N₄ ≤ j := le_trans hJN hj₁
    have hjpos' : 0 < (j : ℝ) := by
      have h := (le_trans hJ89 hj₁ : 89 ≤ j)
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 89) h)
    have hjge1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 89) (le_trans hJ89 hj₁))
    let m : ℕ := j - 85
    have hm4 : 4 ≤ m := by
      dsimp [m]
      omega
    have hm85 : 85 ≤ j := by omega
    have hmj : (m : ℝ) = (j : ℝ) - 85 := by
      dsimp [m]
      exact (Nat.cast_sub hm85)
    let F : Finset ℤ := nativeAveragingFamily f s₀ r₀ D a₀ a₁
    let e : ℝ := Real.exp ((1 / 2 + coefficientCost orderFraction) * j)
    let n64 : ℤ := (j : ℤ) - 64
    let u : ℕ → ℝ := bandUpper
    let t : ℕ → ℝ := fun i => tailLoss D J j i
    let θ : ℕ → ℝ := fun i => endpointExponent D J j i
    let w : ℕ → ℝ := fun i => bandLower D J i
    let N : ℕ → ℝ := fun i => (bandWork j i : ℝ)
    -- every band in the range is admissible
    have hband : ∀ i : ℕ, i < bandCount D J → ModelBandData D J j i := by
      intro i hi
      exact ⟨by nlinarith [Real.exp_pos (Real.exp 1), hDexp], hJbig, hj₁, hj₂, hbb' D hD₃, hi⟩
    -- per-band first-moment bound
    have hfirst : ∀ i : ℕ, i < bandCount D J →
        ∑ Δ ∈ F,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ)‖
            ≤ C₁ * D * (j : ℝ) * e * u i ^ n64 * t i ^ 21 := by
      intro i hi
      simpa [F, e, n64, u, t, tailLoss] using (hfirst' D hD₁ j i (hband i hi))
    -- per-band reduction of the tail-loss and geometry
    have hred : ∀ i : ℕ, i < bandCount D J →
        u i ^ n64 * t i ^ 21 ≤
          (2 : ℝ) ^ 42 * 27 * (endpointConstant⁻¹ ^ 21) * (j : ℝ) ^ 3 *
            ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m) :=
      fun i hi => band_tail_reduction D J j i (hband i hi) (hret' D j i hD₂ (hband i hi)) hj89
    -- sum the reduced bounds over the bands
    have hsumred : ∑ i ∈ Finset.range (bandCount D J), u i ^ n64 * t i ^ 21 ≤
        (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3 * (1 / 16 : ℝ) ^ m * 2 := by
      let A : ℝ := (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3
      calc
        ∑ i ∈ Finset.range (bandCount D J), u i ^ n64 * t i ^ 21
            ≤ ∑ i ∈ Finset.range (bandCount D J),
                A * ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ m * (1 / 2 : ℝ) ^ (i * m) := by
                apply Finset.sum_le_sum
                intro i hi
                have h := hred i (Finset.mem_range.mp hi)
                dsimp [A]
                nlinarith
        _ = A * (1 / 16 : ℝ) ^ m * ∑ i ∈ Finset.range (bandCount D J),
              ((i + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (i * m) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ ≤ A * (1 / 16 : ℝ) ^ m * 2 := by
                exact mul_le_mul_of_nonneg_left (band_series_bound m (bandCount D J) hm4)
                  (by
                    dsimp [A]
                    have hE : 0 < endpointConstant := endpointConstant_pos
                    positivity)
    -- combine with the first moment sum
    calc
      ∑ i ∈ Finset.range (bandCount D J), ∑ Δ ∈ F,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ)‖
          ≤ ∑ i ∈ Finset.range (bandCount D J), C₁ * D * (j : ℝ) * e * u i ^ n64 * t i ^ 21 := by
              apply Finset.sum_le_sum
              intro i hi
              exact hfirst i (Finset.mem_range.mp hi)
      _ = C₁ * D * (j : ℝ) * e * ∑ i ∈ Finset.range (bandCount D J), u i ^ n64 * t i ^ 21 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ ≤ C₁ * D * (j : ℝ) * e *
            ((2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3 *
                (1 / 16 : ℝ) ^ m * 2) := by
              exact mul_le_mul_of_nonneg_left hsumred (by positivity)
      _ ≤ C * D * Real.exp (-(j : ℝ)) := by
          have hCpos' : 0 < C := by
            dsimp [C]
            have hE : 0 < endpointConstant := endpointConstant_pos
            positivity
          -- (1/16)^m = e^{-m·log16} = e^{85·log16}·e^{-j·log16}
          have h16m : (1 / 16 : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log 16) := by
            calc
              (1 / 16 : ℝ) ^ m = ((16 : ℝ)⁻¹) ^ m := by norm_num
              _ = ((16 : ℝ) ^ m)⁻¹ := by rw [inv_pow]
              _ = (Real.exp ((m : ℝ) * Real.log 16))⁻¹ := by
                  congr 1
                  calc
                    (16 : ℝ) ^ m = (Real.exp (Real.log 16)) ^ m := by
                        rw [Real.exp_log (by norm_num : (0 : ℝ) < 16)]
                    _ = Real.exp ((m : ℝ) * Real.log 16) := by
                        rw [← Real.exp_nat_mul]
              _ = Real.exp (-(m : ℝ) * Real.log 16) := by
                  rw [← Real.exp_neg]
                  congr 1
                  ring
          have h16split : Real.exp (-(m : ℝ) * Real.log 16) =
              Real.exp (85 * Real.log 16) * Real.exp (-(j : ℝ) * Real.log 16) := by
            rw [← Real.exp_add]
            congr 1
            rw [hmj]
            ring
          -- the remaining j-dependence
          have hc : (95 / 64 : ℝ) ≤ Real.log 16 - 1 / 2 - coefficientCost orderFraction := by
            have h₁ := log_16_ge
            have h₂ := coefficientCost_orderFraction_le_half
            nlinarith
          have hjnn : 0 ≤ (j : ℝ) := by positivity
          have hcj : (95 / 64 : ℝ) * (j : ℝ) ≤
              (Real.log 16 - 1 / 2 - coefficientCost orderFraction) * (j : ℝ) :=
            mul_le_mul_of_nonneg_right hc hjnn
          have hc' : -(Real.log 16 - 1 / 2 - coefficientCost orderFraction) * (j : ℝ) ≤
              -((95 / 64 : ℝ) * (j : ℝ)) := by
            calc
              -(Real.log 16 - 1 / 2 - coefficientCost orderFraction) * (j : ℝ)
                  = -((Real.log 16 - 1 / 2 - coefficientCost orderFraction) * (j : ℝ)) := by ring
              _ ≤ -((95 / 64 : ℝ) * (j : ℝ)) := by linarith
          have hexple : Real.exp (-(Real.log 16 - 1 / 2 - coefficientCost orderFraction) *
              (j : ℝ)) ≤
              Real.exp (-((95 / 64 : ℝ) * (j : ℝ))) := (Real.exp_le_exp).2 hc'
          have hpow : (j : ℝ) ^ 4 ≤ Real.exp ((31 / 64) * (j : ℝ)) := hN₄ j hjN
          have habsorb : (j : ℝ) ^ 4 * Real.exp (-((95 / 64 : ℝ) * (j : ℝ))) ≤
              Real.exp (-(j : ℝ)) := by
            have h₁ : Real.exp (-((95 / 64 : ℝ) * (j : ℝ))) =
                Real.exp (-(j : ℝ)) * Real.exp (-((31 / 64 : ℝ) * (j : ℝ))) := by
              rw [← Real.exp_add]
              congr 1
              ring
            have h₂ : (j : ℝ) ^ 4 * Real.exp (-((31 / 64 : ℝ) * (j : ℝ))) ≤ 1 := by
              have h₃ : Real.exp ((31 / 64) * (j : ℝ)) *
                  Real.exp (-((31 / 64 : ℝ) * (j : ℝ))) = 1 := by
                rw [← Real.exp_add]
                have h₄ : (31 / 64) * (j : ℝ) + -((31 / 64 : ℝ) * (j : ℝ)) = 0 := by ring
                rw [h₄, Real.exp_zero]
              calc
                (j : ℝ) ^ 4 * Real.exp (-((31 / 64 : ℝ) * (j : ℝ)))
                    ≤ Real.exp ((31 / 64) * (j : ℝ)) * Real.exp (-((31 / 64 : ℝ) * (j : ℝ))) :=
                        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
                _ = 1 := h₃
            calc
              (j : ℝ) ^ 4 * Real.exp (-((95 / 64 : ℝ) * (j : ℝ)))
                  = Real.exp (-(j : ℝ)) * ((j : ℝ) ^ 4 *
                      Real.exp (-((31 / 64 : ℝ) * (j : ℝ)))) := by
                      rw [h₁]
                      ring
              _ ≤ Real.exp (-(j : ℝ)) * 1 := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
              _ = Real.exp (-(j : ℝ)) := by ring
          -- assemble the j-dependent factor
          have hX : (1 / 2 + coefficientCost orderFraction) * j + -(j : ℝ) * Real.log 16 =
              -(Real.log 16 - 1 / 2 - coefficientCost orderFraction) * (j : ℝ) := by ring
          have hmain : (j : ℝ) ^ 4 * e * (1 / 16 : ℝ) ^ m ≤
              Real.exp (85 * Real.log 16) * Real.exp (-(j : ℝ)) := by
            calc
              (j : ℝ) ^ 4 * e * (1 / 16 : ℝ) ^ m
                  = Real.exp (85 * Real.log 16) *
                      ((j : ℝ) ^ 4 * e * Real.exp (-(j : ℝ) * Real.log 16)) := by
                      rw [h16m, h16split]
                      ring
              _ = Real.exp (85 * Real.log 16) * ((j : ℝ) ^ 4 *
                      Real.exp (-(Real.log 16 - 1 / 2 - coefficientCost orderFraction) *
                          (j : ℝ))) := by
                      dsimp [e]
                      calc
                        Real.exp (85 * Real.log 16) *
                            ((j : ℝ) ^ 4 * e * Real.exp (-(j : ℝ) * Real.log 16))
                            = Real.exp (85 * Real.log 16) * ((j : ℝ) ^ 4 *
                                (Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
                                  Real.exp (-(j : ℝ) * Real.log 16))) := by ring
                        _ = Real.exp (85 * Real.log 16) * ((j : ℝ) ^ 4 *
                                Real.exp (-(Real.log 16 - 1 / 2 - coefficientCost orderFraction) *
                                    (j : ℝ))) := by
                                congr 1
                                rw [← Real.exp_add, hX]
              _ ≤ Real.exp (85 * Real.log 16) * ((j : ℝ) ^ 4 *
                      Real.exp (-((95 / 64 : ℝ) * (j : ℝ)))) := by
                      exact mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hexple (by positivity))
                        (Real.exp_pos _).le
              _ ≤ Real.exp (85 * Real.log 16) * Real.exp (-(j : ℝ)) := by
                      exact mul_le_mul_of_nonneg_left habsorb (Real.exp_pos _).le
          -- combine with hmain: multiply by C₁·2^42·27·c₀⁻²¹·2·D
          calc
            C₁ * D * (j : ℝ) * e * ((2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * (j : ℝ) ^ 3 *
                (1 / 16 : ℝ) ^ m * 2)
                = C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * 2 * D * (j : ℝ) ^ 4 * e *
                    (1 / 16 : ℝ) ^ m := by ring
            _ ≤ C * D * Real.exp (-(j : ℝ)) := by
                have hcoef : 0 ≤ C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * 2 * D := by
                  have hE : 0 < endpointConstant := endpointConstant_pos
                  positivity
                calc
                  C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * 2 * D * (j : ℝ) ^ 4 * e *
                      (1 / 16 : ℝ) ^ m
                      = (C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * 2 * D) *
                          ((j : ℝ) ^ 4 * e * (1 / 16 : ℝ) ^ m) := by ring
                  _ ≤ (C₁ * (2 : ℝ) ^ 42 * 27 * (endpointConstant)⁻¹ ^ 21 * 2 * D) *
                          (Real.exp (85 * Real.log 16) * Real.exp (-(j : ℝ))) :=
                      mul_le_mul_of_nonneg_left hmain hcoef
                  _ = C * D * Real.exp (-(j : ℝ)) := by
                      dsimp [C]
                      ring

end AnalyticRankExpDecay

end
