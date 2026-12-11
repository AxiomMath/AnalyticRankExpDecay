module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

import AnalyticRankExpDecay.Count.BandNorm.ActualSide
import AnalyticRankExpDecay.Count.BandNorm.Model
import AnalyticRankExpDecay.Count.BandNorm.TransferProfiles
import AnalyticRankExpDecay.Count.BandNorm.TransferSetup
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.DerivativeKernel.TaylorRemainder
import AnalyticRankExpDecay.Detector.HeatReflection
import AnalyticRankExpDecay.Mollifier.PrimitiveClass
import AnalyticRankExpDecay.PrimeModel.CompanionProduct
import AnalyticRankExpDecay.Count.BandNorm.Profiles
import AnalyticRankExpDecay.DerivativeKernel.BandFourierIntegral
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The band norm on the actual family

`detectorBandActualNorm_le` is the actual-family analogue of `detectorBandModelNorm_le`: the
weighted `L²` norm over the native family `𝒜_{f,s₀,r₀}(D)` of
`(B_i / G_f(D, j)) (R^P_{u_i,j} - R^P_{w_i,j})` is `≪ √D j e^{(1/2 + a_ϱ) j} u_i^{j-64}
[1 + (j θ_i)⁻¹]⁵`. The proof applies the homogeneous class transfer to the transfer profile, bounds
the truncation, transfer and central error terms by the main term once `D` is large, and closes
with the model bound.

## Main results

* `detectorBandActualNorm_le`: the band norm after homogeneous transfer.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2, the actual norm in (116).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

/-! ### Absorbing the error terms -/

private theorem actual_bound_combine (W T Q IΦ C' EM D X M K151 : ℝ) (hW : W ≤ 2 * T + 2 * Q)
    (hT : T ≤ D / 2 * IΦ * M ^ 2 + C' * EM) (hM : M ≤ (K151 + 1) * X) (hM0 : 0 ≤ M)
    (hEM : EM ≤ D * X ^ 2) (hQ : Q ≤ D * X ^ 2) (hIΦ : 0 ≤ IΦ) (hC' : 0 < C') (hD : 0 ≤ D) :
    W ≤ (IΦ * (K151 + 1) ^ 2 + 2 * C' + 2) * D * X ^ 2 := by
  have h1 : M ^ 2 ≤ ((K151 + 1) * X) ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have h2 : D / 2 * IΦ * M ^ 2 ≤ D / 2 * IΦ * ((K151 + 1) * X) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : C' * EM ≤ C' * (D * X ^ 2) := mul_le_mul_of_nonneg_left hEM hC'.le
  nlinarith

/-- `C L² e^{pL} ≤ e^{q L²}` for large `L`. -/
private theorem exists_mul_sq_mul_exp_le_exp_sq (C p q : ℝ) (hq : 0 < q) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → C * L ^ 2 * Real.exp (p * L) ≤ Real.exp (q * L ^ 2) := by
  obtain ⟨L₁, hL₁⟩ := exists_mul_rpow_le_exp 2 C (q / 2) 2 (by positivity) (by norm_num)
  refine ⟨max (max L₁ 0) (2 * |p| / q), fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL0 : 0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLp : 2 * |p| / q ≤ L := le_trans (le_max_right _ _) hL
  have h1 := hL₁ L hL1
  rw [show (L : ℝ) ^ (2 : ℝ) = L ^ 2 by norm_cast] at h1
  have h2 : p * L ≤ q / 2 * L ^ 2 := by
    have : 2 * |p| ≤ q * L := by
      have := (div_le_iff₀ hq).mp hLp
      linarith
    nlinarith [le_abs_self p, abs_nonneg p]
  have h3 : Real.exp (p * L) ≤ Real.exp (q / 2 * L ^ 2) := Real.exp_le_exp.mpr h2
  have hC0 : C * L ^ 2 ≤ Real.exp (q / 2 * L ^ 2) := by
    simpa using h1
  calc C * L ^ 2 * Real.exp (p * L) ≤ Real.exp (q / 2 * L ^ 2) * Real.exp (q / 2 * L ^ 2) := by
        rcases le_or_gt 0 (C * L ^ 2) with h | h
        · exact mul_le_mul hC0 h3 (Real.exp_pos _).le (Real.exp_pos _).le
        · have : C * L ^ 2 * Real.exp (p * L) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h.le (Real.exp_pos _).le
          exact this.trans (by positivity)
    _ = Real.exp (q * L ^ 2) := by rw [← Real.exp_add]; ring_nf

private theorem divisorFunction_le_pow (h n : ℕ) : divisorFunction h n ≤ n ^ h := by
  unfold divisorFunction
  split_ifs with hn
  · exact Nat.zero_le _
  · calc _ ≤ (Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 n)).card := Finset.card_filter_le _ _
      _ = n ^ h := by simp

private theorem transferError_term_le (D w Y Mm C133 C149 a u : ℝ) (j : ℕ) (hD : 1 ≤ D)
    (hL1 : 1 ≤ Real.log D)
    (hw : Real.log D ^ (-(1 / 32 : ℝ)) ≤ w) (hw1 : w ≤ 1 / 16) (hj : (j : ℝ) ≤ Real.log D)
    (hY1 : 1 ≤ Y) (hY : 2 * Y ≤ C133 * D ^ (1 - w / 2) * Real.log D ^ 2)
    (hUN : D ^ (w / 64) * Y ≤ D) (hu : 0 < u) (hM0 : 0 ≤ Mm)
    (hM : Mm ≤ C149 * (1 + (j : ℝ)) ^ 44 * Real.exp (a * j) * u ^ j) (hC149 : 0 < C149)
    (hC133 : 0 < C133)
    (hasym : 128 ^ 73 * C133 * C149 ^ 2 * 2 ^ 88 * Real.log D ^ 70093 ≤
      Real.exp ((29 / 64) * Real.log D ^ (31 / 32 : ℝ))) :
    transferError D (D ^ (w / 64)) Y (w / 128) * Mm ^ 2 ≤ D * (Real.exp (a * j) * u ^ j) ^ 2 := by
  set L := Real.log D with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hLw0 : 0 < L ^ (-(1 / 32 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hw0 : 0 < w := lt_of_lt_of_le hLw0 hw
  -- the factor ε^{-73}
  have he1 : (w / 128) ^ (-(73 : ℤ)) ≤ 128 ^ 73 * L ^ 3 := by
    rw [zpow_neg, show ((73 : ℤ)) = ((73 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow, inv_div]
    have h1 : 1 / w ≤ L ^ (1 / 32 : ℝ) := by
      rw [div_le_iff₀ hw0]
      have : L ^ (1 / 32 : ℝ) * L ^ (-(1 / 32 : ℝ)) = 1 := by
        rw [← Real.rpow_add hL0]; norm_num
      nlinarith [Real.rpow_pos_of_pos hL0 (1 / 32 : ℝ)]
    have h2 : L ^ (1 / 32 : ℝ) ≤ L := by
      calc L ^ (1 / 32 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    have h3 : 128 / w ≤ 128 * L ^ (1 / 32 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 128)
      rw [show (128 : ℝ) / w = 128 * (1 / w) by ring]
      exact this
    have h4 : (128 / w) ^ 73 ≤ (128 * L ^ (1 / 32 : ℝ)) ^ 73 :=
      pow_le_pow_left₀ (by positivity) h3 73
    have h5 : (128 * L ^ (1 / 32 : ℝ)) ^ 73 = 128 ^ 73 * L ^ (73 / 32 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 32 : ℝ)), ← Real.rpow_mul hL0.le]
      norm_num
    have h6 : L ^ (73 / 32 : ℝ) ≤ L ^ 3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc (128 / w) ^ 73 ≤ 128 ^ 73 * L ^ (73 / 32 : ℝ) := h4.trans h5.le
      _ ≤ 128 ^ 73 * L ^ 3 := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- `U² = D^{w/32}`
  have he2 : (D ^ (w / 64)) ^ 2 = D ^ (w / 32) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num; ring_nf
  have hY0 : 0 ≤ Y := by linarith
  have he3 : Y ≤ C133 * D ^ (1 - w / 2) * L ^ 2 := by
    have : 0 ≤ C133 * D ^ (1 - w / 2) * L ^ 2 := by positivity
    linarith
  have hU1 : 1 ≤ D ^ (w / 64) := Real.one_le_rpow hD (by positivity)
  have he4 : (D ^ (w / 64) * Y) ^ (2 * (w / 128)) ≤ D ^ (w / 64) := by
    have := Real.rpow_le_rpow (by positivity) hUN (by positivity : (0 : ℝ) ≤ 2 * (w / 128))
    calc (D ^ (w / 64) * Y) ^ (2 * (w / 128)) ≤ D ^ (2 * (w / 128)) := this
      _ = D ^ (w / 64) := by ring_nf
  have hTE : transferError D (D ^ (w / 64)) Y (w / 128) ≤
      128 ^ 73 * C133 * L ^ 70005 * D ^ (1 - 29 * w / 64) := by
    unfold transferError
    rw [he2]
    have hDpow : D ^ (w / 32) * D ^ (1 - w / 2) * D ^ (w / 64) = D ^ (1 - 29 * w / 64) := by
      rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]; ring_nf
    have hp1 : 0 ≤ (w / 128) ^ (-(73 : ℤ)) := by positivity
    calc (w / 128) ^ (-(73 : ℤ)) * L ^ 70000 * D ^ (w / 32) * Y *
        (D ^ (w / 64) * Y) ^ (2 * (w / 128))
        ≤ (128 ^ 73 * L ^ 3) * L ^ 70000 * D ^ (w / 32) * (C133 * D ^ (1 - w / 2) * L ^ 2) *
            D ^ (w / 64) := by gcongr
      _ = 128 ^ 73 * C133 * L ^ 70005 * (D ^ (w / 32) * D ^ (1 - w / 2) * D ^ (w / 64)) := by ring
      _ = _ := by rw [hDpow]
  -- the seminorm square
  have hM2 : Mm ^ 2 ≤ C149 ^ 2 * 2 ^ 88 * L ^ 88 * (Real.exp (a * j) * u ^ j) ^ 2 := by
    have h1 : (1 + (j : ℝ)) ≤ 2 * L := by linarith
    have h2 : (1 + (j : ℝ)) ^ 88 ≤ (2 * L) ^ 88 := pow_le_pow_left₀ (by positivity) h1 88
    have h3 := pow_le_pow_left₀ hM0 hM 2
    calc Mm ^ 2 ≤ (C149 * (1 + (j : ℝ)) ^ 44 * Real.exp (a * j) * u ^ j) ^ 2 := h3
      _ = C149 ^ 2 * (1 + (j : ℝ)) ^ 88 * (Real.exp (a * j) * u ^ j) ^ 2 := by ring
      _ ≤ C149 ^ 2 * (2 * L) ^ 88 * (Real.exp (a * j) * u ^ j) ^ 2 := by gcongr
      _ = _ := by ring
  -- the decay of `D^{-29w/64}`
  have hwL : L ^ (31 / 32 : ℝ) ≤ w * L := by
    have : L ^ (31 / 32 : ℝ) = L ^ (-(1 / 32 : ℝ)) * L := by
      rw [show (31 / 32 : ℝ) = -(1 / 32) + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right hw hL0.le
  have hDdec : 128 ^ 73 * C133 * C149 ^ 2 * 2 ^ 88 * L ^ 70093 ≤ D ^ (29 * w / 64) := by
    refine hasym.trans ?_
    rw [Real.rpow_def_of_pos hD0, Real.exp_le_exp]
    rw [← hLdef]
    nlinarith
  have hsplit : D ^ (1 - 29 * w / 64) * D ^ (29 * w / 64) = D := by
    rw [← Real.rpow_add hD0]; norm_num
  have hpos : 0 < D ^ (1 - 29 * w / 64) := Real.rpow_pos_of_pos hD0 _
  have hX0 : 0 ≤ (Real.exp (a * j) * u ^ j) ^ 2 := by positivity
  calc transferError D (D ^ (w / 64)) Y (w / 128) * Mm ^ 2
      ≤ (128 ^ 73 * C133 * L ^ 70005 * D ^ (1 - 29 * w / 64)) *
          (C149 ^ 2 * 2 ^ 88 * L ^ 88 * (Real.exp (a * j) * u ^ j) ^ 2) := by
        apply mul_le_mul hTE hM2 (by positivity) (by positivity)
    _ = (128 ^ 73 * C133 * C149 ^ 2 * 2 ^ 88 * L ^ 70093) * D ^ (1 - 29 * w / 64) *
          (Real.exp (a * j) * u ^ j) ^ 2 := by ring
    _ ≤ D ^ (29 * w / 64) * D ^ (1 - 29 * w / 64) * (Real.exp (a * j) * u ^ j) ^ 2 := by gcongr
    _ = D * (Real.exp (a * j) * u ^ j) ^ 2 := by rw [mul_comm (D ^ (29 * w / 64)), hsplit]

private theorem exp_neg_sq_le_pow (L u : ℝ) (j : ℕ) (hL1 : 1 ≤ L) (hu : L ^ (-(1 / 32 : ℝ)) ≤ u)
    (hj : (j : ℝ) ≤ L / 64) : Real.exp (-(L ^ 2 / 2048)) ≤ u ^ j := by
  have hL0 : 0 < L := by linarith
  have h1 : (L ^ (-(1 / 32 : ℝ))) ^ j ≤ u ^ j := pow_le_pow_left₀ (by positivity) hu j
  have h2 : (L ^ (-(1 / 32 : ℝ))) ^ j = Real.exp (-((j : ℝ) / 32) * Real.log L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]
    congr 1; ring
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h3 : -(L ^ 2 / 2048) ≤ -((j : ℝ) / 32) * Real.log L := by
    have : (j : ℝ) / 32 * Real.log L ≤ L / 2048 * L := by
      have hj0 : (0 : ℝ) ≤ j := by positivity
      calc (j : ℝ) / 32 * Real.log L ≤ (L / 64) / 32 * L := by gcongr
        _ = L / 2048 * L := by ring
    nlinarith
  calc Real.exp (-(L ^ 2 / 2048)) ≤ Real.exp (-((j : ℝ) / 32) * Real.log L) :=
        Real.exp_le_exp.mpr h3
    _ = _ := h2.symm
    _ ≤ u ^ j := h1

private theorem truncation_term_le (D G CG Bmax C₀ Mk C140 a κ Y C133 u : ℝ) (j : ℕ) (hD : 1 ≤ D)
    (hL1 : 1 ≤ Real.log D) (hG : 0 < G) (hGinv : G⁻¹ ≤ CG) (hB0 : 0 ≤ Bmax)
    (hB : Bmax ≤ C₀ * Real.log D * D) (hMk0 : 0 ≤ Mk) (hMk : Mk ≤ C140 * Real.exp (a * j))
    (hY0 : 0 ≤ Y) (hY : 2 * Y ≤ C133 * D * Real.log D ^ 2) (hC133 : 0 ≤ C133)
    (hu : Real.log D ^ (-(1 / 32 : ℝ)) ≤ u) (hj : (j : ℝ) ≤ Real.log D / 64)
    (hasym : CG * C₀ * C140 * (4 / 3 : ℝ) ^ κ * (1 + 4 * C133) ^ 2 * Real.log D ^ 2 *
      Real.exp (3 * Real.log D) ≤ Real.exp (1 / 16 * Real.log D ^ 2)) :
    G⁻¹ * Bmax * (Mk * (4 / 3 : ℝ) ^ κ * Real.exp (-(Real.log D ^ 2) / 8) *
      (1 + 8 * Y / Real.log D ^ 2) ^ 2) ≤ Real.exp (a * j) * u ^ j := by
  set L := Real.log D with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hCG : 0 ≤ CG := le_trans (by positivity) hGinv
  have hC₀ : 0 ≤ C₀ := by
    by_contra h
    have : C₀ * L * D < 0 := by
      have : C₀ < 0 := lt_of_not_ge h
      have : 0 < L * D := by positivity
      nlinarith
    linarith
  have hC140 : 0 ≤ C140 := by
    by_contra h
    have : C140 * Real.exp (a * j) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (Real.exp_pos _)
    linarith
  have hD3 : D ^ 3 = Real.exp (3 * L) := by
    rw [hLdef, ← Real.exp_log hD0]; rw [← Real.exp_nat_mul, Real.log_exp]; push_cast; ring_nf
  have h1 : 1 + 8 * Y / L ^ 2 ≤ (1 + 4 * C133) * D := by
    have : 8 * Y / L ^ 2 ≤ 4 * C133 * D := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have h2 : (1 + 8 * Y / L ^ 2) ^ 2 ≤ ((1 + 4 * C133) * D) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hKpos : 0 ≤ CG * C₀ * C140 * (4 / 3 : ℝ) ^ κ * (1 + 4 * C133) ^ 2 := by positivity
  have hstep : G⁻¹ * Bmax * (Mk * (4 / 3 : ℝ) ^ κ * Real.exp (-(L ^ 2) / 8) *
      (1 + 8 * Y / L ^ 2) ^ 2) ≤
      Real.exp (a * j) * ((CG * C₀ * C140 * (4 / 3 : ℝ) ^ κ * (1 + 4 * C133) ^ 2) * L *
        D ^ 3 * Real.exp (-(L ^ 2) / 8)) := by
    calc G⁻¹ * Bmax * (Mk * (4 / 3 : ℝ) ^ κ * Real.exp (-(L ^ 2) / 8) * (1 + 8 * Y / L ^ 2) ^ 2)
        ≤ CG * (C₀ * L * D) * (C140 * Real.exp (a * j) * (4 / 3 : ℝ) ^ κ *
            Real.exp (-(L ^ 2) / 8) * ((1 + 4 * C133) * D) ^ 2) := by gcongr
      _ = _ := by ring
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hlow := exp_neg_sq_le_pow L u j hL1 hu hj
  refine le_trans ?_ hlow
  have hL2 : L ≤ L ^ 2 := by nlinarith
  calc (CG * C₀ * C140 * (4 / 3 : ℝ) ^ κ * (1 + 4 * C133) ^ 2) * L * D ^ 3 *
        Real.exp (-(L ^ 2) / 8)
      ≤ (CG * C₀ * C140 * (4 / 3 : ℝ) ^ κ * (1 + 4 * C133) ^ 2) * L ^ 2 * Real.exp (3 * L) *
        Real.exp (-(L ^ 2) / 8) := by rw [hD3]; gcongr
    _ ≤ Real.exp (1 / 16 * L ^ 2) * Real.exp (-(L ^ 2) / 8) := by gcongr
    _ = Real.exp (-(L ^ 2 / 16)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(L ^ 2 / 2048)) := by
        apply Real.exp_le_exp.mpr; nlinarith

private theorem centralError_term_le (D G CG Bmax C₀ C148 A a₁ Φm SΦ u a : ℝ) (j : ℕ) (hD : 1 ≤ D)
    (hL1 : 1 ≤ Real.log D) (hG : 0 < G) (hGinv : G⁻¹ ≤ CG) (hB0 : 0 ≤ Bmax)
    (hB : Bmax ≤ C₀ * Real.log D * D) (ha₁ : 0 < a₁) (hΦm : 0 ≤ Φm)
    (hS : SΦ ≤ (2 * a₁ * D + 3) * Φm) (hu : 0 ≤ u)
    (hasym : (2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * Real.log D ^ 2 *
      Real.exp ((2 + 2 * |A|) * Real.log D) ≤ Real.exp (1 / 2 * Real.log D ^ 2)) :
    SΦ * (G⁻¹ * Bmax * (|C148| * Real.exp (a * j) * u ^ j * D ^ A *
      Real.exp (-(Real.log D) ^ 2 / 4))) ^ 2 ≤ D * (Real.exp (a * j) * u ^ j) ^ 2 := by
  set L := Real.log D with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hCG : 0 ≤ CG := le_trans (by positivity) hGinv
  have hC₀ : 0 ≤ C₀ := by
    by_contra h
    have : C₀ * L * D < 0 := by
      have : C₀ < 0 := lt_of_not_ge h
      have : 0 < L * D := by positivity
      nlinarith
    linarith
  have hDA : D ^ A ≤ Real.exp (|A| * L) := by
    rw [Real.rpow_def_of_pos hD0, Real.exp_le_exp, ← hLdef, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self A) hL0.le
  have hDsq : D ^ 2 = Real.exp (2 * L) := by
    rw [hLdef, ← Real.exp_log hD0, ← Real.exp_nat_mul, Real.log_exp]; push_cast; ring_nf
  have hBG : G⁻¹ * Bmax ≤ CG * (C₀ * L * D) := mul_le_mul hGinv hB hB0 hCG
  have hBG0 : 0 ≤ G⁻¹ * Bmax := by positivity
  set X := Real.exp (a * j) * u ^ j with hX
  have hX0 : 0 ≤ X := by positivity
  have hin : G⁻¹ * Bmax * (|C148| * Real.exp (a * j) * u ^ j * D ^ A *
      Real.exp (-(L) ^ 2 / 4)) ≤
      CG * (C₀ * L * D) * |C148| * Real.exp (|A| * L) * Real.exp (-(L) ^ 2 / 4) * X := by
    have : |C148| * Real.exp (a * j) * u ^ j * D ^ A * Real.exp (-(L) ^ 2 / 4) =
        (|C148| * D ^ A * Real.exp (-(L) ^ 2 / 4)) * X := by rw [hX]; ring
    rw [this]
    calc G⁻¹ * Bmax * ((|C148| * D ^ A * Real.exp (-(L) ^ 2 / 4)) * X)
        ≤ CG * (C₀ * L * D) * ((|C148| * Real.exp (|A| * L) * Real.exp (-(L) ^ 2 / 4)) * X) := by
          gcongr
      _ = _ := by ring
  have hin0 : 0 ≤ G⁻¹ * Bmax * (|C148| * Real.exp (a * j) * u ^ j * D ^ A *
      Real.exp (-(L) ^ 2 / 4)) := by positivity
  have hsq := pow_le_pow_left₀ hin0 hin 2
  have hS' : SΦ ≤ (2 * a₁ + 3) * Φm * D := by
    have : (2 * a₁ * D + 3) ≤ (2 * a₁ + 3) * D := by nlinarith
    nlinarith
  calc SΦ * (G⁻¹ * Bmax * (|C148| * Real.exp (a * j) * u ^ j * D ^ A *
        Real.exp (-(L) ^ 2 / 4))) ^ 2
      ≤ ((2 * a₁ + 3) * Φm * D) *
          (CG * (C₀ * L * D) * |C148| * Real.exp (|A| * L) * Real.exp (-(L) ^ 2 / 4) * X) ^ 2 :=
        mul_le_mul hS' hsq (by positivity) (by positivity)
    _ = ((2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * L ^ 2 * (Real.exp (|A| * L)) ^ 2 * D ^ 2 *
          (Real.exp (-(L) ^ 2 / 4)) ^ 2) * (D * X ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, mul_pow, mul_pow]; ring
    _ ≤ 1 * (D * X ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hDsq]
        have hstep : (2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * L ^ 2 *
            Real.exp (((2 : ℕ) : ℝ) * (|A| * L)) * Real.exp (2 * L) *
            Real.exp (((2 : ℕ) : ℝ) * (-(L) ^ 2 / 4)) =
            ((2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * L ^ 2 *
              Real.exp ((2 + 2 * |A|) * L)) * Real.exp (-(1 / 2 * L ^ 2)) := by
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, mul_assoc,
            ← Real.exp_add]
          rw [mul_assoc ((2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * L ^ 2), ← Real.exp_add]
          congr 2; push_cast; ring
        rw [hstep]
        calc ((2 * a₁ + 3) * Φm * (CG * C₀ * C148) ^ 2 * L ^ 2 *
              Real.exp ((2 + 2 * |A|) * L)) * Real.exp (-(1 / 2 * L ^ 2))
            ≤ Real.exp (1 / 2 * L ^ 2) * Real.exp (-(1 / 2 * L ^ 2)) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
    _ = D * X ^ 2 := one_mul _

private theorem rpow_mul_numeratorLength_le (D w Y C133 : ℝ) (hD : 1 ≤ D) (hL1 : 1 ≤ Real.log D)
    (hY0 : 0 ≤ Y)
    (hw : Real.log D ^ (-(1 / 32 : ℝ)) ≤ w) (hY : 2 * Y ≤ C133 * D ^ (1 - w / 2) * Real.log D ^ 2)
    (hasym : C133 * Real.log D ^ 2 ≤ Real.exp ((31 / 64) * Real.log D ^ (31 / 32 : ℝ))) :
    D ^ (w / 64) * Y ≤ D := by
  set L := Real.log D with hLdef
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith
  have hwL : L ^ (31 / 32 : ℝ) ≤ w * L := by
    have : L ^ (31 / 32 : ℝ) = L ^ (-(1 / 32 : ℝ)) * L := by
      rw [show (31 / 32 : ℝ) = -(1 / 32) + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right hw hL0.le
  have hdec : C133 * L ^ 2 ≤ D ^ (31 * w / 64) := by
    refine hasym.trans ?_
    rw [Real.rpow_def_of_pos hD0, Real.exp_le_exp, ← hLdef]
    nlinarith
  have hU0 : 0 < D ^ (w / 64) := Real.rpow_pos_of_pos hD0 _
  calc D ^ (w / 64) * Y ≤ D ^ (w / 64) * (C133 * D ^ (1 - w / 2) * L ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hU0.le
        linarith
    _ = (C133 * L ^ 2) * (D ^ (w / 64) * D ^ (1 - w / 2)) := by ring
    _ ≤ D ^ (31 * w / 64) * (D ^ (w / 64) * D ^ (1 - w / 2)) := by gcongr
    _ = D := by
        rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
        rw [show 31 * w / 64 + (w / 64 + (1 - w / 2)) = 1 by ring, Real.rpow_one]

/-! ### Bounds on the transfer data -/

private theorem sum_norm_auxiliary_le (aux : ℕ →₀ ℂ) (C₀ L σ U D : ℝ) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ)
    (haux : ∀ n, ‖aux n‖ ≤ C₀ * L * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ))
    (hsupp : ∀ n ∈ aux.support, 1 ≤ n ∧ (n : ℝ) ≤ U) (hU5 : U ^ 5 ≤ D) (hU : 1 ≤ U) :
    ∑ n ∈ aux.support, ‖aux n‖ ≤ C₀ * L * D := by
  have hsub : aux.support ⊆ Finset.Icc 1 ⌊U⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hsupp n hn
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hcard : (aux.support.card : ℝ) ≤ U := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (aux.support.card : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ U := Nat.floor_le (by linarith)
  have hterm : ∀ n ∈ aux.support, ‖aux n‖ ≤ C₀ * L * U ^ 4 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hsupp n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have hd : (divisorFunction 4 n : ℝ) ≤ (n : ℝ) ^ 4 := by
      exact_mod_cast divisorFunction_le_pow 4 n
    have hpow : (n : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hn4 : (n : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    calc ‖aux n‖ ≤ C₀ * L * (divisorFunction 4 n : ℝ) * (n : ℝ) ^ (-σ) := haux n
      _ ≤ C₀ * L * (n : ℝ) ^ 4 * 1 := by gcongr
      _ ≤ C₀ * L * U ^ 4 := by rw [mul_one]; gcongr
  calc ∑ n ∈ aux.support, ‖aux n‖ ≤ ∑ n ∈ aux.support, C₀ * L * U ^ 4 :=
        Finset.sum_le_sum hterm
    _ = (aux.support.card : ℝ) * (C₀ * L * U ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ U * (C₀ * L * U ^ 4) := by gcongr
    _ = C₀ * L * U ^ 5 := by ring
    _ ≤ C₀ * L * D := by gcongr

private theorem re_model_integral_le (D IΦ M : ℝ) (hD : 0 ≤ D) (Φ : ℝ → ℝ) (hΦn : ∀ x, 0 ≤ Φ x)
    (hΦi : Integrable Φ) (hIΦ : IΦ = ∫ t, Φ t) (E : ℝ → ℂ)
    (hE : ∀ t, Φ t ≠ 0 → ‖E t‖ ≤ M ^ 2) :
    (((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) * E t).re ≤ D / 2 * IΦ * M ^ 2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ t, ‖((Φ t : ℝ) : ℂ) * E t‖ ≤ Φ t * M ^ 2 := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΦn t)]
    by_cases h : Φ t = 0
    · rw [h]; simp
    · exact mul_le_mul_of_nonneg_left (hE t h) (hΦn t)
  calc ∫ t, ‖((Φ t : ℝ) : ℂ) * E t‖ ≤ ∫ t, Φ t * M ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
          (hΦi.mul_const _) (Filter.Eventually.of_forall hpt)
    _ = IΦ * M ^ 2 := by rw [integral_mul_const, hIΦ]

private theorem conductorScale_le_extendedScale (f : HolomorphicNewform) (D ae af y : ℝ)
    (hy : y ∈ Set.Icc ae af) : conductorScale f D y ≤ extendedScale f D ae af := by
  unfold extendedScale
  apply le_csSup
  · apply IsCompact.bddAbove_image isCompact_Icc
    unfold conductorScale
    fun_prop
  · exact ⟨y, hy, rfl⟩

/-- The truncation length dominates `e^{c - w c₋/2} L²`. -/
private theorem log_sq_le_numeratorLength_mul_exp (f : HolomorphicNewform) (D a₀ ae af w t : ℝ)
    (hD : 0 < D)
    (ht : t ∈ Set.Icc ae af) (hae : 0 < ae) (hc : 0 < logConductor f D t) :
    Real.log D ^ 2 ≤ (numeratorLength f D a₀ ae af w : ℝ) *
      Real.exp (w * lowerLogScale f D a₀ / 2 - logConductor f D t) := by
  have ht0 : 0 < t := lt_of_lt_of_le hae ht.1
  have hcs0 : 0 ≤ conductorScale f D t := by unfold conductorScale; positivity
  have hcs : 0 < conductorScale f D t := by
    rcases hcs0.lt_or_eq with h | h
    · exact h
    · exfalso
      unfold logConductor at hc
      rw [← h, Real.log_zero] at hc
      exact lt_irrefl 0 hc
  have hexpc : Real.exp (logConductor f D t) = conductorScale f D t := by
    unfold logConductor; exact Real.exp_log hcs
  have hext := conductorScale_le_extendedScale f D ae af t ht
  set E := Real.exp (-(w * lowerLogScale f D a₀ / 2)) with hE
  have hceil : extendedScale f D ae af * E * Real.log D ^ 2 ≤
      (numeratorLength f D a₀ ae af w : ℝ) := by
    unfold numeratorLength; exact Nat.le_ceil _
  have h1 : conductorScale f D t * E * Real.log D ^ 2 ≤ (numeratorLength f D a₀ ae af w : ℝ) :=
    le_trans (by gcongr) hceil
  have h2 : Real.exp (w * lowerLogScale f D a₀ / 2 - logConductor f D t) =
      E⁻¹ * (conductorScale f D t)⁻¹ := by
    rw [hE, ← hexpc, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [h2]
  have hE0 : 0 < E := Real.exp_pos _
  calc Real.log D ^ 2 = conductorScale f D t * E * Real.log D ^ 2 *
      (E⁻¹ * (conductorScale f D t)⁻¹) := by
        field_simp
    _ ≤ (numeratorLength f D a₀ ae af w : ℝ) * (E⁻¹ * (conductorScale f D t)⁻¹) := by
        gcongr

private theorem one_le_numeratorLength (f : HolomorphicNewform) (D a₀ ae af w : ℝ) (hD : 0 < D)
    (hae : 0 < ae) (haf : ae ≤ af) (hc : 0 < logConductor f D ae) (hL : 0 < Real.log D) :
    1 ≤ numeratorLength f D a₀ ae af w := by
  have hcs0 : 0 ≤ conductorScale f D ae := by unfold conductorScale; positivity
  have hcs : 0 < conductorScale f D ae := by
    rcases hcs0.lt_or_eq with h | h
    · exact h
    · exfalso
      unfold logConductor at hc
      rw [← h, Real.log_zero] at hc
      exact lt_irrefl 0 hc
  have hext := conductorScale_le_extendedScale f D ae af ae ⟨le_rfl, haf⟩
  unfold numeratorLength
  apply Nat.one_le_iff_ne_zero.mpr
  apply ne_of_gt
  apply Nat.ceil_pos.mpr
  have : 0 < extendedScale f D ae af := lt_of_lt_of_le hcs hext
  have hL2 : 0 < Real.log D ^ 2 := by positivity
  exact mul_pos (mul_pos this (Real.exp_pos _)) hL2

/-- `c_f(D, y) = c_f(D, a) + log (y / a)` for `y, a > 0`. -/
private theorem logConductor_pos_of_lt (f : HolomorphicNewform) (D ae : ℝ) (hD : 0 < D)
    (hae : 0 < ae)
    (hc : Real.log 2 < logConductor f D ae) : ∀ y : ℝ, ae / 2 < y → 0 < logConductor f D y := by
  intro y hy
  have hy0 : 0 < y := by linarith
  have hcs0 : 0 ≤ conductorScale f D ae := by unfold conductorScale; positivity
  have hcs : 0 < conductorScale f D ae := by
    rcases hcs0.lt_or_eq with h | h
    · exact h
    · exfalso
      unfold logConductor at hc
      rw [← h, Real.log_zero] at hc
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hrel : conductorScale f D y = conductorScale f D ae * (y / ae) := by
    unfold conductorScale; field_simp
  unfold logConductor at hc ⊢
  rw [hrel, Real.log_mul hcs.ne' (by positivity)]
  have : -Real.log 2 < Real.log (y / ae) := by
    rw [← Real.log_inv]
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ hae]; linarith
  linarith

open scoped Classical in
private theorem sum_nativeAveragingFamily_weight_le (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (D a₀ a₁ : ℝ) (hD : 0 < D)
    (ha₁ : 0 < a₁) (Φ : ℝ → ℝ) (Φm : ℝ) (hΦn : ∀ x, 0 ≤ Φ x) (hΦm : ∀ x, Φ x ≤ Φm) :
    ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, Φ (|(Δ : ℝ)| / D) ≤ (2 * a₁ * D + 3) * Φm := by
  have hΦm0 : 0 ≤ Φm := (hΦn 0).trans (hΦm 0)
  have hsub : nativeAveragingFamily f s₀ r₀ D a₀ a₁ ⊆ Finset.Icc (-⌈a₁ * D⌉) ⌈a₁ * D⌉ :=
    Finset.filter_subset _ _
  have hcard : ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).card : ℝ) ≤ 2 * a₁ * D + 3 := by
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    have hc0 : 0 ≤ ⌈a₁ * D⌉ := Int.ceil_nonneg (by positivity)
    have h2 : ((⌈a₁ * D⌉ + 1 - -⌈a₁ * D⌉).toNat : ℝ) = 2 * (⌈a₁ * D⌉ : ℝ) + 1 := by
      rw [show ⌈a₁ * D⌉ + 1 - -⌈a₁ * D⌉ = 2 * ⌈a₁ * D⌉ + 1 by ring]
      have : (0 : ℤ) ≤ 2 * ⌈a₁ * D⌉ + 1 := by omega
      rw [show ((2 * ⌈a₁ * D⌉ + 1).toNat : ℝ) = ((2 * ⌈a₁ * D⌉ + 1 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg this]
      push_cast; ring
    have h3 : (⌈a₁ * D⌉ : ℝ) ≤ a₁ * D + 1 := (Int.ceil_lt_add_one _).le
    calc ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).card : ℝ)
        ≤ ((⌈a₁ * D⌉ + 1 - -⌈a₁ * D⌉).toNat : ℝ) := by exact_mod_cast h1
      _ = 2 * (⌈a₁ * D⌉ : ℝ) + 1 := h2
      _ ≤ 2 * a₁ * D + 3 := by linarith
  calc ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, Φ (|(Δ : ℝ)| / D)
      ≤ ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, Φm := Finset.sum_le_sum fun Δ _ => hΦm _
    _ = (nativeAveragingFamily f s₀ r₀ D a₀ a₁).card * Φm := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * a₁ * D + 3) * Φm := mul_le_mul_of_nonneg_right hcard hΦm0

private theorem exp_mul_pow_le_band_factor (a u E : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hE : 1 ≤ E) :
    Real.exp (a * j) * u ^ j ≤ j * Real.exp ((1 / 2 + a) * j) * u ^ ((j : ℤ) - 64) * E := by
  have hzp : u ^ ((j : ℤ) - 64) = u ^ j * (u ^ 64)⁻¹ := by
    rw [zpow_sub₀ hu0.ne', zpow_natCast, div_eq_mul_inv]
    norm_cast
  have hinv : 1 ≤ (u ^ 64)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hu0.le hu1)
  have hexp : Real.exp (a * j) ≤ Real.exp ((1 / 2 + a) * j) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [hzp]
  have h0 : 0 ≤ Real.exp (a * j) * u ^ j := by positivity
  calc Real.exp (a * j) * u ^ j = 1 * Real.exp (a * j) * (u ^ j * 1) * 1 := by ring
    _ ≤ j * Real.exp ((1 / 2 + a) * j) * (u ^ j * (u ^ 64)⁻¹) * E := by
        gcongr

/-! ### Assembly -/

/-- **Band norm after homogeneous transfer.** Fix a newform `f`, a local class `(s₀, r₀)`
(`s₀ = ±1`, `(r₀, Q_f) = 1`, `s₀ r₀ ≡ 1 (mod 4)`), `0 < aₑ < a₀ < a₁ < a_f` and a smooth
nonnegative weight `Φ` with support in `I = [a₀, a₁]`. For every `J ≥ J₀(f)` there is a constant
`C > 0` such that, for all sufficiently large `D` and every admissible band `(D, J, j, i)`
(`0 ≤ i < M`), with `ρ = ϱ`,
`‖(B_i / G_f(D, j)) (R^P_{u_i,j} - R^P_{w_i,j})‖_{2,Φ}
  ≤ C √D j e^{(1/2 + a_ϱ) j} u_i^{j-64} [1 + (j θ_i)^{-1}]^5`,
where the weighted norm runs over the native family `𝒜_{f,s₀,r₀}(D)` with weight `Φ(|Δ|/D)`
and `B_i` is evaluated at the character values `χ_Δ(n)`. -/
theorem detectorBandActualNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hr₀ : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦn : ∀ x, 0 ≤ Φ x) (hΦt : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∀ J : ℕ, initialDerivativeOrder f ≤ J → ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∀ j i : ℕ, ModelBandData D J j i →
      weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
          (fun Δ =>
            finitePolynomialEval
                (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s₀ r₀) D J j i)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ))
        ≤ C * Real.sqrt D * j * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
            bandUpper i ^ ((j : ℤ) - 64) *
            (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 := by
  intro J hJ0
  -- fixed data
  have heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ r₀ p ∈ ({-1, 0, 1} : Set ℂ) := by
    intro p _
    by_cases h : p ∈ badPrimes f
    · rw [fixedClassState, ite_eq_left h,
        quadraticCharacter_prime (Nat.prime_of_mem_primeFactors h)]
      unfold kroneckerLocal
      split_ifs <;> simp
    · rw [fixedClassState, ite_eq_right h]
      simp
  have hnu := integerZeroMass_mem_Icc f
  have hρ : 0 < orderFraction := by unfold orderFraction; positivity
  have hκ1 : 1 ≤ halfWeight f := one_le_halfWeight f
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos hκ1
  have hΦc : HasCompactSupport Φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport Φ) hΦt
  have hΦcont : Continuous Φ := hΦs.continuous
  have hΦi : Integrable Φ := hΦcont.integrable_of_hasCompactSupport hΦc
  obtain ⟨Φm, hΦm⟩ := hΦcont.bddAbove_range_of_hasCompactSupport hΦc
  have hΦm' : ∀ x, Φ x ≤ max Φm 0 := fun x => (hΦm ⟨x, rfl⟩).trans (le_max_left _ _)
  have hΦI : tsupport Φ ⊆ Set.Icc ae af := hΦt.trans (Set.Icc_subset_Icc hea₀.le ha₁f.le)
  -- the constants
  obtain ⟨K151, hK151, D151, h151⟩ :=
    detectorBandModelNorm_le hRP f s₀ r₀ ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f J hJ0
  obtain ⟨C₀, hC₀, h112c⟩ := auxiliaryPolynomial_coeff_le hRP f (fixedClassState f s₀ r₀) heta
  obtain ⟨D112c, h112c'⟩ := h112c J
  obtain ⟨D112s, h112s⟩ := auxiliaryPolynomial_support_subset f (fixedClassState f s₀ r₀) J
  obtain ⟨D148, A148, h148⟩ := norm_polynomialShort_sub_sub_sum_le hRP f hae hea₀ ha₀₁ ha₁f
  obtain ⟨C148, h148'⟩ := h148 orderFraction hρ le_rfl
  obtain ⟨D149, C149, hC149, h149⟩ :=
    transferSeminorm_polynomialBandTransferProfile_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f orderFraction
        hρ le_rfl
  obtain ⟨D133, C133, hC133, h133⟩ := two_mul_numeratorLength_le f hae hea₀ (ha₀₁.trans ha₁f)
  obtain ⟨D132, C132, h132⟩ := logConductor_sub_logScale_le f (af := af) hae
  obtain ⟨CG, hCG, hGb⟩ := gammaNormalizer_bounds f
  obtain ⟨C140, hC140, h140⟩ := sum_norm_iteratedDeriv_detectorMonomialCoeff_le
    (M := |C132| + 1) 0 hρ le_rfl
  obtain ⟨D110, h110⟩ := retainedCount_pos_of_large J
  set Cadm : ℝ := CG * C₀ with hCadm
  have hCadm0 : 0 < Cadm := mul_pos hCG hC₀
  obtain ⟨C', hC', h095⟩ := primitiveClass_uncentered_le hRP f Cadm (Set.Icc ae af) (fun _ => 1) Φ
      hΦs hΦc
     hΦn
  set IΦ : ℝ := ∫ t, Φ t with hIΦ
  have hIΦ0 : 0 ≤ IΦ := integral_nonneg hΦn
  set K : ℝ := Real.sqrt (IΦ * (K151 + 1) ^ 2 + 2 * C' + 2) with hKdef
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  set C132' : ℝ := |C132| with hC132'
  have hC132'0 : 0 ≤ C132' := abs_nonneg _
  obtain ⟨L1, hA1⟩ := exists_mul_sq_mul_exp_le_exp_sq
      (CG * C₀ * C140 * (4 / 3 : ℝ) ^ (halfWeight f) *
    (1 + 4 * C133) ^ 2) 3 (1 / 16) (by norm_num)
  obtain ⟨L2, hA2⟩ := exists_mul_rpow_le_exp 70093 (128 ^ 73 * C133 * C149 ^ 2 * 2 ^ 88)
    (29 / 64) (31 / 32) (by norm_num) (by norm_num)
  obtain ⟨L3, hA3⟩ := exists_mul_sq_mul_exp_le_exp_sq
      ((2 * a₁ + 3) * max Φm 0 * (CG * C₀ * C148) ^ 2)
    (2 + 2 * |A148|) (1 / 2) (by norm_num)
  obtain ⟨L4, hA4⟩ := exists_mul_rpow_le_exp 2 C133 (31 / 64) (31 / 32) (by norm_num) (by norm_num)
  obtain ⟨L5, hA5⟩ := exists_mul_rpow_le_exp 2 C133 1 1 (by norm_num) (by norm_num)
  set Lmax : ℝ := max (max (max L1 L2) (max L3 L4)) (max L5 (2 * C132' + 16)) with hLmax
  refine ⟨K, hK, max (max (max (max D151 D112c) (max D112s D148))
    (max (max D149 D133) (max D132 D110))) (Real.exp Lmax), ?_⟩
  intro D hD j i hband
  have hDm := hD
  simp only [max_le_iff] at hDm
  obtain ⟨⟨⟨⟨hD151, hD112c⟩, hD112s, hD148⟩, ⟨hD149, hD133⟩, hD132, hD110⟩, hDexp⟩ := hDm
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDexp
  set L := logScale D with hLdef
  have hLeq : Real.log D = L := rfl
  have hLge : Lmax ≤ L := by
    rw [hLdef, logScale, Real.le_log_iff_exp_le hD0]; exact hDexp
  have hLm := hLge
  simp only [hLmax, max_le_iff] at hLm
  obtain ⟨⟨⟨hLL1, hLL2⟩, hLL3, hLL4⟩, hLL5, hLbig⟩ := hLm
  have hL16 : 16 ≤ L := by linarith only [hLbig, hC132'0]
  have hL1 : 1 ≤ L := by linarith only [hL16]
  have hL0 : 0 < L := by linarith only [hL16]
  have hD1 : 1 ≤ D := by
    have := Real.add_one_le_exp L
    rw [hLdef, logScale, Real.exp_log hD0] at this
    linarith only [this, hL0, hLeq]
  -- band facts
  obtain ⟨hu0, hub, huw, hwu, hvw⟩ := modelBandData_band_bounds D J j i hband
  have hJ256 : 256 ≤ J := le_trans (le_max_left _ _) hband.2.1
  have hjJ : J ≤ j := hband.2.2.1
  have hjL : (j : ℝ) ≤ L / 64 := hband.2.2.2.1
  have hJ0j : initialDerivativeOrder f ≤ j := le_trans hJ0 hjJ
  have hj1 : 1 ≤ j := by omega
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  set u := bandUpper i with hudef
  set w := bandLower D J i with hwdef
  have hw0 : 0 < w := by linarith only [hu0, huw]
  have hu2 : 0 < u / 2 := by positivity
  have hb16 : bandTop = 1 / 16 := rfl
  have hwlow : L ^ (-(1 / 32 : ℝ)) ≤ w := by
    refine le_trans ?_ hvw
    unfold bandBottom
    rw [← hLdef]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    have : (256 : ℝ) ≤ J := by exact_mod_cast hJ256
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    linarith only [this]
  have hulow : L ^ (-(1 / 32 : ℝ)) ≤ u := le_trans hwlow hwu.le
  -- scale comparison
  have hscale : ∀ t ∈ Set.Icc ae af, |logConductor f D t - L| ≤ C132' :=
    fun t ht => (h132 D hD132 t ht).trans (le_abs_self _)
  have ha₀mem : a₀ ∈ Set.Icc ae af := ⟨hea₀.le, (ha₀₁.trans ha₁f).le⟩
  set cmin := lowerLogScale f D a₀ with hcmindef
  have hcmineq : cmin = logConductor f D a₀ := rfl
  have hcminlo : L - C132' ≤ cmin := by
    have := (abs_le.mp (hscale a₀ ha₀mem)).1; rw [hcmineq]; linarith only [this]
  have hcminhi : cmin ≤ L + C132' := by
    have := (abs_le.mp (hscale a₀ ha₀mem)).2; rw [hcmineq]; linarith only [this]
  have hcmin : 0 < cmin := by linarith only [hcminlo, hLbig, hC132'0]
  have hct : ∀ t ∈ Set.Icc ae af, 0 < logConductor f D t := by
    intro t ht; have := (abs_le.mp (hscale t ht)).1; linarith only [this, hLbig, hC132'0]
  have huct : ∀ t ∈ Set.Icc ae af, u * cmin ≤ logConductor f D t := by
    intro t ht
    have h1 := (abs_le.mp (hscale t ht)).1
    have h2 : u * cmin ≤ cmin / 16 := by
      rw [show cmin / 16 = 1 / 16 * cmin by ring]
      exact mul_le_mul_of_nonneg_right (hb16 ▸ hub) hcmin.le
    linarith only [h1, h2, hcminhi, hLbig, hC132'0]
  have hwc : 1 ≤ w * cmin := by
    refine one_le_mul_lowerScale J hJ256 L C132' cmin w hC132'0 (by linarith only [hLbig])
        hcminlo ?_
    have := hvw; unfold bandBottom at this; exact this
  -- the normalizer and the endpoint factor
  set G := gammaNormalizer f D j with hGdef
  have hδ0 : 0 ≤ modelShift D j := by unfold modelShift; positivity
  have hδ1 : modelShift D j ≤ 1 / 32 := by
    unfold modelShift; rw [← hLdef, div_le_iff₀ hL0]; linarith only [hjL, hL0]
  obtain ⟨hGlo, hGhi⟩ := hGb D j hδ0 hδ1
  have hG : 0 < G := lt_of_lt_of_le (inv_pos.mpr hCG) hGlo
  have hGinv : G⁻¹ ≤ CG := by rw [inv_le_comm₀ hG hCG]; exact hGlo
  set E : ℝ := (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 with hEdef
  have hθ : 0 < endpointExponent D J j i :=
    endpointExponent_pos D J j i hband (h110 D j i hD110 hband)
  have hE1 : 1 ≤ E := by
    rw [hEdef]; apply one_le_pow₀
    have : 0 < ((j : ℝ) * endpointExponent D J j i)⁻¹ := by positivity
    linarith only [this]
  -- the lengths
  set U : ℝ := D ^ (w / 64) with hUdef
  have hU1 : 1 ≤ U := Real.one_le_rpow hD1 (by positivity)
  have hw16 : w ≤ 1 / 16 := by have := hb16 ▸ hub; linarith only [this, hwu]
  have hU2 : U ≤ D ^ 2 := by
    rw [hUdef, show (D ^ 2 : ℝ) = D ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith only [hw16, hw0])
  have hU5 : U ^ 5 ≤ D := by
    rw [hUdef, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    calc D ^ (w / 64 * ((5 : ℕ) : ℝ)) ≤ D ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith only [hw16, hw0])
      _ = D := Real.rpow_one D
  set Y := numeratorLength f D a₀ ae af w with hYdef
  have haef : ae ≤ af := (hea₀.trans (ha₀₁.trans ha₁f)).le
  have hY1 : 1 ≤ Y := one_le_numeratorLength f D a₀ ae af w hD0 hae haef
    (hct ae ⟨le_rfl, haef⟩) hL0
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hY133 : 2 * (Y : ℝ) ≤ C133 * D ^ (1 - w / 2) * L ^ 2 :=
    h133 D hD133 w hw0 (by linarith only [hw16])
  have hDw : D ^ (1 - w / 2) ≤ D := by
    calc D ^ (1 - w / 2) ≤ D ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by linarith only [hw0])
      _ = D := Real.rpow_one D
  have hY133' : 2 * (Y : ℝ) ≤ C133 * D * L ^ 2 := by
    exact hY133.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDw hC133.le)
      (sq_nonneg L))
  -- the auxiliary polynomial
  set η := fixedClassState f s₀ r₀ with hηdef
  set aux := auxiliaryPolynomial f (badPrimes f) η D J j i with hauxdef
  have hsupp112 := h112s D hD112s j i hband
  have hcoef := h112c' D hD112c j i hband
  have hcop := auxiliaryPolynomial_support_coprime f η D J j i
  have hσ : 1 / 2 ≤ modelSigma D j := by unfold modelSigma; linarith only [hδ0]
  set Bmax : ℝ := ∑ n ∈ aux.support, ‖aux n‖ with hBmax
  have hB0 : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBle : Bmax ≤ C₀ * L * D :=
    sum_norm_auxiliary_le aux C₀ L (modelSigma D j) U D hC₀.le hL0.le (by linarith only [hσ]) hcoef
      (fun n hn => hsupp112 n hn) hU5 hU1
  set k : ℕ →₀ ℂ := (G : ℂ)⁻¹ • aux with hkdef
  have hGc : (G : ℂ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (by exact_mod_cast hG.ne')
  have hksupp : k.support = aux.support := Finsupp.support_smul_eq hGc
  set H := polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j with hHdef
  -- admissibility
  have hpos : ∀ y : ℝ, ae / 2 < y → 0 < logConductor f D y := by
    apply logConductor_pos_of_lt f D ae hD0 hae
    have hae1 := (abs_le.mp (hscale ae ⟨le_rfl, haef⟩)).1
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith only [this]
    linarith only [hae1, hlog2, hLbig, hC132'0]
  have hseminorm := h149 D hD149 j hJ0j (by linarith only [hjL, hL0]) u w huw hwu hub hwc
  have hN2 : (Y : ℝ) ≤ D ^ 2 := by
    have h5 := hA5 L hLL5
    rw [Real.rpow_one, one_mul, show (L : ℝ) ^ (2 : ℝ) = L ^ 2 by norm_cast] at h5
    have hexpL : Real.exp L = D := by rw [hLdef, logScale, Real.exp_log hD0]
    rw [hexpL] at h5
    calc (Y : ℝ) ≤ 2 * Y := by linarith only [hYpos]
      _ ≤ C133 * D * L ^ 2 := hY133'
      _ = (C133 * L ^ 2) * D := by ring
      _ ≤ D * D := mul_le_mul_of_nonneg_right h5 hD0.le
      _ = D ^ 2 := by ring
  have hUN : U * (Y : ℝ) ≤ D := by
    refine rpow_mul_numeratorLength_le D w Y C133 hD1 hL1 hYpos.le hwlow hY133 ?_
    have h4 := hA4 L hLL4
    rw [show (L : ℝ) ^ (2 : ℝ) = L ^ 2 by norm_cast] at h4
    exact h4
  have hAdm : TransferAdmissible f Cadm (Set.Icc ae af) D U (Y : ℝ) (w / 128) k H := by
    refine ⟨isCompact_Icc, fun t ht => lt_of_lt_of_le hae ht.1, hCadm0, ?_, hU1,
      by exact_mod_cast hY1, hU2, hN2, hUN, by positivity, by
          linarith only [hw16, hw0], ?_, ?_, ?_, ?_, ?_,
      hseminorm.1⟩
    · calc Real.exp 16 ≤ Real.exp Lmax := Real.exp_le_exp.mpr (by
            have : 2 * C132' + 16 ≤ Lmax := le_trans (le_max_right _ _) (le_max_right _ _)
            linarith only [this, hC132'0])
        _ ≤ D := hDexp
    · have : 1 / Real.log D ≤ 1 / 16 := by
        rw [hLeq]; exact one_div_le_one_div_of_le (by norm_num) hL16
      linarith only [this, hw16, hw0]
    · intro n hn
      rw [hksupp] at hn
      obtain ⟨h1, h2⟩ := hsupp112 n hn
      exact ⟨h1, h2, (hcop n hn).2⟩
    · intro n
      have := norm_inv_smul_coeff_le C₀ L (modelSigma D j) G CG hC₀.le hL1 hσ hG hCG hGlo
          aux hcoef n
      rw [hCadm]
      exact this
    · exact contDiff_polynomialBandTransferProfile f orderFraction D ae a₀ a₁ af u w j hae
        hea₀ ha₁f
        hu0 hw0 hcmin hpos
    · exact polynomialBandTransferProfile_eq_zero f orderFraction D ae a₀ a₁ af u w j hYpos
  -- the class transfer
  have h95 := h095 s₀ r₀ D U (Y : ℝ) (w / 128) k H hs₀ hr₀ hsr hAdm
  -- the actual-side tail
  set a := coefficientCost orderFraction with hadef
  have ha0 : 0 ≤ a := by
    rw [hadef]; unfold coefficientCost orderFraction
    have h1 : (1 : ℝ) ≤ 2 / Real.sqrt ((2 : ℝ) ^ (-(24 : ℤ))) := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.sqrt ((2 : ℝ) ^ (-(24 : ℤ))) ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith only [this]
    have := Real.log_nonneg h1
    positivity
  set errA : ℝ := |C148| * Real.exp (a * j) * u ^ j * D ^ A148 *
    Real.exp (-(Real.log D) ^ 2 / 4) with herrdef
  have herr : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      ‖(polynomialShort f orderFraction D a₀ u j Δ - polynomialShort f orderFraction D a₀ w j Δ) -
          ∑ n ∈ Finset.Icc 1 (2 * Y),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
              (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) w (n : ℝ) j -
                polynomialProfile orderFraction D (halfWeight f) (nativeTwistLog f Δ)
                  (lowerLogScale f D a₀) u (n : ℝ) j) *
              ((numeratorCutoff ((n : ℝ) / (Y : ℝ)) : ℝ) : ℂ)‖ ≤ errA := by
    intro Δ hΔ
    obtain ⟨-, -, -, hlo, hhi⟩ := eq_mul_natAbs_of_mem_nativeAveragingFamily f s₀ r₀ hs₀ D a₀ a₁ hΔ
    have h := h148' D hD148 j hJ0j (by linarith only [hjL, hL0]) u w hu2 huw hwu hub Δ
      (le_trans (mul_le_mul_of_nonneg_right hea₀.le hD0.le) hlo)
      (le_trans hhi (mul_le_mul_of_nonneg_right ha₁f.le hD0.le))
    refine h.trans ?_
    rw [herrdef]
    have : 0 ≤ Real.exp (a * j) * u ^ j * D ^ A148 * Real.exp (-(Real.log D) ^ 2 / 4) := by
      positivity
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C148) this
    simp only [mul_assoc] at h2 ⊢
    exact h2
  have hact :=
      bandTransfer_actualSide_le f s₀ r₀ hs₀ D ae a₀ a₁ af u w j hD0 hea₀ ha₁f Φ hΦn hΦt aux
    (fun n hn => (hcop n hn).1) G hG errA herr
  -- the model side
  set X₀ : ℝ := Real.exp (a * j) * u ^ j with hX₀
  set X : ℝ := j * Real.exp ((1 / 2 + a) * j) * u ^ ((j : ℤ) - 64) * E with hXdef
  have hX₀X : X₀ ≤ X := exp_mul_pow_le_band_factor a u E j hj1 hu0
    (by have := hb16 ▸ hub; linarith only [this]) hE1
  have hX₀0 : 0 ≤ X₀ := by positivity
  set τm : ℝ := C140 * Real.exp (a * j) * (4 / 3 : ℝ) ^ (halfWeight f) *
    Real.exp (-(Real.log D ^ 2) / 8) * (1 + 8 * (Y : ℝ) / Real.log D ^ 2) ^ 2 with hτm
  have hR1 : G⁻¹ * Bmax * τm ≤ X₀ := by
    have := truncation_term_le D G CG Bmax C₀ (C140 * Real.exp (a * j)) C140 a (halfWeight f) Y
        C133 u j hD1
      hL1 hG hGinv hB0 hBle (by positivity) le_rfl hYpos.le hY133' hC133.le hulow hjL
      (hA1 L hLL1)
    simp only [hτm, mul_assoc] at this ⊢
    exact this
  set M : ℝ := K151 * X + G⁻¹ * Bmax * τm with hMdef
  have hq0 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (halfWeight f) := Real.rpow_nonneg (by norm_num) _
  have hτ0 : 0 ≤ τm :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC140.le (Real.exp_pos _).le) hq0)
      (Real.exp_pos _).le) (sq_nonneg _)
  have hGB0 : 0 ≤ G⁻¹ * Bmax := mul_nonneg (inv_nonneg.2 hG.le) hB0
  have hM0 : 0 ≤ M :=
    add_nonneg (mul_nonneg hK151.le (le_trans hX₀0 hX₀X)) (mul_nonneg hGB0 hτ0)
  have hMle : M ≤ (K151 + 1) * X := by
    rw [hMdef, add_mul, one_mul]
    exact add_le_add le_rfl (hR1.trans hX₀X)
  have hmodel : (((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
      integerPrimeExpectation (badPrimes f)
        ((Finset.range (max ⌊2 * (Y : ℝ)⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
        (progressionState (classModulus f) s₀ r₀)
        (fun xi => (((‖fixedLocalMollifier (badPrimes f) (fun _ => 1) k xi *
          fullModelNumerator f (Y : ℝ) t H xi‖ ^ 2 : ℝ)) : ℂ))).re ≤ D / 2 * IΦ * M ^ 2 := by
    apply re_model_integral_le D IΦ M hD0.le Φ hΦn hΦi rfl
    intro t ht
    have htI : t ∈ Set.Icc a₀ a₁ := hΦt (subset_tsupport _ ht)
    have htE : t ∈ Set.Icc ae af := ⟨le_trans hea₀.le htI.1, le_trans htI.2 ha₁f.le⟩
    have hms := bandTransfer_modelSide_le hRP f s₀ r₀ heta hnu aux G hG D ae a₀ a₁ af u w U j
        (Real.log D ^ 2)
       hea₀ ha₁f t htI (hct t htE) hcmin hu2 huw hwu (huct t htE) hY1
      (by rw [hLeq]; exact pow_pos hL0 2)
          (log_sq_le_numeratorLength_mul_exp f D a₀ ae af w t hD0 htE hae (hct t htE))
      (fun n hn => (hsupp112 n hn).2)
    refine hms.trans ?_
    have hMN := h151 D hD151 j i hband t htE
    have hMN0 : 0 ≤ modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
        (fun xi =>
          finitePolynomialEval aux (multiplicativeState xi) / (G : ℂ) *
            ∑' n : ℕ,
              ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) w ((n + 1 : ℕ) : ℝ) j -
                  polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) u ((n + 1 : ℕ) : ℝ) j)) := by
      unfold modelNorm
      exact Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
    -- the coefficient sum at `d = δ c - j`
    have hd : ‖((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ)‖ ≤ |C132| + 1 := by
      have heq : ((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ) =
          (((j : ℝ) / L * (logConductor f D t - L) : ℝ) : ℂ) := by
        unfold modelShift
        rw [← hLdef]
        have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
        push_cast
        field_simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h1 : (j : ℝ) / L ≤ 1 := by rw [div_le_one hL0]; linarith only [hjL, hL0]
      have h2 := hscale t htE
      calc (j : ℝ) / L * |logConductor f D t - L| ≤ 1 * C132' :=
            mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ ≤ |C132| + 1 := by rw [hC132']; linarith only
    have hMk := h140 j _ hd
    simp only [iteratedDeriv_zero] at hMk
    have hτt : (∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
          ‖detectorMonomialCoeff orderFraction j a
            (((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ))‖) *
          (4 / 3 : ℝ) ^ (halfWeight f) * Real.exp (-(Real.log D ^ 2) / 8) *
          (1 + 8 * (Y : ℝ) / Real.log D ^ 2) ^ 2 ≤ τm := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMk hq0) (Real.exp_pos _).le) (sq_nonneg _)
    have hinner : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
        (fun xi =>
          finitePolynomialEval aux (multiplicativeState xi) / (G : ℂ) *
            ∑' n : ℕ,
              ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) w ((n + 1 : ℕ) : ℝ) j -
                  polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) u ((n + 1 : ℕ) : ℝ) j)) +
        G⁻¹ * Bmax * ((∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
          ‖detectorMonomialCoeff orderFraction j a
            (((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ))‖) *
          (4 / 3 : ℝ) ^ (halfWeight f) * Real.exp (-(Real.log D ^ 2) / 8) *
          (1 + 8 * (Y : ℝ) / Real.log D ^ 2) ^ 2) ≤ M := by
      rw [hMdef]
      refine add_le_add (hMN.trans (le_of_eq ?_)) (mul_le_mul_of_nonneg_left hτt hGB0)
      rw [hXdef]; ring
    have h0 : 0 ≤ modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
        (fun xi =>
          finitePolynomialEval aux (multiplicativeState xi) / (G : ℂ) *
            ∑' n : ℕ,
              ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                (polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) w ((n + 1 : ℕ) : ℝ) j -
                  polynomialProfile orderFraction D (halfWeight f) (logConductor f D t)
                    (lowerLogScale f D a₀) u ((n + 1 : ℕ) : ℝ) j)) +
        G⁻¹ * Bmax * ((∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
          ‖detectorMonomialCoeff orderFraction j a
            (((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ))‖) *
          (4 / 3 : ℝ) ^ (halfWeight f) * Real.exp (-(Real.log D ^ 2) / 8) *
          (1 + 8 * (Y : ℝ) / Real.log D ^ 2) ^ 2) := by
      have : 0 ≤ (∑ a ∈ Finset.range (degreeCutoff orderFraction j + 1),
          ‖detectorMonomialCoeff orderFraction j a
            (((modelShift D j : ℝ) : ℂ) * (logConductor f D t : ℂ) - (j : ℂ))‖) :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      exact add_nonneg hMN0 (mul_nonneg hGB0 (mul_nonneg (mul_nonneg (mul_nonneg this hq0)
        (Real.exp_pos _).le) (sq_nonneg _)))
    exact pow_le_pow_left₀ h0 hinner 2
  -- the transfer error
  have hsem0 : 0 ≤ transferSeminorm H := by
    unfold transferSeminorm
    apply Real.sSup_nonneg
    rintro x ⟨h, -, m, -, t, y, rfl⟩
    exact norm_nonneg _
  have hR2 : transferError D U (Y : ℝ) (w / 128) * transferSeminorm H ^ 2 ≤ D * X₀ ^ 2 := by
    have h2 := hA2 L hLL2
    rw [show (L : ℝ) ^ (70093 : ℝ) = L ^ (70093 : ℕ) by norm_cast] at h2
    exact transferError_term_le D w Y (transferSeminorm H) C133 C149 a u j hD1 hL1 hwlow hw16
        (by rw [hLeq]; linarith only [hjL, hL0])
      (by exact_mod_cast hY1) hY133 hUN hu0 hsem0 hseminorm.2 hC149 hC133 h2
  -- the actual tail
  set SΦ : ℝ := ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁, Φ (|(Δ : ℝ)| / D) with hSΦ
  have hSΦ0 : 0 ≤ SΦ := Finset.sum_nonneg fun Δ _ => hΦn _
  have ha₁ : 0 < a₁ := hae.trans (hea₀.trans ha₀₁)
  have hR3 : SΦ * (G⁻¹ * Bmax * errA) ^ 2 ≤ D * X₀ ^ 2 :=
    centralError_term_le D G CG Bmax C₀ C148 A148 a₁ (max Φm 0) SΦ u a j hD1 hL1 hG hGinv
        hB0 hBle ha₁
      (le_max_right _ _) (sum_nativeAveragingFamily_weight_le f s₀ r₀ D a₀ a₁ hD0 ha₁ Φ
          (max Φm 0) hΦn hΦm')
      hu0.le (hA3 L hLL3)
  -- combine
  have hX0 : 0 ≤ X := le_trans hX₀0 hX₀X
  have hXsq : X₀ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hX₀0 hX₀X 2
  have hact' := hact
  rw [mul_assoc (2 : ℝ) SΦ] at hact'
  have hfin := actual_bound_combine _ _ _ IΦ C' _ D X M K151 hact' (h95.trans (add_le_add hmodel
      (le_of_eq (by ring)))) hMle hM0 (hR2.trans (mul_le_mul_of_nonneg_left hXsq hD0.le))
      (hR3.trans (mul_le_mul_of_nonneg_left hXsq hD0.le))
      hIΦ0 hC' hD0.le
  unfold weightedNorm
  have hKsq : K ^ 2 = IΦ * (K151 + 1) ^ 2 + 2 * C' + 2 := by
    rw [hKdef, Real.sq_sqrt (add_nonneg (add_nonneg (mul_nonneg hIΦ0 (sq_nonneg _))
      (mul_nonneg zero_le_two hC'.le)) zero_le_two)]
  calc Real.sqrt _ ≤ Real.sqrt ((IΦ * (K151 + 1) ^ 2 + 2 * C' + 2) * D * X ^ 2) :=
        Real.sqrt_le_sqrt hfin
    _ = K * Real.sqrt D * X := by
        rw [← hKsq, show K ^ 2 * D * X ^ 2 = (K * X) ^ 2 * D by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hK.le hX0)]
        ring
    _ = _ := by rw [hXdef]; ring

end AnalyticRankExpDecay

end
