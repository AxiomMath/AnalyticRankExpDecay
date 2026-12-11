module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.Companion.HalfTail
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.FullSquare.ExponentialCentering
import AnalyticRankExpDecay.FullSquare.MixedHalfNorm
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.HalfRatioNorm
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The full half polynomial against a prefix of the Euler half power

For a newform `f`, a class `(s₀, a)` and admissible band data `(D, J, j, i)`, this file bounds the
eighth model norm of `P_X(σ) · L_{≤ Z_i}(σ)_E^{1/2}`, the full half reciprocal polynomial times the
Euler half power of the good primes up to `Z_i = D^{θ_i}`, by `C (W_i^*)⁸`, uniformly in the two
laws `ν^int`, `ν^sf`. The proof writes `P_X(σ) L_{≤ Z_i}(σ)_E^{1/2}` through the positive contour
identity of `FullSquare/HalfPower/ContourIdentity` as an integral over the line
`Re u = σ + 1 / log X` against the cutoff kernel, splits the prefix at `max X Z_i` into the full
Euler half power and the reciprocal of its tail, and then applies Hölder in the contour variable,
Tonelli and Cauchy–Schwarz in the state: the half ratio is bounded by
`finiteEulerHalf_ratio_modelNorm_le` and the reciprocal tail by `companion_tail_sixteenth_norm`.

## Main results

* `companion_prefix_norm_le`: `‖P_X(σ) L_{≤ Z_i}(σ)_E^{1/2}‖_{8,ν} ≤ C (W_i^*)⁸`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §8.3 (pairing with the full square).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### Bochner versus Lebesgue integrals of powers of norms -/

/-! ### Hölder in the contour variable, Tonelli, and Cauchy–Schwarz in the state -/

private lemma lintegral_rpow_eight_le {ν : Measure ℝ} {h : ℝ → ENNReal} (hh : Measurable h) :
    (∫⁻ t, h t ∂ν) ^ (8 : ℝ) ≤ (∫⁻ t, h t ^ (8 : ℝ) ∂ν) * ν Set.univ ^ (7 : ℝ) := by
  have hpq : (8 : ℝ).HolderConjugate (8 / 7) := Real.holderConjugate_iff.mpr
      ⟨by norm_num, by norm_num⟩
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hh.aemeasurable
    (aemeasurable_const (b := (1 : ENNReal)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at H
  calc (∫⁻ t, h t ∂ν) ^ (8 : ℝ)
      ≤ ((∫⁻ t, h t ^ (8 : ℝ) ∂ν) ^ (1 / 8 : ℝ) * ν Set.univ ^ (1 / (8 / 7) : ℝ)) ^ (8 : ℝ) :=
        ENNReal.rpow_le_rpow H (by norm_num)
    _ = (∫⁻ t, h t ^ (8 : ℝ) ∂ν) * ν Set.univ ^ (7 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

private lemma lintegral_mul_rpow_eight_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ENNReal} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, u ω ^ (8 : ℝ) * v ω ^ (8 : ℝ) ∂μ ≤
      (∫⁻ ω, u ω ^ (16 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, v ω ^ (16 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hu.pow_const (8 : ℝ)).aemeasurable (hv.pow_const (8 : ℝ)).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at H
  norm_num at H ⊢
  exact H

private lemma abstract_eighth_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure ℝ) [SFinite ν] (G T : Ω → ENNReal)
    (h : Ω → ℝ → ENNReal) (hh : Measurable (Function.uncurry h)) (hT : Measurable T)
    {c V A B : ℝ} (hc : 0 ≤ c) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : ∀ ω, G ω ≤ ENNReal.ofReal c * (∫⁻ t, h ω t ∂ν) * T ω)
    (hν : ν Set.univ ≤ ENNReal.ofReal V)
    (hhA : ∀ t, ∫⁻ ω, h ω t ^ (16 : ℝ) ∂μ ≤ ENNReal.ofReal (A ^ (16 : ℝ)))
    (hTB : ∫⁻ ω, T ω ^ (16 : ℝ) ∂μ ≤ ENNReal.ofReal (B ^ (16 : ℝ))) :
    ∫⁻ ω, G ω ^ (8 : ℝ) ∂μ ≤ ENNReal.ofReal ((c * V * A * B) ^ (8 : ℝ)) := by
  have hsec : ∀ ω, Measurable (h ω) := fun ω => hh.comp (measurable_const.prodMk measurable_id)
  have hsec' : ∀ t, Measurable (fun ω => h ω t) :=
    fun t => hh.comp (measurable_id.prodMk measurable_const)
  have hνtop : ν Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν
  have hAB : ∀ t, ∫⁻ ω, h ω t ^ (8 : ℝ) * T ω ^ (8 : ℝ) ∂μ ≤ ENNReal.ofReal
      ((A * B) ^ (8 : ℝ)) := by
    intro t
    refine (lintegral_mul_rpow_eight_le (hsec' t) hT).trans ?_
    calc _ ≤ ENNReal.ofReal (A ^ (16 : ℝ)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (B ^ (16 : ℝ)) ^
        (1 / 2 : ℝ) := by
          exact mul_le_mul' (ENNReal.rpow_le_rpow (hhA t) (by norm_num))
            (ENNReal.rpow_le_rpow hTB (by norm_num))
      _ = ENNReal.ofReal ((A * B) ^ (8 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB,
            Real.mul_rpow hA hB]
          norm_num
  have hmeas2 : Measurable (Function.uncurry fun ω t => h ω t ^ (8 : ℝ) * T ω ^ (8 : ℝ)) :=
    (hh.pow_const _).mul ((hT.comp measurable_fst).pow_const _)
  calc ∫⁻ ω, G ω ^ (8 : ℝ) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal c ^ (8 : ℝ) * ν Set.univ ^ (7 : ℝ) *
          ∫⁻ t, h ω t ^ (8 : ℝ) * T ω ^ (8 : ℝ) ∂ν ∂μ := by
        refine lintegral_mono (fun ω => ?_)
        calc G ω ^ (8 : ℝ) ≤ (ENNReal.ofReal c * (∫⁻ t, h ω t ∂ν) * T ω) ^ (8 : ℝ) :=
              ENNReal.rpow_le_rpow (hG ω) (by norm_num)
          _ = ENNReal.ofReal c ^ (8 : ℝ) * (∫⁻ t, h ω t ∂ν) ^ (8 : ℝ) * T ω ^ (8 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          _ ≤ ENNReal.ofReal c ^ (8 : ℝ) * ((∫⁻ t, h ω t ^ (8 : ℝ) ∂ν) * ν Set.univ ^ (7 : ℝ)) *
                T ω ^ (8 : ℝ) := by
              gcongr
              exact lintegral_rpow_eight_le (hsec ω)
          _ = ENNReal.ofReal c ^ (8 : ℝ) * ν Set.univ ^ (7 : ℝ) *
                ∫⁻ t, h ω t ^ (8 : ℝ) * T ω ^ (8 : ℝ) ∂ν := by
              rw [lintegral_mul_const _ ((hsec ω).pow_const _)]
              ring
    _ = ENNReal.ofReal c ^ (8 : ℝ) * ν Set.univ ^ (7 : ℝ) *
          ∫⁻ t, ∫⁻ ω, h ω t ^ (8 : ℝ) * T ω ^ (8 : ℝ) ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hνtop))]
        rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    _ ≤ ENNReal.ofReal c ^ (8 : ℝ) * ν Set.univ ^ (7 : ℝ) *
          ∫⁻ _t, ENNReal.ofReal ((A * B) ^ (8 : ℝ)) ∂ν := by
        gcongr with t
        exact hAB t
    _ = ENNReal.ofReal c ^ (8 : ℝ) * ν Set.univ ^ (8 : ℝ) * ENNReal.ofReal ((A * B) ^ (8 : ℝ)) := by
        rw [lintegral_const]
        have : ν Set.univ ^ (8 : ℝ) = ν Set.univ ^ (7 : ℝ) * ν Set.univ := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
            ENNReal.rpow_natCast, ENNReal.rpow_natCast, pow_succ]
        rw [this]
        ring
    _ ≤ ENNReal.ofReal c ^ (8 : ℝ) * ENNReal.ofReal V ^ (8 : ℝ) *
          ENNReal.ofReal ((A * B) ^ (8 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal ((c * V * A * B) ^ (8 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hV (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hc hV,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        ring

/-! ### The cutoff kernel on the line `Re u = 1 / log X` -/

private lemma re_contour_point {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    ((((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)).re = 1 := by
  simp [Complex.mul_re]
  field_simp

private lemma abs_mul_le_norm_contour_point {ℓ : ℝ} (t : ℝ) :
    ‖ℓ * t‖ ≤ ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  simp [Complex.mul_im, Real.norm_eq_abs, mul_comm]

private lemma norm_cutoffKernel_le {CF : ℝ}
    (hCF : ∀ z : ℂ, ‖cutoffTransform z‖ ≤
      CF * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-((68 : ℕ) : ℤ)))
    {X : ℝ} (hX : 1 < X) (t : ℝ) :
    ‖cutoffKernel X (((1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      CF * Real.exp 1 * Real.log X *
        (1 + ‖(((1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (Real.log X : ℂ)‖) ^
          (-(68 : ℝ)) := by
  set ℓ := Real.log X with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos hX
  set w : ℂ := ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I with hw
  set z : ℂ := w * (ℓ : ℂ) with hz
  have hzre : z.re = 1 := re_contour_point hℓ t
  have hz1 : 1 ≤ ‖z‖ := hzre ▸ Complex.re_le_norm z
  have hwz : ‖w‖ = ‖z‖ / ℓ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
    field_simp
  have hw0 : 0 < ‖w‖ := by rw [hwz]; exact div_pos (by linarith) hℓ
  have hF := hCF z
  rw [hzre, show max ((1 : ℝ) / 2) 1 = 1 by norm_num] at hF
  have hpow : (1 + ‖z‖) ^ (-((68 : ℕ) : ℤ)) = (1 + ‖z‖) ^ (-(68 : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; ring_nf
  rw [hpow] at hF
  have hFn : 0 ≤ ‖cutoffTransform z‖ := norm_nonneg _
  unfold cutoffKernel
  rw [norm_div, div_le_iff₀ hw0, hwz]
  have hpos : 0 ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(68 : ℝ)) := le_trans hFn hF
  calc ‖cutoffTransform z‖ ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(68 : ℝ)) := hF
    _ ≤ CF * Real.exp 1 * (1 + ‖z‖) ^ (-(68 : ℝ)) * ‖z‖ := le_mul_of_one_le_right hpos hz1
    _ = CF * Real.exp 1 * ℓ * (1 + ‖z‖) ^ (-(68 : ℝ)) * (‖z‖ / ℓ) := by
        field_simp

private lemma lintegral_kernelWeight_le {K ℓ : ℝ} (hK : 0 ≤ K) (hℓ : 0 < ℓ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (K * ℓ *
        (1 + ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖) ^ (-(2 : ℝ))) ≤
      ENNReal.ofReal (K * kernelVolume) := by
  have hint : Integrable (fun t : ℝ => K * ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm_two.comp_mul_left' hℓ.ne').const_mul (K * ℓ)
  calc _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (K * ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) := by
        refine lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
          (by norm_num)) (by positivity)
        linarith [abs_mul_le_norm_contour_point (ℓ := ℓ) t]
    _ = ENNReal.ofReal (∫ t : ℝ, K * ℓ * (1 + ‖ℓ * t‖) ^ (-(2 : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun _ => by positivity))).symm
    _ = ENNReal.ofReal (K * kernelVolume) := by
        congr 1
        rw [integral_const_mul, Measure.integral_comp_mul_left
          (fun v : ℝ => (1 + ‖v‖) ^ (-(2 : ℝ))) ℓ, kernelVolume, smul_eq_mul,
          abs_inv, abs_of_pos hℓ]
        field_simp

/-! ### Euler half powers: splitting, fixed factors, bounds -/

private lemma norm_exp_inv_le (u : ℂ) : ‖(Complex.exp u)⁻¹‖ ≤ Real.exp ‖u‖ := by
  rw [← Complex.exp_neg, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (-u).re ≤ ‖-u‖ := Complex.re_le_norm _
    _ = ‖u‖ := norm_neg u

private lemma goodPrimePrefix_filter_not (S : Finset ℕ) (X : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (goodPrimePrefix S (max X Z)).filter (fun p : ℕ => ¬ Z < (p : ℝ)) = goodPrimePrefix S Z := by
  ext p
  simp only [goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc, not_lt]
  constructor
  · rintro ⟨⟨⟨h2, -⟩, hp⟩, hpZ⟩
    exact ⟨⟨h2, Nat.le_floor hpZ⟩, hp⟩
  · rintro ⟨⟨h2, hpZ⟩, hp⟩
    exact ⟨⟨⟨h2, hpZ.trans (Nat.floor_mono (le_max_right _ _))⟩, hp⟩,
      (Nat.le_floor_iff hZ).mp hpZ⟩

private lemma eulerHalfPower_prefix_split (f : HolomorphicNewform) (S : Finset ℕ) (X : ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (ξ : ℕ → ℂ) (s : ℂ) :
    eulerHalfPower f (goodPrimePrefix S Z) ξ s =
      eulerHalfPower f (goodPrimePrefix S (max X Z)) ξ s *
        (eulerHalfPower f ((goodPrimePrefix S (max X Z)).filter (fun p : ℕ => Z < (p : ℝ))) ξ
            s)⁻¹ := by
  unfold eulerHalfPower goodEulerLog
  rw [← Finset.sum_filter_add_sum_filter_not (goodPrimePrefix S (max X Z))
      (fun p : ℕ => Z < (p : ℝ)),
    goodPrimePrefix_filter_not S X hZ, mul_add, Complex.exp_add]
  have := Complex.exp_ne_zero ((1 / 2 : ℂ) *
    ∑ p ∈ (goodPrimePrefix S (max X Z)).filter (fun p : ℕ => Z < (p : ℝ)), localEulerLogSeries f p
        (ξ p) s)
  field_simp

/-! ### The companion prefix norm -/

/-- **Full half polynomial paired with an auxiliary prefix.** Fix a newform `f`, a class
`(s₀, a)` (so `S = S_f` and `η = η_{f,s₀,a}`) and `J`. There are a constant `C` and a threshold `D₀`
such that for every `D ≥ D₀`, all admissible band data `(D, J, j, i)` and either law
`ν ∈ {ν^int, ν^sf}`, `‖P_X(σ) L_{≤ Z_i}(σ)_E^{1/2}‖_{8,ν} ≤ C (W_i^*)⁸`, where `X = D^{1/256}`,
`σ = 1/2 + j / log D`, `Z_i = D^{θ_i}` and `W_i^* = 1 + (j θ_i)⁻¹`; the half power of the prefix is
`L_H(σ)_E^{1/2}` for `H = ℋ(Z_i)`, the good primes through `Z_i`. -/
theorem companion_prefix_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ)
    (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
          (heta : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s0 a) hnu heta 8
            (fun xi =>
              finitePolynomialEval
                  (halfReciprocalPolynomial f (badPrimes f) (fixedClassState f s0 a)
                    (modelSigma D j) (fullLength D)) (multiplicativeState xi) *
                finiteEulerHalf f (badPrimes f)
                  (goodPrimePrefix (badPrimes f) (finalEndpoint D J j i))
                  (fixedClassState f s0 a) xi ((modelSigma D j : ℝ) : ℂ)) ≤
          C * (tailLoss D J j i) ^ 8 := by
  classical
  have hSprime : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hη : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)
  swap
  · exact ⟨1, one_pos, 0, fun D _ j i _ nu _ hnu heta => absurd heta hη⟩
  have hηn : ∀ p ∈ badPrimes f, ‖fixedClassState f s0 a p‖ ≤ 1 := by
    intro p hp
    have h := hη p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨Cr, hCr0, hCr⟩ :=
    finiteEulerHalf_ratio_modelNorm_le hRP f (fixedClassState f s0 a) hη 16 (by norm_num)
  obtain ⟨CT, hCT⟩ := companion_tail_sixteenth_norm hRP f s0 a
  obtain ⟨CF, hCF⟩ := cutoffTransform_decay 68
  obtain ⟨D1, hD1⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D2, hD2⟩ := smallPrimeCutoff_lt_blockEndpoint_zero_of_large J
  have hCF0 : 0 ≤ CF := by
    have h0 := hCF 0
    have hpos : 0 < Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) * (1 + ‖(0 : ℂ)‖) ^
        (-((68 : ℕ) : ℤ)) :=
      by positivity
    by_contra hneg
    rw [not_le] at hneg
    have : CF * Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) * (1 + ‖(0 : ℂ)‖) ^ (-((68 : ℕ) : ℤ)) <
        0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hpos
    linarith [norm_nonneg (cutoffTransform 0)]
  set M : ℝ := Real.exp (∑ p ∈ badPrimes f, seriesBound p + ∑ p ∈ badPrimes f, seriesBound p)
    with hMdef
  have hM0 : 0 < M := Real.exp_pos _
  set c : ℝ := 1 / (2 * Real.pi) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set V : ℝ := CF * Real.exp 1 * kernelVolume with hVdef
  have hV0 : 0 ≤ V := mul_nonneg (mul_nonneg hCF0 (Real.exp_pos 1).le) kernelVolume_nonneg
  refine ⟨c * V * (M * Cr) * max CT 0 + 1, by positivity, max D1 D2, ?_⟩
  intro D hD j i hband nu hnulaw hnu heta
  have hD1' : D1 ≤ D := le_trans (le_max_left _ _) hD
  have hD2' : D2 ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨hDe, hJ, hJj, hjL, -, -⟩ := id hband
  have hD1lt : 1 < D :=
    lt_trans (by simpa using Real.exp_pos 1 : (1 : ℝ) < Real.exp (Real.exp 1)) hDe
  have hD0 : 0 < D := by linarith
  have hL : 0 < logScale D := Real.log_pos hD1lt
  have hj256 : (256 : ℝ) ≤ j := by
    have : 256 ≤ j := le_trans (le_trans (le_max_left _ _) hJ) hJj
    exact_mod_cast this
  have hδ : 0 < modelShift D j := div_pos (by linarith) hL
  have hδ4 : modelShift D j ≤ 1 / 4 := by
    unfold modelShift
    rw [div_le_iff₀ hL]
    linarith
  have hX : 1 < fullLength D := Real.one_lt_rpow hD1lt (by norm_num)
  have hℓeq : Real.log (fullLength D) = logScale D / 256 := by
    unfold fullLength logScale
    rw [Real.rpow_eq_pow, Real.log_rpow hD0]
    ring
  have hℓ : 0 < Real.log (fullLength D) := Real.log_pos hX
  have hδℓ : 1 ≤ modelShift D j * Real.log (fullLength D) := by
    rw [hℓeq]
    unfold modelShift
    rw [div_mul_div_comm, mul_comm (j : ℝ), ← div_mul_div_comm, div_self hL.ne', one_mul,
      le_div_iff₀ (by norm_num)]
    linarith
  have hσ : 0 < modelSigma D j := by unfold modelSigma; linarith
  have hZ3 : 3 ≤ finalEndpoint D J j i := by
    have hy5 := hD1 D j i hD1' hband
    have hyz := hD2 D j i hD2' hband
    have hz0 : blockEndpoint D J i 0 ≤ finalEndpoint D J j i := by
      change blockEndpoint D J i 0 ≤ blockEndpoint D J i (retainedCount D j i - 1)
      rcases Nat.eq_zero_or_pos (retainedCount D j i - 1) with h0 | hpos
      · rw [h0]
      · exact (block_endpoints_strict D J j i hband 0 _ hpos (by omega)).le
    linarith
  set S := badPrimes f with hSdef
  set η := fixedClassState f s0 a with hηdef
  set X := fullLength D with hXdef
  set ℓ := Real.log X with hℓdef
  set σ := modelSigma D j with hσdef
  set δ := modelShift D j with hδdef
  set Z := finalEndpoint D J j i with hZdef
  set W := tailLoss D J j i with hWdef
  have hσδ : σ = 1 / 2 + δ := rfl
  set H := goodPrimePrefix S (max X Z) with hHdef
  have hHmem : ∀ p ∈ H, p.Prime ∧ p ∉ S := fun p hp => goodPrimePrefix_mem hp
  have hHprime : ∀ p ∈ H, p.Prime := fun p hp => (hHmem p hp).1
  have hXH : ∀ p ∈ goodPrimePrefix S X, p ∈ H :=
    fun p hp => goodPrimePrefix_mono S (le_max_left _ _) hp
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  have hs₁re : 1 / 2 ≤ ((σ : ℂ)).re := by simp only [Complex.ofReal_re]; linarith
  have hs₂re : ∀ t : ℝ, 1 / 2 + δ ≤ ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
    intro t
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have : 0 < 1 / ℓ := by positivity
    linarith
  have hs₂re' : ∀ t : ℝ, 1 / 2 ≤ ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re :=
    fun t => le_trans (by linarith) (hs₂re t)
  have hs₂c : Continuous (fun t : ℝ => (σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  -- the three functions of the state
  let Tf : (ℕ → ℂ) → ℂ := fun ξ =>
    (eulerHalfPower f (H.filter (fun p : ℕ => Z < (p : ℝ))) ξ (σ : ℂ))⁻¹
  let Rf : ℝ → (ℕ → ℂ) → ℂ := fun t ξ =>
    eulerHalfPower f H ξ (σ : ℂ) /
      eulerHalfPower f H ξ ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let Qf : ℝ → (ℕ → ℂ) → ℂ := fun t ξ =>
    finiteEulerHalf f S H η ξ (σ : ℂ) /
      finiteEulerHalf f S H η ξ ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  -- the exact contour identity, state by state
  have hpt : ∀ ω : ℕ → Fin 3,
      finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ω)) *
        finiteEulerHalf f S (goodPrimePrefix S Z) η (decodePrimeState ω) (σ : ℂ) =
      ((c : ℝ) : ℂ) * (∫ t : ℝ, cutoffKernel X (((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Rf t (decodePrimeState ω)) * Tf (decodePrimeState ω) := by
    intro ω
    have hcont := halfReciprocalPolynomial_positive_contour hRP f η H hHmem X (1 / ℓ) hX
      (by positivity) hXH σ hσ (σ : ℂ) (decodePrimeState ω)
      (fun p _ => decodePrimeState_mem ω p)
    have hanc := sqrt_fixedReciprocal_mul_fixedEulerHalf hRP f S hSprime η hη hσ
    have hsplit : finiteEulerHalf f S (goodPrimePrefix S Z) η (decodePrimeState ω) (σ : ℂ) =
        finiteEulerHalf f S H η (decodePrimeState ω) (σ : ℂ) * Tf (decodePrimeState ω) := by
      simp only [finiteEulerHalf, Tf]
      rw [eulerHalfPower_prefix_split f S X (by linarith : (0 : ℝ) ≤ Z)]
      ring
    rw [hsplit, ← mul_assoc, hcont, hanc]
    simp only [Rf, hcdef]
    ring
  -- the weight in the contour variable
  let E : ℝ → ℝ := fun t => 1 + ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖
  have hE1 : ∀ t, 1 ≤ E t := fun t => by
    have := norm_nonneg ((((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ))
    simp only [E]
    linarith
  have hE0 : ∀ t, 0 < E t := fun t => lt_of_lt_of_le one_pos (hE1 t)
  have hEc : Continuous E := by fun_prop
  let ρ : ℝ → ENNReal := fun t => ENNReal.ofReal (CF * Real.exp 1 * ℓ * E t ^ (-(2 : ℝ)))
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_const.mul (hEc.rpow_const (fun t => Or.inl (hE0 t).ne'))
  let ν : Measure ℝ := volume.withDensity ρ
  -- measurability
  have hRm : Measurable (fun q : (ℕ → Fin 3) × ℝ => Rf q.2 (decodePrimeState q.1)) := by
    have h1 : Measurable (fun q : (ℕ → Fin 3) × ℝ =>
        goodEulerLog f H (decodePrimeState q.1) (σ : ℂ)) :=
      (measurable_goodEulerLog_decode_fixed hRP f hHprime hs₁re).comp measurable_fst
    have h2 := measurable_goodEulerLog_decode hRP f hHprime hs₂c hs₂re'
    simp only [Rf, eulerHalfPower]
    exact (Complex.measurable_exp.comp (h1.const_mul _)).div
      (Complex.measurable_exp.comp (h2.const_mul _))
  let h : (ℕ → Fin 3) → ℝ → ENNReal := fun ω t =>
    ‖Rf t (decodePrimeState ω)‖ₑ * ENNReal.ofReal (E t ^ (-(66 : ℝ)))
  have hhm : Measurable (Function.uncurry h) := by
    have hEm : Measurable (fun q : (ℕ → Fin 3) × ℝ => ENNReal.ofReal (E q.2 ^ (-(66 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp ((hEc.rpow_const (fun t => Or.inl (hE0 t).ne')).measurable.comp
        measurable_snd)
    exact hRm.eNorm.mul hEm
  have hHfilt : ∀ p ∈ H.filter (fun p : ℕ => Z < (p : ℝ)), p.Prime :=
    fun p hp => hHprime p (Finset.mem_filter.mp hp).1
  have hTm : Measurable (fun ω : ℕ → Fin 3 => Tf (decodePrimeState ω)) := by
    have h1 := measurable_goodEulerLog_decode_fixed hRP f hHfilt hs₁re
    simp only [Tf, eulerHalfPower]
    exact (Complex.measurable_exp.comp (h1.const_mul _)).inv
  -- the kernel bound gives the pointwise domination by `ρ · h`
  have hG : ∀ ω : ℕ → Fin 3,
      ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ω)) *
        finiteEulerHalf f S (goodPrimePrefix S Z) η (decodePrimeState ω) (σ : ℂ)‖ₑ ≤
      ENNReal.ofReal c * (∫⁻ t, h ω t ∂ν) * ‖Tf (decodePrimeState ω)‖ₑ := by
    intro ω
    have hcn : ‖((c : ℝ) : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc0]
    rw [hpt ω, eNorm_mul, eNorm_mul, hcn]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hsec : Measurable (h ω) := by
      have h2 : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
      have heq : h ω = Function.uncurry h ∘ (fun t : ℝ => (ω, t)) := by funext t; rfl
      rw [heq]
      exact hhm.comp h2
    rw [show (∫⁻ t, h ω t ∂ν) = ∫⁻ t, (ρ * h ω) t from
      lintegral_withDensity_eq_lintegral_mul _ hρm hsec]
    refine lintegral_mono (fun t => ?_)
    rw [eNorm_mul]
    have hK := norm_cutoffKernel_le hCF hX t
    have hsplitE : E t ^ (-(68 : ℝ)) = E t ^ (-(2 : ℝ)) * E t ^ (-(66 : ℝ)) := by
      rw [← Real.rpow_add (hE0 t)]; norm_num
    calc ‖cutoffKernel X (((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ₑ * ‖Rf t (decodePrimeState ω)‖ₑ
        ≤ ENNReal.ofReal (CF * Real.exp 1 * ℓ * E t ^ (-(68 : ℝ))) * ‖Rf t
            (decodePrimeState ω)‖ₑ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hK
      _ = (ρ * h ω) t := by
          simp only [Pi.mul_apply, ρ, h]
          rw [hsplitE, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          ring
  -- the total mass of the weight
  have hν : ν Set.univ ≤ ENNReal.ofReal V := by
    simp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_kernelWeight_le (K := CF * Real.exp 1) (by positivity) hℓ
  -- the reciprocal tail
  have hTnorm : ∀ ω : ℕ → Fin 3, ‖Tf (decodePrimeState ω)‖ ≤
      Real.exp (∑ p ∈ H.filter (fun p : ℕ => Z < (p : ℝ)), seriesBound p) := by
    intro ω
    simp only [Tf, eulerHalfPower]
    refine (norm_exp_inv_le _).trans (Real.exp_le_exp.mpr ?_)
    have := norm_half_sum_localEulerLogSeries_le hRP f hHfilt
        (fun p _ => norm_decodePrimeState_le_one ω p) hs₁re
    simpa only [goodEulerLog] using this
  have hTail := hCT D hD1lt J j i hZ3 hδ H hHmem nu hnulaw hnu heta
  have hB : 0 ≤ CT * W ^ 8 := by
    refine le_trans ?_ hTail
    unfold modelNorm
    exact Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  have hTB : ∫⁻ ω, ‖Tf (decodePrimeState ω)‖ₑ ^ (16 : ℝ) ∂μ ≤
      ENNReal.ofReal ((CT * W ^ 8) ^ (16 : ℝ)) :=
    lintegral_enorm_rpow_le_of_norm_le μ _ hTm _ hTnorm (by norm_num) hTail
  -- the half ratio
  have hQnorm : ∀ (t : ℝ) (ω : ℕ → Fin 3), ‖Qf t (decodePrimeState ω)‖ ≤
      Real.exp ((∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p) +
        (∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p)) := by
    intro t ω
    simp only [Qf, finiteEulerHalf, fixedEulerHalf, eulerHalfPower, goodEulerLog]
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine (norm_exp_div_exp_le _ _).trans (Real.exp_le_exp.mpr ?_)
    have a1 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn hs₁re
    have a2 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn (hs₂re' t)
    have b1 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ω p) hs₁re
    have b2 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ω p) (hs₂re' t)
    have c1 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p) (σ : ℂ))
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ω p) (σ : ℂ))
    have c2 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p)
        ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ω p)
        ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    linarith
  have hQm : ∀ t : ℝ, Measurable (fun ω : ℕ → Fin 3 => Qf t (decodePrimeState ω)) := by
    intro t
    have h1 := measurable_goodEulerLog_decode_fixed hRP f hHprime hs₁re
    have h2 := measurable_goodEulerLog_decode_fixed hRP f hHprime (hs₂re' t)
    simp only [Qf, finiteEulerHalf, eulerHalfPower]
    exact ((Complex.measurable_exp.comp (h1.const_mul _)).const_mul _).div
      ((Complex.measurable_exp.comp (h2.const_mul _)).const_mul _)
  have hRQ : ∀ (t : ℝ) (ξ : ℕ → ℂ), ‖Rf t ξ‖ ≤ M * ‖Qf t ξ‖ := by
    intro t ξ
    have hid : Rf t ξ = Qf t ξ * (fixedEulerHalf f S η ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) +
        (t : ℂ) * Complex.I) / fixedEulerHalf f S η (σ : ℂ)) := by
      simp only [Rf, Qf, finiteEulerHalf]
      have := fixedEulerHalf_ne_zero f S η (σ : ℂ)
      have := fixedEulerHalf_ne_zero f S η ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      have := eulerHalfPower_ne_zero f H ξ ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      field_simp
    rw [hid, norm_mul, mul_comm M]
    gcongr
    exact norm_fixedEulerHalf_div_le hRP f hSprime hηn hs₁re (hs₂re' t)
  have hQb : ∀ t : ℝ, modelNorm nu S η hnu heta 16 (Qf t) ≤
      Cr * (1 + ‖(σ : ℂ) - ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / δ) ^
        (2 + 4 * (16 : ℝ)) :=
    fun t => hCr H hHmem δ (σ : ℂ) _ hδ hδ4 (by rw [Complex.ofReal_re, hσδ]) (hs₂re t) nu
      hnulaw hnu
  have hhA : ∀ t : ℝ, ∫⁻ ω, h ω t ^ (16 : ℝ) ∂μ ≤ ENNReal.ofReal ((M * Cr) ^ (16 : ℝ)) := by
    intro t
    set u : ℝ := 1 + ‖(σ : ℂ) - ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / δ with hu
    have hu0 : 0 ≤ u := by positivity
    have huE : u ≤ E t := by
      simp only [hu, E]
      have hn : ‖(σ : ℂ) - ((σ : ℂ) + ((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
          ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖ / ℓ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ,
          mul_div_cancel_right₀ _ hℓ.ne', ← norm_neg]
        congr 1
        ring
      rw [hn, div_div]
      have hz := norm_nonneg ((((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ))
      have : ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖ / (ℓ * δ) ≤
          ‖(((1 / ℓ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (ℓ : ℂ)‖ :=
        div_le_self hz (by linarith [mul_comm ℓ δ])
      linarith
    have hQint : ∫⁻ ω, ‖Qf t (decodePrimeState ω)‖ₑ ^ (16 : ℝ) ∂μ ≤
        ENNReal.ofReal ((Cr * u ^ (2 + 4 * (16 : ℝ))) ^ (16 : ℝ)) :=
      lintegral_enorm_rpow_le_of_norm_le μ _ (hQm t) _ (hQnorm t) (by norm_num) (hQb t)
    have hEm : 0 ≤ M * E t ^ (-(66 : ℝ)) := by have := hE0 t; positivity
    calc ∫⁻ ω, h ω t ^ (16 : ℝ) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal ((M * E t ^ (-(66 : ℝ))) ^ (16 : ℝ)) *
            ‖Qf t (decodePrimeState ω)‖ₑ ^ (16 : ℝ) ∂μ := by
          refine lintegral_mono (fun ω => ?_)
          simp only [h]
          rw [← ENNReal.ofReal_rpow_of_nonneg hEm (by norm_num),
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hEm]
          apply ENNReal.ofReal_le_ofReal
          have := hRQ t (decodePrimeState ω)
          have hE66 : 0 ≤ E t ^ (-(66 : ℝ)) := by have := hE0 t; positivity
          calc ‖Rf t (decodePrimeState ω)‖ * E t ^ (-(66 : ℝ))
              ≤ M * ‖Qf t (decodePrimeState ω)‖ * E t ^ (-(66 : ℝ)) := by gcongr
            _ = M * E t ^ (-(66 : ℝ)) * ‖Qf t (decodePrimeState ω)‖ := by ring
      _ = ENNReal.ofReal ((M * E t ^ (-(66 : ℝ))) ^ (16 : ℝ)) *
            ∫⁻ ω, ‖Qf t (decodePrimeState ω)‖ₑ ^ (16 : ℝ) ∂μ :=
          lintegral_const_mul _ ((hQm t).eNorm.pow_const _)
      _ ≤ ENNReal.ofReal ((M * E t ^ (-(66 : ℝ))) ^ (16 : ℝ)) *
            ENNReal.ofReal ((Cr * u ^ (2 + 4 * (16 : ℝ))) ^ (16 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((M * E t ^ (-(66 : ℝ)) * (Cr * u ^ (2 + 4 * (16 : ℝ)))) ^ (16 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hEm (by positivity)]
      _ ≤ ENNReal.ofReal ((M * Cr) ^ (16 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have hu66 : u ^ (2 + 4 * (16 : ℝ)) ≤ E t ^ (66 : ℝ) := by
            rw [show (2 + 4 * (16 : ℝ)) = 66 by norm_num]
            exact Real.rpow_le_rpow hu0 huE (by norm_num)
          have hEE : E t ^ (-(66 : ℝ)) * E t ^ (66 : ℝ) = 1 := by
            rw [← Real.rpow_add (hE0 t)]; norm_num
          calc M * E t ^ (-(66 : ℝ)) * (Cr * u ^ (2 + 4 * (16 : ℝ)))
              ≤ M * E t ^ (-(66 : ℝ)) * (Cr * E t ^ (66 : ℝ)) := by gcongr
            _ = M * Cr * (E t ^ (-(66 : ℝ)) * E t ^ (66 : ℝ)) := by ring
            _ = M * Cr := by rw [hEE, mul_one]
  -- assembly
  have hmain := abstract_eighth_moment_le μ ν
    (fun ω => ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
        (multiplicativeState (decodePrimeState ω)) *
      finiteEulerHalf f S (goodPrimePrefix S Z) η (decodePrimeState ω) (σ : ℂ)‖ₑ)
    (fun ω => ‖Tf (decodePrimeState ω)‖ₑ) h hhm hTm.eNorm hc0 hV0
    (by positivity : 0 ≤ M * Cr) hB hG hν hhA hTB
  have hK0 : 0 ≤ c * V * (M * Cr) := by positivity
  have hW8 : 0 ≤ W ^ 8 := by positivity
  unfold modelNorm
  refine le_trans (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_norm_rpow_le_toReal_lintegral μ _ (by norm_num)).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hmain)) (by norm_num)) ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  have : CT * W ^ 8 ≤ max CT 0 * W ^ 8 := mul_le_mul_of_nonneg_right (le_max_left _ _) hW8
  nlinarith [mul_le_mul_of_nonneg_left this hK0]


end AnalyticRankExpDecay
