module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorBound
import AnalyticRankExpDecay.SecondMoment.Separated.LocalFactors
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The separated identity: the residual near the lines and double contour shifts

For `h ∈ ℋ_g`, the residual `Y_h(α, β, s; k₁, 1)` of the Gauss–Euler factorization is
holomorphic in each variable on a region `Re α, Re β ≥ -b / log (3 + |Im α| + |Im β|)` and
`≪_ε (3 + |Im α| + |Im β|)^ε` there, uniformly in `Re s ≥ 3/5` and `k₁`: this combines the
holomorphy of `Z_{2,h}`, of `ζ⁻¹` and of the deleted symmetric-square reciprocals near `Re = 1`.
The second half provides the integration tools on vertical lines: the weight
`λ(y) = ((1 + |y|)(1 + y²))⁻¹`, truncation of integrals dominated by `λ`, Cauchy's theorem on a
thin rectangle, and the resulting truncated two-variable contour shift
`|𝒱₀ 𝒱₀ Φ| ≤ (B₀ + B₁)/(1 + T) + B₁ R₁^{-δ} R₂^{-δ}`.

## Main results

* `gaussEulerResidual_region`: size and holomorphy of `Y_h` near the lines `Re α = Re β = 0`.
* `lineWeight`: the integrable weight `((1 + |y|)(1 + y²))⁻¹`.
* `norm_doubleVerticalIntegral_sub_le`: the truncated two-variable contour shift.
* `norm_doubleVerticalIntegral_le`: the trivial bound `|𝒱₀ 𝒱₀ Φ| ≤ B₀` on the lines.
* `three_add_abs_add_abs_le_mul`, `pow_mul_decay_le_lineWeight`: height bookkeeping.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-! ### The residual `Y_h` near the lines `Re α = Re β = 0` -/

private lemma log_pow_le_rpow {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 < ε) :
    Real.log X ^ 7 ≤ (7 / ε) ^ 7 * X ^ ε := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ X) (by positivity : 0 < ε / 7)
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX
  calc Real.log X ^ 7 ≤ (X ^ (ε / 7) / (ε / 7)) ^ 7 := pow_le_pow_left₀ hl h 7
    _ = (7 / ε) ^ 7 * X ^ ε := by
      rw [div_pow, ← Real.rpow_natCast (X ^ (ε / 7)), ← Real.rpow_mul (by linarith)]
      field_simp
      ring_nf

private lemma le_norm_prod_one_sub_prime_cpow (g : HolomorphicNewform) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (1 / 4 : ℝ) ^ (badPrimes g).card ≤ ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-z))‖ := by
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hn : ‖(p : ℂ) ^ (-z)‖ ≤ 3 / 4 := by
    rw [norm_natCast_cpow_neg hpp.pos]
    calc (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
          apply inv_anti₀ (by positivity)
          exact Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
      _ ≤ 3 / 4 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          rw [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
  calc (1 / 4 : ℝ) ≤ 1 - ‖(p : ℂ) ^ (-z)‖ := by linarith
    _ = ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-z)‖ := by rw [norm_one]
    _ ≤ ‖1 - (p : ℂ) ^ (-z)‖ := norm_sub_norm_le _ _

private lemma differentiable_prod_one_sub_prime_cpow (g : HolomorphicNewform) :
    Differentiable ℂ (fun z : ℂ => ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-z))) := by
  intro z
  apply differentiableAt_finset_prod_fun
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl hp0))

/-- **The residual `Y_h` near the lines.** For `h ∈ ℋ_g` there is `b > 0` such that, for every
`ε > 0`, `|Y_h(α, β, s; k₁, 1)| ≪_ε (3 + |Im α| + |Im β|)^ε` uniformly in `Re s ≥ 3/5` and signed
squarefree `k₁ ≠ 0`, whenever `-b / log(3 + |Im α| + |Im β|) ≤ Re α, Re β ≤ 1`; at those points
`Y_h` is holomorphic in each variable and jointly continuous. -/
lemma gaussEulerResidual_region (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 40 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, 3 / 5 ≤ s.re → ∀ k1 : ℤ, k1 ≠ 0 → Squarefree k1 → ∀ α β : ℂ,
        -b / Real.log (3 + |α.im| + |β.im|) ≤ α.re → α.re ≤ 1 →
        -b / Real.log (3 + |α.im| + |β.im|) ≤ β.re → β.re ≤ 1 →
        ‖gaussEulerResidual g h α β s k1 1‖ ≤ C * (3 + |α.im| + |β.im|) ^ ε ∧
        DifferentiableAt ℂ (fun a => gaussEulerResidual g h a β s k1 1) α ∧
        DifferentiableAt ℂ (fun b => gaussEulerResidual g h α b s k1 1) β ∧
        ContinuousAt (fun q : ℂ × ℂ => gaussEulerResidual g h q.1 q.2 s k1 1) (α, β) := by
  obtain ⟨bz, hbz, Cz, hCz, hZ⟩ := analyticZetaInverse_region
  obtain ⟨bL, hbL, CL, hCL, hL⟩ := deletedSymmetricSquareL_inv_region hRP h (badPrimes g)
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  let b : ℝ := min (min (bz / 2) (bL / 4)) (1 / 40)
  have hb : 0 < b := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hb40 : b ≤ 1 / 40 := min_le_right _ _
  have hbz' : b ≤ bz / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hbL' : b ≤ bL / 4 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨b, hb, hb40, ?_⟩
  intro ε hε
  obtain ⟨CN, hCN, hNb⟩ := hRP.exists_norm_gaussRegularNumerator_le g h hh (1 / 10) (by norm_num)
    (by norm_num) 1 one_pos
  let K : ℝ := CN * Cz * 4 ^ (badPrimes g).card * (CL * 4) * CL * (CL * 4)
  refine ⟨K * (7 / ε) ^ 7, by positivity, ?_⟩
  intro s hs k1 hk1 hsq α β hα1 hα2 hβ1 hβ2
  set X : ℝ := 3 + |α.im| + |β.im| with hX
  have hX3 : 3 ≤ X := by rw [hX]; linarith [abs_nonneg α.im, abs_nonneg β.im]
  have hlogX : 1 < Real.log X :=
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hX3)
  have hlogX0 : 0 < Real.log X := by linarith
  have hδ : b / Real.log X ≤ 1 / 40 := by
    rw [div_le_iff₀ hlogX0]
    nlinarith
  have hαre : -(1 / 40 : ℝ) ≤ α.re := by
    have : -b / Real.log X ≥ -(1 / 40) := by rw [neg_div]; linarith
    linarith
  have hβre : -(1 / 40 : ℝ) ≤ β.re := by
    have : -b / Real.log X ≥ -(1 / 40) := by rw [neg_div]; linarith
    linarith
  -- the arguments of the reciprocal factors lie in their regions
  have hlogmono : ∀ y : ℝ, 0 ≤ y → y ≤ X - 3 → Real.log (3 + y) ≤ Real.log X := by
    intro y hy hyX
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : ∀ y : ℝ, 0 ≤ y → y ≤ X - 3 → Real.log (3 + 2 * y) ≤ 2 * Real.log X := by
    intro y hy hyX
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [Real.rpow_two]
    have : 3 * (3 + y) ≤ X * X := mul_le_mul hX3 (by linarith) (by linarith) (by linarith)
    nlinarith
  have hsum_im : |(1 + α + β).im| ≤ X - 3 := by
    simp only [Complex.add_im, Complex.one_im, zero_add]
    rw [hX]
    linarith [abs_add_le α.im β.im]
  have hregion : ∀ (c : ℝ) (z : ℂ), 2 * b ≤ c → 1 - 2 * (b / Real.log X) ≤ z.re →
      Real.log (3 + |z.im|) ≤ Real.log X → 1 - c / Real.log (3 + |z.im|) ≤ z.re := by
    intro c z hc hz hlz
    have hlz0 : 0 < Real.log (3 + |z.im|) :=
      Real.log_pos (by linarith [abs_nonneg z.im])
    have : 2 * (b / Real.log X) ≤ c / Real.log (3 + |z.im|) := by
      rw [← mul_div_assoc]
      calc 2 * b / Real.log X ≤ c / Real.log X := div_le_div_of_nonneg_right hc hlogX0.le
        _ ≤ c / Real.log (3 + |z.im|) := div_le_div_of_nonneg_left (by linarith) hlz0 hlz
    linarith
  have hαre' : -(b / Real.log X) ≤ α.re := by rw [← neg_div]; exact hα1
  have hβre' : -(b / Real.log X) ≤ β.re := by rw [← neg_div]; exact hβ1
  -- `1 + α + β`
  have hz1 : 1 - 2 * (b / Real.log X) ≤ (1 + α + β).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hz1' : Real.log (3 + |(1 + α + β).im|) ≤ Real.log X :=
    hlogmono _ (abs_nonneg _) hsum_im
  obtain ⟨hZd, hZb⟩ := hZ (1 + α + β) (hregion bz _ (by linarith) hz1 hz1')
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
  obtain ⟨hLd2, hLb2⟩ := hL (1 + α + β) (hregion bL _ (by linarith) hz1 hz1')
  -- `1 + 2α` and `1 + 2β`
  have him2 : ∀ a : ℂ, |a.im| ≤ X - 3 → |(1 + 2 * a).im| = 2 * |a.im| := by
    intro a _
    simp [abs_mul]
  have hαX : |α.im| ≤ X - 3 := by rw [hX]; linarith [abs_nonneg β.im]
  have hβX : |β.im| ≤ X - 3 := by rw [hX]; linarith [abs_nonneg α.im]
  have hreg2 : ∀ a : ℂ, |a.im| ≤ X - 3 → -(b / Real.log X) ≤ a.re →
      1 - bL / Real.log (3 + |(1 + 2 * a).im|) ≤ (1 + 2 * a).re := by
    intro a ha hare
    rw [him2 a ha]
    have hl := hlog2 _ (abs_nonneg _) ha
    have hl0 : 0 < Real.log (3 + 2 * |a.im|) := Real.log_pos (by linarith [abs_nonneg a.im])
    have : 2 * (b / Real.log X) ≤ bL / Real.log (3 + 2 * |a.im|) := by
      calc 2 * (b / Real.log X) = 4 * b / (2 * Real.log X) := by field_simp; ring
        _ ≤ bL / (2 * Real.log X) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ bL / Real.log (3 + 2 * |a.im|) := div_le_div_of_nonneg_left (by linarith) hl0 hl
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  obtain ⟨hLd1, hLb1⟩ := hL (1 + 2 * α) (hreg2 α hαX hαre')
  obtain ⟨hLd3, hLb3⟩ := hL (1 + 2 * β) (hreg2 β hβX hβre')
  -- the finite Euler factor
  have hPg : (1 / 4 : ℝ) ^ (badPrimes g).card ≤
      ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + α + β)))‖ :=
    le_norm_prod_one_sub_prime_cpow g (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hPne : ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + α + β))) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hPg
    exact absurd hPg (not_le.mpr (by positivity))
  -- the numerator
  have hNreg : (α, β, s) ∈ liNumeratorRegion (1 / 10) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith
  have hNbd := hNb k1 hsq hk1 1 le_rfl (α, β, s) hNreg
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hNbd
  obtain ⟨hNc, hNd1, hNd2⟩ :=
    continuousOn_and_differentiableOn_gaussRegularNumerator hRP g h hh hs hk1 hsq
  have hU : {q : ℂ × ℂ | -1 / 20 < q.1.re ∧ -1 / 20 < q.2.re} ∈ 𝓝 (α, β) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
    · exact ⟨by linarith, by linarith⟩
  have hU1 : {a : ℂ | -1 / 20 < a.re} ∈ 𝓝 α :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change -1/20 < α.re; linarith)
  have hU2 : {a : ℂ | -1 / 20 < a.re} ∈ 𝓝 β :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change -1/20 < β.re; linarith)
  -- the non-numerator part, jointly holomorphic
  set G : ℂ × ℂ → ℂ := fun q =>
    analyticZetaInverse (1 + q.1 + q.2) *
        (∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + q.1 + q.2))))⁻¹ *
      (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * q.1))⁻¹ *
      (deletedSymmetricSquareL h (badPrimes g) (1 + q.1 + q.2))⁻¹ *
      (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * q.2))⁻¹ with hG
  have hGd : DifferentiableAt ℂ G (α, β) := by
    have hs12 : DifferentiableAt ℂ (fun q : ℂ × ℂ => 1 + q.1 + q.2) (α, β) := by fun_prop
    have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => 1 + 2 * q.1) (α, β) := by fun_prop
    have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => 1 + 2 * q.2) (α, β) := by fun_prop
    have hz : DifferentiableAt ℂ (fun q : ℂ × ℂ => analyticZetaInverse (1 + q.1 + q.2)) (α, β) :=
      differentiableAt_fun_comp (f := analyticZetaInverse)
          (g := fun q : ℂ × ℂ => 1 + q.1 + q.2) hZd hs12
    have hp : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + q.1 + q.2)))) (α, β) :=
      differentiableAt_fun_comp (f := fun z : ℂ => ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-z)))
        (g := fun q : ℂ × ℂ => 1 + q.1 + q.2)
        (differentiable_prod_one_sub_prime_cpow g (1 + α + β)) hs12
    have hl1 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * q.1))⁻¹) (α, β) :=
      differentiableAt_fun_comp (f := fun w => (deletedSymmetricSquareL h (badPrimes g) w)⁻¹)
        (g := fun q : ℂ × ℂ => 1 + 2 * q.1) hLd1 h1
    have hl2 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        (deletedSymmetricSquareL h (badPrimes g) (1 + q.1 + q.2))⁻¹) (α, β) :=
      differentiableAt_fun_comp (f := fun w => (deletedSymmetricSquareL h (badPrimes g) w)⁻¹)
        (g := fun q : ℂ × ℂ => 1 + q.1 + q.2) hLd2 hs12
    have hl3 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
        (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * q.2))⁻¹) (α, β) :=
      differentiableAt_fun_comp (f := fun w => (deletedSymmetricSquareL h (badPrimes g) w)⁻¹)
        (g := fun q : ℂ × ℂ => 1 + 2 * q.2) hLd3 h2
    exact ((((hz.mul (hp.inv hPne)).mul hl1).mul hl2).mul hl3)
  have hY : ∀ q : ℂ × ℂ, gaussEulerResidual g h q.1 q.2 s k1 1 =
      gaussRegularNumerator g h q.1 q.2 s k1 1 * G q := by
    intro q
    simp only [gaussEulerResidual, hG]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the bound
    rw [hY (α, β)]
    have hGb : ‖G (α, β)‖ ≤ Cz * 4 ^ (badPrimes g).card * (CL * 4) * CL * (CL * 4) *
        Real.log X ^ 7 := by
      simp only [hG, norm_mul, norm_inv]
      have hP' : ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + α + β)))‖⁻¹ ≤
          4 ^ (badPrimes g).card := by
        have := inv_anti₀ (by positivity) hPg
        rwa [one_div, inv_pow, inv_inv] at this
      have hl2a : Real.log (3 + |(1 + 2 * α).im|) ≤ 2 * Real.log X := by
        rw [him2 α hαX]; exact hlog2 _ (abs_nonneg _) hαX
      have hl2b : Real.log (3 + |(1 + 2 * β).im|) ≤ 2 * Real.log X := by
        rw [him2 β hβX]; exact hlog2 _ (abs_nonneg _) hβX
      have hl0a : 0 ≤ Real.log (3 + |(1 + 2 * α).im|) :=
        Real.log_nonneg (by linarith [abs_nonneg (1 + 2 * α).im])
      have hl0b : 0 ≤ Real.log (3 + |(1 + 2 * β).im|) :=
        Real.log_nonneg (by linarith [abs_nonneg (1 + 2 * β).im])
      have hl0c : 0 ≤ Real.log (3 + |(1 + α + β).im|) :=
        Real.log_nonneg (by linarith [abs_nonneg (1 + α + β).im])
      have e1 : ‖analyticZetaInverse (1 + α + β)‖ ≤ Cz * Real.log X :=
        hZb.trans (mul_le_mul_of_nonneg_left hz1' hCz)
      have e2 : ‖(deletedSymmetricSquareL h (badPrimes g) (1 + 2 * α))⁻¹‖ ≤
          CL * 4 * Real.log X ^ 2 := by
        calc _ ≤ CL * Real.log (3 + |(1 + 2 * α).im|) ^ 2 := hLb1
          _ ≤ CL * (2 * Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0a hl2a 2) hCL
          _ = CL * 4 * Real.log X ^ 2 := by ring
      have e3 : ‖(deletedSymmetricSquareL h (badPrimes g) (1 + α + β))⁻¹‖ ≤
          CL * Real.log X ^ 2 :=
        hLb2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0c hz1' 2) hCL)
      have e4 : ‖(deletedSymmetricSquareL h (badPrimes g) (1 + 2 * β))⁻¹‖ ≤
          CL * 4 * Real.log X ^ 2 := by
        calc _ ≤ CL * Real.log (3 + |(1 + 2 * β).im|) ^ 2 := hLb3
          _ ≤ CL * (2 * Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0b hl2b 2) hCL
          _ = CL * 4 * Real.log X ^ 2 := by ring
      simp only [norm_inv] at e2 e3 e4
      calc _ ≤ (Cz * Real.log X) * 4 ^ (badPrimes g).card * (CL * 4 * Real.log X ^ 2) *
            (CL * Real.log X ^ 2) * (CL * 4 * Real.log X ^ 2) := by
            gcongr
        _ = _ := by ring
    calc ‖gaussRegularNumerator g h α β s k1 1 * G (α, β)‖
        ≤ CN * (Cz * 4 ^ (badPrimes g).card * (CL * 4) * CL * (CL * 4) * Real.log X ^ 7) := by
          rw [norm_mul]
          exact mul_le_mul hNbd hGb (norm_nonneg _) hCN
      _ = K * Real.log X ^ 7 := by simp only [K]; ring
      _ ≤ K * ((7 / ε) ^ 7 * X ^ ε) :=
          mul_le_mul_of_nonneg_left (log_pow_le_rpow (by linarith) hε) (by positivity)
      _ = K * (7 / ε) ^ 7 * X ^ ε := by ring
  · have hN : DifferentiableAt ℂ (fun a => gaussRegularNumerator g h a β s k1 1) α :=
      (hNd1 β (by linarith)).differentiableAt hU1
    have hGa : DifferentiableAt ℂ (fun a => G (a, β)) α := by
      have h2 : DifferentiableAt ℂ (fun a : ℂ => (a, β)) α := by fun_prop
      exact DifferentiableAt.comp (f := fun a : ℂ => (a, β)) (g := G) α hGd h2
    exact (hN.mul hGa).congr_of_eventuallyEq (Eventually.of_forall fun a => hY (a, β))
  · have hN : DifferentiableAt ℂ (fun b => gaussRegularNumerator g h α b s k1 1) β :=
      (hNd2 α (by linarith)).differentiableAt hU2
    have hGb : DifferentiableAt ℂ (fun b => G (α, b)) β := by
      have h2 : DifferentiableAt ℂ (fun b : ℂ => (α, b)) β := by fun_prop
      exact DifferentiableAt.comp (f := fun b : ℂ => (α, b)) (g := G) β hGd h2
    exact (hN.mul hGb).congr_of_eventuallyEq (Eventually.of_forall fun b => hY (α, b))
  · have hN : ContinuousAt (fun q : ℂ × ℂ => gaussRegularNumerator g h q.1 q.2 s k1 1) (α, β) :=
      hNc.continuousAt hU
    exact (hN.mul hGd.continuousAt).congr (Eventually.of_forall fun q => (hY q).symm)

/-! ### Integration lemmas on vertical lines -/

/-- The integrable weight `((1 + |y|)(1 + y²))⁻¹`. -/
noncomputable def lineWeight (y : ℝ) : ℝ := ((1 + |y|) * (1 + y ^ 2))⁻¹

lemma lineWeight_nonneg (y : ℝ) : 0 ≤ lineWeight y := by
  unfold lineWeight; positivity

private lemma lineWeight_le (y : ℝ) : lineWeight y ≤ (1 + y ^ 2)⁻¹ := by
  unfold lineWeight
  apply inv_anti₀ (by positivity)
  nlinarith [abs_nonneg y, sq_nonneg y]

private lemma lineWeight_le_one (y : ℝ) : lineWeight y ≤ 1 :=
  (lineWeight_le y).trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y]))

private lemma lineWeight_tail {T y : ℝ} (hT : 0 ≤ T) (hy : T ≤ |y|) :
    lineWeight y ≤ (1 + T)⁻¹ * (1 + y ^ 2)⁻¹ := by
  unfold lineWeight
  rw [mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact inv_anti₀ (by positivity) (by linarith)

private lemma lineWeight_integrable : Integrable lineWeight := by
  apply integrable_inv_one_add_sq.mono'
  · exact (Measurable.inv (by fun_prop)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (lineWeight_nonneg y)]
    exact lineWeight_le y

private lemma lineWeight_integral_le : ∫ y, lineWeight y ≤ Real.pi := by
  rw [← integral_univ_inv_one_add_sq]
  exact integral_mono lineWeight_integrable integrable_inv_one_add_sq lineWeight_le

/-- `‖∫ f‖ ≤ c π` when `‖f‖ ≤ c · lineWeight`. -/
private lemma norm_integral_le_lineWeight {f : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y, ‖f y‖ ≤ c * lineWeight y) : ‖∫ y, f y‖ ≤ c * Real.pi := by
  calc ‖∫ y, f y‖ ≤ ∫ y, c * lineWeight y :=
        norm_integral_le_of_norm_le (lineWeight_integrable.const_mul c)
          (Eventually.of_forall hf)
    _ = c * ∫ y, lineWeight y := integral_const_mul _ _
    _ ≤ c * Real.pi := mul_le_mul_of_nonneg_left lineWeight_integral_le hc

private lemma norm_intervalIntegral_le_lineWeight {f : ℝ → ℂ} {c T : ℝ} (hc : 0 ≤ c)
    (hT : 0 ≤ T) (hf : ∀ y ∈ Icc (-T) T, ‖f y‖ ≤ c * lineWeight y) :
    ‖∫ y in (-T)..T, f y‖ ≤ c * Real.pi := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hi : Integrable (fun y => c * lineWeight y) := lineWeight_integrable.const_mul c
  calc ‖∫ y in Ioc (-T) T, f y‖ ≤ ∫ y in Ioc (-T) T, c * lineWeight y := by
        apply norm_integral_le_of_norm_le hi.integrableOn
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards with y hy
        exact hf y ⟨hy.1.le, hy.2⟩
    _ ≤ ∫ y, c * lineWeight y :=
        setIntegral_le_integral hi (Eventually.of_forall fun y =>
          mul_nonneg hc (lineWeight_nonneg y))
    _ = c * ∫ y, lineWeight y := integral_const_mul _ _
    _ ≤ c * Real.pi := mul_le_mul_of_nonneg_left lineWeight_integral_le hc

/-- Truncating an integral dominated by `c · lineWeight` at height `T` costs `c π / (1 + T)`. -/
private lemma norm_integral_sub_interval_le {f : ℝ → ℂ} {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hfi : Integrable f) (hf : ∀ y, ‖f y‖ ≤ c * lineWeight y) :
    ‖(∫ y, f y) - ∫ y in (-T)..T, f y‖ ≤ c * ((1 + T)⁻¹ * Real.pi) := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hfi, add_sub_cancel_left]
  have hg : Integrable (fun y : ℝ => c * ((1 + T)⁻¹ * (1 + y ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.const_mul _).const_mul _
  calc ‖∫ y in (Ioc (-T) T)ᶜ, f y‖
      ≤ ∫ y in (Ioc (-T) T)ᶜ, c * ((1 + T)⁻¹ * (1 + y ^ 2)⁻¹) := by
        apply norm_integral_le_of_norm_le hg.integrableOn
        rw [ae_restrict_iff' measurableSet_Ioc.compl]
        filter_upwards with y hy
        have hy' : T ≤ |y| := by
          simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with hy | hy
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (hf y).trans (mul_le_mul_of_nonneg_left (lineWeight_tail hT hy') hc)
    _ ≤ ∫ y, c * ((1 + T)⁻¹ * (1 + y ^ 2)⁻¹) :=
        setIntegral_le_integral hg (Eventually.of_forall fun y => by positivity)
    _ = c * ((1 + T)⁻¹ * Real.pi) := by
        rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]

/-- **Cauchy's theorem on a rectangle `[-δ, 0] × [-T, T]`**: the two vertical sides differ by at
most `2 δ M` when `f` is bounded by `M` on the horizontal sides. -/
private lemma norm_sub_verticalSides_le {f : ℂ → ℂ} {δ T M : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hd : ∀ z : ℂ, z.re ∈ Icc (-δ) 0 → z.im ∈ Icc (-T) T → DifferentiableAt ℂ f z)
    (hM : ∀ x ∈ Icc (-δ) 0, ‖f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ M ∧
      ‖f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)‖ ≤ M) :
    ‖(∫ y in (-T)..T, f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y in (-T)..T, f (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * δ * M := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((-δ : ℝ) + ((-T : ℝ) : ℂ) * Complex.I) ((0 : ℝ) + ((T : ℝ) : ℂ) * Complex.I) (by
      intro z hz
      apply (hd z _ _).differentiableWithinAt
      · have := hz.1
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, 
          uIcc_of_le (by linarith : -δ ≤ 0)] at this
        exact this
      · have := hz.2
        simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
          uIcc_of_le (by linarith : -T ≤ T)] at this
        exact this)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    Complex.add_im, Complex.mul_im, smul_eq_mul] at h
  set A := ∫ y in (-T)..T, f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  set B := ∫ y in (-T)..T, f (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  set H1 := ∫ x in (-δ)..0, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
  set H2 := ∫ x in (-δ)..0, f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
  have he : Complex.I * (A - B) = -(H1 - H2) := by linear_combination h
  have hH1 : ‖H1‖ ≤ M * δ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 0)
      (C := M) (f := fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        exact (hM x ⟨hx.1.le, hx.2⟩).1)
    rwa [sub_neg_eq_add, zero_add, abs_of_nonneg hδ] at this
  have hH2 : ‖H2‖ ≤ M * δ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 0)
      (C := M) (f := fun x : ℝ => f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) (by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        exact (hM x ⟨hx.1.le, hx.2⟩).2)
    rwa [sub_neg_eq_add, zero_add, abs_of_nonneg hδ] at this
  have hAB : ‖A - B‖ = ‖H1 - H2‖ := by
    have := congrArg norm he
    rwa [norm_mul, Complex.norm_I, one_mul, norm_neg] at this
  rw [hAB]
  calc ‖H1 - H2‖ ≤ ‖H1‖ + ‖H2‖ := norm_sub_le _ _
    _ ≤ M * δ + M * δ := add_le_add hH1 hH2
    _ = 2 * δ * M := by ring

/-- A parametric interval integral of a function continuous on a square is continuous on the
side. -/
private lemma continuousOn_intervalIntegral_of_continuousOn_prod {F : ℝ → ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn (fun y : ℝ × ℝ => F y.1 y.2) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun y1 => ∫ y2 in a..b, F y1 y2) (Icc a b) := by
  let c : ℝ → ℝ := fun y => (projIcc a b hab y : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ y, c y ∈ Icc a b := fun y => (projIcc a b hab y).2
  have hcid : ∀ y ∈ Icc a b, c y = y := fun y hy => by simp [c, projIcc_of_mem hab hy]
  let G : ℝ → ℝ → ℂ := fun y1 y2 => F (c y1) (c y2)
  have hG : Continuous (Function.uncurry G) :=
    hF.comp_continuous ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
      (fun y => ⟨hcm _, hcm _⟩)
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hG a b
  apply h.continuousOn.congr
  intro y1 hy1
  apply intervalIntegral.integral_congr
  intro y2 hy2
  rw [uIcc_of_le hab] at hy2
  simp only [G, hcid y1 hy1, hcid y2 hy2]

/-- The truncated two-variable contour shift. Let `Φ(w₁, w₂)` be continuous on the lines
`Re w₁ = Re w₂ = 0` with `|Φ| ≤ B₀ λ(Im w₁) λ(Im w₂)` there (`λ = lineWeight`), holomorphic in
each variable on the rectangle `[-δ, 0] × [-T, T]` (the other variable on the relevant line), and
bounded by `B₁ R₁^{Re w₁} R₂^{Re w₂} λ(Im w₁) λ(Im w₂)` on the product of the rectangles. Then
`|𝒱₀ 𝒱₀ Φ| ≤ (B₀ + B₁)/(1 + T) + B₁ R₁^{-δ} R₂^{-δ}`. -/
lemma norm_doubleVerticalIntegral_sub_le (Φ : ℂ → ℂ → ℂ) {T δ B0 B1 R1 R2 : ℝ} (hT : 1 ≤ T)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2)
    (hcont : Continuous (fun y : ℝ × ℝ =>
      Φ (((0 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I) (((0 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I)))
    (hline : ∀ y1 y2 : ℝ, ‖Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
      (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤ B0 * (lineWeight y1 * lineWeight y2))
    (hcont2 : ContinuousOn (fun y : ℝ × ℝ =>
      Φ (((0 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I) (((-δ : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I))
      (Icc (-T) T ×ˢ Icc (-T) T))
    (hcont3 : ContinuousOn (fun y : ℝ × ℝ =>
      Φ (((-δ : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I) (((-δ : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I))
      (Icc (-T) T ×ˢ Icc (-T) T))
    (hdiff2 : ∀ y1 ∈ Icc (-T) T, ∀ z : ℂ, z.re ∈ Icc (-δ) 0 → z.im ∈ Icc (-T) T →
      DifferentiableAt ℂ (Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)) z)
    (hdiff1 : ∀ y2 ∈ Icc (-T) T, ∀ z : ℂ, z.re ∈ Icc (-δ) 0 → z.im ∈ Icc (-T) T →
      DifferentiableAt ℂ (fun w => Φ w (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)) z)
    (hreg : ∀ x1 ∈ Icc (-δ) 0, ∀ x2 ∈ Icc (-δ) 0, ∀ y1 ∈ Icc (-T) T, ∀ y2 ∈ Icc (-T) T,
      ‖Φ ((x1 : ℂ) + (y1 : ℂ) * Complex.I) ((x2 : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤
        B1 * (R1 ^ x1 * R2 ^ x2) * (lineWeight y1 * lineWeight y2)) :
    ‖verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2))‖ ≤
      (B0 + B1) * (1 + T)⁻¹ + B1 * (R1 ^ (-δ) * R2 ^ (-δ)) := by
  have hT0 : 0 ≤ T := by linarith
  have hTT : -T ≤ T := by linarith
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hTinv : 0 ≤ (1 + T)⁻¹ := by positivity
  have hwT : ∀ y : ℝ, y = T ∨ y = -T → lineWeight y ≤ (1 + T)⁻¹ := by
    intro y hy
    have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_nonneg hT0]
    calc lineWeight y ≤ (1 + T)⁻¹ * (1 + y ^ 2)⁻¹ := lineWeight_tail hT0 hyT.ge
      _ ≤ (1 + T)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])) hTinv
      _ = (1 + T)⁻¹ := mul_one _
  have hRle : ∀ (R x : ℝ), 1 ≤ R → x ≤ 0 → R ^ x ≤ 1 :=
    fun R x hR hx => Real.rpow_le_one_of_one_le_of_nonpos hR hx
  have hRnn : ∀ (R x : ℝ), 1 ≤ R → 0 ≤ R ^ x := fun R x hR => Real.rpow_nonneg (by linarith) x
  set P : ℝ → ℝ → ℂ := fun y1 y2 =>
    Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) with hP
  -- integrability on the lines
  have hPc : ∀ y1, Continuous (P y1) := fun y1 =>
    hcont.comp (continuous_const.prodMk continuous_id)
  have hPi : ∀ y1, Integrable (P y1) := by
    intro y1
    apply ((lineWeight_integrable.const_mul (B0 * lineWeight y1))).mono'
        (hPc y1).aestronglyMeasurable
    filter_upwards with y2
    calc ‖P y1 y2‖ ≤ B0 * (lineWeight y1 * lineWeight y2) := hline y1 y2
      _ = B0 * lineWeight y1 * lineWeight y2 := by ring
  set K : ℝ → ℂ := fun y1 => ∫ y2, P y1 y2 with hK
  have hKc : Continuous K := by
    apply continuous_of_dominated (bound := fun y2 => B0 * lineWeight y2)
    · exact fun y1 => (hPc y1).aestronglyMeasurable
    · intro y1
      filter_upwards with y2
      calc ‖P y1 y2‖ ≤ B0 * (lineWeight y1 * lineWeight y2) := hline y1 y2
        _ ≤ B0 * (1 * lineWeight y2) := by
          gcongr
          · exact lineWeight_nonneg y2
          · exact lineWeight_le_one y1
        _ = B0 * lineWeight y2 := by ring
    · exact lineWeight_integrable.const_mul B0
    · filter_upwards with y2
      exact hcont.comp (continuous_id.prodMk continuous_const)
  have hKb : ∀ y1, ‖K y1‖ ≤ B0 * Real.pi * lineWeight y1 := by
    intro y1
    have := norm_integral_le_lineWeight (c := B0 * lineWeight y1)
      (mul_nonneg hB0 (lineWeight_nonneg y1)) (fun y2 => by
        calc ‖P y1 y2‖ ≤ B0 * (lineWeight y1 * lineWeight y2) := hline y1 y2
          _ = B0 * lineWeight y1 * lineWeight y2 := by ring)
    calc ‖K y1‖ ≤ B0 * lineWeight y1 * Real.pi := this
      _ = B0 * Real.pi * lineWeight y1 := by ring
  have hKi : Integrable K := by
    apply ((lineWeight_integrable.const_mul (B0 * Real.pi))).mono' hKc.aestronglyMeasurable
    filter_upwards with y1
    exact hKb y1
  -- step (a): truncate the outer integral
  have hstepA := norm_integral_sub_interval_le (mul_nonneg hB0 (by positivity)) hT0 hKi hKb
  -- step (b): truncate the inner integral
  set I : ℝ → ℂ := fun y1 => ∫ y2 in (-T)..T, P y1 y2 with hI
  have hIc : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := P) hcont (-T) T
  have hKI : ∀ y1, ‖K y1 - I y1‖ ≤ B0 * ((1 + T)⁻¹ * Real.pi) * lineWeight y1 := by
    intro y1
    have := norm_integral_sub_interval_le (c := B0 * lineWeight y1)
      (mul_nonneg hB0 (lineWeight_nonneg y1)) hT0 (hPi y1) (fun y2 => by
        calc ‖P y1 y2‖ ≤ B0 * (lineWeight y1 * lineWeight y2) := hline y1 y2
          _ = B0 * lineWeight y1 * lineWeight y2 := by ring)
    calc ‖K y1 - I y1‖ ≤ B0 * lineWeight y1 * ((1 + T)⁻¹ * Real.pi) := this
      _ = _ := by ring
  have hstepB : ‖(∫ y1 in (-T)..T, K y1) - ∫ y1 in (-T)..T, I y1‖ ≤
      B0 * ((1 + T)⁻¹ * Real.pi) * Real.pi := by
    rw [← intervalIntegral.integral_sub (hKc.intervalIntegrable _ _) (hIc.intervalIntegrable _ _)]
    exact norm_intervalIntegral_le_lineWeight (by positivity) hT0 (fun y1 _ => hKI y1)
  -- step (c): shift the inner contour
  set Q : ℝ → ℝ → ℂ := fun y1 y2 =>
    Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) with hQ
  set I' : ℝ → ℂ := fun y1 => ∫ y2 in (-T)..T, Q y1 y2 with hI'
  have hI'c : ContinuousOn I' (Icc (-T) T) :=
    continuousOn_intervalIntegral_of_continuousOn_prod hTT hcont2
  have hII' : ∀ y1 ∈ Icc (-T) T, ‖I y1 - I' y1‖ ≤ 2 * B1 * (1 + T)⁻¹ * lineWeight y1 := by
    intro y1 hy1
    have h := norm_sub_verticalSides_le (f := Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I))
      (M := B1 * lineWeight y1 * (1 + T)⁻¹) hδ0.le hT0 (fun z hz1 hz2 => hdiff2 y1 hy1 z hz1 hz2)
      (by
        intro x hx
        have hb : ∀ y2 : ℝ, (y2 = T ∨ y2 = -T) → ‖Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
            ((x : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤ B1 * lineWeight y1 * (1 + T)⁻¹ := by
          intro y2 hy2
          have hy2' : y2 ∈ Icc (-T) T := by rcases hy2 with rfl | rfl <;> constructor <;> linarith
          calc _ ≤ B1 * (R1 ^ (0 : ℝ) * R2 ^ x) * (lineWeight y1 * lineWeight y2) :=
                hreg 0 ⟨by linarith, le_rfl⟩ x hx y1 hy1 y2 hy2'
            _ ≤ B1 * 1 * (lineWeight y1 * (1 + T)⁻¹) := by
                have hr : R1 ^ (0 : ℝ) * R2 ^ x ≤ 1 := by
                  rw [Real.rpow_zero, one_mul]; exact hRle R2 x hR2 hx.2
                have hw : lineWeight y1 * lineWeight y2 ≤ lineWeight y1 * (1 + T)⁻¹ :=
                  mul_le_mul_of_nonneg_left (hwT y2 hy2) (lineWeight_nonneg y1)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hr hB1) hw
                  (mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)) (by linarith)
            _ = _ := by ring
        exact ⟨hb (-T) (Or.inr rfl), hb T (Or.inl rfl)⟩)
    calc ‖I y1 - I' y1‖ ≤ 2 * δ * (B1 * lineWeight y1 * (1 + T)⁻¹) := h
      _ ≤ 2 * 1 * (B1 * lineWeight y1 * (1 + T)⁻¹) := by
          gcongr
          exact mul_nonneg (mul_nonneg hB1 (lineWeight_nonneg y1)) hTinv
      _ = _ := by ring
  have hstepC : ‖(∫ y1 in (-T)..T, I y1) - ∫ y1 in (-T)..T, I' y1‖ ≤
      2 * B1 * (1 + T)⁻¹ * Real.pi := by
    rw [← intervalIntegral.integral_sub (hIc.intervalIntegrable _ _)
      ((uIcc_of_le hTT ▸ hI'c).intervalIntegrable)]
    exact norm_intervalIntegral_le_lineWeight (by positivity) hT0 hII'
  -- step (d): Fubini on the square, then shift the other contour
  have hFub : (∫ y1 in (-T)..T, I' y1) = ∫ y2 in (-T)..T, ∫ y1 in (-T)..T, Q y1 y2 := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    have hcomp : IsCompact (Icc (-T) T ×ˢ Icc (-T) T) := isCompact_Icc.prod isCompact_Icc
    have := hcont2.integrableOn_compact (μ := volume) hcomp
    apply this.mono_set
    rw [uIoc_of_le hTT]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  set J : ℝ → ℂ := fun y2 => ∫ y1 in (-T)..T, Q y1 y2 with hJ
  set J' : ℝ → ℂ := fun y2 => ∫ y1 in (-T)..T,
    Φ (((-δ : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) with hJ'
  have hJc : ContinuousOn J (Icc (-T) T) := by
    have hsw : ContinuousOn (fun y : ℝ × ℝ => Q y.2 y.1) (Icc (-T) T ×ˢ Icc (-T) T) :=
      hcont2.comp continuous_swap.continuousOn (fun y hy => ⟨hy.2, hy.1⟩)
    exact continuousOn_intervalIntegral_of_continuousOn_prod (F := fun y2 y1 => Q y1 y2) hTT hsw
  have hJ'c : ContinuousOn J' (Icc (-T) T) := by
    have hsw : ContinuousOn (fun y : ℝ × ℝ => Φ (((-δ : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I)
        (((-δ : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I)) (Icc (-T) T ×ˢ Icc (-T) T) :=
      hcont3.comp continuous_swap.continuousOn (fun y hy => ⟨hy.2, hy.1⟩)
    exact continuousOn_intervalIntegral_of_continuousOn_prod
      (F := fun y2 y1 => Φ (((-δ : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
        (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)) hTT hsw
  have hJJ' : ∀ y2 ∈ Icc (-T) T, ‖J y2 - J' y2‖ ≤ 2 * B1 * (1 + T)⁻¹ * lineWeight y2 := by
    intro y2 hy2
    have h := norm_sub_verticalSides_le (f := fun w => Φ w (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I))
      (M := B1 * lineWeight y2 * (1 + T)⁻¹) hδ0.le hT0 (fun z hz1 hz2 => hdiff1 y2 hy2 z hz1 hz2)
      (by
        intro x hx
        have hb : ∀ y1 : ℝ, (y1 = T ∨ y1 = -T) → ‖Φ ((x : ℂ) + (y1 : ℂ) * Complex.I)
            (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤ B1 * lineWeight y2 * (1 + T)⁻¹ := by
          intro y1 hy1
          have hy1' : y1 ∈ Icc (-T) T := by rcases hy1 with rfl | rfl <;> constructor <;> linarith
          calc _ ≤ B1 * (R1 ^ x * R2 ^ (-δ)) * (lineWeight y1 * lineWeight y2) :=
                hreg x hx (-δ) ⟨le_rfl, by linarith⟩ y1 hy1' y2 hy2
            _ ≤ B1 * 1 * ((1 + T)⁻¹ * lineWeight y2) := by
                have hr : R1 ^ x * R2 ^ (-δ) ≤ 1 := by
                  have h1 := hRle R1 x hR1 hx.2
                  have h2 := hRle R2 (-δ) hR2 (by linarith)
                  have h3 := hRnn R2 (-δ) hR2
                  nlinarith [hRnn R1 x hR1]
                have hw : lineWeight y1 * lineWeight y2 ≤ (1 + T)⁻¹ * lineWeight y2 :=
                  mul_le_mul_of_nonneg_right (hwT y1 hy1) (lineWeight_nonneg y2)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hr hB1) hw
                  (mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)) (by linarith)
            _ = _ := by ring
        exact ⟨hb (-T) (Or.inr rfl), hb T (Or.inl rfl)⟩)
    calc ‖J y2 - J' y2‖ ≤ 2 * δ * (B1 * lineWeight y2 * (1 + T)⁻¹) := h
      _ ≤ 2 * 1 * (B1 * lineWeight y2 * (1 + T)⁻¹) := by
          gcongr
          exact mul_nonneg (mul_nonneg hB1 (lineWeight_nonneg y2)) hTinv
      _ = _ := by ring
  have hstepD : ‖(∫ y2 in (-T)..T, J y2) - ∫ y2 in (-T)..T, J' y2‖ ≤
      2 * B1 * (1 + T)⁻¹ * Real.pi := by
    rw [← intervalIntegral.integral_sub ((uIcc_of_le hTT ▸ hJc).intervalIntegrable)
      ((uIcc_of_le hTT ▸ hJ'c).intervalIntegrable)]
    exact norm_intervalIntegral_le_lineWeight (by positivity) hT0 hJJ'
  -- step (e): the fully shifted square
  have hstepE : ‖∫ y2 in (-T)..T, J' y2‖ ≤ B1 * (R1 ^ (-δ) * R2 ^ (-δ)) * Real.pi * Real.pi := by
    apply norm_intervalIntegral_le_lineWeight (by
      have := mul_nonneg (hRnn R1 (-δ) hR1) (hRnn R2 (-δ) hR2)
      positivity) hT0
    intro y2 hy2
    have hE := mul_nonneg (hRnn R1 (-δ) hR1) (hRnn R2 (-δ) hR2)
    have hw := lineWeight_nonneg y2
    have := norm_intervalIntegral_le_lineWeight
      (c := B1 * (R1 ^ (-δ) * R2 ^ (-δ)) * lineWeight y2) (by positivity) hT0
      (f := fun y1 => Φ (((-δ : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
        (((-δ : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)) (by
        intro y1 hy1
        calc _ ≤ B1 * (R1 ^ (-δ) * R2 ^ (-δ)) * (lineWeight y1 * lineWeight y2) :=
              hreg (-δ) ⟨le_rfl, by linarith⟩ (-δ) ⟨le_rfl, by linarith⟩ y1 hy1 y2 hy2
          _ = _ := by ring)
    calc ‖J' y2‖ ≤ B1 * (R1 ^ (-δ) * R2 ^ (-δ)) * lineWeight y2 * Real.pi := this
      _ = _ := by ring
  -- assembly
  have htot : ‖∫ y1, K y1‖ ≤ 4 * Real.pi ^ 2 *
      ((B0 + B1) * (1 + T)⁻¹ + B1 * (R1 ^ (-δ) * R2 ^ (-δ))) := by
    have e1 : (∫ y1, K y1) = ((∫ y1, K y1) - ∫ y1 in (-T)..T, K y1) +
        ((∫ y1 in (-T)..T, K y1) - ∫ y1 in (-T)..T, I y1) +
        ((∫ y1 in (-T)..T, I y1) - ∫ y1 in (-T)..T, I' y1) +
        ((∫ y2 in (-T)..T, J y2) - ∫ y2 in (-T)..T, J' y2) + ∫ y2 in (-T)..T, J' y2 := by
      rw [hFub]
      ring
    rw [e1]
    have hE := mul_nonneg (hRnn R1 (-δ) hR1) (hRnn R2 (-δ) hR2)
    calc _ ≤ ‖(∫ y1, K y1) - ∫ y1 in (-T)..T, K y1‖ +
        ‖(∫ y1 in (-T)..T, K y1) - ∫ y1 in (-T)..T, I y1‖ +
        ‖(∫ y1 in (-T)..T, I y1) - ∫ y1 in (-T)..T, I' y1‖ +
        ‖(∫ y2 in (-T)..T, J y2) - ∫ y2 in (-T)..T, J' y2‖ + ‖∫ y2 in (-T)..T, J' y2‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ B0 * Real.pi * ((1 + T)⁻¹ * Real.pi) + B0 * ((1 + T)⁻¹ * Real.pi) * Real.pi +
          2 * B1 * (1 + T)⁻¹ * Real.pi + 2 * B1 * (1 + T)⁻¹ * Real.pi +
          B1 * (R1 ^ (-δ) * R2 ^ (-δ)) * Real.pi * Real.pi := by
          gcongr
      _ ≤ _ := by
          have h1 : 0 ≤ B0 * (1 + T)⁻¹ := mul_nonneg hB0 hTinv
          have h2 : 0 ≤ B1 * (1 + T)⁻¹ := mul_nonneg hB1 hTinv
          have h3 : 0 ≤ B1 * (R1 ^ (-δ) * R2 ^ (-δ)) := mul_nonneg hB1 hE
          nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ Real.pi - 1),
            mul_nonneg (mul_nonneg h2 (by linarith : (0 : ℝ) ≤ Real.pi - 1))
                (by linarith : (0 : ℝ) ≤ Real.pi)]
  -- the vertical integrals
  have hV : verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2)) =
      (1 / (2 * (Real.pi : ℂ))) * ((1 / (2 * (Real.pi : ℂ))) * ∫ y1, K y1) := by
    unfold verticalIntegral
    rw [integral_const_mul]
  rw [hV, norm_mul, norm_mul]
  have hn : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  calc 1 / (2 * Real.pi) * (1 / (2 * Real.pi) * ‖∫ y1, K y1‖)
      ≤ 1 / (2 * Real.pi) * (1 / (2 * Real.pi) * (4 * Real.pi ^ 2 *
        ((B0 + B1) * (1 + T)⁻¹ + B1 * (R1 ^ (-δ) * R2 ^ (-δ))))) := by gcongr
    _ = _ := by field_simp; ring

/-- The trivial bound on the lines: `|𝒱₀ 𝒱₀ Φ| ≤ B₀` when `|Φ| ≤ B₀ λ(Im w₁) λ(Im w₂)` there. -/
lemma norm_doubleVerticalIntegral_le (Φ : ℂ → ℂ → ℂ) {B0 : ℝ} (hB0 : 0 ≤ B0)
    (hline : ∀ y1 y2 : ℝ, ‖Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
      (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I)‖ ≤ B0 * (lineWeight y1 * lineWeight y2)) :
    ‖verticalIntegral 0 (fun w1 => verticalIntegral 0 (fun w2 => Φ w1 w2))‖ ≤ B0 := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hn : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hin : ∀ y1 : ℝ, ‖verticalIntegral 0 (fun w2 => Φ (((0 : ℝ) : ℂ) +
      (y1 : ℂ) * Complex.I) w2)‖ ≤ B0 / 2 * lineWeight y1 := by
    intro y1
    unfold verticalIntegral
    rw [norm_mul, hn]
    have := norm_integral_le_lineWeight (c := B0 * lineWeight y1)
      (mul_nonneg hB0 (lineWeight_nonneg y1))
      (f := fun y2 => Φ (((0 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I)
        (((0 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I))
      (fun y2 => (hline y1 y2).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp)
  unfold verticalIntegral
  rw [norm_mul, hn]
  have := norm_integral_le_lineWeight (c := B0 / 2) (by positivity) (fun y1 => by
    have := hin y1
    unfold verticalIntegral at this
    exact this)
  calc _ ≤ 1 / (2 * Real.pi) * (B0 / 2 * Real.pi) := by gcongr
    _ ≤ B0 := by
      field_simp
      nlinarith

lemma three_add_abs_add_abs_le_mul (A B y1 y2 : ℝ) :
    3 + |A + y1| + |B + y2| ≤ (3 + |A| + |B|) * ((1 + |y1|) * (1 + |y2|)) := by
  have h1 := abs_add_le A y1
  have h2 := abs_add_le B y2
  have ha := abs_nonneg A
  have hb := abs_nonneg B
  have hy1 := abs_nonneg y1
  have hy2 := abs_nonneg y2
  nlinarith [mul_nonneg hy1 hy2, mul_nonneg (mul_nonneg hy1 hy2)
      (by linarith : (0 : ℝ) ≤ 3 + |A| + |B|),
    mul_nonneg ha hy1, mul_nonneg hb hy2, mul_nonneg ha hy2, mul_nonneg hb hy1]

lemma pow_mul_decay_le_lineWeight {ε y : ℝ} (hε1 : ε ≤ 1) :
    (1 + |y|) ^ ε * ((1 + |y|) ^ 4)⁻¹ ≤ lineWeight y := by
  have hy : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have h1 : (1 + |y|) ^ ε ≤ 1 + |y| := by
    calc (1 + |y|) ^ ε ≤ (1 + |y|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy hε1
      _ = 1 + |y| := Real.rpow_one _
  unfold lineWeight
  calc (1 + |y|) ^ ε * ((1 + |y|) ^ 4)⁻¹ ≤ (1 + |y|) * ((1 + |y|) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((1 + |y|) ^ 3)⁻¹ := by field_simp
    _ ≤ ((1 + |y|) * (1 + y ^ 2))⁻¹ := by
        apply inv_anti₀ (by positivity)
        have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        rw [this]
        nlinarith [abs_nonneg y]

end AnalyticRankExpDecay

end
