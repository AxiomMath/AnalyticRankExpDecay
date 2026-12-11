module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds

import AnalyticRankExpDecay.Analysis.Fourier.Inversion
import AnalyticRankExpDecay.Detector.BandTail
import AnalyticRankExpDecay.Detector.HeatReflection
import AnalyticRankExpDecay.Detector.HeatSum.MellinInversion
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.NumberTheory.Divisors.Bounds
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# The positive-half Mellin identity for the completion

For a native primitive twist `Δ ∈ 𝒞_{f,s₀,r₀}` the completed twisted `L`-function is the Mellin
transform of the heat sum `B_Δ(v) = ∑_n λ_f(n) χ_Δ(n) n^{(k-1)/2} e^{-2πnv/√(|Δ| N)}`, folded onto
`(1, ∞)` by the reflection `B_Δ(1/v) = ε_Δ v^k B_Δ(v)`:
`Λ*_{f,Δ}(z) = ∫_1^∞ (v^z + ε_Δ v^{-z}) B_Δ(v) dv / v`.

The proof bounds the heat terms (under `RamanujanPetersson`), so that `x ↦ B_Δ(e^x)` decays
exponentially in both directions; then `z ↦ ∫ e^{zx} B_Δ(e^x) dx` is entire, it agrees with
`Λ*_{f,Δ}` on the line `Re z = 3/4` (Mellin inversion of the heat sum), hence everywhere, and
splitting the integral at `x = 0` gives the identity.

## Main results

* `norm_heatSum_exp_le`: `‖B_Δ(e^x)‖ ≤ K e^{-j|x|}` for every `j`.
* `completion_eq_integral_exp_heatSum`: `Λ*_{f,Δ}(z) = ∫_ℝ e^{zx} B_Δ(e^x) dx`.
* `completion_eq_integral_heatSum`: the positive-half Mellin identity.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §9 (the positive-half Mellin
  identity).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology

/-- The summand of the heat sum. -/
private noncomputable def heatTerm (f : HolomorphicNewform) (Δ : ℤ) (n : ℕ) (v : ℝ) : ℂ :=
  ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) *
      (((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ) ^ halfWeight f *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ)) /
        Real.Gamma (halfWeight f) : ℝ)) : ℂ)

private lemma heatSum_eq_tsum_heatTerm (f : HolomorphicNewform) (Δ : ℤ) (v : ℝ) :
    heatSum f Δ v = ∑' n, heatTerm f Δ n v := rfl

private lemma nativeTwistScale_pos (f : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    0 < nativeTwistScale f Δ := by
  have hq1 : (1:ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
  have : (0:ℝ) < |(Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  unfold nativeTwistScale conductorScale
  have := Real.sqrt_pos.mpr (show (0:ℝ) < level f by linarith)
  positivity

/-- Main bound on a heat term: for `v ≥ a > 0`,
`‖term‖ ≤ (M/Γ) (C/v)^j (n+1)^2 e^{-(n+1) a/(2C)}`. -/
private lemma norm_heatTerm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : Δ ≠ 0)
    (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (a v : ℝ), 0 < a → a ≤ v → ∀ n : ℕ,
      ‖heatTerm f Δ n v‖ ≤ M * (nativeTwistScale f Δ / v) ^ j *
        (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp
            (-(a / (2 * nativeTwistScale f Δ)) * ((n + 1 : ℕ) : ℝ))) := by
  set C := nativeTwistScale f Δ with hCdef
  have hCpos : 0 < C := nativeTwistScale_pos f hΔ
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  obtain ⟨M, hM0, hM⟩ := rpow_mul_exp_neg_mul_pow_le hκ j
  have hΓ := Real.Gamma_pos_of_pos hκ
  refine ⟨M / Real.Gamma (halfWeight f), div_nonneg hM0 hΓ.le, ?_⟩
  intro a v ha hav n
  have hv : 0 < v := ha.trans_le hav
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hNpos : 0 < N := by linarith
  set y := N * v / C with hy
  have hypos : 0 < y := by positivity
  unfold heatTerm
  rw [← hN, ← hCdef, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, ← hy]
  have hlam : ‖normalizedHeckeCoeff f (n + 1)‖ ≤ N ^ 2 := by
    rw [Real.norm_eq_abs]
    refine (abs_normalizedHeckeCoeff_le_divisorFunction hRP f (n + 1) (by omega)).trans ?_
    have := divisorFunction_two_le_sq (n + 1)
    rw [hN]; exact_mod_cast this
  have hχ := norm_quadraticCharacter_le_one Δ ((n + 1 : ℕ) : ℤ)
  have hhalf : N ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hhalf0 : 0 ≤ N ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hcore := hM y hypos.le
  -- y^κ e^{-y} ≤ M e^{-y/2} y^{-j}
  have hyj : 0 < y ^ j := pow_pos hypos j
  have hcore' : y ^ halfWeight f * Real.exp (-y) ≤ M * Real.exp (-y / 2) / y ^ j := by
    rw [le_div_iff₀ hyj]; exact hcore
  have hyinv : 1 / y ^ j ≤ (C / v) ^ j := by
    rw [one_div, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [hy, inv_div]
    rw [div_le_div_iff₀ (by positivity) hv]
    nlinarith [mul_pos hCpos hv]
  have hexp : Real.exp (-y / 2) ≤ Real.exp (-(a / (2 * C)) * N) := by
    apply Real.exp_le_exp.mpr
    rw [hy]
    have : a * N ≤ N * v := by nlinarith
    rw [show -(N * v / C) / 2 = -(N * v) / (2 * C) by ring,
      show -(a / (2 * C)) * N = -(a * N) / (2 * C) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hval : ‖N ^ (-(1 / 2 : ℝ)) * y ^ halfWeight f * Real.exp (-y) / Real.Gamma (halfWeight f)‖ ≤
      M / Real.Gamma (halfWeight f) * (C / v) ^ j * Real.exp (-(a / (2 * C)) * N) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_assoc (N ^ _), div_le_iff₀ hΓ]
    have h1 : N ^ (-(1 / 2 : ℝ)) * (y ^ halfWeight f * Real.exp (-y)) ≤
        y ^ halfWeight f * Real.exp (-y) :=
      mul_le_of_le_one_left (by positivity) hhalf
    have h2 : M * Real.exp (-y / 2) / y ^ j ≤ M * (C / v) ^ j * Real.exp (-(a / (2 * C)) * N) := by
      rw [div_eq_mul_one_div, mul_right_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hyinv hM0) hexp (by positivity) (by positivity)
    calc _ ≤ M * (C / v) ^ j * Real.exp (-(a / (2 * C)) * N) := h1.trans (hcore'.trans h2)
      _ = _ := by field_simp
  calc ‖normalizedHeckeCoeff f (n + 1)‖ * ‖quadraticCharacter Δ ((n + 1 : ℕ) : ℤ)‖ *
        ‖N ^ (-(1 / 2 : ℝ)) * y ^ halfWeight f * Real.exp (-y) / Real.Gamma (halfWeight f)‖
      ≤ N ^ 2 * 1 * (M / Real.Gamma (halfWeight f) * (C / v) ^ j *
          Real.exp (-(a / (2 * C)) * N)) := by
        gcongr
    _ = _ := by ring

private lemma summable_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b * ((n + 1 : ℕ) : ℝ))) := by
  have := Real.summable_pow_mul_exp_neg_nat_mul 2 hb
  exact (summable_nat_add_iff 1).mpr this |>.congr (fun n => by push_cast; ring_nf)

/-- Uniform bound of the heat sum on `[a, ∞)`. -/
private lemma norm_heatSum_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : Δ ≠ 0)
    (j : ℕ) {a : ℝ} (ha : 0 < a) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, a ≤ v →
      ‖heatSum f Δ v‖ ≤ K / v ^ j := by
  obtain ⟨M, hM0, hM⟩ := norm_heatTerm_le hRP f hΔ j
  set C := nativeTwistScale f Δ
  have hCpos : 0 < C := nativeTwistScale_pos f hΔ
  have hb : 0 < a / (2 * C) := by positivity
  have hs := summable_sq_mul_exp_neg hb
  set S := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(a / (2 * C)) * ((n + 1 : ℕ) : ℝ))
  have hS0 : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  refine ⟨M * C ^ j * S, by positivity, ?_⟩
  intro v hv
  have hvpos : 0 < v := ha.trans_le hv
  rw [heatSum_eq_tsum_heatTerm]
  have hsum := (hs.mul_left (M * (C / v) ^ j)).hasSum
  refine (tsum_of_norm_bounded hsum (fun n => hM a v ha hv n)).trans_eq ?_
  rw [tsum_mul_left, div_pow]; ring

private lemma heatTerm_continuous (f : HolomorphicNewform) (Δ : ℤ) (n : ℕ) :
    Continuous (fun v => heatTerm f Δ n v) := by
  unfold heatTerm
  have hκ : 0 < halfWeight f := by linarith [one_le_halfWeight f]
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  refine ((continuous_const.mul ?_).mul ?_).div_const _
  · exact (by fun_prop :
      Continuous fun v : ℝ => ((n + 1 : ℕ) : ℝ) * v / nativeTwistScale f Δ).rpow_const
      (fun _ => Or.inr hκ.le)
  · fun_prop

/-- The heat sum is continuous on `(0, ∞)`. -/
private lemma heatSum_continuousOn (hRP : RamanujanPetersson) (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : Δ ≠ 0) :
    ContinuousOn (heatSum f Δ) (Ioi 0) := by
  intro v₀ hv₀
  have hv₀' : (0:ℝ) < v₀ := hv₀
  obtain ⟨M, hM0, hM⟩ := norm_heatTerm_le hRP f hΔ 0
  set C := nativeTwistScale f Δ
  have hCpos : 0 < C := nativeTwistScale_pos f hΔ
  have hb : 0 < (v₀ / 2) / (2 * C) := by positivity
  have hs := (summable_sq_mul_exp_neg hb).mul_left M
  have hcont : ContinuousOn (fun v => ∑' n, heatTerm f Δ n v) (Ici (v₀ / 2)) := by
    refine continuousOn_tsum (fun n => (heatTerm_continuous f Δ n).continuousOn) hs ?_
    intro n v hv
    have := hM (v₀ / 2) v (by positivity) hv n
    simpa using this
  have hnhds : Ici (v₀ / 2) ∈ 𝓝 v₀ := Ici_mem_nhds (by linarith)
  exact (hcont.continuousAt hnhds).continuousWithinAt

/-- Two-sided exponential decay of `x ↦ B_Δ(e^x)`. -/
lemma norm_heatSum_exp_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖heatSum f Δ (Real.exp x)‖ ≤ K * Real.exp (-(j * |x|)) := by
  have hΔ0 : Δ ≠ 0 := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1.ne_zero
  obtain ⟨K, hK0, hK⟩ := norm_heatSum_le hRP f hΔ0 j one_pos
  set ε := primitiveRootNumber f Δ
  refine ⟨(1 + ‖ε‖) * K, by positivity, ?_⟩
  have hpos : ∀ x : ℝ, 0 ≤ x → ‖heatSum f Δ (Real.exp x)‖ ≤ K * Real.exp (-(j * x)) := by
    intro x hx
    refine (hK _ (Real.one_le_exp hx)).trans_eq ?_
    rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
  intro x
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine (hpos x hx).trans ?_
    have : 0 ≤ ‖ε‖ * K * Real.exp (-(j * x)) := by positivity
    nlinarith
  · rw [abs_of_neg hx]
    have hrefl := heatSum_inv_eq_rootNumber_mul f hs hr hsr hΔ (Real.exp_pos (-x))
    rw [one_div, ← Real.exp_neg, neg_neg] at hrefl
    rw [hrefl, norm_mul]
    have := hpos (-x) (by linarith)
    have h2 : ‖ε‖ * ‖heatSum f Δ (Real.exp (-x))‖ ≤ ‖ε‖ * (K * Real.exp (-(j * -x))) :=
      mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have : 0 ≤ K * Real.exp (-(j * -x)) := by positivity
    nlinarith

lemma continuous_heatSum_exp (hRP : RamanujanPetersson) (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : Δ ≠ 0) :
    Continuous (fun x : ℝ => heatSum f Δ (Real.exp x)) :=
  (heatSum_continuousOn hRP f hΔ).comp_continuous Real.continuous_exp (fun x => Real.exp_pos x)

lemma ofReal_exp_cpow (x : ℝ) (w : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ w = Complex.exp ((x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

/-- On the line `Re z = 3/4`, `Λ*_{f,Δ}(z) = ∫_ℝ e^{zx} B_Δ(e^x) dx`. -/
lemma completion_eq_integral_exp_heatSum_of_re_eq (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (t₀ : ℝ) :
    primitiveCentralCompletion f Δ (((3 / 4 : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I) =
      ∫ x : ℝ, Complex.exp ((((3 / 4 : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I) * (x : ℂ)) *
        heatSum f Δ (Real.exp x) := by
  obtain ⟨hfund, hodd, hcop⟩ := localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ
  have hΔ0 : Δ ≠ 0 := hfund.ne_zero
  set φ : ℝ → ℂ := fun t => primitiveCentralCompletion f Δ (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    with hφ
  have hent := differentiable_primitiveCentralCompletion f Δ
  have hφc : Continuous φ := hent.continuous.comp (by fun_prop)
  have hφi : Integrable φ := by
    obtain ⟨C, hCb⟩ := primitiveCentralCompletion_strip_decay f
      (θ := 1) one_pos (by linarith [Real.pi_gt_three])
    refine ((integrable_exp_neg_mul_abs one_pos).const_mul C).mono' hφc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have := hCb (3 / 4) t (by norm_num [abs_of_pos])
    simpa [hφ] using this
  -- the Fourier transform of `φ`
  have hφhat : ∀ x : ℝ, fourierTransform φ x =
      2 * (Real.pi : ℂ) * Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ)) * heatSum f Δ (Real.exp x) := by
    intro x
    have hB := heatSum_eq_verticalIntegral f hfund hodd hcop (Real.exp_pos x)
    unfold verticalIntegral at hB
    have hint : (∫ t : ℝ, primitiveCentralCompletion f Δ (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.exp x : ℝ) : ℂ) ^ (-(((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        Complex.exp (-(((3 / 4 : ℝ) : ℂ) * (x : ℂ))) * fourierTransform φ x := by
      unfold fourierTransform
      rw [← integral_const_mul]
      congr 1
      funext t
      rw [ofReal_exp_cpow]
      have : Complex.exp ((x : ℂ) * -(((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          Complex.exp (-(((3 / 4 : ℝ) : ℂ) * (x : ℂ))) *
            Complex.exp (-(Complex.I * (x : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add]; ring_nf
      rw [this, hφ]; ring
    rw [hint] at hB
    have hexp : Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(((3 / 4 : ℝ) : ℂ) * (x : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    rw [hB]
    field_simp
    linear_combination (-fourierTransform φ x) * hexp
  have hφhat_fun : fourierTransform φ = fun x : ℝ =>
      2 * (Real.pi : ℂ) * Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ)) * heatSum f Δ (Real.exp x) :=
    funext hφhat
  have hBc := continuous_heatSum_exp hRP f hΔ0
  have hφhati : Integrable (fourierTransform φ) := by
    rw [hφhat_fun]
    obtain ⟨K, hK0, hK⟩ := norm_heatSum_exp_le hRP f hs hr hsr hΔ 2
    refine ((integrable_exp_neg_mul_abs (show (0:ℝ) < 5 / 4 by norm_num)).const_mul
      (2 * Real.pi * K)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    have h1 : ‖Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ))‖ ≤ Real.exp (3 / 4 * |x|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (((3 / 4 : ℝ) : ℂ) * (x : ℂ)).re = 3 / 4 * x := by simp
      rw [this]; nlinarith [le_abs_self x]
    have h2 := hK x
    have h3 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [norm_mul]; simp
    rw [h3]
    calc 2 * Real.pi * ‖Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ))‖ * ‖heatSum f Δ (Real.exp x)‖
        ≤ 2 * Real.pi * Real.exp (3 / 4 * |x|) * (K * Real.exp (-(((2:ℕ):ℝ) * |x|))) := by
          gcongr
      _ = 2 * Real.pi * K * Real.exp (-(5 / 4 * |x|)) := by
          rw [mul_comm K, ← mul_assoc, mul_assoc (2 * Real.pi), ← Real.exp_add]
          ring_nf
  have hinv := fourier_inversion φ hφc hφi hφhati t₀
  rw [hφhat_fun] at hinv
  change φ t₀ = _
  rw [hinv, ← integral_const_mul]
  congr 1
  funext x
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have : Complex.exp ((((3 / 4 : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I) * (x : ℂ)) =
      Complex.exp (((3 / 4 : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (t₀ : ℂ)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [this]
  field_simp

lemma norm_cexp_mul_ofReal_le (z : ℂ) (x : ℝ) :
    ‖Complex.exp (z * (x : ℂ))‖ ≤ Real.exp (|z.re| * |x|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (z * (x : ℂ)).re = z.re * x := by simp
  rw [this, ← abs_mul]; exact le_abs_self _

lemma integrable_cexp_mul_heatSum_exp (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z * (x : ℂ)) * heatSum f Δ (Real.exp x)) := by
  have hΔ0 : Δ ≠ 0 := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1.ne_zero
  obtain ⟨K, hK0, hK⟩ := norm_heatSum_exp_le hRP f hs hr hsr hΔ (⌈|z.re|⌉₊ + 1)
  have hBc := continuous_heatSum_exp hRP f hΔ0
  refine ((integrable_exp_neg_mul_abs one_pos).const_mul K).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have hj : |z.re| + 1 ≤ ((⌈|z.re|⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil |z.re|]
  calc ‖Complex.exp (z * (x : ℂ))‖ * ‖heatSum f Δ (Real.exp x)‖
      ≤ Real.exp (|z.re| * |x|) * (K * Real.exp (-(((⌈|z.re|⌉₊ + 1 : ℕ) : ℝ) * |x|))) := by
        gcongr
        · exact norm_cexp_mul_ofReal_le z x
        · exact hK x
    _ = K * Real.exp (|z.re| * |x| - ((⌈|z.re|⌉₊ + 1 : ℕ) : ℝ) * |x|) := by
        rw [Real.exp_sub, Real.exp_neg]; ring
    _ ≤ K * Real.exp (-(1 * |x|)) := by
        gcongr
        nlinarith [abs_nonneg x]

/-- `Ψ(z) = ∫ e^{zx} B_Δ(e^x) dx` is entire. -/
private lemma differentiable_integral_cexp_mul_heatSum_exp (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) :
    Differentiable ℂ (fun z : ℂ => ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * heatSum f Δ
        (Real.exp x)) := by
  intro z₀
  have hΔ0 : Δ ≠ 0 := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1.ne_zero
  have hBc := continuous_heatSum_exp hRP f hΔ0
  set R := |z₀.re| + 1
  obtain ⟨K, hK0, hK⟩ := norm_heatSum_exp_le hRP f hs hr hsr hΔ (⌈R⌉₊ + 2)
  have hj : R + 2 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil R]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (x : ℝ) => Complex.exp (z * (x : ℂ)) * heatSum f Δ (Real.exp x))
    (F' := fun (z : ℂ) (x : ℝ) => Complex.exp (z * (x : ℂ)) * (x : ℂ) * heatSum f Δ (Real.exp x))
    (x₀ := z₀) (μ := volume) (bound := fun x : ℝ => K * Real.exp (-(1 * |x|)))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (z * (x : ℂ)) * heatSum f Δ (Real.exp x)).aestronglyMeasurable)
    (integrable_cexp_mul_heatSum_exp hRP f hs hr hsr hΔ z₀)
    ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (z₀ * (x : ℂ)) * (x : ℂ) * heatSum f Δ (Real.exp x)).aestronglyMeasurable)
    (Eventually.of_forall fun x z hz => ?_)
    ((integrable_exp_neg_mul_abs one_pos).const_mul K)
    (Eventually.of_forall fun x z _ => ?_)
  · exact hderiv.2.differentiableAt
  · have hzre : |z.re| ≤ R := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have := abs_sub_abs_le_abs_sub z.re z₀.re
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx : |x| ≤ Real.exp (|x|) := by linarith [Real.add_one_le_exp (|x|)]
    calc ‖Complex.exp (z * (x : ℂ))‖ * |x| * ‖heatSum f Δ (Real.exp x)‖
        ≤ Real.exp (R * |x|) * Real.exp (|x|) *
            (K * Real.exp (-(((⌈R⌉₊ + 2 : ℕ) : ℝ) * |x|))) := by
          gcongr
          · exact (norm_cexp_mul_ofReal_le z x).trans (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hzre (abs_nonneg x)))
          · exact hK x
      _ = K * Real.exp (R * |x| + |x| - ((⌈R⌉₊ + 2 : ℕ) : ℝ) * |x|) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_neg]; ring
      _ ≤ K * Real.exp (-(1 * |x|)) := by
          gcongr
          nlinarith [abs_nonneg x]
  · have := ((hasDerivAt_id z).mul_const (x : ℂ)).cexp.mul_const (heatSum f Δ (Real.exp x))
    simpa using this

/-- `Λ*_{f,Δ}(z) = ∫_ℝ e^{zx} B_Δ(e^x) dx` for every `z`. -/
lemma completion_eq_integral_exp_heatSum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ}
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (z : ℂ) :
    primitiveCentralCompletion f Δ z =
      ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * heatSum f Δ (Real.exp x) := by
  have hfund := (localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ).1
  have hA := (Complex.analyticOnNhd_univ_iff_differentiable).mpr
      (differentiable_primitiveCentralCompletion f Δ)
  have hB := (Complex.analyticOnNhd_univ_iff_differentiable).mpr
    (differentiable_integral_cexp_mul_heatSum_exp hRP f hs hr hsr hΔ)
  have heq := AnalyticOnNhd.eq_of_frequently_eq (z₀ := (((3 / 4 : ℝ) : ℂ))) hA hB ?_
  · exact congrFun heq z
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  refine ⟨((3 / 4 : ℝ) : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, hsub ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, mul_eq_zero,
      Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero]
    exact (by positivity : ε / 2 ≠ 0) |> fun h => by intro h'; exact h (by linarith)
  · exact completion_eq_integral_exp_heatSum_of_re_eq hRP f hs hr hsr hΔ (ε / 2)

/-- **Positive-half Mellin identity.** For every native primitive twist `Δ ∈ 𝒞_{f,s₀,r₀}` and every
`z ∈ ℂ`, the integrand `(v^z + ε_Δ v^{-z}) B_Δ(v) / v` is integrable on `(1, ∞)` and
`Λ*_{f,Δ}(z) = ∫_1^∞ (v^z + ε_Δ v^{-z}) B_Δ(v) dv / v`. -/
theorem completion_eq_integral_heatSum (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ} (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) {Δ : ℤ} (hΔ : Δ ∈ localClass f s₀ r₀) (z : ℂ) :
    MeasureTheory.IntegrableOn
        (fun v : ℝ => (((v : ℂ) ^ z + primitiveRootNumber f Δ * (v : ℂ) ^ (-z)) *
          heatSum f Δ v) / (v : ℂ)) (Set.Ioi (1 : ℝ)) ∧
      primitiveCentralCompletion f Δ z =
        ∫ v in Set.Ioi (1 : ℝ),
          (((v : ℂ) ^ z + primitiveRootNumber f Δ * (v : ℂ) ^ (-z)) * heatSum f Δ v) / (v : ℂ) := by
  set ε := primitiveRootNumber f Δ
  set G : ℝ → ℂ := fun v => (((v : ℂ) ^ z + ε * (v : ℂ) ^ (-z)) * heatSum f Δ v) / (v : ℂ)
  set F : ℂ → ℝ → ℂ := fun w x => Complex.exp (w * (x : ℂ)) * heatSum f Δ (Real.exp x)
  have hFi : ∀ w, Integrable (F w) := fun w => integrable_cexp_mul_heatSum_exp hRP f hs hr hsr hΔ w
  have himg : Real.exp '' Ioi 0 = Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt Real.exp (Real.exp x) (Ioi 0) x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : InjOn Real.exp (Ioi 0) := Real.exp_injective.injOn
  have hpull : ∀ x : ℝ, |Real.exp x| • G (Real.exp x) = F z x + ε * F (-z) x := by
    intro x
    simp only [G, F]
    rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, ofReal_exp_cpow, ofReal_exp_cpow]
    have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    field_simp
  have hHi : IntegrableOn (fun x => F z x + ε * F (-z) x) (Ioi 0) :=
    ((hFi z).add ((hFi (-z)).const_mul ε)).integrableOn
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj]
    exact hHi.congr_fun (fun x _ => (hpull x).symm) measurableSet_Ioi
  · rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hpull x)]
    rw [integral_add (hFi z).integrableOn ((hFi (-z)).const_mul ε).integrableOn, integral_const_mul]
    rw [completion_eq_integral_exp_heatSum hRP f hs hr hsr hΔ z]
    change ∫ x, F z x = _
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hFi z).integrableOn (hFi z).integrableOn]
    have hneg : ∫ x in Iic (0:ℝ), F z x = ε * ∫ x in Ioi (0:ℝ), F (-z) x := by
      have := integral_comp_neg_Ioi 0 (F z)
      rw [neg_zero] at this
      rw [← this, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      have hrefl := heatSum_inv_eq_rootNumber_mul f hs hr hsr hΔ (Real.exp_pos x)
      rw [one_div, ← Real.exp_neg] at hrefl
      simp only [F]
      rw [hrefl]
      push_cast
      simp only [ε]
      ring_nf
    rw [hneg]; ring

end AnalyticRankExpDecay
