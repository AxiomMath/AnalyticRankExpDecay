module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

import AnalyticRankExpDecay.Detector.HeatSum.MellinInversion
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.LiInflation
import AnalyticRankExpDecay.SecondMoment.SmoothWeightNorm
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The global shifted `L`-norm of the twists

Fix a newform `f`, a native class `(s₀, a)` and a weight `Φ ∈ C_c^∞` supported in `[a₀, a₁]`. We
bound the weighted `ℓ²` norm of `Δ ↦ L(1/2 + x + it, f ⊗ χ_Δ)` over the native averaging family
`𝒜_{f,s₀,a}(D)` by `C √D x⁻¹ (1 + |t|)²`, uniformly for `0 < x ≤ 1/8`.

The proof splits `L(s, f ⊗ χ_Δ)` into dyadic blocks
`B_m(s, Δ) = ∑_{n ≤ 2^{m+1}} λ_f(n) χ_Δ(n) n^{-s} G(n / 2^m)` with the Li cutoff `G`. For
`Re s > 2` the blocks sum to the Dirichlet series (`hasSum_dyadicBlock_of_two_lt`); a uniform
geometric bound on the blocks in `1/2 < Re s < 7/2` and analytic continuation extend this to the
whole strip (`hasSum_dyadicBlock`). The smooth-weight Li norm of each block, applied to the
weights `y ↦ G(y) y^{-x}`, gives an `ℓ²` bound with saving `2^{-mx}`, and summing the geometric
series over `m` gives the factor `x⁻¹`.

## Main results

* `hasSum_unitaryL`: the Dirichlet series of `L(s, h)` for `Re s > 2`.
* `twistL_globalNorm_le`: the global shifted `L`-norm bound.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 10.1 (the global uninserted
  norm).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Finset Set MeasureTheory UpperHalfPlane

open scoped ContDiff Topology

/-! ### Elementary estimates: divisor bound, gamma integrals, the Dirichlet series -/

private lemma divisorFunction_two_le_self (n : ℕ) (hn : 1 ≤ n) : (divisorFunction 2 n : ℝ) ≤ n := by
  rw [divisorFunction_two_eq_card_divisors n (by omega)]
  exact_mod_cast Nat.card_divisors_le_self n

/-- `∫ e^{-c e^u} e^{wu} du = (1/c)^w Γ(w)`. -/
private lemma integral_exp_exp_eq_cpow_mul_Gamma {w : ℂ} (hw : 0 < w.re) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, Complex.exp (-(c * Real.exp u)) * Complex.exp (w * u) =
      (1 / (c : ℂ)) ^ w * Complex.Gamma w := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hc, ← MeasureTheory.integral_comp_exp]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [Complex.real_smul]
  have hpos : (0 : ℝ) < Real.exp u := Real.exp_pos u
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp]
  push_cast
  rw [show w * (u : ℂ) = (u : ℂ) + (u : ℂ) * (w - 1) by ring, Complex.exp_add]
  ring

private lemma integrable_exp_exp_mul_cexp {w : ℂ} (hw : 0 < w.re) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Complex.exp (-(c * Real.exp u)) * Complex.exp (w * u)) := by
  have hint : IntegrableOn (fun y : ℝ => y ^ (w.re - 1) * Real.exp (-c * y ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hc
  have h2 := (integrable_comp_exp (fun y : ℝ => y ^ (w.re - 1) * Real.exp
      (-c * y ^ (1 : ℝ)))).2 hint
  refine h2.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (-((c : ℂ) * (Real.exp u : ℂ))).re = -(c * Real.exp u) := by
    simp [Complex.mul_re, -Complex.ofReal_exp]
  have hre2 : (w * (u : ℂ)).re = w.re * u := by simp [Complex.mul_re]
  rw [hre1, hre2, smul_eq_mul, Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

/-- Real version: `∫ e^{-c e^u} e^{σu} du = (1/c)^σ Γ(σ)`. -/
private lemma integral_exp_exp_eq_rpow_mul_Gamma {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp u)) * Real.exp (σ * u) = (1 / c) ^ σ * Real.Gamma σ := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hc, ← MeasureTheory.integral_comp_exp]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The Dirichlet series of `L(s, h)` for `Re s > 2`.** -/
theorem hasSum_unitaryL (hRP : RamanujanPetersson) (h : HolomorphicNewform) {s : ℂ}
    (hs : 2 < s.re) :
    HasSum (fun n : ℕ => ((normalizedHeckeCoeff h (n + 1) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (unitaryL h s) := by
  unfold unitaryL
  set w : ℂ := s + ((weight h : ℂ) - 1) / 2 with hwdef
  have hk1 : (1 : ℝ) ≤ (weight h : ℝ) := by
    have := h.two_le_k; simp only [weight]; exact_mod_cast (by omega : 1 ≤ h.k)
  have hwre : w.re = s.re + ((weight h : ℝ) - 1) / 2 := by simp [hwdef]
  have hσ : 0 < w.re := by rw [hwre]; linarith
  set a : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 (h.f : ℍ → ℂ)).coeff (n + 1)
  set c : ℕ → ℝ := fun n => 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  set F : ℕ → ℝ → ℂ := fun n u =>
    a n * (Complex.exp (-((c n : ℂ) * (Real.exp u : ℂ))) * Complex.exp (w * u)) with hF
  -- the integrand as a series
  have hser : ∀ u : ℝ, (h.f : ℍ → ℂ) (impExp u) * Complex.exp (w * u) = ∑' n, F n u := by
    intro u
    rw [← (hasSum_qExpansion_impExp h u).tsum_eq, ← tsum_mul_right]
    congr 1; funext n
    simp only [hF, c, a]
    rw [show ((Real.exp (-(2 * Real.pi * Real.exp u)) ^ (n + 1) : ℝ) : ℂ) =
        Complex.exp (-(((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (Real.exp u : ℂ))) by
      rw [← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring]
    ring
  have hFint : ∀ n, Integrable (F n) := fun n =>
    (integrable_exp_exp_mul_cexp hσ (hc n)).const_mul (a n)
  have hanorm : ∀ n, ‖a n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) + 1) / 2) := by
    intro n
    simp only [a]
    rw [qExpansion_coeff_eq_normalizedHeckeCoeff h (by omega), Complex.norm_real,
        Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) - 1) / 2))]
    have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP h (n + 1) (by omega)
    have h2 := divisorFunction_two_le_self (n + 1) (by omega)
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc |normalizedHeckeCoeff h (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) - 1) / 2)
        ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) + 1) / 2) := by
          rw [← Real.rpow_one_add' hN.le (by positivity)]; congr 1; ring
  have hFnorm : ∀ n, ∫ u, ‖F n u‖ = ‖a n‖ * ((1 / c n) ^ w.re * Real.Gamma w.re) := by
    intro n
    rw [← integral_exp_exp_eq_rpow_mul_Gamma hσ (hc n), ← MeasureTheory.integral_const_mul]
    congr 1; funext u
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 2
    · simp [Complex.mul_re, -Complex.ofReal_exp]
    · simp [Complex.mul_re]
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) := by
    simp_rw [hFnorm]
    have hexp : ((weight h : ℝ) + 1) / 2 - w.re < -1 := by rw [hwre]; linarith
    have hs0 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) + 1) / 2 - w.re)) := by
      have hs1 : Summable (fun n : ℕ => (n : ℝ) ^ (((weight h : ℝ) + 1) / 2 - w.re)) :=
        Real.summable_nat_rpow.mpr hexp
      exact (summable_nat_add_iff 1).mpr hs1
    refine (hs0.mul_left ((1 / (2 * Real.pi)) ^ w.re * Real.Gamma w.re)).of_nonneg_of_le
      (fun n => by positivity) (fun n => ?_)
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcn : (1 / c n) ^ w.re = (1 / (2 * Real.pi)) ^ w.re * ((n + 1 : ℕ) : ℝ) ^ (-w.re) := by
      simp only [c]
      rw [one_div, mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN.le,
        ← Real.rpow_neg hN.le, one_div]
    rw [hcn]
    have hG : 0 ≤ Real.Gamma w.re := (Real.Gamma_pos_of_pos hσ).le
    calc ‖a n‖ * ((1 / (2 * Real.pi)) ^ w.re * ((n + 1 : ℕ) : ℝ) ^ (-w.re) * Real.Gamma w.re)
        ≤ ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) + 1) / 2) *
            ((1 / (2 * Real.pi)) ^ w.re * ((n + 1 : ℕ) : ℝ) ^ (-w.re) * Real.Gamma w.re) :=
          mul_le_mul_of_nonneg_right (hanorm n) (by positivity)
      _ = (1 / (2 * Real.pi)) ^ w.re * Real.Gamma w.re *
            ((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) + 1) / 2 - w.re) := by
          rw [Real.rpow_sub hN]; rw [Real.rpow_neg hN.le]; field_simp
  have hint := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hsum
  have hInt : (∫ u : ℝ, (h.f : ℍ → ℂ) (impExp u) * Complex.exp (w * u)) = ∑' n, ∫ u, F n u := by
    rw [hint]; congr 1; funext u; exact hser u
  have hFval : ∀ n, ∫ u, F n u = a n * ((1 / (c n : ℂ)) ^ w * Complex.Gamma w) := by
    intro n
    simp only [hF]
    rw [MeasureTheory.integral_const_mul, integral_exp_exp_eq_cpow_mul_Gamma hσ (hc n)]
  have hsumC : Summable (fun n => ∫ u, F n u) :=
    Summable.of_norm (hsum.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => MeasureTheory.norm_integral_le_integral_norm _))
  change HasSum _ ((2 * Real.pi : ℂ) ^ w / Complex.Gamma w *
    ∫ u : ℝ, (h.f : ℍ → ℂ) (impExp u) * Complex.exp (w * u))
  rw [hInt]
  have hhs := (hsumC.hasSum).mul_left ((2 * Real.pi : ℂ) ^ w / Complex.Gamma w)
  convert hhs using 1
  funext n
  rw [hFval]
  have hGw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hσ
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [a]
  rw [qExpansion_coeff_eq_normalizedHeckeCoeff h (by omega)]
  -- `(2π)^w (1/(2π(n+1)))^w = (n+1)^{-w}`
  have hpow : (2 * Real.pi : ℂ) ^ w * (1 / (c n : ℂ)) ^ w = ((n + 1 : ℕ) : ℂ) ^ (-w) := by
    simp only [c]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (1 / (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ)) : ℂ)) =
        (((1 / (2 * Real.pi) : ℝ) : ℂ)) * ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; field_simp]
    rw [Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← mul_assoc,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.mul_cpow_ofReal_nonneg h2pi.le (by positivity)]
    rw [← Complex.ofReal_mul, show (2 * Real.pi) * (1 / (2 * Real.pi)) = (1 : ℝ) by field_simp]
    rw [Complex.ofReal_one, Complex.one_cpow, one_mul, Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hN.le]; exact Real.pi_ne_zero.symm),
      ← Complex.cpow_neg]
    push_cast; rfl
  have hcoef : ((((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) - 1) / 2) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^
      (-w) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [Complex.ofReal_cpow hN.le, Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (by exact_mod_cast (Nat.succ_ne_zero n))]
    push_cast
    congr 1
    rw [hwdef]; ring
  calc ((normalizedHeckeCoeff h (n + 1) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)
      = ((normalizedHeckeCoeff h (n + 1) : ℝ) : ℂ) *
          (((((n + 1 : ℕ) : ℝ) ^ (((weight h : ℝ) - 1) / 2) : ℝ) : ℂ) *
            ((2 * Real.pi : ℂ) ^ w * (1 / (c n : ℂ)) ^ w)) := by rw [hpow, hcoef]
    _ = _ := by
        push_cast
        field_simp

/-! ### The dyadic weights and blocks -/

/-- `g_x(y) = G(y) y^{-x}`. -/
noncomputable def shiftedLiWeight (x y : ℝ) : ℝ := liCutoff y * y ^ (-x)

/-- The complex weight `W_x(y) = G(y) y^{-x}`. -/
noncomputable def shiftedLiWeightC (x y : ℝ) : ℂ := ((shiftedLiWeight x y : ℝ) : ℂ)

lemma shiftedLiWeight_support (x : ℝ) : Function.support (shiftedLiWeight x) ⊆ Set.Icc
    (3 / 4) 2 := by
  intro y hy
  by_contra hmem
  apply hy
  simp only [shiftedLiWeight]
  rcases not_and_or.1 (show ¬ (3 / 4 ≤ y ∧ y ≤ 2) from hmem) with h | h
  · rw [liCutoff_eq_zero_of_le (by linarith), zero_mul]
  · rw [liCutoff_eq_zero_of_ge (by linarith), zero_mul]

lemma shiftedLiWeightC_support (x : ℝ) : Function.support (shiftedLiWeightC x) ⊆ Set.Icc
    (3 / 4) 2 := by
  intro y hy
  apply shiftedLiWeight_support x
  intro h0
  apply hy
  simp [shiftedLiWeightC, h0]

lemma shiftedLiWeight_contDiff (x : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shiftedLiWeight x) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y (3 / 4) with hy | hy
  · have hev : shiftedLiWeight x =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [shiftedLiWeight, liCutoff_eq_zero_of_le (le_of_lt hz)]
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hy0 : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
    exact liCutoff_contDiff.contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne hy0)

lemma shiftedLiWeightC_contDiff (x : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shiftedLiWeightC x) :=
  Complex.ofRealCLM.contDiff.comp (shiftedLiWeight_contDiff x)

lemma shiftedLiWeightC_hasCompactSupport (x : ℝ) : HasCompactSupport (shiftedLiWeightC x) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 2)) ?_
  intro y hy
  by_contra h
  exact hy (shiftedLiWeightC_support x h)

private lemma norm_iteratedFDeriv_liCutoff_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ 4, ∀ y : ℝ,
    ‖iteratedFDeriv ℝ i liCutoff y‖ ≤ B := by
  have hcs : HasCompactSupport liCutoff := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 2)) ?_
    intro y hy
    rcases not_and_or.1 (show ¬ (3 / 4 ≤ y ∧ y ≤ 2) from hy) with h | h
    · exact liCutoff_eq_zero_of_le (by linarith)
    · exact liCutoff_eq_zero_of_ge (by linarith)
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ i liCutoff y‖ ≤ C := by
    intro i
    exact Continuous.bounded_above_of_compact_support
      (liCutoff_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      (hcs.iteratedFDeriv i)
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range 5, |C i|, by positivity, fun i hi y => ?_⟩
  calc ‖iteratedFDeriv ℝ i liCutoff y‖ ≤ C i := hC i y
    _ ≤ |C i| := le_abs_self _
    _ ≤ ∑ i ∈ Finset.range 5, |C i| :=
        Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))

private lemma abs_descPochhammer_eval_le {r : ℝ} (hr : |r| ≤ 3) :
    ∀ n ≤ 4, |(descPochhammer ℝ n).eval r| ≤ 7 ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [descPochhammer_succ_right, Polynomial.eval_mul, abs_mul, pow_succ]
    have h1 := ih (by omega)
    have h2 : |Polynomial.eval r (Polynomial.X - (n : Polynomial ℝ))| ≤ 7 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
      have : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      have h3 : |r - n| ≤ |r| + n := by
        have := abs_sub r (n : ℝ); rwa [Nat.abs_cast] at this
      linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

private lemma norm_iteratedFDeriv_rpow_neg_le {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 3) {i : ℕ}
    (hi : i ≤ 4) {y : ℝ}
    (hy : 1 / 2 ≤ y) :
    ‖iteratedFDeriv ℝ i (fun y : ℝ => y ^ (-x)) y‖ ≤ 7 ^ 4 * 128 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, Real.norm_eq_abs, abs_mul]
  have hy0 : 0 < y := by linarith
  have h1 : |(descPochhammer ℝ i).eval (-x)| ≤ 7 ^ 4 := by
    refine (abs_descPochhammer_eval_le (by rw [abs_neg, abs_of_nonneg hx0]; exact hx3) i
        hi).trans ?_
    exact pow_le_pow_right₀ (by norm_num) hi
  have h2 : |y ^ (-x - i)| ≤ 128 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hle : -x - (i : ℝ) ≤ 0 := by have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith
    calc y ^ (-x - i) ≤ (1 / 2 : ℝ) ^ (-x - i) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hy hle
      _ = (2 : ℝ) ^ (x + i) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (7 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
          linarith
      _ = 128 := by norm_num
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- The weights `W_x`, `0 ≤ x ≤ 3`, have uniformly bounded `C⁴` norm. -/
private lemma shiftedLiWeightC_smoothFourNorm_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 3 →
    smoothFourNorm (shiftedLiWeightC x) ≤ K := by
  obtain ⟨B, hB0, hB⟩ := norm_iteratedFDeriv_liCutoff_le
  refine ⟨16 * B * (7 ^ 4 * 128), by positivity, fun x hx0 hx3 => ?_⟩
  unfold smoothFourNorm
  refine csSup_le ⟨‖iteratedDeriv 0 (shiftedLiWeightC x) 0‖, ?_⟩ ?_
  · exact ⟨0, by norm_num, 0, rfl⟩
  rintro a ⟨j, hj, y, rfl⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hglW : shiftedLiWeightC x = Complex.ofRealLI ∘ shiftedLiWeight x := rfl
  rw [hglW, LinearIsometry.norm_iteratedFDeriv_comp_left _ (shiftedLiWeight_contDiff x).contDiffAt
    (by exact_mod_cast le_top)]
  by_cases hy : y ∈ Set.Icc (3 / 4 : ℝ) 2
  · have hyU : y ∈ Set.Ioi (1 / 2 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hy.1]
    have hopen : IsOpen (Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi
    rw [← iteratedFDerivWithin_of_isOpen j hopen hyU]
    have hGc : ContDiffOn ℝ (⊤ : ℕ∞) liCutoff (Set.Ioi (1 / 2)) := liCutoff_contDiff.contDiffOn
    have hPc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => y ^ (-x)) (Set.Ioi (1 / 2)) := by
      intro z hz
      have hz0 : z ≠ 0 := by simp only [Set.mem_Ioi] at hz; intro h; rw [h] at hz; norm_num at hz
      exact (Real.contDiffAt_rpow_const_of_ne hz0).contDiffWithinAt
    have hL := norm_iteratedFDerivWithin_mul_le hGc hPc hopen.uniqueDiffOn hyU
      (n := j) (by exact_mod_cast le_top)
    refine (show ‖iteratedFDerivWithin ℝ j (shiftedLiWeight x) (Set.Ioi (1 / 2)) y‖ ≤ _ from
        hL).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1),
        ((j.choose i : ℕ) : ℝ) * ‖iteratedFDerivWithin ℝ i liCutoff (Set.Ioi (1 / 2)) y‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun y : ℝ => y ^ (-x)) (Set.Ioi (1 / 2)) y‖ ≤
        ((j.choose i : ℕ) : ℝ) * (B * (7 ^ 4 * 128)) := by
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedFDerivWithin_of_isOpen i hopen hyU, iteratedFDerivWithin_of_isOpen (j - i) hopen
          hyU]
      have h1 := hB i (hi'.trans hj) y
      have h2 := norm_iteratedFDeriv_rpow_neg_le hx0 hx3 (i := j - i) (by omega) (le_of_lt hyU)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul h1 h2 (norm_nonneg _) hB0
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have : ((2 ^ j : ℕ) : ℝ) ≤ 16 := by
      have : 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hj
      exact_mod_cast this
    calc ((2 ^ j : ℕ) : ℝ) * (B * (7 ^ 4 * 128)) ≤ 16 * (B * (7 ^ 4 * 128)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 16 * B * (7 ^ 4 * 128) := by ring
  · have hts : tsupport (shiftedLiWeight x) ⊆ Set.Icc (3 / 4) 2 :=
      closure_minimal (shiftedLiWeight_support x) isClosed_Icc
    have h0 : iteratedFDeriv ℝ j (shiftedLiWeight x) y = 0 := by
      by_contra hne
      exact hy (hts (support_iteratedFDeriv_subset j hne))
    rw [h0, norm_zero]
    positivity

/-- The dyadic block `B_m(s, Δ) = ∑_{n ≤ 2^{m+1}} λ_f(n) χ_Δ(n) n^{-s} G(n/2^m)`. -/
private noncomputable def dyadicBlock (f : HolomorphicNewform) (Δ : ℤ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ m⌋₊,
    ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) * (n : ℂ) ^ (-s) *
      ((liCutoff ((n : ℝ) / (2 : ℝ) ^ m) : ℝ) : ℂ)

private lemma dyadicBlock_eq (f : HolomorphicNewform) (Δ : ℤ) (m : ℕ) (x t : ℝ) :
    dyadicBlock f Δ m ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I) =
      ((((2 : ℝ) ^ m) ^ (-x) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ m⌋₊,
          ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
            (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * shiftedLiWeightC x
                ((n : ℝ) / (2 : ℝ) ^ m) := by
  unfold dyadicBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsplit : (n : ℂ) ^ (-((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)) =
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (((n : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [show -((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I) =
      (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) + ((-x : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hn0, Complex.ofReal_cpow hnr.le]
    simp
  rw [hsplit]
  unfold shiftedLiWeightC shiftedLiWeight
  have hdiv : ((n : ℝ) / (2 : ℝ) ^ m) ^ (-x) = (n : ℝ) ^ (-x) * (((2 : ℝ) ^ m) ^ (-x))⁻¹ := by
    rw [Real.div_rpow hnr.le h2m.le]
    rw [div_eq_mul_inv]
  rw [hdiv]
  have hne : ((2 : ℝ) ^ m) ^ (-x) ≠ 0 := (Real.rpow_pos_of_pos h2m _).ne'
  have hne' : ((((2 : ℝ) ^ m) ^ (-x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  push_cast
  field_simp

open Classical in
/-- The family `ℓ²` bound for the blocks, from the smooth-weight Li norm (`liSmoothWeight_norm_le`).
-/
private lemma dyadicBlock_family_bound (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ (m : ℕ) (x t : ℝ), 0 ≤ x → x ≤ 3 →
      Real.sqrt (∑ Δ ∈ (liDyadicRange M).filter (fun Δ => IsFundamental Δ),
          ‖dyadicBlock f Δ m ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * Real.sqrt M * (1 + |t|) ^ 2 * ((2 : ℝ) ^ m) ^ (-x) := by
  obtain ⟨C₈, hC₈, h80⟩ := liSmoothWeight_norm_le hRP f
  obtain ⟨K, hK0, hK⟩ := shiftedLiWeightC_smoothFourNorm_le
  refine ⟨C₈ * K, by positivity, fun M hM m x t hx0 hx3 => ?_⟩
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hb := h80 (shiftedLiWeightC x) (shiftedLiWeightC_contDiff x)
      (shiftedLiWeightC_hasCompactSupport x) (shiftedLiWeightC_support x) M
    ((2 : ℝ) ^ m) t hM h2m
  set A : ℝ := ((2 : ℝ) ^ m) ^ (-x) with hA
  have hA0 : 0 ≤ A := (Real.rpow_pos_of_pos (by positivity) _).le
  have hsum : (∑ Δ ∈ (liDyadicRange M).filter (fun Δ => IsFundamental Δ),
      ‖dyadicBlock f Δ m ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) =
      A ^ 2 * ∑ Δ ∈ (liDyadicRange M).filter (fun Δ => IsFundamental Δ),
        ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ m⌋₊,
          ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) *
            (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * shiftedLiWeightC x
                ((n : ℝ) / (2 : ℝ) ^ m)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Δ _
    rw [dyadicBlock_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0]
  rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq hA0]
  have hW := hK x hx0 hx3
  calc A * Real.sqrt _ ≤ A * (C₈ * (smoothFourNorm (shiftedLiWeightC x) * Real.sqrt M * (1 + |t|) ^
      2)) :=
        mul_le_mul_of_nonneg_left hb hA0
    _ ≤ A * (C₈ * (K * Real.sqrt M * (1 + |t|) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hA0
        apply mul_le_mul_of_nonneg_left _ hC₈
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)
    _ = C₈ * K * Real.sqrt M * (1 + |t|) ^ 2 * A := by ring

/-- `Δ` lies in the dyadic range at `M = |Δ|`. -/
private lemma mem_liDyadicRange_abs {Δ : ℤ} (hΔ : Δ ≠ 0) :
    Δ ∈ liDyadicRange (|(Δ : ℝ)|) := by
  unfold liDyadicRange
  rw [Finset.mem_filter, Finset.mem_Icc]
  have h1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hΔ
  refine ⟨⟨?_, ?_⟩, le_rfl, by linarith⟩
  · have : (-(⌈2 * |(Δ : ℝ)|⌉ : ℤ) : ℝ) ≤ Δ := by
      have := Int.le_ceil (2 * |(Δ : ℝ)|)
      have := neg_abs_le (Δ : ℝ)
      linarith
    exact_mod_cast this
  · have : (Δ : ℝ) ≤ (⌈2 * |(Δ : ℝ)|⌉ : ℤ) := by
      have := Int.le_ceil (2 * |(Δ : ℝ)|)
      have := le_abs_self (Δ : ℝ)
      linarith
    exact_mod_cast this

/-- The single-`Δ` block bound. -/
private lemma dyadicBlock_bound (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℤ, IsFundamental Δ → ∀ (m : ℕ) (x t : ℝ), 0 ≤ x → x ≤ 3 →
      ‖dyadicBlock f Δ m ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.sqrt (|(Δ : ℝ)|) * (1 + |t|) ^ 2 * ((2 : ℝ) ^ m) ^ (-x) := by
  classical
  obtain ⟨C, hC0, hfam⟩ := dyadicBlock_family_bound hRP f
  refine ⟨C, hC0, fun Δ hΔ m x t hx0 hx3 => ?_⟩
  have hΔ0 : Δ ≠ 0 := by
    rcases hΔ with ⟨h0, -⟩ | ⟨k, hk0, -, -, rfl⟩
    · exact h0
    · exact mul_ne_zero (by norm_num) hk0
  have h1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hΔ0
  have hb := hfam (|(Δ : ℝ)|) h1 m x t hx0 hx3
  refine le_trans ?_ hb
  apply Real.le_sqrt_of_sq_le
  apply Finset.single_le_sum (f := fun Δ => ‖dyadicBlock f Δ m
      ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
    (fun _ _ => by positivity)
  rw [Finset.mem_filter]
  exact ⟨mem_liDyadicRange_abs hΔ0, hΔ⟩

/-! ### The dyadic decomposition of the twisted `L`-function -/

/-- The dyadic decomposition of `L(s, f ⊗ χ_Δ)` for `Re s > 2`. -/
private theorem hasSum_dyadicBlock_of_two_lt (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {Δ : ℤ}
    (hΔ : IsFundamental Δ) (hcop : Nat.Coprime Δ.natAbs (2 * level f))
    {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun m : ℕ => dyadicBlock f Δ m s) (twistL f Δ s) := by
  set c : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) *
    quadraticCharacter Δ ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℂ) ^ (-s) with hcdef
  have h1 : HasSum c (twistL f Δ s) := by
    have := hasSum_unitaryL hRP (primitiveTwist f Δ) hs
    unfold twistL
    convert this using 2 with n
    rw [normalizedHeckeCoeff_primitiveTwist_of_coprime f hΔ hcop
      (by omega)]
  -- norm bound
  have hcn : ∀ n : ℕ, ‖c n‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
    intro n
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [hcdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    have hl := abs_normalizedHeckeCoeff_le_divisorFunction hRP f (n + 1) (by omega)
    have hd := divisorFunction_two_le_self (n + 1) (by omega)
    have hχ := norm_quadraticCharacter_le_one Δ ((n + 1 : ℕ) : ℤ)
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    calc |normalizedHeckeCoeff f (n + 1)| * ‖quadraticCharacter Δ ((n + 1 : ℕ) : ℤ)‖ *
          ((n + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((n + 1 : ℕ) : ℝ) * 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
          gcongr
          · exact hl.trans hd
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
          rw [mul_one, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
  have hcs : Summable (fun n => ‖c n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) hcn ?_
    have := (Real.summable_nat_rpow (p := 1 - s.re)).2 (by linarith)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by push_cast; ring_nf)
  -- the double family
  set F : ℕ × ℕ → ℂ := fun p => c p.1 * ((liCutoff (((p.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ p.2) : ℝ) : ℂ)
    with hF
  have hpart : ∀ n : ℕ, HasSum (fun m : ℕ => liCutoff (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) 1 :=
    fun n => liCutoff_dyadic_hasSum (by simp)
  have hFn : ∀ n : ℕ, HasSum (fun m : ℕ => F (n, m)) (c n) := by
    intro n
    have := (Complex.hasSum_ofReal.2 (hpart n)).mul_left (c n)
    simpa [hF] using this
  have hFnorm : Summable (fun p => ‖F p‖) := by
    have hnn : 0 ≤ fun p => ‖F p‖ := fun p => norm_nonneg _
    rw [summable_prod_of_nonneg hnn]
    have hfib : ∀ n : ℕ, HasSum (fun m : ℕ => ‖F (n, m)‖) ‖c n‖ := by
      intro n
      have := (hpart n).mul_left ‖c n‖
      simp only [mul_one] at this
      convert this using 1
      funext m
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (liCutoff_nonneg _)]
    refine ⟨fun n => (hfib n).summable, ?_⟩
    exact hcs.congr (fun n => ((hfib n).tsum_eq).symm)
  have hFs : Summable F := hFnorm.of_norm
  have htot : HasSum F (twistL f Δ s) := by
    have := hFs.hasSum.prod_fiberwise hFn
    rw [h1.unique this]
    exact hFs.hasSum
  -- swap and sum over `n` for fixed `m`
  have hswap : HasSum (fun p : ℕ × ℕ => F (p.2, p.1)) (twistL f Δ s) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot
  refine hswap.prod_fiberwise (fun m => ?_)
  change HasSum (fun n => F (n, m)) (dyadicBlock f Δ m s)
  -- the fiber over `m` is the finite block
  set K : ℕ := ⌊2 * (2 : ℝ) ^ m⌋₊
  have hzero : ∀ n ∉ Finset.range K, F (n, m) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h2 : 2 * (2 : ℝ) ^ m < ((n + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (2 : ℝ) ^ m)
      have : ((K : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
      linarith
    have : liCutoff (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = 0 := by
      apply liCutoff_eq_zero_of_ge
      rw [le_div_iff₀ (by positivity)]; linarith
    change c n * _ = 0
    rw [this]; simp
  have : HasSum (fun n => F (n, m)) (∑ n ∈ Finset.range K, F (n, m)) :=
    hasSum_sum_of_ne_finset_zero hzero
  convert this using 1
  unfold dyadicBlock
  have hIcc : Finset.Icc 1 K = (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro n _
  simp only [hF, hcdef, Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]

/-- A uniform geometric bound for the blocks on `Re s ∈ [1/2 + δ, 7/2]`. -/
private lemma dyadicBlock_geometric_bound (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℤ, IsFundamental Δ → ∀ (m : ℕ) (s : ℂ) (δ : ℝ), 0 < δ →
      1 / 2 + δ ≤ s.re → s.re ≤ 7 / 2 →
      ‖dyadicBlock f Δ m s‖ ≤ C * Real.sqrt (|(Δ : ℝ)|) * (1 + |s.im|) ^ 2 * ((2 : ℝ) ^ (-δ)) ^
          m := by
  obtain ⟨C, hC0, hb⟩ := dyadicBlock_bound hRP f
  refine ⟨C, hC0, fun Δ hΔ m s δ hδ hs1 hs2 => ?_⟩
  have hs : s = (1 / 2 : ℂ) + ((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hs]
  have h := hb Δ hΔ m (s.re - 1 / 2) s.im (by linarith) (by linarith)
  have him : ((1 / 2 : ℂ) + ((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I).im = s.im := by simp
  rw [him]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

private lemma dyadicBlock_differentiable (f : HolomorphicNewform) (Δ : ℤ) (m : ℕ) :
    Differentiable ℂ (dyadicBlock f Δ m) := by
  intro s
  unfold dyadicBlock
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  apply DifferentiableAt.mul_const
  apply DifferentiableAt.const_mul
  exact (differentiableAt_id.neg).const_cpow (Or.inl hn0)

/-- **Analytic continuation of the dyadic decomposition** to `1/2 < Re s < 7/2`. -/
private theorem hasSum_dyadicBlock (hRP : RamanujanPetersson) (f : HolomorphicNewform) {Δ : ℤ}
    (hΔ : IsFundamental Δ) (hcop : Nat.Coprime Δ.natAbs (2 * level f))
    {s : ℂ} (hs1 : 1 / 2 < s.re) (hs2 : s.re < 7 / 2) :
    HasSum (fun m : ℕ => dyadicBlock f Δ m s) (twistL f Δ s) := by
  obtain ⟨C, hC0, hb⟩ := dyadicBlock_geometric_bound hRP f
  set U : Set ℂ := {z : ℂ | 1 / 2 < z.re ∧ z.re < 7 / 2} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hsum : ∀ z ∈ U, Summable (fun m : ℕ => dyadicBlock f Δ m z) := by
    intro z hz
    set δ := (z.re - 1 / 2) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith [hz.1]
    have hr : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (C * Real.sqrt (|(Δ : ℝ)|) * (1 + |z.im|) ^ 2)) (fun m => ?_)
    exact hb Δ hΔ m z δ hδ (by simp only [δ]; linarith [hz.1]) hz.2.le
  set F : ℂ → ℂ := fun z => ∑' m : ℕ, dyadicBlock f Δ m z with hF
  have hFd : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    set δ := (z₀.re - 1 / 2) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith [hz₀.1]
    set r : ℝ := min (min δ (7 / 2 - z₀.re)) 1
    have hr : 0 < r := lt_min (lt_min hδ (by linarith [hz₀.2])) one_pos
    have hr1 : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ 7 / 2 - z₀.re := (min_le_left _ _).trans (min_le_right _ _)
    have hr3 : r ≤ 1 := min_le_right _ _
    have hq : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hV : DifferentiableOn ℂ F (Metric.ball z₀ r) := by
      apply Complex.differentiableOn_tsum_of_summable_norm
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left
          (C * Real.sqrt (|(Δ : ℝ)|) * (2 + |z₀.im|) ^ 2))
        (fun m => (dyadicBlock_differentiable f Δ m).differentiableOn) Metric.isOpen_ball
      intro m w hw
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have hre : |w.re - z₀.re| < r := by
        have := Complex.abs_re_le_norm (w - z₀); rw [Complex.sub_re] at this; linarith
      have him : |w.im - z₀.im| < r := by
        have := Complex.abs_im_le_norm (w - z₀); rw [Complex.sub_im] at this; linarith
      have hw1 : 1 / 2 + δ ≤ w.re := by
        have := (abs_lt.1 hre).1
        simp only [δ] at hr1 ⊢; linarith
      have hw2 : w.re ≤ 7 / 2 := by have := (abs_lt.1 hre).2; linarith
      have hwim : 1 + |w.im| ≤ 2 + |z₀.im| := by
        have : |w.im| ≤ |z₀.im| + |w.im - z₀.im| := by
          calc |w.im| = |z₀.im + (w.im - z₀.im)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      refine (hb Δ hΔ m w δ hδ hw1 hw2).trans ?_
      gcongr
    exact (hV.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr))).differentiableWithinAt
  have hFa : AnalyticOnNhd ℂ F U := hFd.analyticOnNhd hUo
  have hLa : AnalyticOnNhd ℂ (twistL f Δ) U :=
    (differentiable_twistL f Δ).differentiableOn.analyticOnNhd hUo
  have hUc : IsPreconnected U := by
    apply Convex.isPreconnected
    intro a ha b hb' t₁ t₂ ht₁ ht₂ ht
    simp only [hU, Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at ha hb' ⊢
    rcases le_total a.re b.re with h | h
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ht₂, mul_le_mul_of_nonneg_left h ht₁]
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ht₂, mul_le_mul_of_nonneg_left h ht₁]
  have h3 : (3 : ℂ) ∈ U := by simp only [hU, Set.mem_ofPred_eq]; norm_num
  have hev : F =ᶠ[𝓝 (3 : ℂ)] twistL f Δ := by
    have ho : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
    exact (hasSum_dyadicBlock_of_two_lt hRP f hΔ hcop hz).tsum_eq
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq hLa hUc h3 hev
  have hsU : s ∈ U := ⟨hs1, hs2⟩
  rw [← heq hsU]
  exact (hsum s hsU).hasSum

/-! ### The global norm -/

/-- `∑_{m} 2^{-mx} ≤ 3/x` for `0 < x ≤ 1/8`. -/
private lemma sum_rpow_neg_pow_le {x : ℝ} (hx0 : 0 < x) (hx8 : x ≤ 1 / 8) (K : ℕ) :
    ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (-x)) ^ m ≤ 3 / x := by
  set ρ : ℝ := (2 : ℝ) ^ (-x)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ = Real.exp (-(x * Real.log 2)) := by
    change (2 : ℝ) ^ (-x) = _
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set y : ℝ := x * Real.log 2
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by nlinarith
  have hρ1 : ρ ≤ 1 - y / 2 := by
    rw [hρ, Real.exp_neg]
    have h1 := Real.add_one_le_exp y
    calc (Real.exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ ≤ 1 - y / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
  have hρlt : ρ < 1 := by linarith
  have hgs : ∑ m ∈ Finset.range K, ρ ^ m ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq hρlt.ne, show (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) by
      rw [← neg_div_neg_eq]; ring_nf]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [pow_nonneg hρ0 K]
  -- careful: `geom_sum_eq` gives `(ρ^K - 1)/(ρ - 1)`
  refine hgs.trans ?_
  rw [div_le_div_iff₀ (by linarith) hx0]
  nlinarith

/-- Finite Minkowski for `weightedNorm`. -/
private lemma weightedNorm_sum_le {I : Finset ℤ} {Phi : ℝ → ℝ} {D : ℝ}
    (hPhi : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D)) (B : ℕ → ℤ → ℂ) (K : ℕ) :
    weightedNorm I Phi D (fun Δ => ∑ m ∈ Finset.range K, B m Δ) ≤
      ∑ m ∈ Finset.range K, weightedNorm I Phi D (B m) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [weightedNorm_def]
    simp
  | succ K ih =>
    have hfun : (fun Δ => ∑ m ∈ Finset.range (K + 1), B m Δ) =
        (fun Δ => ∑ m ∈ Finset.range K, B m Δ) + B K := by
      funext Δ; simp [Finset.sum_range_succ]
    rw [hfun, Finset.sum_range_succ]
    exact (weightedNorm_add_le hPhi _ _).trans (by linarith)

/-- A sum over a finite union of nonnegative terms is at most the sum of the sums. -/
private lemma sum_biUnion_le_sum_sum {ι : Type*} [DecidableEq ι] (s : Finset ℕ) (t : ℕ → Finset ι)
    {g : ι → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg (fun x _ => hg x)
    linarith

/-- Global shifted `L`-norm. Fix a newform `f`, a class `(s₀, a)` (`s₀ = ±1`, `(a, Q_f) = 1`,
`s₀ a ≡ 1 mod 4`), `0 < a₀ ≤ a₁` and a nonnegative weight `Φ ∈ C_c^∞` supported in `[a₀, a₁]`.
There are a threshold `D₀` and a constant `C` (depending on all of these) such that for
`D ≥ D₀`, `0 < x ≤ 1/8` and real `t`,
`‖Δ ↦ L(1/2 + x + it, f ⊗ χ_Δ)‖_{2,Φ} ≤ C √D x⁻¹ (1+|t|)²`, the norm being taken over the finite
native averaging family `𝒜_{f,s₀,a}(D)`. -/
theorem twistL_globalNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (sgn a : ℤ)
    (hsgn : sgn = -1 ∨ sgn = 1) (ha : IsCoprime a (classModulus f : ℤ))
    (hsa : sgn * a ≡ 1 [ZMOD 4]) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (Phi : ℝ → ℝ) (hPhi_nonneg : ∀ x, 0 ≤ Phi x) (hPhi_smooth : ContDiff ℝ ∞ Phi)
    (hPhi_compact : HasCompactSupport Phi) :
    ∃ D₀ C : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ x t : ℝ, 0 < x → x ≤ 1 / 8 →
      weightedNorm (nativeAveragingFamily f sgn a D a₀ a₁) Phi D
          (fun Δ : ℤ => twistL f Δ ((1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I)) ≤
        C * Real.sqrt D * x⁻¹ * (1 + |t|) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁0, hfam⟩ := dyadicBlock_family_bound hRP f
  obtain ⟨BΦ, hBΦ⟩ := hPhi_compact.exists_bound_of_continuous hPhi_smooth.continuous
  have hBΦ' : ∀ y, Phi y ≤ |BΦ| := fun y => by
    have := hBΦ y; rw [Real.norm_eq_abs, abs_of_nonneg (hPhi_nonneg y)] at this
    exact this.trans (le_abs_self _)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (a₁ / a₀) (by norm_num : (1 : ℝ) < 2)
  set W : ℝ := (2 : ℝ) ^ (J + 1) * a₀
  refine ⟨1 / a₀, 3 * (Real.sqrt |BΦ| * C₁ * Real.sqrt W), fun D hD x t hx0 hx8 => ?_⟩
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have ha₀D : 1 ≤ a₀ * D := by
    rw [div_le_iff₀ ha₀] at hD; linarith
  set I := nativeAveragingFamily f sgn a D a₀ a₁ with hIdef
  set s : ℂ := (1 / 2 : ℂ) + (x : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 + x := by simp [hsdef]
  have hPhiI : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D) := fun Δ _ => hPhi_nonneg _
  -- membership facts
  have hmemI : ∀ Δ ∈ I, Δ ∈ localClass f sgn a ∧ a₀ * D ≤ |(Δ : ℝ)| ∧ |(Δ : ℝ)| ≤ a₁ * D := by
    intro Δ hΔ
    simp only [hIdef, nativeAveragingFamily, Finset.mem_filter] at hΔ
    exact hΔ.2
  have hnat : ∀ Δ ∈ I, IsFundamental Δ ∧ Odd Δ ∧ Nat.Coprime Δ.natAbs (2 * level f) :=
    fun Δ hΔ => localClass_fundamental_odd_coprime f hsgn ha hsa (hmemI Δ hΔ).1
  have hHS : ∀ Δ ∈ I, HasSum (fun m : ℕ => dyadicBlock f Δ m s) (twistL f Δ s) := by
    intro Δ hΔ
    obtain ⟨h1, h2, h3⟩ := hnat Δ hΔ
    exact hasSum_dyadicBlock hRP f h1 h3 (by rw [hsre]; linarith) (by rw [hsre]; linarith)
  -- dyadic covering of the family
  set ρ : ℝ := (2 : ℝ) ^ (-x) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set Dy : ℕ → Finset ℤ := fun j =>
    (liDyadicRange (a₀ * D * 2 ^ j)).filter (fun Δ => IsFundamental Δ) with hDy
  have hcover : I ⊆ (Finset.range (J + 1)).biUnion Dy := by
    intro Δ hΔ
    obtain ⟨-, h1, h2⟩ := hmemI Δ hΔ
    have hge : 1 ≤ |(Δ : ℝ)| / (a₀ * D) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hge (by norm_num : (1 : ℝ) < 2)
    have hnJ : n ≤ J := by
      have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ J := by
        refine hn1.trans (le_trans ?_ hJ.le)
        rw [div_le_div_iff₀ (by positivity) ha₀]
        nlinarith
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_range.2 (by omega), ?_⟩
    simp only [hDy, Finset.mem_filter]
    refine ⟨mem_liDyadicRange_of_le ?_ ?_, (hnat Δ hΔ).1⟩
    · rw [le_div_iff₀ (by positivity)] at hn1; linarith
    · rw [div_lt_iff₀ (by positivity)] at hn2
      rw [pow_succ] at hn2; linarith
  -- the block bound
  set β : ℝ := Real.sqrt |BΦ| * C₁ * Real.sqrt (W * D) * (1 + |t|) ^ 2 with hβ
  have hblock : ∀ m : ℕ, weightedNorm I Phi D (fun Δ => dyadicBlock f Δ m s) ≤ β * ρ ^ m := by
    intro m
    have hpow : ((2 : ℝ) ^ m) ^ (-x) = ρ ^ m := by
      rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have hfam' : ∀ j : ℕ, ∑ Δ ∈ Dy j, ‖dyadicBlock f Δ m s‖ ^ 2 ≤
        (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (a₀ * D * 2 ^ j) := by
      intro j
      have hM : 1 ≤ a₀ * D * 2 ^ j := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h := hfam (a₀ * D * 2 ^ j) hM m x t hx0.le (by linarith)
      rw [hpow] at h
      have hS0 : 0 ≤ ∑ Δ ∈ Dy j, ‖dyadicBlock f Δ m s‖ ^ 2 := Finset.sum_nonneg
          (fun _ _ => by positivity)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt hS0] at h2
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsum : ∑ Δ ∈ I, ‖dyadicBlock f Δ m s‖ ^ 2 ≤ (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 *
        (W * D) := by
      calc ∑ Δ ∈ I, ‖dyadicBlock f Δ m s‖ ^ 2
          ≤ ∑ Δ ∈ (Finset.range (J + 1)).biUnion Dy, ‖dyadicBlock f Δ m s‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ Δ ∈ Dy j, ‖dyadicBlock f Δ m s‖ ^ 2 :=
            sum_biUnion_le_sum_sum _ _ (fun _ => by positivity)
        _ ≤ ∑ j ∈ Finset.range (J + 1), (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (a₀ * D * 2 ^ j) :=
            Finset.sum_le_sum (fun j _ => hfam' j)
        _ = (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (a₀ * D) *
              ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (a₀ * D) * (2 : ℝ) ^ (J + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (J + 1)]
        _ = (C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (W * D) := by simp only [W]; ring
    rw [weightedNorm_def]
    calc Real.sqrt (∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖dyadicBlock f Δ m s‖ ^ 2)
        ≤ Real.sqrt (|BΦ| * ∑ Δ ∈ I, ‖dyadicBlock f Δ m s‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun Δ _ =>
            mul_le_mul_of_nonneg_right (hBΦ' _) (by positivity))
      _ ≤ Real.sqrt (|BΦ| * ((C₁ * (1 + |t|) ^ 2 * ρ ^ m) ^ 2 * (W * D))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
      _ = β * ρ ^ m := by
          rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
          simp only [hβ]; ring
  -- partial sums and the limit
  have hpart : ∀ K : ℕ, weightedNorm I Phi D (fun Δ => ∑ m ∈ Finset.range K, dyadicBlock f Δ m s) ≤
      β * (3 / x) := by
    intro K
    refine (weightedNorm_sum_le hPhiI (fun m Δ => dyadicBlock f Δ m s) K).trans ?_
    calc ∑ m ∈ Finset.range K, weightedNorm I Phi D (fun Δ => dyadicBlock f Δ m s)
        ≤ ∑ m ∈ Finset.range K, β * ρ ^ m := Finset.sum_le_sum (fun m _ => hblock m)
      _ = β * ∑ m ∈ Finset.range K, ρ ^ m := by rw [Finset.mul_sum]
      _ ≤ β * (3 / x) := mul_le_mul_of_nonneg_left (sum_rpow_neg_pow_le hx0 hx8 K) (by positivity)
  have hlim : Tendsto (fun K : ℕ => weightedNorm I Phi D
      (fun Δ => ∑ m ∈ Finset.range K, dyadicBlock f Δ m s)) atTop
      (𝓝 (weightedNorm I Phi D (fun Δ => twistL f Δ s))) := by
    simp only [weightedNorm_def]
    apply (Real.continuous_sqrt.tendsto _).comp
    apply tendsto_finsetSum
    intro Δ hΔ
    exact (((hHS Δ hΔ).tendsto_sum_nat.norm).pow 2).const_mul _
  have hfin := le_of_tendsto' hlim hpart
  refine hfin.trans (le_of_eq ?_)
  simp only [hβ, W]
  rw [Real.sqrt_mul (by positivity)]
  field_simp

end AnalyticRankExpDecay
