module

public import Mathlib.NumberTheory.LSeries.Basic

public import AnalyticRankExpDecay.Basic

import Mathlib.NumberTheory.LSeries.Dirichlet

import AnalyticRankExpDecay.NewForms.CompletedLFunction
import AnalyticRankExpDecay.NewForms.Hecke

/-!
# The `L`-function of a newform as a Dirichlet series

For a newform `h`, the unitary `L`-function is the absolutely convergent Dirichlet series
`L(s, h) = ∑ λ_h(n) n^{-s}` on `Re s > 1`, hence bounded on every half-plane `Re s ≥ σ₀ > 1`.
The coefficient bound `|λ_h(n)| ≤ d(n)` comes from the prime-power bound
`abs_normalizedHeckeCoeff_prime_pow_le` and the factorization of `λ_h(n)` over the prime powers
dividing `n`; the identification of the Mellin-defined `unitaryL` with the series is a change of
variables in the Mellin integral.

## Main results

* `abs_normalizedHeckeCoeff_le_card_divisors`: `|λ_h(n)| ≤ #divisors(n)`.
* `lseriesSummable_normalizedHeckeCoeff`: the series converges absolutely on `Re s > 1`.
* `unitaryL_eq_LSeries`: `L(s, h) = ∑ λ_h(n) n^{-s}` for `Re s > 1`.
* `unitaryL_bounded_of_gt`: `‖L(s, h)‖` is bounded on `Re s ≥ σ₀` for every `σ₀ > 1`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

attribute [local instance] newform_neZero_q

/-- `|λ_h(n)| ≤ #divisors(n)`. -/
theorem abs_normalizedHeckeCoeff_le_card_divisors (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {n : ℕ} (hn : 1 ≤ n) :
    |normalizedHeckeCoeff h n| ≤ (n.divisors.card : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [normalizedHeckeCoeff_eq_prod_primeFactors h hn, Finset.abs_prod,
    Nat.card_divisors hn0]
  push_cast
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p hp
  exact abs_normalizedHeckeCoeff_prime_pow_le hRP h p (Nat.mem_primeFactors.mp hp).1 _

private theorem norm_term_le (hRP : RamanujanPetersson) (h : HolomorphicNewform) (z : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)) z n‖ ≤
      ‖LSeries.term (LSeries.convolution 1 1) z n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ite_eq_right hn.ne', ite_eq_right hn.ne', LSeries.convolution_def]
  simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs]
  have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [hcard]
  gcongr
  exact abs_normalizedHeckeCoeff_le_card_divisors hRP h hn

/-- The Dirichlet series of `λ_h` converges absolutely on `Re s > 1`. -/
theorem lseriesSummable_normalizedHeckeCoeff (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)) z := by
  have h1 : LSeriesSummable 1 z := LSeriesSummable_one_iff.mpr hz
  have h2 := summable_norm_iff.mpr (LSeriesSummable.convolution h1 h1)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hRP h z) h2).of_norm

private theorem unitaryL_eq_L (h : HolomorphicNewform) (z : ℂ)
    (hz : z + ((weight h : ℂ) - 1) / 2 ≠ 0) :
    unitaryL h z = ModularForm.L (HolomorphicNewform.k_pos h) h.f
        (z + ((weight h : ℂ) - 1) / 2) := by
  rw [ModularForm.L, Function.update_of_ne hz]
  simp only [unitaryL]
  rw [integral_impExp_eq_Λ]
  set w := z + ((weight h : ℂ) - 1) / 2
  rw [Complex.Gammaℂ, Complex.cpow_neg]
  have h2 : (2 * (Real.pi : ℂ)) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero hz]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  by_cases hG : Complex.Gamma w = 0
  · simp [hG]
  · field_simp

private theorem term_eq (h : HolomorphicNewform) (z : ℂ)
    (hz : z + ((weight h : ℂ) - 1) / 2 ≠ 0) (n : ℕ) :
    (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (h.f : UpperHalfPlane → ℂ)) /
        (n : ℂ) ^ (z + ((weight h : ℂ) - 1) / 2) =
      LSeries.term (fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)) z n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Complex.zero_cpow hz]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hre := im_qExpansion_coeff_eq_zero h n
  have hc : (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (h.f : UpperHalfPlane → ℂ)) =
      (((PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (h.f : UpperHalfPlane → ℂ))).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hre)
  rw [LSeries.term_of_ne_zero hn.ne', hc, normalizedHeckeCoeff, ite_eq_right hn.ne',
    Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.cpow_add _ _ hn0]
  push_cast
  rw [Complex.cpow_neg, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ ((_ - 1) / 2))]
  ring

/-- `L(z, h) = ∑ λ_h(n) n^{-z}` for `Re z > 1`. -/
theorem unitaryL_eq_LSeries (hRP : RamanujanPetersson) (h : HolomorphicNewform) {z : ℂ}
    (hz : 1 < z.re) :
    unitaryL h z = LSeries (fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)) z := by
  set c : ℕ → ℂ := fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)
  set H : ℂ → ℂ := fun z => ModularForm.L (HolomorphicNewform.k_pos h) h.f
    (z + ((weight h : ℂ) - 1) / 2)
  have hk : (2 : ℝ) ≤ h.k := by exact_mod_cast h.two_le_k
  have hne : ∀ w : ℂ, 1 < w.re → w + ((weight h : ℂ) - 1) / 2 ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.re h0
    simp [weight] at h1
    linarith
  have habs : LSeries.abscissaOfAbsConv c ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      lseriesSummable_normalizedHeckeCoeff hRP h (z := (y : ℂ)) (by simpa using hy)
  have hU : IsPreconnected {w : ℂ | 1 < w.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hL : AnalyticOnNhd ℂ (LSeries c) {w : ℂ | 1 < w.re} := by
    refine (LSeries_analyticOnNhd c).mono fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact lt_of_le_of_lt habs (by exact_mod_cast hw)
  have hH : AnalyticOnNhd ℂ H {w : ℂ | 1 < w.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    exact ((CuspForm.differentiable_L (HolomorphicNewform.k_pos h) h.f).comp
      (differentiable_id.add_const _)).differentiableOn
  have hev : LSeries c =ᶠ[nhds (2 : ℂ)] H := by
    have hopen : IsOpen {w : ℂ | 3 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with w hw
    have hw' : 3 / 2 < w.re := hw
    have hs := CuspForm.hasSum_L (HolomorphicNewform.k_pos h) h.f
      (s := w + ((weight h : ℂ) - 1) / 2) (by simp [weight]; linarith)
    simp only [CongruenceSubgroup.strictWidthInfty_Gamma0, Complex.ofReal_one, Complex.one_cpow,
      one_mul] at hs
    change LSeries c w =
      ModularForm.L (HolomorphicNewform.k_pos h) h.f (w + ((weight h : ℂ) - 1) / 2)
    rw [LSeries, ← hs.tsum_eq]
    congr 1
    funext n
    exact (term_eq h w (hne w (by linarith)) n).symm
  have := hL.eqOn_of_preconnected_of_eventuallyEq hH hU (by norm_num) hev
  rw [this hz]
  exact unitaryL_eq_L h z (hne z hz)

/-- `‖L(s, h)‖` is bounded on every half-plane `Re s ≥ σ₀ > 1`. -/
theorem unitaryL_bounded_of_gt (hRP : RamanujanPetersson) (h : HolomorphicNewform) {σ0 : ℝ}
    (hσ0 : 1 < σ0) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, σ0 ≤ s.re → ‖unitaryL h s‖ ≤ D := by
  set c : ℕ → ℂ := fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ)
  have hσ : LSeriesSummable c (σ0 : ℂ) :=
    lseriesSummable_normalizedHeckeCoeff hRP h (by simpa using hσ0)
  refine ⟨∑' n, ‖LSeries.term c σ0 n‖, tsum_nonneg fun _ => norm_nonneg _, fun s hs => ?_⟩
  rw [unitaryL_eq_LSeries hRP h (by linarith)]
  have hs' : LSeriesSummable c s := hσ.of_re_le_re (by simpa using hs)
  refine (norm_tsum_le_tsum_norm hs'.norm).trans ?_
  exact hs'.norm.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re c (by simpa using hs) n)
    hσ.norm


end AnalyticRankExpDecay

end
