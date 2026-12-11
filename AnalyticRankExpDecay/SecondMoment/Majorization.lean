module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ModularForms.LFunction

import AnalyticRankExpDecay.Analysis.Fourier.CosineMellin
import AnalyticRankExpDecay.Analysis.Mellin.Decay
import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.FixedEstimates

/-!
# The Dirichlet series of `L(s, g)` and the Li majorization

The Dirichlet series `∑ λ_g(n) n^{-z}` of the unitary `L`-function converges absolutely for
`Re z > 1`, by `|λ_g(n)| ≤ d(n)`; it equals `L(z, g)` there because both sides are analytic on
`Re z > 1` and agree for `Re z > 3/2`, where Mathlib's `CuspForm.hasSum_L` applies. The positive
real residue of the Rankin–Selberg function at `s = 1` follows from the pole of `rankinL` and its
positivity on the real axis `σ > 1`.

For the chosen Li majorant `F_Li` (even, Schwartz, `F_Li ≥ 1` on `[-4, 4]`), the smoothed moment
`𝒮_h(X,N,t) = ∑_{m ∈ ℤ} F_Li(m/X) |P_h(m;N,t)|²` converges absolutely, and it majorizes the two
dyadic moments `B_h^all(X,N,t) + B_h^all(2X,N,t)`.

Finally, the cosine transform of `F_Li` is written as a vertical integral against the cosine
Mellin kernel `liCosineMellinKernel`.

## Main results

* `hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL`: `L(z, g) = ∑_{n ≥ 1} λ_g(n) n^{-z}` absolutely
  for `Re z > 1`.
* `exists_pos_tendsto_sub_one_mul_rankinL`: `(σ - 1) L(σ, g × g) → c > 0` as `σ ↓ 1`.
* `summable_smoothedLiMoment`: absolute convergence of the smoothed Li moment.
* `integerLiMoment_add_le_smoothedLiMoment`: `B_h^all(X,N,t) + B_h^all(2X,N,t) ≤ 𝒮_h(X,N,t)`.
* `arithmeticFourier_liMajorant_eq_verticalIntegral`: the cosine Mellin form of `F̂_Li`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

/-! ### Bounds for the Li polynomials and the Li majorant -/

/-- A bound on `‖P_h(m;N,t)‖` uniform in `m`. -/
private theorem exists_norm_liPolynomialG_le (g h : HolomorphicNewform) (N t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℤ, ‖liPolynomialG g h m N t‖ ≤ B := by
  refine ⟨∑ n ∈ Finset.Icc 1 ⌊4 * N⌋₊, ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ *
      ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ * ‖((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)‖,
    Finset.sum_nonneg (fun _ _ => by positivity), fun m => ?_⟩
  unfold liPolynomialG liPolynomial
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  split_ifs
  · rw [norm_mul, norm_mul, norm_mul]
    have := norm_quadraticCharacter_le_one m n
    have h1 : 0 ≤ ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ := norm_nonneg _
    have h3 : 0 ≤ ‖((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)‖ := norm_nonneg _
    have h4 : 0 ≤ ‖quadraticCharacter m (n : ℤ)‖ := norm_nonneg _
    nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h3, mul_nonneg h1 h3]
  · simp only [norm_zero]; positivity

/-- Polynomial decay `x² |F_Li(x)| ≤ C`. -/
private theorem liMajorant_decay :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ 2 * |liMajorant x| ≤ C := by
  obtain ⟨f, hf⟩ := (liMajorant_spec).2.2.1
  obtain ⟨C, -, hC'⟩ := f.decay 2 0
  refine ⟨C, fun x => ?_⟩
  have := hC' x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, hf] at this

/-! ### The Dirichlet series of `L(·, g)` -/

section DirichletSeries

open MeasureTheory

private theorem unitaryL_eq_modularFormL (g : HolomorphicNewform) (z : ℂ)
    (hz : z + ((weight g : ℂ) - 1) / 2 ≠ 0) :
    haveI : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
    unitaryL g z = ModularForm.L (HolomorphicNewform.k_pos g) g.f
        (z + ((weight g : ℂ) - 1) / 2) := by
  have : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
  rw [ModularForm.L, Function.update_of_ne hz, CuspForm.Λ_eq_mellin,
    Mellin.mellin_eq_logarithmic_integral]
  simp only [unitaryL]
  have hint : (∫ t : ℝ, (g.f : UpperHalfPlane → ℂ) (impExp t) *
      Complex.exp ((z + ((weight g : ℂ) - 1) / 2) * (t : ℂ))) =
      ∫ t : ℝ, g.f (UpperHalfPlane.ofComplex (Complex.I * ((Real.exp t : ℝ) : ℂ))) *
        Complex.exp ((z + ((weight g : ℂ) - 1) / 2) * (t : ℂ)) := by
    congr 1
    funext t
    congr 2
    have him : 0 < (Complex.I * ((Real.exp t : ℝ) : ℂ)).im := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simp [Real.exp_pos]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    rfl
  rw [hint]
  set w := z + ((weight g : ℂ) - 1) / 2
  set I := ∫ t : ℝ, g.f (UpperHalfPlane.ofComplex (Complex.I * ((Real.exp t : ℝ) : ℂ))) *
        Complex.exp (w * (t : ℂ))
  rw [Complex.Gammaℂ, Complex.cpow_neg]
  have h2 : (2 * (Real.pi : ℂ)) ^ w ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    · exact hz
  by_cases hG : Complex.Gamma w = 0
  · simp [hG]
  · field_simp

private theorem qExpansion_coeff_div_cpow_eq
    (g : HolomorphicNewform) (z : ℂ)
    (hz : z + ((weight g : ℂ) - 1) / 2 ≠ 0) (n : ℕ) :
    (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)) /
        (n : ℂ) ^ (z + ((weight g : ℂ) - 1) / 2) =
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff, Complex.zero_cpow hz]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hre := im_qExpansion_coeff_eq_zero g n
  have hc : (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)) =
      (((PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ))).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hre)
  rw [hc, normalizedHeckeCoeff, ite_eq_right hn.ne', Complex.ofReal_mul,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.cpow_add _ _ hn0]
  push_cast
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [mul_inv, Complex.cpow_neg, Complex.cpow_neg, mul_comm]

private theorem hasSum_unitaryL_of_three_halves_lt_re
    (g : HolomorphicNewform) (z : ℂ)
    (hz : 3 / 2 < z.re) :
    HasSum (fun n : ℕ => ((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z))
      (unitaryL g z) := by
  have : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
  have hs0 : z + ((weight g : ℂ) - 1) / 2 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 : (2 : ℝ) ≤ g.k := by exact_mod_cast g.two_le_k
    simp [weight] at h1
    linarith
  have h :=
      CuspForm.hasSum_L (HolomorphicNewform.k_pos g) g.f (s := z + ((weight g : ℂ) - 1) / 2) (by
    have h2 : (2 : ℝ) ≤ g.k := by exact_mod_cast g.two_le_k
    simp [weight]
    linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  rw [unitaryL_eq_modularFormL g z hs0]
  convert h using 1
  · funext n
    exact (qExpansion_coeff_div_cpow_eq g z hs0 n).symm
  · simp

private theorem norm_heckeTerm_le_divisorTerm (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (z : ℂ) (n : ℕ) :
    ‖((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z)‖ ≤
      ‖LSeries.term (LSeries.convolution 1 1) z n‖ := by
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff]
  rw [ite_eq_right hn.ne', norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_real,
    Real.norm_eq_abs, LSeries.convolution_def]
  simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul, Complex.norm_natCast,
    Complex.neg_re]
  have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [hcard, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
  gcongr
  have := abs_normalizedHeckeCoeff_le_divisorFunction hRP g n hn
  rwa [divisorFunction_two_eq_card_divisors n hn.ne'] at this

private theorem summable_norm_heckeTerm (hRP : RamanujanPetersson) (g : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    Summable (fun n : ℕ => ‖((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z)‖) := by
  have h1 : LSeriesSummable 1 z := LSeriesSummable_one_iff.mpr hz
  have h2 := summable_norm_iff.mpr (LSeriesSummable.convolution h1 h1)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_heckeTerm_le_divisorTerm hRP g z) h2

private theorem LSeries_term_heckeCoeff (g : HolomorphicNewform) (z : ℂ) (n : ℕ) :
    LSeries.term (fun n => ((normalizedHeckeCoeff g n : ℝ) : ℂ)) z n =
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff]
  rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]

private theorem LSeries_heckeCoeff_eq_unitaryL (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    LSeries (fun n => ((normalizedHeckeCoeff g n : ℝ) : ℂ)) z = unitaryL g z := by
  have : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
  set c : ℕ → ℂ := fun n => ((normalizedHeckeCoeff g n : ℝ) : ℂ)
  set H : ℂ → ℂ :=
      fun z => ModularForm.L (HolomorphicNewform.k_pos g) g.f (z + ((weight g : ℂ) - 1) / 2)
  have hk : (2 : ℝ) ≤ g.k := by exact_mod_cast g.two_le_k
  have hne : ∀ w : ℂ, 1 < w.re → w + ((weight g : ℂ) - 1) / 2 ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.re h
    simp [weight] at h1
    linarith
  have habs : LSeries.abscissaOfAbsConv c ≤ (1 : ℝ) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have := summable_norm_heckeTerm hRP g (y : ℂ) (by simpa using hy)
    refine (summable_norm_iff.mp ?_)
    convert this using 2 with n
    rw [LSeries_term_heckeCoeff]
  have hU : IsPreconnected {w : ℂ | 1 < w.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hL : AnalyticOnNhd ℂ (LSeries c) {w : ℂ | 1 < w.re} := by
    refine (LSeries_analyticOnNhd c).mono fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact lt_of_le_of_lt habs (by exact_mod_cast hw)
  have hH : AnalyticOnNhd ℂ H {w : ℂ | 1 < w.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    exact ((CuspForm.differentiable_L (HolomorphicNewform.k_pos g) g.f).comp
      (differentiable_id.add_const _)).differentiableOn
  have hev : LSeries c =ᶠ[nhds (2 : ℂ)] H := by
    have hopen : IsOpen {w : ℂ | 3 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with w hw
    have hw' : 3 / 2 < w.re := hw
    have hw1 : 1 < w.re := by linarith
    change LSeries c w = ModularForm.L (HolomorphicNewform.k_pos g) g.f
        (w + ((weight g : ℂ) - 1) / 2)
    rw [← unitaryL_eq_modularFormL g w (hne w hw1)]
    rw [LSeries]
    rw [← (hasSum_unitaryL_of_three_halves_lt_re g w hw').tsum_eq]
    congr 1
    funext n
    exact LSeries_term_heckeCoeff g w n
  have := hL.eqOn_of_preconnected_of_eventuallyEq hH hU (by norm_num) hev
  rw [this hz]
  exact (unitaryL_eq_modularFormL g z (hne z hz)).symm

end DirichletSeries

/-- **Dirichlet series of `L(·, g)`.** For `Re z > 1`, `L(z, g) = ∑_{n ≥ 1} λ_g(n) n^{-z}`, with
absolute convergence. (The `n = 0` term of the sum over `ℕ` is zero.) -/
theorem hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (z : ℂ)
    (hz : 1 < z.re) :
    Summable (fun n : ℕ => ‖((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z)‖) ∧
      HasSum (fun n : ℕ => ((normalizedHeckeCoeff g n : ℝ) : ℂ) * (n : ℂ) ^ (-z))
        (unitaryL g z) := by
  have hs := summable_norm_heckeTerm hRP g z hz
  refine ⟨hs, ?_⟩
  have h := (summable_norm_iff.mp hs).hasSum
  rw [← LSeries_heckeCoeff_eq_unitaryL hRP g z hz, LSeries]
  convert h using 1
  congr 1
  funext n
  exact LSeries_term_heckeCoeff g z n

/-- **Positive residue of the Rankin–Selberg function.** There is a real `c > 0` with
`lim_{σ ↓ 1} (σ - 1) L(σ, g × g) = c`, the real value embedded in `ℂ`. -/
theorem exists_pos_tendsto_sub_one_mul_rankinL (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun σ : ℝ => (((σ - 1 : ℝ)) : ℂ) * rankinL g (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (c : ℂ)) := by
  obtain ⟨c, hc0, hc⟩ := hRP.exists_tendsto_sub_one_mul_rankinL g
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_one]
      exact ne_of_gt hσ
  have hlim : Tendsto (fun σ : ℝ => (((σ - 1 : ℝ)) : ℂ) * rankinL g (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 c) := by
    refine (hc.comp hmap).congr fun σ => ?_
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_one]
  have hS : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hev : ∀ᶠ σ in 𝓝[>] (1 : ℝ),
      (((σ - 1 : ℝ)) : ℂ) * rankinL g (σ : ℂ) ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    obtain ⟨r, hr, hre⟩ := exists_pos_rankinL_ofReal_eq hRP g σ hσ
    have hσ' : (0 : ℝ) ≤ σ - 1 := by linarith [Set.mem_Ioi.mp hσ]
    rw [hre, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    positivity
  have hcS := hS.mem_of_tendsto hlim hev
  have hcre : 0 < c.re := by
    rcases hcS.2.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext (by simpa using h.symm) (by simpa using hcS.1)) hc0
  refine ⟨c.re, hcre, ?_⟩
  have : c = (c.re : ℂ) := Complex.ext (by simp) (by simpa using hcS.1)
  rwa [← this]

/-- **Absolute convergence of the smoothed Li moment.** For `X, N > 0` (and every `t`), the series
`∑_{m ∈ ℤ} F_Li(m/X) |P_h(m;N,t)|²` defining `𝒮_h(X,N,t)` converges absolutely. -/
theorem summable_smoothedLiMoment (g h : HolomorphicNewform)
    (X N t : ℝ)
    (hX : 0 < X) :
    Summable (fun m : ℤ => ‖liMajorant ((m : ℝ) / X) * ‖liPolynomialG g h m N t‖ ^ 2‖) := by
  obtain ⟨C, hCd⟩ := liMajorant_decay
  obtain ⟨B, hB0, hB⟩ := exists_norm_liPolynomialG_le g h N t
  have hsum : Summable (fun m : ℤ => |(m : ℝ)| ^ (-(2 : ℝ))) :=
    Real.summable_abs_int_rpow (by norm_num)
  refine Summable.of_norm_bounded_eventually (hsum.mul_left (C * X ^ 2 * B ^ 2)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hmpos : 0 < |(m : ℝ)| := abs_pos.mpr hm0
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤
      ‖liPolynomialG g h m N t‖ ^ 2)]
  have hd := hCd ((m : ℝ) / X)
  rw [abs_div, abs_of_pos hX, div_pow] at hd
  have hF : |liMajorant ((m : ℝ) / X)| ≤ C * X ^ 2 * |(m : ℝ)| ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]
    have hm2 : 0 < |(m : ℝ)| ^ 2 := by positivity
    have hX2 : 0 < X ^ 2 := by positivity
    have heq : |liMajorant ((m : ℝ) / X)| =
        (|(m : ℝ)| ^ 2 / X ^ 2 * |liMajorant ((m : ℝ) / X)|) * (X ^ 2 * (|(m : ℝ)| ^ 2)⁻¹) := by
      field_simp
    rw [heq]
    calc (|(m : ℝ)| ^ 2 / X ^ 2 * |liMajorant ((m : ℝ) / X)|) * (X ^ 2 * (|(m : ℝ)| ^ 2)⁻¹)
        ≤ C * (X ^ 2 * (|(m : ℝ)| ^ 2)⁻¹) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = C * X ^ 2 * (|(m : ℝ)| ^ 2)⁻¹ := by ring
  have hP : ‖liPolynomialG g h m N t‖ ^ 2 ≤ B ^ 2 := by
    gcongr; exact hB m
  calc |liMajorant ((m : ℝ) / X)| * ‖liPolynomialG g h m N t‖ ^ 2
      ≤ (C * X ^ 2 * |(m : ℝ)| ^ (-(2 : ℝ))) * B ^ 2 := by
        gcongr
        exact (abs_nonneg _).trans hF
    _ = C * X ^ 2 * B ^ 2 * |(m : ℝ)| ^ (-(2 : ℝ)) := by ring

/-- **Majorization of the dyadic moments.** For `X, N > 0`,
`B_h^all(X,N,t) + B_h^all(2X,N,t) ≤ 𝒮_h(X,N,t)`. -/
theorem integerLiMoment_add_le_smoothedLiMoment (g h : HolomorphicNewform) (X N t : ℝ)
    (hX : 0 < X) :
    integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t ≤ smoothedLiMoment g h X N t := by
  have hspec := liMajorant_spec
  have hsumm : Summable (fun m : ℤ => liMajorant ((m : ℝ) / X) * ‖liPolynomialG g h m N t‖ ^ 2) :=
    (summable_smoothedLiMoment g h X N t hX).of_norm
  have hdisj : Disjoint (liDyadicRange X) (liDyadicRange (2 * X)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [liDyadicRange, Finset.mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  unfold integerLiMoment smoothedLiMoment
  rw [← Finset.sum_union hdisj]
  refine le_trans (Finset.sum_le_sum fun m hm => ?_)
    (hsumm.sum_le_tsum _ fun m _ => mul_nonneg (hspec.2.1 _) (by positivity))
  have hlt : |(m : ℝ)| < 4 * X := by
    rcases Finset.mem_union.mp hm with h1 | h1 <;>
      simp only [liDyadicRange, Finset.mem_filter] at h1 <;> linarith [h1.2.2]
  have h4 : |(m : ℝ) / X| ≤ 4 := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]; linarith
  have := hspec.2.2.2.1 _ h4
  nlinarith [sq_nonneg ‖liPolynomialG g h m N t‖]

/-- **Mellin representation of the cosine transform of the Li majorant.** If `x ≠ 0` and
`0 < c < 1`, then `ℱ₂(F_Li)(x) = ∫_{(c)} A_F(s) |x|^{-s} ds / (2πi)`. -/
theorem arithmeticFourier_liMajorant_eq_verticalIntegral (x c : ℝ) (hx : x ≠ 0) (hc0 : 0 < c)
    (hc1 : c < 1) :
    arithmeticFourier (fun t : ℝ => (liMajorant t : ℂ)) x =
      verticalIntegral c (fun s : ℂ => liCosineMellinKernel s * ((|x| : ℝ) : ℂ) ^ (-s)) := by
  obtain ⟨heven, -, ⟨f, hf⟩, -, hvan⟩ := liMajorant_spec
  unfold arithmeticFourier verticalIntegral liCosineMellinKernel mellinTransform
  rw [← hf] at hvan ⊢
  refine CosineMellin.cosine_mellin_generic f (fun t => by rw [hf]; exact heven t) (fun y hy => ?_)
      x c hx hc0 hc1
  have := hvan y hy
  unfold arithmeticFourier at this
  exact this


end AnalyticRankExpDecay
