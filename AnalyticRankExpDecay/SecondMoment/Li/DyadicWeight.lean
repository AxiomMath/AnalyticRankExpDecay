module

public import AnalyticRankExpDecay.SecondMoment.Li.DualKernel

import Mathlib.Analysis.MellinInversion

import AnalyticRankExpDecay.Analysis.Mellin.Decay
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff

/-!
# The dyadic Mellin separation of Li's dual kernel

For a scale `β > 0` the cutoff dual kernel `F_β(y) = G(y) 𝒢_t(βy)` (`liSeparatedCutoff`, with
`G = liCutoff` and `𝒢_t = liDualKernel`) is continuous and vanishes off `[3/4, 2]`. By Fubini its
Mellin transform is an integral of the amplitude `Γ(k/2 + z - it)/Γ(k/2 - z + it) 𝔐G(-z)` against
`𝔐G`, and moving the line of integration to `Re z = -1/2` or `Re z = 4` according to the size of
`β/(1 + |t|)²` gives `‖𝔐F_β(iu)‖ ≪_k w(β/(1 + |t|)²) (1 + |u|)^{-8}`, with
`w = dualLengthEnvelope`. Mellin inversion on `Re s = 0` then separates the variables in a block
`∑_n a_n G(n/U) 𝒢_t(Xn)`, which is bounded by the mean of `‖∑_n a_n V(n/U) n^{-iu}‖` against
`(1 + |u|)^{-8}`. Finally `w` is stable under dilations by `l ∈ [1/4, 1]` and summable along
dyadic scales.

## Main results

* `liDualKernel_continuousOn`: the dual kernel is continuous on `(0, ∞)`.
* `mellin_liSeparatedCutoff`: the Mellin transform of `F_β` by Fubini.
* `exists_norm_mellin_liSeparatedCutoff_le`: `‖𝔐F_β(iu)‖ ≪_k w(β/(1 + |t|)²) (1 + |u|)^{-8}`.
* `liSeparatedCutoff_inversion`: Mellin inversion for `F_β` on `Re s = 0`.
* `exists_norm_sum_liDualKernel_le`: the block bound for `∑_n a_n G(n/U) 𝒢_t(Xn)`.
* `dualLengthEnvelope_mul_le`, `dualLengthEnvelope_dyadic_summable`: the envelope `w`.
-/

@[expose] public section

open MeasureTheory Set Filter

open scoped Topology Interval

namespace AnalyticRankExpDecay

/-! ### The dyadic Mellin separation -/

/-- The amplitude `Γ(k/2+z-it)/Γ(k/2-z+it) 𝔐G(-z)`, so that the dual integrand is
`liDualAmplitude k t z * x^{-z}`. -/
noncomputable def liDualAmplitude (k : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  liGammaFactor k t z * mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) (-z)

theorem liDualIntegrand_eq_amplitude (k : ℕ) (t x : ℝ) (z : ℂ) :
    liDualIntegrand k t x z = liDualAmplitude k t z * (x : ℂ) ^ (-z) := rfl

/-- On every line `Re z = c > -1` the amplitude is continuous and integrable. -/
theorem liDualAmplitude_line (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {c : ℝ} (hc : -1 < c) :
    Continuous (fun v : ℝ => liDualAmplitude k t ((c : ℂ) + v * Complex.I)) ∧
      Integrable (fun v : ℝ => liDualAmplitude k t ((c : ℂ) + v * Complex.I)) := by
  have he : ∀ z : ℂ, liDualAmplitude k t z = liDualIntegrand k t 1 z := fun z => by
    rw [liDualIntegrand_eq_amplitude, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hcont : Continuous (fun v : ℝ => liDualAmplitude k t ((c : ℂ) + v * Complex.I)) := by
    simp only [he]
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (liDualIntegrand_differentiableAt k t one_pos (z := (c : ℂ) + v * Complex.I)
      (by simpa using neg_half_weight_lt k hk hc)).continuousAt.comp
      (f := fun v : ℝ => (c : ℂ) + v * Complex.I) (by fun_prop)
  refine ⟨hcont, ?_⟩
  obtain ⟨C, -, hb⟩ := liDualIntegrand_strip_decay k c (neg_half_weight_lt k hk hc) t
    one_pos 2
  refine ((integrable_inv_one_add_abs_pow le_rfl).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [he]
  exact hb c ⟨le_rfl, le_rfl⟩ v

private theorem rpow_le_add_of_mem {a b y p : ℝ} (ha : 0 < a) (hy : y ∈ Icc a b) :
    y ^ p ≤ a ^ p + b ^ p := by
  have hy0 : 0 < y := ha.trans_le hy.1
  rcases le_total 0 p with h | h
  · have := Real.rpow_le_rpow hy0.le hy.2 h
    linarith [Real.rpow_nonneg ha.le p]
  · have := Real.rpow_le_rpow_of_nonpos ha hy.1 h
    linarith [Real.rpow_nonneg (ha.trans_le (hy.1.trans hy.2)).le p]

/-- `x ↦ 𝒢_t(x)` is continuous on `(0, ∞)`. -/
theorem liDualKernel_continuousOn (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {c : ℝ} (hc : -1 < c) :
    ContinuousOn (fun x => liDualKernel k t x c) (Ioi 0) := by
  obtain ⟨hAc, hAi⟩ := liDualAmplitude_line k hk t hc
  refine continuousOn_of_forall_continuousAt fun x₀ hx₀ => ?_
  have hx₀ : 0 < x₀ := hx₀
  simp only [liDualKernel_eq_verticalIntegral, verticalIntegral, liDualIntegrand_eq_amplitude]
  refine continuousAt_const.mul ?_
  have hnhd : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  apply continuousAt_of_dominated
    (bound := fun v : ℝ => ‖liDualAmplitude k t ((c : ℂ) + v * Complex.I)‖ *
      ((x₀ / 2) ^ (-c) + (2 * x₀) ^ (-c)))
  · filter_upwards [hnhd] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (hAc.mul ((by fun_prop : Continuous (fun v : ℝ => -((c : ℂ) + v * Complex.I))).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 hx0.ne')))).aestronglyMeasurable
  · filter_upwards [hnhd] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    refine Eventually.of_forall fun v => ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hre : (-((c : ℂ) + v * Complex.I)).re = -c := by simp
    rw [hre]
    exact rpow_le_add_of_mem (by linarith) ⟨hx.1.le, hx.2.le⟩
  · exact hAi.norm.mul_const _
  · refine Eventually.of_forall fun v => continuousAt_const.mul ?_
    exact (Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.2 hx₀)

/-- `F_β(y) = G(y) 𝒢_t(βy)`, the cutoff dual kernel at scale `β`. -/
noncomputable def liSeparatedCutoff (k : ℕ) (t β : ℝ) (y : ℝ) : ℂ :=
  (liCutoff y : ℂ) * liDualKernel k t (β * y) 4

theorem liSeparatedCutoff_vanish (k : ℕ) (t β : ℝ) :
    ∀ y ∉ Icc (3 / 4 : ℝ) 2, liSeparatedCutoff k t β y = 0 := fun y hy => by
  simp [liSeparatedCutoff, liCutoff_eq_zero_of_notMem hy]

theorem liSeparatedCutoff_continuous (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous (liSeparatedCutoff k t β) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  rcases lt_or_ge y₀ (3 / 4) with h | h
  · have he : liSeparatedCutoff k t β =ᶠ[𝓝 y₀] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact liSeparatedCutoff_vanish k t β y (fun h' => by linarith [h'.1, Set.mem_Iio.1 hy])
    exact continuousAt_const.congr he.symm
  · have hy0 : 0 < β * y₀ := mul_pos hβ (by linarith)
    have h1 : ContinuousAt (fun x => liDualKernel k t x 4) (β * y₀) :=
      (liDualKernel_continuousOn k hk t (by norm_num)).continuousAt (Ioi_mem_nhds hy0)
    exact (Complex.continuous_ofReal.comp liCutoff_continuous).continuousAt.mul
      (h1.comp (continuous_const.mul continuous_id).continuousAt)

theorem norm_one_div_two_pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = (2 * Real.pi)⁻¹ := by
  rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  simp

/-- The Mellin transform of `F_β`, by Fubini: for any line `c > -1`,
`𝔐F_β(s) = (2π)⁻¹ ∫ A(c+iv) β^{-(c+iv)} 𝔐G(s - c - iv) dv`. -/
theorem mellin_liSeparatedCutoff (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hc : -1 < c) (s : ℂ) :
    mellin (liSeparatedCutoff k t β) s = (1 / (2 * (Real.pi : ℂ))) *
      ∫ v : ℝ, liDualAmplitude k t ((c : ℂ) + v * Complex.I) *
        (β : ℂ) ^ (-((c : ℂ) + v * Complex.I)) *
        mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) (s - ((c : ℂ) + v * Complex.I)) := by
  obtain ⟨hAc, hAi⟩ := liDualAmplitude_line k hk t hc
  set A : ℝ → ℂ := fun v => liDualAmplitude k t ((c : ℂ) + v * Complex.I) with hA
  set Φ : ℝ → ℝ → ℂ := fun y v => (y : ℂ) ^ (s - 1) * (liCutoff y : ℂ) *
    (A v * (β : ℂ) ^ (-((c : ℂ) + v * Complex.I)) * (y : ℂ) ^ (-((c : ℂ) + v * Complex.I)))
    with hΦ
  rw [mellin_eq_intervalIntegral_of_vanish (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 2) (liSeparatedCutoff_vanish k t β) s,
    intervalIntegral.integral_of_le (by norm_num)]
  have hpt : ∀ y ∈ Ioc (3 / 4 : ℝ) 2, (y : ℂ) ^ (s - 1) * liSeparatedCutoff k t β y =
      (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, Φ y v := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    unfold liSeparatedCutoff
    rw [liDualKernel_contour k hk t (mul_pos hβ hy0) (show (-1 : ℝ) < 4 by norm_num) hc,
      liDualKernel_eq_verticalIntegral, verticalIntegral]
    calc (y : ℂ) ^ (s - 1) * ((liCutoff y : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ v : ℝ, liDualIntegrand k t (β * y) ((c : ℂ) + v * Complex.I)))
        = (1 / (2 * (Real.pi : ℂ))) * ((y : ℂ) ^ (s - 1) * (liCutoff y : ℂ) *
          ∫ v : ℝ, liDualIntegrand k t (β * y) ((c : ℂ) + v * Complex.I)) := by ring
      _ = (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, (y : ℂ) ^ (s - 1) * (liCutoff y : ℂ) *
          liDualIntegrand k t (β * y) ((c : ℂ) + v * Complex.I) := by
          rw [integral_const_mul]
      _ = (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, Φ y v := by
          congr 1
          apply integral_congr_ae
          filter_upwards with v
          simp only [hΦ, hA, liDualIntegrand_eq_amplitude]
          rw [show ((β * y : ℝ) : ℂ) = (β : ℂ) * (y : ℂ) by push_cast; ring,
            Complex.mul_cpow_ofReal_nonneg hβ.le hy0.le]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul]
  congr 1
  -- Fubini
  have hm : Measurable (fun p : ℝ × ℝ => Φ p.1 p.2) := by
    have hexp : Measurable (fun p : ℝ × ℝ => -((c : ℂ) + (p.2 : ℂ) * Complex.I)) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ => -((c : ℂ) + (p.2 : ℂ) * Complex.I))).measurable
    have m1 : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1)) :=
      (Complex.measurable_ofReal.comp measurable_fst).pow_const _
    have m2 : Measurable (fun p : ℝ × ℝ => (liCutoff p.1 : ℂ)) :=
      Complex.measurable_ofReal.comp (liCutoff_continuous.measurable.comp measurable_fst)
    have m3 : Measurable (fun p : ℝ × ℝ => A p.2) := hAc.measurable.comp measurable_snd
    have m4 : Measurable (fun p : ℝ × ℝ => (β : ℂ) ^ (-((c : ℂ) + (p.2 : ℂ) * Complex.I))) :=
      measurable_const.pow hexp
    have m5 : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-((c : ℂ) + (p.2 : ℂ) * Complex.I))) :=
      (Complex.measurable_ofReal.comp measurable_fst).pow hexp
    exact (m1.mul m2).mul ((m3.mul m4).mul m5)
  set Cy : ℝ := (3 / 4 : ℝ) ^ (s.re - 1 - c) + (2 : ℝ) ^ (s.re - 1 - c) with hCy
  have hbound : ∀ p : ℝ × ℝ, ‖Φ p.1 p.2‖ ≤ Cy * (‖A p.2‖ * β ^ (-c)) := by
    rintro ⟨y, v⟩
    by_cases hG : liCutoff y = 0
    · simp only [hΦ, hG, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
      positivity
    have hy : y ∈ Icc (3 / 4 : ℝ) 2 := by
      by_contra h
      exact hG (liCutoff_eq_zero_of_notMem h)
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [hΦ]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      Complex.norm_cpow_eq_rpow_re_of_pos hβ, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg y)]
    have hre : (-((c : ℂ) + v * Complex.I)).re = -c := by simp
    have hre1 : (s - 1).re = s.re - 1 := by simp
    rw [hre, hre1]
    have hyc : y ^ (s.re - 1) * y ^ (-c) = y ^ (s.re - 1 - c) := by
      rw [← Real.rpow_add hy0]
      ring_nf
    have hG1 := liCutoff_le_one y
    have hGn := liCutoff_nonneg y
    have hyb := rpow_le_add_of_mem (p := s.re - 1 - c) (by norm_num : (0 : ℝ) < 3 / 4) hy
    have hAn := norm_nonneg (A v)
    have hβn := Real.rpow_nonneg hβ.le (-c)
    calc y ^ (s.re - 1) * liCutoff y * (‖A v‖ * β ^ (-c) * y ^ (-c))
        = liCutoff y * (y ^ (s.re - 1) * y ^ (-c)) * (‖A v‖ * β ^ (-c)) := by ring
      _ ≤ 1 * Cy * (‖A v‖ * β ^ (-c)) := by
          rw [hyc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hG1 hyb (by positivity) zero_le_one
      _ = _ := by ring
  have hint : Integrable (fun p : ℝ × ℝ => Φ p.1 p.2)
      ((volume.restrict (Ioc (3 / 4 : ℝ) 2)).prod volume) := by
    refine Integrable.mono' ((integrable_const Cy).mul_prod (hAi.norm.mul_const (β ^ (-c))))
      hm.aestronglyMeasurable (Eventually.of_forall hbound)
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards with v
  simp only [hΦ]
  have he : ∀ y ∈ Ioc (3 / 4 : ℝ) 2, (y : ℂ) ^ (s - 1) * (liCutoff y : ℂ) *
      (A v * (β : ℂ) ^ (-((c : ℂ) + v * Complex.I)) * (y : ℂ) ^ (-((c : ℂ) + v * Complex.I))) =
      (A v * (β : ℂ) ^ (-((c : ℂ) + v * Complex.I))) *
        ((y : ℂ) ^ ((s - ((c : ℂ) + v * Complex.I)) - 1) * (liCutoff y : ℂ)) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hy.1])
    have hc' : (y : ℂ) ^ ((s - ((c : ℂ) + v * Complex.I)) - 1) =
        (y : ℂ) ^ (s - 1) * (y : ℂ) ^ (-((c : ℂ) + v * Complex.I)) := by
      rw [← Complex.cpow_add _ _ hy0]
      ring_nf
    rw [hc']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_const_mul, mellinTransform_eq_mellin,
    mellin_eq_intervalIntegral_of_vanish (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) ≤ 2) liCutoff_complex_vanish,
    intervalIntegral.integral_of_le (by norm_num)]

private theorem one_add_abs_le_mul (u v : ℝ) : 1 + |u| ≤ (1 + |v|) * (1 + |u - v|) := by
  have : |u| ≤ |v| + |u - v| := by
    calc |u| = |v + (u - v)| := by ring_nf
      _ ≤ |v| + |u - v| := abs_add_le _ _
  nlinarith [abs_nonneg v, abs_nonneg (u - v), mul_nonneg (abs_nonneg v) (abs_nonneg (u - v))]

private theorem norm_mellin_liSeparatedCutoff_le (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {β : ℝ}
    (hβ : 0 < β) {c : ℝ} (hc : -1 < c) {C' D : ℝ} (hC' : 0 ≤ C') (hD : 0 ≤ D)
    (hG : ∀ s : ℂ, s.re ∈ Icc (-c) (-c) →
      ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) s‖ ≤ C' / (1 + |s.im|) ^ 8)
    (hA : ∀ v : ℝ, ‖liDualAmplitude k t ((c : ℂ) + v * Complex.I)‖ ≤ D * ((1 + |v|) ^ 10)⁻¹)
    (u : ℝ) :
    ‖mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I)‖ ≤
      (2 * Real.pi)⁻¹ * (D * β ^ (-c) * C' * ∫ v : ℝ, ((1 + |v|) ^ 2)⁻¹) *
        ((1 + |u|) ^ 8)⁻¹ := by
  rw [mellin_liSeparatedCutoff k hk t hβ hc, norm_mul, norm_one_div_two_pi]
  have hpt : ∀ v : ℝ, ‖liDualAmplitude k t ((c : ℂ) + v * Complex.I) *
      (β : ℂ) ^ (-((c : ℂ) + v * Complex.I)) *
      mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) (((u : ℂ) * Complex.I) -
        ((c : ℂ) + v * Complex.I))‖ ≤
      D * β ^ (-c) * C' * ((1 + |u|) ^ 8)⁻¹ * ((1 + |v|) ^ 2)⁻¹ := by
    intro v
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hβ]
    have hre : (-((c : ℂ) + v * Complex.I)).re = -c := by simp
    rw [hre]
    have hG' := hG (((u : ℂ) * Complex.I) - ((c : ℂ) + v * Complex.I)) (by simp)
    have him : (((u : ℂ) * Complex.I) - ((c : ℂ) + v * Complex.I)).im = u - v := by simp
    rw [him] at hG'
    have hP : C' / (1 + |u - v|) ^ 8 ≤ C' * (1 + |v|) ^ 8 * ((1 + |u|) ^ 8)⁻¹ := by
      have key : (1 + |u|) ^ 8 ≤ ((1 + |v|) * (1 + |u - v|)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (one_add_abs_le_mul u v) 8
      rw [div_le_iff₀ (by positivity)]
      have he : C' * (1 + |v|) ^ 8 * ((1 + |u|) ^ 8)⁻¹ * (1 + |u - v|) ^ 8 =
          C' * (((1 + |v|) * (1 + |u - v|)) ^ 8 / (1 + |u|) ^ 8) := by
        rw [mul_pow]
        field_simp
      rw [he]
      apply le_mul_of_one_le_right hC'
      rw [one_le_div (by positivity)]
      exact key
    have hβn := Real.rpow_nonneg hβ.le (-c)
    calc _ ≤ (D * ((1 + |v|) ^ 10)⁻¹) * β ^ (-c) * (C' * (1 + |v|) ^ 8 * ((1 + |u|) ^ 8)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hA v) hβn) (hG'.trans hP) (norm_nonneg _)
            (by positivity)
      _ = D * β ^ (-c) * C' * ((1 + |u|) ^ 8)⁻¹ * ((1 + |v|) ^ 2)⁻¹ := by
          rw [show (10 : ℕ) = 8 + 2 by norm_num, pow_add]
          field_simp
  have hint : Integrable (fun v : ℝ =>
      D * β ^ (-c) * C' * ((1 + |u|) ^ 8)⁻¹ * ((1 + |v|) ^ 2)⁻¹) :=
    (integrable_inv_one_add_abs_pow le_rfl).const_mul _
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _) hint
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hmono
  calc _ ≤ (2 * Real.pi)⁻¹ * (D * β ^ (-c) * C' * ((1 + |u|) ^ 8)⁻¹ *
        ∫ v : ℝ, ((1 + |v|) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hmono)
          (by positivity)
    _ = _ := by ring

/-- **The separated Mellin bound**: `‖𝔐F_β(iu)‖ ≪_k w(β/(1+|t|)²) (1+|u|)^{-8}`. -/
theorem exists_norm_mellin_liSeparatedCutoff_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t β : ℝ), 0 < β → ∀ u : ℝ,
      ‖mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I)‖ ≤
        C * dualLengthEnvelope (β / (1 + |t|) ^ 2) * ((1 + |u|) ^ 8)⁻¹ := by
  obtain ⟨C₄', hC₄', hG₄'⟩ := liCutoff_mellin_decay (-4) (-4) 8
  obtain ⟨Ch', hCh', hGh'⟩ := liCutoff_mellin_decay (-(-1 / 2)) (-(-1 / 2)) 8
  obtain ⟨C₄, hC₄, hG₄⟩ := liCutoff_mellin_decay (-4) (-4) 18
  obtain ⟨Ch, hCh, hGh⟩ := liCutoff_mellin_decay (1 / 2) (1 / 2) 11
  set A₄ : ℝ := (1 + |(k : ℝ) / 2 - 4| + 8) ^ 8 with hA₄
  set J : ℝ := ∫ v : ℝ, ((1 + |v|) ^ 2)⁻¹ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => by positivity
  have hA₄0 : 0 ≤ A₄ := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * J * (A₄ * C₄ * C₄' + 4 * Ch * Ch'), by positivity, ?_⟩
  intro t β hβ u
  have ht : 0 < 1 + |t| := by positivity
  set r : ℝ := β / (1 + |t|) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hβr : β = r * (1 + |t|) ^ 2 := by rw [hr]; field_simp
  -- the line `Re z = 4`
  have hline4 : ‖mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I)‖ ≤
      (2 * Real.pi)⁻¹ * ((A₄ * C₄ * (1 + |t|) ^ 8) * β ^ (-(4 : ℝ)) * C₄' * J) *
        ((1 + |u|) ^ 8)⁻¹ := by
    refine norm_mellin_liSeparatedCutoff_le k hk t hβ (c := 4) (by norm_num) hC₄'
      (by positivity) hG₄' (fun v => ?_) u
    unfold liDualAmplitude
    rw [norm_mul]
    have h1 : ‖liGammaFactor k t (((4 : ℝ) : ℂ) + v * Complex.I)‖ ≤
        A₄ * (1 + |t|) ^ 8 * (1 + |v|) ^ 8 := by
      refine (norm_liGammaFactor_four_le k t v).trans ?_
      change A₄ * (1 + |v - t|) ^ 8 ≤ A₄ * (1 + |t|) ^ 8 * (1 + |v|) ^ 8
      calc A₄ * (1 + |v - t|) ^ 8 ≤ A₄ * ((1 + |t|) * (1 + |v|)) ^ 8 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (one_add_abs_sub_le v t) 8) hA₄0
        _ = A₄ * (1 + |t|) ^ 8 * (1 + |v|) ^ 8 := by rw [mul_pow]; ring
    have h2 : ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ))
        (-(((4 : ℝ) : ℂ) + v * Complex.I))‖ ≤ C₄ / (1 + |v|) ^ 18 := by
      have h := hG₄ (-(((4 : ℝ) : ℂ) + v * Complex.I)) (by simp)
      simpa using h
    calc _ ≤ (A₄ * (1 + |t|) ^ 8 * (1 + |v|) ^ 8) * (C₄ / (1 + |v|) ^ 18) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = A₄ * C₄ * (1 + |t|) ^ 8 * ((1 + |v|) ^ 10)⁻¹ := by
          rw [show (18 : ℕ) = 8 + 10 by norm_num, pow_add]
          field_simp
  -- the line `Re z = -1/2`
  have hlineh : ‖mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I)‖ ≤
      (2 * Real.pi)⁻¹ * ((4 * Ch / (1 + |t|)) * β ^ (-(-1 / 2 : ℝ)) * Ch' * J) *
        ((1 + |u|) ^ 8)⁻¹ := by
    refine norm_mellin_liSeparatedCutoff_le k hk t hβ (c := -1 / 2) (by norm_num) hCh'
      (by positivity) hGh' (fun v => ?_) u
    unfold liDualAmplitude
    rw [norm_mul]
    have h1 : ‖liGammaFactor k t (((-1 / 2 : ℝ) : ℂ) + v * Complex.I)‖ ≤
        4 * (1 + |v|) / (1 + |t|) := by
      refine (norm_liGammaFactor_neg_half_le k hk t v).trans ?_
      rw [div_le_div_iff₀ (by positivity) ht]
      have := one_add_abs_le_mul t v
      rw [abs_sub_comm] at this
      nlinarith
    have h2 : ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ))
        (-(((-1 / 2 : ℝ) : ℂ) + v * Complex.I))‖ ≤ Ch / (1 + |v|) ^ 11 := by
      have h := hGh (-(((-1 / 2 : ℝ) : ℂ) + v * Complex.I)) (by norm_num)
      simpa using h
    calc _ ≤ (4 * (1 + |v|) / (1 + |t|)) * (Ch / (1 + |v|) ^ 11) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * Ch / (1 + |t|) * ((1 + |v|) ^ 10)⁻¹ := by
          rw [show (11 : ℕ) = 10 + 1 by norm_num, pow_add]
          field_simp
  have hu8 : 0 ≤ ((1 + |u|) ^ 8)⁻¹ := by positivity
  unfold dualLengthEnvelope
  by_cases hr1 : r ≤ 1
  · rw [ite_eq_left ⟨hr0, hr1⟩]
    refine hlineh.trans ?_
    have hβh : β ^ (-(-1 / 2 : ℝ)) = r ^ ((1 : ℝ) / 2) * (1 + |t|) := by
      rw [hβr, show (-(-1 / 2 : ℝ)) = (1 : ℝ) / 2 by norm_num,
        Real.mul_rpow hr0.le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    have hrr : r ^ ((1 : ℝ) / 2) ≤ r ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
    rw [hβh]
    have e1 : (2 * Real.pi)⁻¹ * (4 * Ch / (1 + |t|) * (r ^ ((1 : ℝ) / 2) * (1 + |t|)) * Ch' * J) *
        ((1 + |u|) ^ 8)⁻¹ = ((2 * Real.pi)⁻¹ * J * (4 * Ch * Ch')) * r ^ ((1 : ℝ) / 2) *
        ((1 + |u|) ^ 8)⁻¹ := by
      field_simp
    rw [e1]
    have hC0 : 0 ≤ (2 * Real.pi)⁻¹ * J * (4 * Ch * Ch') := by positivity
    have hC1 : (2 * Real.pi)⁻¹ * J * (4 * Ch * Ch') ≤
        (2 * Real.pi)⁻¹ * J * (A₄ * C₄ * C₄' + 4 * Ch * Ch') := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ A₄ * C₄ * C₄' := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul hC1 hrr (by positivity) (by positivity)) hu8
  · have hr1' : 1 < r := lt_of_not_ge hr1
    rw [ite_eq_right (fun h => hr1 h.2), ite_eq_left hr1']
    refine hline4.trans ?_
    have hβ4 : β ^ (-(4 : ℝ)) = r ^ (-(4 : ℝ)) * ((1 + |t|) ^ 8)⁻¹ := by
      rw [hβr, Real.mul_rpow hr0.le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        show ((2 : ℕ) : ℝ) * -4 = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le,
        Real.rpow_natCast]
    rw [hβ4]
    have e1 : (2 * Real.pi)⁻¹ * (A₄ * C₄ * (1 + |t|) ^ 8 * (r ^ (-(4 : ℝ)) * ((1 + |t|) ^ 8)⁻¹) *
        C₄' * J) * ((1 + |u|) ^ 8)⁻¹ = ((2 * Real.pi)⁻¹ * J * (A₄ * C₄ * C₄')) *
        r ^ (-(4 : ℝ)) * ((1 + |u|) ^ 8)⁻¹ := by
      field_simp
    rw [e1]
    have hC1 : (2 * Real.pi)⁻¹ * J * (A₄ * C₄ * C₄') ≤
        (2 * Real.pi)⁻¹ * J * (A₄ * C₄ * C₄' + 4 * Ch * Ch') := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ 4 * Ch * Ch' := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) hu8

theorem liSeparatedCutoff_mellin_continuous (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    Continuous (fun u : ℝ => mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I)) :=
  (mellin_differentiable_of_vanish (liSeparatedCutoff_continuous k hk t hβ)
    (by norm_num : (0 : ℝ) < 3 / 4) (liSeparatedCutoff_vanish k t β)).continuous.comp
    (by fun_prop)

/-- **Mellin inversion for `F_β`** on the line `Re s = 0`:
`G(y) 𝒢_t(βy) = ∫ (2π)⁻¹ 𝔐F_β(iu) y^{-iu} du` for `y > 0`. -/
theorem liSeparatedCutoff_inversion (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {β : ℝ} (hβ : 0 < β)
    {y : ℝ} (hy : 0 < y) :
    liSeparatedCutoff k t β y = ∫ u : ℝ, (1 / (2 * (Real.pi : ℂ))) *
      mellin (liSeparatedCutoff k t β) ((u : ℂ) * Complex.I) *
        (y : ℂ) ^ (-((u : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_mellin_liSeparatedCutoff_le k hk
  have hcont := liSeparatedCutoff_continuous k hk t hβ
  have hvi : Complex.VerticalIntegrable (mellin (liSeparatedCutoff k t β)) 0 := by
    unfold Complex.VerticalIntegrable
    simp only [Complex.ofReal_zero, zero_add]
    exact ((integrable_inv_one_add_abs_pow (n := 8) (by norm_num)).const_mul
      (C * dualLengthEnvelope (β / (1 + |t|) ^ 2))).mono'
      (liSeparatedCutoff_mellin_continuous k hk t hβ).aestronglyMeasurable
      (Eventually.of_forall fun u => hb t β hβ u)
  have h := mellinInv_mellin_eq 0 (liSeparatedCutoff k t β) hy
    (mellinConvergent_of_vanish hcont (by norm_num : (0 : ℝ) < 3 / 4)
      (liSeparatedCutoff_vanish k t β) _) hvi hcont.continuousAt
  rw [← h, mellinInv, Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Complex.ofReal_zero, zero_add, smul_eq_mul]
  push_cast
  ring

/-- **The block bound**: for `k ≥ 2` there is `C` such that for all `t`, `X, U > 0`, `c > -1`,
finite sets `S` of positive integers and coefficients `a`,
`‖∑_{n ∈ S} a_n G(n/U) 𝒢_t(Xn)‖ ≤ C w(XU/(1+|t|)²) ∫ ‖∑_{n ∈ S} a_n V(n/U) n^{-iu}‖ (1+|u|)^{-8}`
(the integral is over `u ∈ ℝ`). -/
theorem exists_norm_sum_liDualKernel_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t X U c : ℝ), 0 < X → 0 < U → -1 < c →
      ∀ (S : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ S, 0 < n) →
        ‖∑ n ∈ S, a n * (liCutoff ((n : ℝ) / U) : ℂ) * liDualKernel k t (X * n) c‖ ≤
          C * dualLengthEnvelope (X * U / (1 + |t|) ^ 2) *
            ∫ u : ℝ, ‖∑ n ∈ S, a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
              (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ / (1 + |u|) ^ 8 := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_mellin_liSeparatedCutoff_le k hk
  refine ⟨(2 * Real.pi)⁻¹ * C₀, by positivity, ?_⟩
  intro t X U c hX hU hc S a hS
  set β : ℝ := X * U with hβdef
  have hβ : 0 < β := mul_pos hX hU
  set W : ℝ := dualLengthEnvelope (β / (1 + |t|) ^ 2) with hW
  have hW0 : 0 ≤ W := by
    rw [hW]
    unfold dualLengthEnvelope
    split_ifs <;> positivity
  set F := liSeparatedCutoff k t β with hF
  set M : ℝ → ℂ := fun u => (1 / (2 * (Real.pi : ℂ))) * mellin F ((u : ℂ) * Complex.I) with hM
  have hMc : Continuous M := continuous_const.mul (liSeparatedCutoff_mellin_continuous k hk t hβ)
  have hMb : ∀ u, ‖M u‖ ≤ (2 * Real.pi)⁻¹ * (C₀ * W * ((1 + |u|) ^ 8)⁻¹) := fun u => by
    simp only [hM]
    rw [norm_mul, norm_one_div_two_pi]
    exact mul_le_mul_of_nonneg_left (hb t β hβ u) (by positivity)
  have hMi : Integrable M :=
    ((integrable_inv_one_add_abs_pow (n := 8) (by norm_num)).const_mul
      ((2 * Real.pi)⁻¹ * (C₀ * W))).mono' hMc.aestronglyMeasurable
      (Eventually.of_forall fun u => (hMb u).trans_eq (by ring))
  set E : ℝ → ℂ := fun u => ((U⁻¹ : ℝ) : ℂ) ^ (-((u : ℂ) * Complex.I)) with hE
  have hEn : ∀ u, ‖E u‖ = 1 := fun u => by
    simp only [hE]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.2 hU)]
    simp
  have hEc : Continuous E :=
    (by fun_prop : Continuous (fun u : ℝ => -((u : ℂ) * Complex.I))).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 (inv_pos.2 hU).ne'))
  have hnorm_n : ∀ n ∈ S, ∀ u : ℝ, ‖(n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ = 1 := by
    intro n hn u
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hS n hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  set P : ℝ → ℂ := fun u => ∑ n ∈ S, a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
    (n : ℂ) ^ (-((u : ℂ) * Complex.I)) with hP
  have hPc : Continuous P := by
    simp only [hP]
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    exact (by fun_prop : Continuous (fun u : ℝ => -((u : ℂ) * Complex.I))).const_cpow
      (Or.inl (Nat.cast_ne_zero.2 (hS n hn).ne'))
  have hPb : ∀ u, ‖P u‖ ≤ ∑ n ∈ S, ‖a n‖ * 3 := fun u => by
    simp only [hP]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, hnorm_n n hn u, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (liCompanionCutoff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (liCompanionCutoff_le_three _) (norm_nonneg _)
  -- each term through the separation identity
  have hterm : ∀ n ∈ S, a n * (liCutoff ((n : ℝ) / U) : ℂ) * liDualKernel k t (X * n) c =
      ∫ u : ℝ, M u * E u * (a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
        (n : ℂ) ^ (-((u : ℂ) * Complex.I))) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hS n hn
    have hy : 0 < (n : ℝ) / U := div_pos hn0 hU
    have hXn : X * n = β * ((n : ℝ) / U) := by rw [hβdef]; field_simp
    rw [hXn, liDualKernel_contour k hk t (mul_pos hβ hy) hc (show (-1 : ℝ) < 4 by norm_num)]
    have hFy : (liCutoff ((n : ℝ) / U) : ℂ) * liDualKernel k t (β * ((n : ℝ) / U)) 4 =
        (liCompanionCutoff ((n : ℝ) / U) : ℂ) * F ((n : ℝ) / U) := by
      simp only [hF, liSeparatedCutoff]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (liCompanionCutoff _),
        liCutoff_mul_companion]
    rw [mul_assoc, hFy, hF, liSeparatedCutoff_inversion k hk t hβ hy, ← integral_const_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    have hsplit : (((n : ℝ) / U : ℝ) : ℂ) ^ (-((u : ℂ) * Complex.I)) =
        (n : ℂ) ^ (-((u : ℂ) * Complex.I)) * E u := by
      simp only [hE]
      rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn0.le
        (inv_pos.2 hU).le, Complex.ofReal_natCast]
    rw [hsplit]
    simp only [hM]
    ring
  have hint : ∀ n ∈ S, Integrable (fun u : ℝ => M u * E u * (a n *
      (liCompanionCutoff ((n : ℝ) / U) : ℂ) * (n : ℂ) ^ (-((u : ℂ) * Complex.I)))) := by
    intro n hn
    refine (hMi.norm.mul_const (‖a n‖ * 3)).mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((hMc.mul hEc).mul (continuous_const.mul
        ((by fun_prop : Continuous (fun u : ℝ => -((u : ℂ) * Complex.I))).const_cpow
          (Or.inl (Nat.cast_ne_zero.2 (hS n hn).ne'))))).aestronglyMeasurable
    · have h1 : ‖a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
          (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ ≤ ‖a n‖ * 3 := by
        rw [norm_mul, norm_mul, hnorm_n n hn u, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (liCompanionCutoff_nonneg _)]
        exact mul_le_mul_of_nonneg_left (liCompanionCutoff_le_three _) (norm_nonneg _)
      calc ‖M u * E u * (a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
            (n : ℂ) ^ (-((u : ℂ) * Complex.I)))‖
          = ‖M u‖ * ‖E u‖ * ‖a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
            (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ := by
            rw [norm_mul (M u * E u), norm_mul (M u)]
        _ ≤ ‖M u‖ * 1 * (‖a n‖ * 3) := by
            rw [hEn]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖M u‖ * (‖a n‖ * 3) := by ring
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum S hint]
  have hsum : ∀ u : ℝ, ∑ n ∈ S, M u * E u * (a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
      (n : ℂ) ^ (-((u : ℂ) * Complex.I))) = M u * E u * P u := fun u => by
    simp only [hP, Finset.mul_sum]
  simp only [hsum]
  have hg : Integrable (fun u : ℝ => (2 * Real.pi)⁻¹ * C₀ * W * (‖P u‖ / (1 + |u|) ^ 8)) := by
    refine Integrable.const_mul ?_ _
    refine ((integrable_inv_one_add_abs_pow (n := 8) (by norm_num)).const_mul
      (∑ n ∈ S, ‖a n‖ * 3)).mono' (hPc.norm.div (by fun_prop)
        (fun u => by positivity)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hPb u) (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hg
    (Eventually.of_forall fun u => by
      change ‖M u * E u * P u‖ ≤ (2 * Real.pi)⁻¹ * C₀ * W * (‖P u‖ / (1 + |u|) ^ 8)
      rw [norm_mul (M u * E u), norm_mul (M u), hEn, mul_one]
      calc ‖M u‖ * ‖P u‖ ≤ ((2 * Real.pi)⁻¹ * (C₀ * W * ((1 + |u|) ^ 8)⁻¹)) * ‖P u‖ :=
            mul_le_mul_of_nonneg_right (hMb u) (norm_nonneg _)
        _ = (2 * Real.pi)⁻¹ * C₀ * W * (‖P u‖ / (1 + |u|) ^ 8) := by ring)
  rw [integral_const_mul] at hmono
  refine hmono.trans (le_of_eq ?_)
  rw [hW, hβdef]

/-! ### The dyadic weight `w = dualLengthEnvelope` -/

theorem dualLengthEnvelope_nonneg (x : ℝ) : 0 ≤ dualLengthEnvelope x := by
  unfold dualLengthEnvelope
  split_ifs with h1 h2
  · exact Real.rpow_nonneg h1.1.le _
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

private theorem rpow_neg_four_eq {x : ℝ} (hx : 0 < x) : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
  rw [Real.rpow_neg hx.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `w(l x) ≤ 256 w(x)` for `1/4 ≤ l ≤ 1`, `x > 0`. -/
theorem dualLengthEnvelope_mul_le {x l : ℝ} (hx : 0 < x) (hl1 : 1 / 4 ≤ l) (hl : l ≤ 1) :
    dualLengthEnvelope (l * x) ≤ 256 * dualLengthEnvelope x := by
  have hl0 : 0 < l := by linarith
  have hlx : 0 < l * x := mul_pos hl0 hx
  have hle : l * x ≤ x := by nlinarith
  unfold dualLengthEnvelope
  by_cases hx1 : x ≤ 1
  · rw [ite_eq_left (show 0 < l * x ∧ l * x ≤ 1 from ⟨hlx, hle.trans hx1⟩),
      ite_eq_left (show 0 < x ∧ x ≤ 1 from ⟨hx, hx1⟩)]
    have := Real.rpow_le_rpow hlx.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith [Real.rpow_nonneg hx.le ((1 : ℝ) / 4)]
  · have hx1' : 1 < x := lt_of_not_ge hx1
    rw [ite_eq_right (show ¬(0 < x ∧ x ≤ 1) from fun h => hx1 h.2), ite_eq_left hx1',
      rpow_neg_four_eq hx]
    have hx4 : x ≤ 4 * (l * x) := by nlinarith
    by_cases hlx1 : l * x ≤ 1
    · rw [ite_eq_left (show 0 < l * x ∧ l * x ≤ 1 from ⟨hlx, hlx1⟩)]
      have h1 : (l * x) ^ ((1 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one hlx.le hlx1 (by norm_num)
      have h2 : x ^ 4 ≤ 256 := by
        have : x ≤ 4 := by linarith
        calc x ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ hx.le this 4
          _ = 256 := by norm_num
      have h3 : 1 ≤ 256 * (x ^ 4)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have hlx1' : 1 < l * x := lt_of_not_ge hlx1
      rw [ite_eq_right (show ¬(0 < l * x ∧ l * x ≤ 1) from fun h => hlx1 h.2), ite_eq_left hlx1',
        rpow_neg_four_eq hlx]
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_pow]
      have hl4 : (1 / 4 : ℝ) ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (by norm_num) hl1 4
      have hx4p : 0 < x ^ 4 := by positivity
      calc (1 : ℝ) = 256 * (1 / 4) ^ 4 * x ^ 4 * (x ^ 4)⁻¹ := by field_simp; norm_num
        _ ≤ 256 * l ^ 4 * x ^ 4 * (x ^ 4)⁻¹ := by gcongr
        _ = 256 * (x ^ 4)⁻¹ * (l ^ 4 * x ^ 4) := by ring

/-- `∑_j w(2^j/K) (2^j)^3 < ∞` for `K > 0`. -/
theorem dualLengthEnvelope_dyadic_summable {K : ℝ} (hK : 0 < K) :
    Summable (fun j : ℕ => dualLengthEnvelope ((2 : ℝ) ^ j / K) * ((2 : ℝ) ^ j) ^ 3) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  apply (summable_nat_add_iff N).mp
  have hs := (summable_geometric_two).mul_left (K ^ 4 / (2 : ℝ) ^ N)
  refine hs.congr fun j => ?_
  have hj : K < (2 : ℝ) ^ (j + N) := hN.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpos : 0 < (2 : ℝ) ^ (j + N) := by positivity
  have hgt : 1 < (2 : ℝ) ^ (j + N) / K := (one_lt_div hK).2 hj
  unfold dualLengthEnvelope
  rw [ite_eq_right (fun h => absurd h.2 (not_le.2 hgt)), ite_eq_left hgt,
    rpow_neg_four_eq (by positivity)]
  rw [pow_add, one_div_pow]
  field_simp

end AnalyticRankExpDecay
