module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.GaussEuler.Factorization
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleSeries
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Majorization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The separated identity: Mellin collapse and the coefficient identity

Auxiliary results for the exact separated Poisson–Mellin identity `liNonzeroTerm_eq_separated`. The
inner `u, v` vertical integrals of the separated integrand are finite sums of Mellin inversions of
the Li cutoff (`verticalIntegral_verticalIntegral_sum_liCutoffMellin`); on a line
`Re s = c ∈ (0, 1)` the cosine Mellin kernel collapses absolutely convergent `x^{-s}` series to
values of `ℱ₂(F_Li)` (`verticalIntegral_liCosineMellinKernel_mul_sum_tsum`). Möbius inversion
between the twisted Hecke coefficients `λ_h(n) χ(n) / √n` and their reciprocals `μ_h(n) χ(n) / √n`
turns the residual coefficients of the Gauss–Euler factorization back into the Gauss sums
`λ_h(d₁) λ_h(d₂) G_k(d₁d₂) / (d₁d₂)` (`sum_gaussResidualCoeff_mul_twistedHeckeCoeff`). Finally the
residual coefficients are bounded and summable, a triple series over `ℕ+³` with bounded support in
two variables is a finite double sum of series, and `P_h(m; L, τ)` is a sum over any range `[1, B]`
with `2L ≤ B`.

## Main results

* `verticalIntegral_verticalIntegral_sum_liCutoffMellin`: the double finite Mellin collapse.
* `verticalIntegral_liCosineMellinKernel_mul_sum_tsum`: collapse of the `s`-line to `ℱ₂(F_Li)`.
* `sum_gaussResidualCoeff_mul_twistedHeckeCoeff`: the coefficient identity.
* `exists_norm_gaussResidualCoeff_le`, `summable_norm_gaussResidualCoeff_mul`: bounds for the
  residual coefficients.
* `tsum_pnat_triple_eq_sum_Icc`: a triple series over `ℕ+³` as a finite double sum of series.
* `liPolynomialG_eq_sum_Icc`: the Li polynomial as a sum over `[1, B]`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-! ### Finite sums of Mellin inversions -/

/-- Translating the integrand by `s` moves the line by `Re s`. -/
private lemma verticalIntegral_comp_add (α : ℝ) (H : ℂ → ℂ) (s : ℂ) :
    verticalIntegral α (fun v => H (v + s)) = verticalIntegral (α + s.re) H := by
  unfold verticalIntegral
  congr 1
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ => H (((α + s.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)) s.im
  rw [← h]
  congr 1
  funext y
  exact congrArg H (by apply Complex.ext <;> simp)

private lemma integrable_liCutoffMellin_mul_cpow (α : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ =>
      mellinTransform (fun x => (liCutoff x : ℂ)) ((α : ℂ) + (y : ℂ) * Complex.I + s) *
        (x : ℂ) ^ (-((α : ℂ) + (y : ℂ) * Complex.I + s))) := by
  have hI := liCutoff_mellin_verticalIntegrable (α + s.re)
  unfold Complex.VerticalIntegrable at hI
  have hI' := hI.comp_add_right s.im
  have heq : (fun y : ℝ => mellinTransform (fun x => (liCutoff x : ℂ))
      (((α + s.re : ℝ) : ℂ) + ((y + s.im : ℝ) : ℂ) * Complex.I)) =
      fun y : ℝ => mellinTransform (fun x => (liCutoff x : ℂ))
          ((α : ℂ) + (y : ℂ) * Complex.I + s) := by
    funext y
    exact congrArg _ (by apply Complex.ext <;> simp)
  rw [heq] at hI'
  rw [show (fun y : ℝ =>
      mellinTransform (fun x => (liCutoff x : ℂ)) ((α : ℂ) + (y : ℂ) * Complex.I + s) *
        (x : ℂ) ^ (-((α : ℂ) + (y : ℂ) * Complex.I + s))) = fun y : ℝ =>
      (x : ℂ) ^ (-((α : ℂ) + (y : ℂ) * Complex.I + s)) *
      mellinTransform (fun x => (liCutoff x : ℂ)) ((α : ℂ) + (y : ℂ) * Complex.I + s) by
    funext y; ring]
  refine hI'.bdd_mul (c := x ^ (-(α + s.re))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
  · refine Eventually.of_forall fun y => ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    apply le_of_eq
    congr 1
    simp

/-- One Mellin inversion on a shifted line. -/
private lemma verticalIntegral_liCutoffMellin_mul_cpow (α : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    verticalIntegral α (fun v => mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
      (x : ℂ) ^ (-(v + s))) = (liCutoff x : ℂ) := by
  rw [verticalIntegral_comp_add α (fun z => mellinTransform (fun x => (liCutoff x : ℂ)) z *
      (x : ℂ) ^ (-z)) s]
  exact liCutoff_mellin_inversion _ hx

/-- Finite sums of Mellin inversions. -/
private lemma verticalIntegral_sum_liCutoffMellin_mul_cpow {ι : Type*} (I : Finset ι) (α : ℝ)
    (s : ℂ) (c : ι → ℂ)
    (x : ι → ℝ) (hx : ∀ i ∈ I, 0 < x i) :
    verticalIntegral α (fun v => ∑ i ∈ I, c i * (mellinTransform (fun x => (liCutoff x : ℂ))
        (v + s) *
      (x i : ℂ) ^ (-(v + s)))) = ∑ i ∈ I, c i * (liCutoff (x i) : ℂ) := by
  unfold verticalIntegral
  rw [integral_finsetSum I (fun i hi => (integrable_liCutoffMellin_mul_cpow α s
      (hx i hi)).const_mul (c i))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul]
  have := verticalIntegral_liCutoffMellin_mul_cpow α s (hx i hi)
  unfold verticalIntegral at this
  rw [← this]
  ring

/-- The double finite Mellin collapse. -/
lemma verticalIntegral_verticalIntegral_sum_liCutoffMellin {ι : Type*} (I : Finset ι) (α β : ℝ)
    (s : ℂ) (a : ι → ℂ)
    (p q : ι → ℝ) (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ i ∈ I, 0 < q i) :
    verticalIntegral α (fun u => verticalIntegral β (fun v => ∑ i ∈ I, a i *
      (mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) * (p i : ℂ) ^ (-(u + s))) *
      (mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) * (q i : ℂ) ^ (-(v + s))))) =
      ∑ i ∈ I, a i * (liCutoff (p i) : ℂ) * (liCutoff (q i) : ℂ) := by
  have hin : ∀ u : ℂ, verticalIntegral β (fun v => ∑ i ∈ I, a i *
      (mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) * (p i : ℂ) ^ (-(u + s))) *
      (mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) * (q i : ℂ) ^ (-(v + s)))) =
      ∑ i ∈ I, (a i * (liCutoff (q i) : ℂ)) *
        (mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) * (p i : ℂ) ^ (-(u + s))) := by
    intro u
    rw [verticalIntegral_sum_liCutoffMellin_mul_cpow I β s (fun i => a i *
      (mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) * (p i : ℂ) ^ (-(u + s)))) q hq]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hin]
  rw [verticalIntegral_sum_liCutoffMellin_mul_cpow I α s _ p hp]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Collapse of the `s`-line -/

/-- Shorthand for `ℱ₂(F_Li)`. -/
noncomputable def liMajorantFourier (y : ℝ) : ℂ :=
  arithmeticFourier (fun x => (liMajorant x : ℂ)) y

private lemma continuous_liMajorantFourier : Continuous liMajorantFourier := by
  obtain ⟨_, hnn, ⟨f, hf⟩, _, _⟩ := liMajorant_spec
  have hint : Integrable liMajorant := by rw [← hf]; exact f.integrable
  have hcont : Continuous liMajorant := by rw [← hf]; exact f.continuous
  unfold liMajorantFourier arithmeticFourier
  refine continuous_of_dominated (bound := fun t => |liMajorant t|) (fun y => ?_) (fun y => ?_)
    hint.abs (Eventually.of_forall fun t => by fun_prop)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) =
        ((-(2 * Real.pi * t * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma liMajorantFourier_zero_ne_zero : liMajorantFourier 0 ≠
    0 := by
  obtain ⟨_, hnn, ⟨f, hf⟩, hge, _⟩ := liMajorant_spec
  have hint : Integrable liMajorant := by rw [← hf]; exact f.integrable
  unfold liMajorantFourier arithmeticFourier
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  rw [integral_complex_ofReal]
  have hpos : 0 < ∫ x, liMajorant x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hnn x) hint]
    have hsub : Icc (-4 : ℝ) 4 ⊆ Function.support liMajorant := by
      intro x hx
      have : |x| ≤ 4 := abs_le.mpr hx
      have := hge x this
      simp only [Function.mem_support]
      linarith
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc]
    norm_num
  exact_mod_cast hpos.ne'

private lemma exists_pos_liMajorantFourier_ne_zero : ∃ x : ℝ,
    0 < x ∧ liMajorantFourier x ≠ 0 := by
  have hopen : IsOpen {y : ℝ | liMajorantFourier y ≠ 0} :=
    isOpen_ne_fun (continuous_liMajorantFourier) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (liMajorantFourier_zero_ne_zero)
  refine ⟨ε / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

/-- The cosine Mellin kernel is integrable on every line `0 < c < 1`. -/
private lemma integrable_liCosineMellinKernel {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    Integrable (fun y : ℝ => liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I)) := by
  obtain ⟨x, hx, hne⟩ := exists_pos_liMajorantFourier_ne_zero
  have hcm := arithmeticFourier_liMajorant_eq_verticalIntegral x c hx.ne' hc0 hc1
  rw [abs_of_pos hx] at hcm
  have hgi : Integrable (fun y : ℝ => liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
    by_contra hni
    apply hne
    unfold liMajorantFourier
    rw [hcm]
    unfold verticalIntegral
    rw [integral_undef hni, mul_zero]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have heq : (fun y : ℝ => liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I)) = fun y : ℝ =>
      (x : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) *
      (liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
    funext y
    rw [Complex.cpow_neg]
    have : (x : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    field_simp
  rw [heq]
  refine hgi.bdd_mul (c := x ^ c) ?_ ?_
  · exact Continuous.aestronglyMeasurable (Continuous.const_cpow (by fun_prop) (Or.inl hx0))
  · refine Eventually.of_forall fun y => ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp

/-- **Collapse of the `s`-line**: on `Re s = c`, a finite sum of absolutely convergent
`x^{-s}` series against the cosine Mellin kernel integrates to the `ℱ₂(F_Li)` values. -/
lemma verticalIntegral_liCosineMellinKernel_mul_sum_tsum {ι : Type*}
    (Q : Finset ι) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (β : ι → ℕ → ℂ) (x : ι → ℕ → ℝ) (hx : ∀ q ∈ Q, ∀ r, 0 < x q r)
    (hsum : ∀ q ∈ Q, Summable (fun r => ‖β q r‖ * (x q r) ^ (-c))) :
    verticalIntegral c (fun s => liCosineMellinKernel s *
      ∑ q ∈ Q, ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-s)) =
      ∑ q ∈ Q, ∑' r, β q r * liMajorantFourier (x q r) := by
  have hA := integrable_liCosineMellinKernel hc0 hc1
  set A : ℝ → ℂ := fun y => liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I) with hAdef
  have hnorm : ∀ q ∈ Q, ∀ r (y : ℝ), ‖β q r * ((x q r : ℝ) : ℂ) ^
      (-((c : ℂ) + (y : ℂ) * Complex.I))‖ =
      ‖β q r‖ * (x q r) ^ (-c) := by
    intro q hq r y
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx q hq r)]
    simp
  have hterm : ∀ q ∈ Q, ∀ r, Integrable (fun y : ℝ => A y *
      (β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)))) := by
    intro q hq r
    have hx0 : ((x q r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hx q hq r).ne'
    rw [show (fun y : ℝ => A y * (β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)))) =
      fun y : ℝ => (β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) * A y by
      funext y; ring]
    refine hA.bdd_mul (c := ‖β q r‖ * (x q r) ^ (-c)) ?_ ?_
    · exact Continuous.aestronglyMeasurable
        (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx0)))
    · exact Eventually.of_forall fun y => (hnorm q hq r y).le
  have hq : ∀ q ∈ Q, Integrable (fun y : ℝ => A y *
        ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) ∧
      ∫ y : ℝ, A y * ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) =
        (2 * (Real.pi : ℂ)) * ∑' r, β q r * liMajorantFourier (x q r) := by
    intro q hqQ
    have hS := hsum q hqQ
    constructor
    · rw [show (fun y : ℝ => A y *
          ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) = fun y : ℝ =>
          (∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) * A y by
        funext y; ring]
      refine hA.bdd_mul (c := ∑' r, ‖β q r‖ * (x q r) ^ (-c)) ?_ ?_
      · apply Continuous.aestronglyMeasurable
        refine continuous_tsum (fun r => ?_) hS (fun r y => (hnorm q hqQ r y).le)
        have hx0 : ((x q r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hx q hqQ r).ne'
        exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx0))
      · refine Eventually.of_forall fun y => ?_
        refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
        · exact hS.congr fun r => (hnorm q hqQ r y).symm
        · exact tsum_congr fun r => hnorm q hqQ r y
    · have hpt : ∀ y : ℝ, A y *
          ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) =
          ∑' r, A y * (β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
        intro y
        rw [tsum_mul_left]
      simp_rw [hpt]
      rw [← integral_tsum_of_summable_integral_norm (hterm q hqQ)]
      · rw [← tsum_mul_left]
        refine tsum_congr fun r => ?_
        have hcm := arithmeticFourier_liMajorant_eq_verticalIntegral (x q r) c (hx q hqQ r).ne' hc0
            hc1
        rw [abs_of_pos (hx q hqQ r)] at hcm
        unfold liMajorantFourier
        rw [hcm]
        unfold verticalIntegral
        rw [show (fun y : ℝ => A y * (β q r * ((x q r : ℝ) : ℂ) ^
            (-((c : ℂ) + (y : ℂ) * Complex.I)))) = fun y : ℝ => β q r *
            (liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I) *
              ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) by
          funext y; rw [hAdef]; ring]
        rw [integral_const_mul]
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          exact mul_ne_zero two_ne_zero this
        field_simp
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [mul_comm Complex.I]
      · have : (fun r => ∫ y : ℝ, ‖A y * (β q r * ((x q r : ℝ) : ℂ) ^
            (-((c : ℂ) + (y : ℂ) * Complex.I)))‖) =
            fun r => (‖β q r‖ * (x q r) ^ (-c)) * ∫ y : ℝ, ‖A y‖ := by
          funext r
          rw [← integral_const_mul]
          congr 1
          funext y
          rw [norm_mul, hnorm q hqQ r y]
          ring
        rw [this]
        exact hS.mul_right _
  unfold verticalIntegral
  have hpt : ∀ y : ℝ, liCosineMellinKernel ((c : ℂ) + (y : ℂ) * Complex.I) *
      ∑ q ∈ Q, ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) =
      ∑ q ∈ Q, A y * ∑' r, β q r * ((x q r : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y
    rw [Finset.mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum Q (fun q hqQ => (hq q hqQ).1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hqQ => ?_
  rw [(hq q hqQ).2]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-! ### Möbius inversion of the twisted Hecke coefficients -/

private noncomputable def normalizedHeckeArith (h : HolomorphicNewform) : ArithmeticFunction ℝ :=
  ⟨fun n => normalizedHeckeCoeff h n, normalizedHeckeCoeff_zero h⟩

private noncomputable def reciprocalHeckeArith (h : HolomorphicNewform) : ArithmeticFunction ℝ :=
  ⟨fun n => reciprocalHeckeCoeff h n, reciprocalHeckeCoeff_zero h⟩

private lemma isMultiplicative_normalizedHeckeArith
    (h : HolomorphicNewform) :
    (normalizedHeckeArith h).IsMultiplicative := by
  refine ⟨normalizedHeckeCoeff_one h, fun {m n} hmn => ?_⟩
  change normalizedHeckeCoeff h (m * n) = normalizedHeckeCoeff h m * normalizedHeckeCoeff h n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [normalizedHeckeCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff_zero]
  have := ofReal_normalizedHeckeCoeff_mul_of_coprime h hm hn hmn
  exact_mod_cast this

private lemma isMultiplicative_reciprocalHeckeArith (h : HolomorphicNewform) :
    (reciprocalHeckeArith h).IsMultiplicative :=
  ⟨reciprocalHeckeCoeff_one h, fun {_ _} hmn => reciprocalHeckeCoeff_mul h hmn⟩

private lemma arithmeticFunction_mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hj) hp.pos]

private lemma normalizedHeckeArith_mul_reciprocalHeckeArith
    (h : HolomorphicNewform) :
    normalizedHeckeArith h * reciprocalHeckeArith h = 1 := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.IsMultiplicative.mul (isMultiplicative_normalizedHeckeArith h)
        (isMultiplicative_reciprocalHeckeArith h))
    1 ArithmeticFunction.isMultiplicative_one]
  intro p k hp
  rw [arithmeticFunction_mul_apply_prime_pow _ _ hp k]
  have hL : ∀ n : ℕ, normalizedHeckeArith h n = normalizedHeckeCoeff h n := fun _ => rfl
  have hM : ∀ n : ℕ, reciprocalHeckeArith h n = reciprocalHeckeCoeff h n := fun _ => rfl
  simp only [hL, hM]
  rcases k with _ | _ | m
  · simp [normalizedHeckeCoeff_one, reciprocalHeckeCoeff_one]
  · have h1 := reciprocalHeckeCoeff_prime_pow h hp (e := 1) one_ne_zero
    simp only [pow_one, ite_true] at h1
    simp [Finset.sum_range_succ, normalizedHeckeCoeff_one, reciprocalHeckeCoeff_one, h1,
      hp.one_lt.ne']
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range m, normalizedHeckeCoeff h (p ^ j) *
        reciprocalHeckeCoeff h (p ^ (m + 1 + 1 - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j < m := Finset.mem_range.mp hj
      rw [reciprocalHeckeCoeff_prime_pow h hp (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), mul_zero]
    rw [hzero, zero_add]
    have e1 : m + 1 + 1 - m = 2 := by omega
    have e2 : m + 1 + 1 - (m + 1) = 1 := by omega
    have e3 : m + 1 + 1 - (m + 1 + 1) = 0 := by omega
    rw [e1, e2, e3, pow_zero, reciprocalHeckeCoeff_one,
        reciprocalHeckeCoeff_prime_pow h hp (by norm_num),
      reciprocalHeckeCoeff_prime_pow h hp (by norm_num)]
    simp only [ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
    have hk := ofReal_normalizedHeckeCoeff_prime_mul h hp (Nat.one_le_pow (m + 1) p hp.pos)
    have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
    have hdiv : p ^ (m + 1) / p = p ^ m := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    have hmul : p * p ^ (m + 1) = p ^ (m + 1 + 1) := by ring
    rw [ite_eq_left hdvd, hdiv, hmul] at hk
    have hk' : normalizedHeckeCoeff h (p ^ (m + 1 + 1)) =
        normalizedHeckeCoeff h p * normalizedHeckeCoeff h (p ^ (m + 1)) -
          (if p ∣ level h then 0 else 1) * normalizedHeckeCoeff h (p ^ m) := by
      have : ((normalizedHeckeCoeff h (p ^ (m + 1 + 1)) : ℝ) : ℂ) =
          (((normalizedHeckeCoeff h p * normalizedHeckeCoeff h (p ^ (m + 1)) -
          (if p ∣ level h then 0 else 1) * normalizedHeckeCoeff h (p ^ m)) : ℝ) : ℂ) := by
        rw [hk]; push_cast; split_ifs <;> simp
      exact_mod_cast this
    have hne : p ^ (m + 1 + 1) ≠ 1 := by
      have := Nat.one_lt_pow (n := m + 1 + 1) (by omega) hp.one_lt; omega
    rw [ArithmeticFunction.one_apply, ite_eq_right hne, hk']
    split_ifs <;> ring

/-- The twisted coefficients `1_{(n,P)=1} λ_h(n) χ(n) / √n`. -/
noncomputable def twistedHeckeCoeff (g h : HolomorphicNewform) (Δ : ℤ) (n : ℕ) : ℂ :=
  if Nat.Coprime n (badProduct g) then
    ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) / ((Real.sqrt n : ℝ) : ℂ)
  else 0

/-- The twisted coefficients `1_{(n,P)=1} μ_h(n) χ(n) / √n`. -/
private noncomputable def twistedReciprocalHeckeCoeff (g h : HolomorphicNewform) (Δ : ℤ)
    (n : ℕ) : ℂ :=
  if Nat.Coprime n (badProduct g) then
    ((reciprocalHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) / ((Real.sqrt n : ℝ) : ℂ)
  else 0

private lemma sum_twistedHeckeCoeff_mul_twistedReciprocalHeckeCoeff
    (g h : HolomorphicNewform) (Δ : ℤ) {e : ℕ}
    (he : e ≠ 0) :
    ∑ x ∈ e.divisorsAntidiagonal, twistedHeckeCoeff g h Δ x.1 *
        twistedReciprocalHeckeCoeff g h Δ x.2 = if e = 1 then 1 else 0 := by
  have hconv := congrArg (fun F : ArithmeticFunction ℝ => F e)
      (normalizedHeckeArith_mul_reciprocalHeckeArith h)
  simp only [ArithmeticFunction.mul_apply] at hconv
  have hterm : ∀ x ∈ e.divisorsAntidiagonal, twistedHeckeCoeff g h Δ x.1 *
      twistedReciprocalHeckeCoeff g h Δ x.2 =
      (if Nat.Coprime e (badProduct g) then
        quadraticCharacter Δ (e : ℤ) / ((Real.sqrt e : ℝ) : ℂ) else 0) *
        ((normalizedHeckeArith h x.1 * reciprocalHeckeArith h x.2 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hxe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hxe; exact he hxe.symm
    have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hxe; exact he hxe.symm
    unfold twistedHeckeCoeff twistedReciprocalHeckeCoeff
    rw [← hxe]
    simp only [Nat.coprime_mul_iff_left]
    by_cases c1 : Nat.Coprime x.1 (badProduct g) <;> by_cases c2 : Nat.Coprime x.2 (badProduct g)
    · rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨c1, c2⟩,
        quadraticCharacter_natCast_mul Δ h1 h2]
      have hs : Real.sqrt ((x.1 * x.2 : ℕ) : ℝ) = Real.sqrt x.1 * Real.sqrt x.2 := by
        push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
      rw [hs]
      have hs1 : ((Real.sqrt x.1 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < Real.sqrt x.1 := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h1)
        exact_mod_cast this.ne'
      have hs2 : ((Real.sqrt x.2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < Real.sqrt x.2 := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h2)
        exact_mod_cast this.ne'
      simp only [normalizedHeckeArith, reciprocalHeckeArith, ArithmeticFunction.coe_mk]
      push_cast
      field_simp
    · simp [c2]
    · simp [c1]
    · simp [c1, c2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have : ∑ x ∈ e.divisorsAntidiagonal, ((normalizedHeckeArith h x.1 *
      reciprocalHeckeArith h x.2 : ℝ) : ℂ) =
      (((1 : ArithmeticFunction ℝ) e : ℝ) : ℂ) := by
    rw [← hconv]; push_cast; rfl
  rw [this, ArithmeticFunction.one_apply]
  split_ifs with h1 h2 <;> subst_vars <;> simp_all [quadraticCharacter]

/-- **Möbius inversion** for the twisted pair `(twistedHeckeCoeff, twistedReciprocalHeckeCoeff)`. -/
private lemma twistedHeckeCoeff_moebius_inversion
    (g h : HolomorphicNewform) (Δ : ℤ) (H : ℕ → ℂ)
    {m : ℕ} (hm : m ≠ 0) :
    ∑ x ∈ m.divisorsAntidiagonal, twistedHeckeCoeff g h Δ x.1 *
      ∑ y ∈ x.2.divisorsAntidiagonal, twistedReciprocalHeckeCoeff g h Δ y.1 * H y.2 = H m := by
  let Fa : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else twistedHeckeCoeff g h Δ n,
      by simp⟩
  let Ga : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else twistedReciprocalHeckeCoeff g h Δ n, by simp⟩
  let Ha : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else H n, by simp⟩
  have hFG : Fa * Ga = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        ← sum_twistedHeckeCoeff_mul_twistedReciprocalHeckeCoeff g h Δ hn]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hxe; exact hn hxe.symm
    have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hxe; exact hn hxe.symm
    simp [Fa, Ga, h1, h2]
  have key : (Fa * (Ga * Ha)) m = Ha m := by rw [← mul_assoc, hFG, one_mul]
  rw [ArithmeticFunction.mul_apply] at key
  have hHa : Ha m = H m := by simp [Ha, hm]
  rw [hHa] at key
  rw [← key]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hxe; exact hm hxe.symm
  have h2 : x.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hxe; exact hm hxe.symm
  rw [ArithmeticFunction.mul_apply]
  simp only [Fa, ArithmeticFunction.coe_mk, ite_eq_right h1]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hye, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy
  have h3 : y.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hye; exact h2 hye.symm
  have h4 : y.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hye; exact h2 hye.symm
  simp [Ga, Ha, h3, h4]

/-! ### The coefficient identity -/

/-- `λ_h(d₁) λ_h(d₂) G_k(d₁d₂) / (d₁d₂)`. -/
noncomputable def heckeGaussPairCoeff (h : HolomorphicNewform) (k : ℤ) (d1 d2 : ℕ) : ℂ :=
  (normalizedHeckeCoeff h d1 : ℂ) * (normalizedHeckeCoeff h d2 : ℂ) *
    quadraticGauss k (d1 * d2) / ((d1 * d2 : ℕ) : ℂ)

private noncomputable def heckeGaussPairCoeffCoprime (g h : HolomorphicNewform) (k : ℤ)
    (d1 d2 : ℕ) : ℂ :=
  if Nat.Coprime d1 (badProduct g) ∧ Nat.Coprime d2 (badProduct g) then
    heckeGaussPairCoeff h k d1 d2 else 0

private lemma sum_divisorsAntidiagonal_prod {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M)
    {r1 r2 : ℕ} :
    ∑ p ∈ r1.divisorsAntidiagonal, ∑ q ∈ r2.divisorsAntidiagonal, F p.1 q.1 p.2 q.2 =
      ∑ a ∈ r1.divisors, ∑ b ∈ r2.divisors, F a b (r1 / a) (r2 / b) := by
  rw [Nat.sum_divisorsAntidiagonal (fun a d => ∑ q ∈ r2.divisorsAntidiagonal, F a q.1 d q.2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Nat.sum_divisorsAntidiagonal (fun b d => F a b (r1 / a) d)

private lemma gaussResidualCoeff_eq_sum_divisorsAntidiagonal (g h : HolomorphicNewform) (k1 : ℤ)
    {r1 r2 r3 : ℕ}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) :
    gaussResidualCoeff g h k1 r1 r2 r3 =
      ∑ p ∈ r1.divisorsAntidiagonal, ∑ q ∈ r2.divisorsAntidiagonal,
        twistedReciprocalHeckeCoeff g h (frequencyDiscriminant k1) p.1 *
            twistedReciprocalHeckeCoeff g h (frequencyDiscriminant k1) q.1 *
          heckeGaussPairCoeffCoprime g h (k1 * (r3 : ℤ) ^ 2) p.2 q.2 := by
  rw [sum_divisorsAntidiagonal_prod (fun a b d1 d2 =>
    twistedReciprocalHeckeCoeff g h (frequencyDiscriminant k1) a *
      twistedReciprocalHeckeCoeff g h (frequencyDiscriminant k1) b *
        heckeGaussPairCoeffCoprime g h (k1 * (r3 : ℤ) ^ 2) d1 d2)]
  unfold gaussResidualCoeff
  by_cases hc : Nat.Coprime (r1 * r2) (badProduct g)
  · rw [ite_eq_right (by tauto)]
    have hc1 : Nat.Coprime r1 (badProduct g) := Nat.Coprime.coprime_mul_right hc
    have hc2 : Nat.Coprime r2 (badProduct g) := Nat.Coprime.coprime_mul_left hc
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' := Nat.dvd_of_mem_divisors ha
    have hb' := Nat.dvd_of_mem_divisors hb
    have ca : Nat.Coprime a (badProduct g) := Nat.Coprime.coprime_dvd_left ha' hc1
    have cb : Nat.Coprime b (badProduct g) := Nat.Coprime.coprime_dvd_left hb' hc2
    have cda : Nat.Coprime (r1 / a) (badProduct g) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd ha') hc1
    have cdb : Nat.Coprime (r2 / b) (badProduct g) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hb') hc2
    have a0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors ha)
    have b0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hb)
    unfold twistedReciprocalHeckeCoeff heckeGaussPairCoeffCoprime heckeGaussPairCoeff
    rw [ite_eq_left ca, ite_eq_left cb, ite_eq_left ⟨cda, cdb⟩]
    have hs : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt a * Real.sqrt b := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hs]
    have hsa : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero a0)
      exact_mod_cast this.ne'
    have hsb : ((Real.sqrt b : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero b0)
      exact_mod_cast this.ne'
    push_cast
    field_simp
  · rw [ite_eq_left (by tauto)]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' := Nat.dvd_of_mem_divisors ha
    have hb' := Nat.dvd_of_mem_divisors hb
    unfold twistedReciprocalHeckeCoeff heckeGaussPairCoeffCoprime
    by_cases ca : Nat.Coprime a (badProduct g)
    · by_cases cb : Nat.Coprime b (badProduct g)
      · have hn : ¬ (Nat.Coprime (r1 / a) (badProduct g) ∧
            Nat.Coprime (r2 / b) (badProduct g)) := by
          rintro ⟨cda, cdb⟩
          apply hc
          rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb']
          exact Nat.Coprime.mul_left (Nat.Coprime.mul_left ca cda) (Nat.Coprime.mul_left cb cdb)
        rw [ite_eq_right hn, mul_zero]
      · rw [ite_eq_right cb]; simp
    · rw [ite_eq_right ca]; simp

/-- **The coefficient identity**: convolving the residual coefficients with the twisted Hecke
coefficients of the two `L`-factors recovers the Gauss–Euler coefficients. -/
lemma sum_gaussResidualCoeff_mul_twistedHeckeCoeff
    (g h : HolomorphicNewform) (k1 : ℤ)
    {r3 m1 m2 : ℕ} (hr3 : r3 ≠ 0) (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) :
    ∑ x ∈ m1.divisorsAntidiagonal, ∑ y ∈ m2.divisorsAntidiagonal,
      gaussResidualCoeff g h k1 x.2 y.2 r3 * twistedHeckeCoeff g h (frequencyDiscriminant k1) x.1 *
        twistedHeckeCoeff g h (frequencyDiscriminant k1) y.1 =
      if Nat.Coprime (m1 * m2) (badProduct g) then
        heckeGaussPairCoeff h (k1 * (r3 : ℤ) ^ 2) m1 m2 else 0 := by
  set Δ := frequencyDiscriminant k1
  set L := heckeGaussPairCoeffCoprime g h (k1 * (r3 : ℤ) ^ 2)
  have hne : ∀ {m : ℕ} {x : ℕ × ℕ}, m ≠ 0 → x ∈ m.divisorsAntidiagonal → x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    intro m x hm hx
    obtain ⟨hxe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    constructor
    · rintro h0; rw [h0, zero_mul] at hxe; exact hm hxe.symm
    · rintro h0; rw [h0, mul_zero] at hxe; exact hm hxe.symm
  have step : ∑ x ∈ m1.divisorsAntidiagonal, ∑ y ∈ m2.divisorsAntidiagonal,
      gaussResidualCoeff g h k1 x.2 y.2 r3 * twistedHeckeCoeff g h Δ x.1 *
          twistedHeckeCoeff g h Δ y.1 =
      ∑ x ∈ m1.divisorsAntidiagonal, twistedHeckeCoeff g h Δ x.1 * ∑ p ∈ x.2.divisorsAntidiagonal,
        twistedReciprocalHeckeCoeff g h Δ p.1 * (∑ y ∈ m2.divisorsAntidiagonal,
            twistedHeckeCoeff g h Δ y.1 *
          ∑ q ∈ y.2.divisorsAntidiagonal, twistedReciprocalHeckeCoeff g h Δ q.1 * L p.2 q.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 := (hne hm1 hx).2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy2 := (hne hm2 hy).2
    rw [gaussResidualCoeff_eq_sum_divisorsAntidiagonal g h k1 hx2 hy2 hr3]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [step]
  have inner : ∀ d1 : ℕ, ∑ y ∈ m2.divisorsAntidiagonal, twistedHeckeCoeff g h Δ y.1 *
      ∑ q ∈ y.2.divisorsAntidiagonal, twistedReciprocalHeckeCoeff g h Δ q.1 * L d1 q.2 = L d1 m2 :=
    fun d1 => twistedHeckeCoeff_moebius_inversion g h Δ (fun d2 => L d1 d2) hm2
  simp_rw [inner]
  rw [twistedHeckeCoeff_moebius_inversion g h Δ (fun d1 => L d1 m2) hm1]
  simp only [L, heckeGaussPairCoeffCoprime, Nat.coprime_mul_iff_left]

/-! ### Bounds for the residual coefficients -/

/-- The residual coefficients are bounded in `r₃` for fixed `r₁, r₂`. -/
lemma exists_norm_gaussResidualCoeff_le (g h : HolomorphicNewform) (k1 : ℤ) {r1 r2 : ℕ}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r3 : ℕ, ‖gaussResidualCoeff g h k1 r1 r2 r3‖ ≤ K := by
  set Δ := frequencyDiscriminant k1
  refine ⟨∑ p ∈ r1.divisorsAntidiagonal, ∑ q ∈ r2.divisorsAntidiagonal,
    ‖twistedReciprocalHeckeCoeff g h Δ p.1‖ * ‖twistedReciprocalHeckeCoeff g h Δ q.1‖ *
      (2 * (|normalizedHeckeCoeff h p.2| * |normalizedHeckeCoeff h q.2|)), by positivity, ?_⟩
  intro r3
  rcases eq_or_ne r3 0 with rfl | h3
  · simp only [gaussResidualCoeff, true_or, or_true, ite_true, norm_zero]; positivity
  rw [gaussResidualCoeff_eq_sum_divisorsAntidiagonal g h k1 h1 h2 h3]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold heckeGaussPairCoeffCoprime heckeGaussPairCoeff
  split_ifs
  · obtain ⟨hpe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    obtain ⟨hqe, -⟩ := Nat.mem_divisorsAntidiagonal.mp hq
    have hp2 : p.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hpe; exact h1 hpe.symm
    have hq2 : q.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hqe; exact h2 hqe.symm
    have hm : (0 : ℝ) < ((p.2 * q.2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero hp2 hq2)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rw [div_le_iff₀ hm]
    have hg := norm_quadraticGauss_le_two_mul (k1 * (r3 : ℤ) ^ 2) (p.2 * q.2)
    calc |normalizedHeckeCoeff h p.2| * |normalizedHeckeCoeff h q.2| *
          ‖quadraticGauss (k1 * (r3 : ℤ) ^ 2) (p.2 * q.2)‖
        ≤ |normalizedHeckeCoeff h p.2| * |normalizedHeckeCoeff h q.2| *
          (2 * ((p.2 * q.2 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hg
      _ = _ := by ring
  · simp only [norm_zero]; positivity

/-- The residual coefficients against a sequence decaying like `(n + 1)^{-σ}`, `σ > 1`, are
absolutely summable. -/
lemma summable_norm_gaussResidualCoeff_mul (g h : HolomorphicNewform) (k1 : ℤ) {r1 r2 : ℕ}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) {σ : ℝ} (hσ : 1 < σ) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((n : ℝ) + 1) ^ (-σ)) :
    Summable (fun n : ℕ => ‖gaussResidualCoeff g h k1 r1 r2 (n + 1)‖ * ‖c n‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaussResidualCoeff_le g h k1 h1 h2
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    have := (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; ring_nf
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left K)
  exact mul_le_mul (hK _) (hc n) (norm_nonneg _) hK0

/-! ### Finite ranges -/

/-- A series over `ℕ+³` whose terms vanish unless the first two variables are at most `B₁` and
`B₂` is a finite double sum of series in the third variable. -/
lemma tsum_pnat_triple_eq_sum_Icc (f : ℕ → ℕ → ℕ → ℂ) (B1 B2 : ℕ)
    (hz : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → f a b c ≠ 0 → a ≤ B1 ∧ b ≤ B2)
    (hs : ∀ a b : ℕ, Summable (fun n : ℕ => f a b (n + 1))) :
    ∑' r : ℕ+ × ℕ+ × ℕ+, f (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ) =
      ∑ a ∈ Finset.Icc 1 B1, ∑ b ∈ Finset.Icc 1 B2, ∑' n : ℕ, f a b (n + 1) := by
  let piece : ℕ × ℕ → ℕ+ × ℕ+ × ℕ+ → ℂ := fun ab r =>
    if (r.1 : ℕ) = ab.1 ∧ (r.2.1 : ℕ) = ab.2 then f (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ) else 0
  have hpt : (fun r : ℕ+ × ℕ+ × ℕ+ => f (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ)) =
      fun r => ∑ ab ∈ Finset.Icc 1 B1 ×ˢ Finset.Icc 1 B2, piece ab r := by
    funext r
    by_cases hf : f (r.1 : ℕ) (r.2.1 : ℕ) (r.2.2 : ℕ) = 0
    · rw [hf]; symm
      exact Finset.sum_eq_zero fun ab _ => by simp only [piece]; split_ifs <;> simp [hf]
    · obtain ⟨hb1, hb2⟩ := hz _ _ _ r.1.pos r.2.1.pos r.2.2.pos hf
      rw [Finset.sum_eq_single ((r.1 : ℕ), (r.2.1 : ℕ))]
      · simp [piece]
      · intro ab _ hne
        simp only [piece]
        rw [ite_eq_right]
        rintro ⟨e1, e2⟩
        exact hne (Prod.ext e1.symm e2.symm)
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨r.1.pos, hb1⟩, ⟨r.2.1.pos, hb2⟩⟩
  have hpiece : ∀ ab ∈ Finset.Icc 1 B1 ×ˢ Finset.Icc 1 B2,
      HasSum (piece ab) (∑' n : ℕ, f ab.1 ab.2 (n + 1)) := by
    intro ab hab
    simp only [Finset.mem_product, Finset.mem_Icc] at hab
    let a : ℕ+ := ⟨ab.1, by omega⟩
    let b : ℕ+ := ⟨ab.2, by omega⟩
    let e : ℕ → ℕ+ × ℕ+ × ℕ+ := fun n => (a, b, n.succPNat)
    have he : Function.Injective e := by
      intro n m hnm
      simp only [e, Prod.mk.injEq] at hnm
      exact Nat.succPNat_inj.mp hnm.2.2
    have hsupp : ∀ r ∉ Set.range e, piece ab r = 0 := by
      intro r hr
      simp only [piece]
      rw [ite_eq_right]
      rintro ⟨e1, e2⟩
      apply hr
      refine ⟨(r.2.2 : ℕ) - 1, ?_⟩
      simp only [e, a, b]
      refine Prod.ext (PNat.eq e1.symm) (Prod.ext (PNat.eq e2.symm) ?_)
      apply PNat.eq
      simp only [Nat.succPNat_coe]
      have := r.2.2.pos
      omega
    rw [← (he.hasSum_iff hsupp)]
    have hcomp : piece ab ∘ e = fun n => f ab.1 ab.2 (n + 1) := by
      funext n
      simp [piece, e, a, b]
    rw [hcomp]
    exact (hs ab.1 ab.2).hasSum
  have hall := hasSum_sum hpiece
  rw [← hpt] at hall
  rw [hall.tsum_eq, Finset.sum_product]

/-- The coefficient `1_{(n, P_g) = 1} λ_h(n) χ_Δ(n)` of the Li polynomial. -/
noncomputable def liPolynomialCoeff (g h : HolomorphicNewform) (Δ : ℤ) (n : ℕ) : ℂ :=
  if Nat.Coprime n (badProduct g) then
    ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) else 0

private lemma sum_Icc_eq_sum_Icc_of_eq_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ)
    (hab : ∀ n, a < n → n ≤ b → f n = 0) (hba : ∀ n, b < n → n ≤ a → f n = 0) :
    ∑ n ∈ Finset.Icc 1 a, f n = ∑ n ∈ Finset.Icc 1 b, f n := by
  rcases le_total a b with h | h
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun n hn hna => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hn hna
    exact hab n (hna hn.1) hn.2
  · symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun n hn hna => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hn hna
    exact hba n (hna hn.1) hn.2

/-- `P_h(m; L, τ)` as a sum over any range `[1, B]` with `2L ≤ B`. -/
lemma liPolynomialG_eq_sum_Icc (g h : HolomorphicNewform) (m : ℤ) {L : ℝ} (hL : 0 < L)
    (τ : ℝ) (B : ℕ) (hB : 2 * L ≤ B) :
    liPolynomialG g h m L τ = ∑ n ∈ Finset.Icc 1 B,
      liPolynomialCoeff g h m n * (n : ℂ) ^ (-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I) *
        ((liCutoff ((n : ℝ) / L) : ℝ) : ℂ) := by
  unfold liPolynomialG liPolynomial
  have hcong : ∀ n ∈ Finset.Icc 1 ⌊4 * L⌋₊, (if Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I) * ((liCutoff ((n : ℝ) / L) : ℝ) : ℂ)
      else 0) = liPolynomialCoeff g h m n * (n : ℂ) ^ (-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I) *
        ((liCutoff ((n : ℝ) / L) : ℝ) : ℂ) := by
    intro n _
    unfold liPolynomialCoeff
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcong]
  have hz : ∀ n : ℕ, 2 * L ≤ n → liPolynomialCoeff g h m n * (n : ℂ) ^
      (-(1 / 2 : ℂ) - (τ : ℂ) * Complex.I) *
      ((liCutoff ((n : ℝ) / L) : ℝ) : ℂ) = 0 := by
    intro n hn
    rw [liCutoff_eq_zero_of_ge (by rw [le_div_iff₀ hL]; linarith), Complex.ofReal_zero,
      mul_zero]
  apply sum_Icc_eq_sum_Icc_of_eq_zero
  · intro n hn _
    apply hz
    have : (⌊4 * L⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have := Nat.lt_floor_add_one (4 * L)
    linarith
  · intro n hn _
    apply hz
    have : (B : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith

/-- The residual-smoothing coefficient `∑_{r₃} C(k₁;r₁,r₂,r₃) r₃^{-2s}`. -/
noncomputable def gaussResidualDirichlet (g h : HolomorphicNewform) (k1 : ℤ) (r1 r2 : ℕ)
    (s : ℂ) : ℂ :=
  ∑' n : ℕ, gaussResidualCoeff g h k1 r1 r2 (n + 1) / (((n + 1 : ℕ) : ℂ) ^ (2 * s))

end AnalyticRankExpDecay

end
