module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.Deriv.Star

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A single Fourier shell: absolute bounds for the triple vertical integrals

Preliminaries for the bound on one Fourier shell `ℬ_{H₀,R}` of the shifted transfer Mellin
expression (`AnalyticRankExpDecay.Mollifier.FourierShell.Block`). The shell is a finite sum of weighted triple
vertical integrals `∫_{(σ)} ∫_{(ℓ)} ∫_{(ℓ)}`; we bound such a sum in `ℝ≥0∞` by the triple integral
of the absolute values, and the resulting height integral of the majorant
`(1+|τ|)^{-12} (1+|y₁|)^{-12} (1+|y₂|)^{-12} (1+|τ+y₁|)² (1+|τ+y₂|)²` by an explicit constant.
We also record that the numerator seminorm `𝓜₁₂(H)` of a smooth weight supported in `[1/2, 2N]`
is a supremum of a bounded set, and that it is invariant under complex conjugation.

## Main definitions

* `heightMajorant`: the majorant of the height integrand.
* `heightConst`: the product of the three one-variable integrals that bound it.

## Main results

* `enorm_sum_mul_tripleVerticalIntegral_le`: the absolute bound for a finite sum of weighted
  triple vertical integrals.
* `lintegral_heightMajorant_le`: `∫∫∫ K · heightMajorant ≤ K · heightConst`.
* `bddAbove_numeratorSeminorm`: the set defining `numeratorSeminorm H` is bounded above.
* `numeratorSeminorm_conj`, `numeratorSeminorm_nonneg`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-! ### Vertical integrals: absolute bounds -/

private lemma enorm_verticalIntegral_le (σ : ℝ) (F : ℂ → ℂ) :
    ‖verticalIntegral σ F‖ₑ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
      ∫⁻ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ₑ := by
  unfold verticalIntegral
  rw [eNorm_mul]
  refine mul_le_mul' (le_of_eq ?_) (eNorm_integral_le_lintegral_eNorm _)
  have h : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma finset_sum_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ℕ) (f : ℕ → α → ℝ≥0∞) :
    ∑ i ∈ S, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ S, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    calc ∫⁻ x, f a x ∂μ + ∑ i ∈ S, ∫⁻ x, f i x ∂μ
        ≤ ∫⁻ x, f a x ∂μ + ∫⁻ x, ∑ i ∈ S, f i x ∂μ := add_le_add_right ih _
      _ ≤ ∫⁻ x, (f a x + ∑ i ∈ S, f i x) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ x, ∑ i ∈ insert a S, f i x ∂μ := by
          congr 1; funext x; rw [Finset.sum_insert ha]

/-- The absolute bound for a finite sum of weighted triple vertical integrals. -/
lemma enorm_sum_mul_tripleVerticalIntegral_le (σ ℓ : ℝ) (S : Finset ℕ) (a : ℕ → ℂ)
    (G : ℕ → ℂ → ℂ → ℂ → ℂ) :
    ‖∑ t ∈ S, a t * verticalIntegral σ (fun s => verticalIntegral ℓ (fun w1 =>
        verticalIntegral ℓ (fun w2 => G t s w1 w2)))‖ₑ ≤
      ENNReal.ofReal (1 / (2 * Real.pi)) ^ 3 * ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ,
        ∑ t ∈ S, ‖a t‖ₑ * ‖G t ((σ : ℂ) + (τ : ℂ) * Complex.I) ((ℓ : ℂ) + (y1 : ℂ) * Complex.I)
          ((ℓ : ℂ) + (y2 : ℂ) * Complex.I)‖ₑ := by
  set c := ENNReal.ofReal (1 / (2 * Real.pi)) with hcdef
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set g : ℕ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun t τ y1 y2 =>
    ‖G t ((σ : ℂ) + (τ : ℂ) * Complex.I) ((ℓ : ℂ) + (y1 : ℂ) * Complex.I)
      ((ℓ : ℂ) + (y2 : ℂ) * Complex.I)‖ₑ with hg
  have hV : ∀ t, ‖verticalIntegral σ (fun s => verticalIntegral ℓ (fun w1 =>
      verticalIntegral ℓ (fun w2 => G t s w1 w2)))‖ₑ ≤
        c ^ 3 * ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, g t τ y1 y2 := by
    intro t
    calc _ ≤ c * ∫⁻ τ : ℝ, ‖verticalIntegral ℓ (fun w1 => verticalIntegral ℓ (fun w2 =>
          G t ((σ : ℂ) + (τ : ℂ) * Complex.I) w1 w2))‖ₑ := enorm_verticalIntegral_le _ _
      _ ≤ c * ∫⁻ τ : ℝ, c * ∫⁻ y1 : ℝ, ‖verticalIntegral ℓ (fun w2 =>
          G t ((σ : ℂ) + (τ : ℂ) * Complex.I) ((ℓ : ℂ) + (y1 : ℂ) * Complex.I) w2)‖ₑ :=
          mul_le_mul' le_rfl (lintegral_mono fun τ => enorm_verticalIntegral_le _ _)
      _ ≤ c * ∫⁻ τ : ℝ, c * ∫⁻ y1 : ℝ, c * ∫⁻ y2 : ℝ, g t τ y1 y2 :=
          mul_le_mul' le_rfl (lintegral_mono fun τ => mul_le_mul' le_rfl
            (lintegral_mono fun y1 => enorm_verticalIntegral_le _ _))
      _ = c ^ 3 * ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, g t τ y1 y2 := by
          simp_rw [lintegral_const_mul' _ _ hc]
          ring
  calc _ ≤ ∑ t ∈ S, ‖a t * verticalIntegral σ (fun s => verticalIntegral ℓ (fun w1 =>
        verticalIntegral ℓ (fun w2 => G t s w1 w2)))‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ t ∈ S, ‖a t‖ₑ * (c ^ 3 * ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, g t τ y1 y2) := by
        apply Finset.sum_le_sum
        intro t _
        rw [eNorm_mul]
        exact mul_le_mul' le_rfl (hV t)
    _ = c ^ 3 * ∑ t ∈ S, ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, ‖a t‖ₑ * g t τ y1 y2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp_rw [lintegral_const_mul' _ _ eNorm_ne_top]
        ring
    _ ≤ c ^ 3 * ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, ∑ t ∈ S, ‖a t‖ₑ * g t τ y1 y2 := by
        refine mul_le_mul' le_rfl ?_
        refine (finset_sum_lintegral_le S _).trans (lintegral_mono fun τ => ?_)
        refine (finset_sum_lintegral_le S _).trans (lintegral_mono fun y1 => ?_)
        exact finset_sum_lintegral_le S _

/-! ### The height integral -/

private lemma integrable_one_add_abs_zpow (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun u : ℝ => (1 + |u|) ^ (-(k : ℤ))) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (k : ℝ))
    (by rw [Module.finrank_self]; exact_mod_cast (by omega : 1 < k))
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [← Real.rpow_intCast]
  push_cast
  rfl

private lemma lintegral_ofReal_eq {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ u, 0 ≤ f u) :
    ∫⁻ u : ℝ, ENNReal.ofReal (f u) = ENNReal.ofReal (∫ u : ℝ, f u) :=
  (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)).symm

/-- `(1 + |τ + y|)^2 ≤ (1 + |τ|)^2 (1 + |y|)^2`. -/
private lemma one_add_abs_add_sq_le (τ y : ℝ) :
    (1 + |τ + y|) ^ 2 ≤ (1 + |τ|) ^ 2 * (1 + |y|) ^ 2 := by
  have h1 : 1 + |τ + y| ≤ (1 + |τ|) * (1 + |y|) := by
    have := abs_add_le τ y
    nlinarith [abs_nonneg τ, abs_nonneg y]
  have h0 : 0 ≤ 1 + |τ + y| := by positivity
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 h1 2

/-- The majorant `(1+|τ|)^{-12} (1+|y₁|)^{-12} (1+|y₂|)^{-12} (1+|τ+y₁|)² (1+|τ+y₂|)²` of the
height integrand of one Fourier shell. -/
noncomputable def heightMajorant (τ y1 y2 : ℝ) : ℝ :=
  (1 + |τ|) ^ (-12 : ℤ) * (1 + |y1|) ^ (-12 : ℤ) * (1 + |y2|) ^ (-12 : ℤ) *
    ((1 + |τ + y1|) ^ 2 * (1 + |τ + y2|) ^ 2)

private lemma heightMajorant_le (τ y1 y2 : ℝ) :
    heightMajorant τ y1 y2 ≤
      (1 + |τ|) ^ (-(8 : ℕ) : ℤ) * ((1 + |y1|) ^ (-(10 : ℕ) : ℤ) *
        (1 + |y2|) ^ (-(10 : ℕ) : ℤ)) := by
  unfold heightMajorant
  have a1 := one_add_abs_add_sq_le τ y1
  have a2 := one_add_abs_add_sq_le τ y2
  have hτ : 0 < 1 + |τ| := by positivity
  have hy1 : 0 < 1 + |y1| := by positivity
  have hy2 : 0 < 1 + |y2| := by positivity
  have hP : 0 ≤ (1 + |τ|) ^ (-12 : ℤ) * (1 + |y1|) ^ (-12 : ℤ) * (1 + |y2|) ^ (-12 : ℤ) := by
    positivity
  calc _ ≤ (1 + |τ|) ^ (-12 : ℤ) * (1 + |y1|) ^ (-12 : ℤ) * (1 + |y2|) ^ (-12 : ℤ) *
        (((1 + |τ|) ^ 2 * (1 + |y1|) ^ 2) * ((1 + |τ|) ^ 2 * (1 + |y2|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by positivity) (by positivity)) hP
    _ = _ := by
        have e1 : (1 + |τ|) ^ (-12 : ℤ) * ((1 + |τ|) ^ 2 * (1 + |τ|) ^ 2) =
            (1 + |τ|) ^ (-(8 : ℕ) : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hτ.ne', ← zpow_add₀ hτ.ne']
          norm_num
        have e2 : (1 + |y1|) ^ (-12 : ℤ) * (1 + |y1|) ^ 2 = (1 + |y1|) ^ (-(10 : ℕ) : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hy1.ne']
          norm_num
        have e3 : (1 + |y2|) ^ (-12 : ℤ) * (1 + |y2|) ^ 2 = (1 + |y2|) ^ (-(10 : ℕ) : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hy2.ne']
          norm_num
        rw [← e1, ← e2, ← e3]
        ring

/-- The constant `(∫ (1+|u|)^{-8}) (∫ (1+|u|)^{-10})²` bounding the height integral of
`heightMajorant`. -/
noncomputable def heightConst : ℝ :=
  (∫ u : ℝ, (1 + |u|) ^ (-(8 : ℕ) : ℤ)) * ((∫ u : ℝ, (1 + |u|) ^ (-(10 : ℕ) : ℤ)) *
    (∫ u : ℝ, (1 + |u|) ^ (-(10 : ℕ) : ℤ)))

lemma heightConst_nonneg : 0 ≤ heightConst := by
  unfold heightConst
  have h : ∀ k : ℕ, 0 ≤ ∫ u : ℝ, (1 + |u|) ^ (-(k : ℕ) : ℤ) := fun k =>
    integral_nonneg fun u => by positivity
  exact mul_nonneg (h 8) (mul_nonneg (h 10) (h 10))

/-- The height integral: `∫∫∫ K · heightMajorant τ y₁ y₂ ≤ K · heightConst` for `K ≥ 0`. -/
lemma lintegral_heightMajorant_le (K : ℝ) (hK : 0 ≤ K) :
    ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ, ENNReal.ofReal (K * heightMajorant τ y1 y2) ≤
      ENNReal.ofReal (K * heightConst) := by
  set e : ℕ → ℝ → ℝ := fun k u => (1 + |u|) ^ (-(k : ℕ) : ℤ) with he
  have he0 : ∀ k u, 0 ≤ e k u := fun k u => by rw [he]; positivity
  have hI : ∀ k : ℕ, 2 ≤ k → ∫⁻ u : ℝ, ENNReal.ofReal (e k u) = ENNReal.ofReal (∫ u, e k u) :=
    fun k hk => lintegral_ofReal_eq (integrable_one_add_abs_zpow k hk) (he0 k)
  set I8 : ℝ := ∫ u, e 8 u with hI8
  set I10 : ℝ := ∫ u, e 10 u with hI10
  have hA : ∀ τ y1 : ℝ, ∫⁻ y2 : ℝ, ENNReal.ofReal (K * e 8 τ) *
      (ENNReal.ofReal (e 10 y1) * ENNReal.ofReal (e 10 y2)) =
      ENNReal.ofReal (K * e 8 τ) * (ENNReal.ofReal (e 10 y1) * ENNReal.ofReal I10) := by
    intro τ y1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI 10 (by norm_num)]
  have hB : ∀ τ : ℝ, ∫⁻ y1 : ℝ, ENNReal.ofReal (K * e 8 τ) *
      (ENNReal.ofReal (e 10 y1) * ENNReal.ofReal I10) =
      ENNReal.ofReal (K * e 8 τ) * (ENNReal.ofReal I10 * ENNReal.ofReal I10) := by
    intro τ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hI 10 (by norm_num)]
  have hC : ∫⁻ τ : ℝ, ENNReal.ofReal (K * e 8 τ) * (ENNReal.ofReal I10 * ENNReal.ofReal I10) =
      ENNReal.ofReal (K * I8) * (ENNReal.ofReal I10 * ENNReal.ofReal I10) := by
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
    congr 1
    rw [show (fun τ => ENNReal.ofReal (K * e 8 τ)) = fun τ => ENNReal.ofReal K *
        ENNReal.ofReal (e 8 τ) from funext fun τ => ENNReal.ofReal_mul hK,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI 8 (by norm_num),
      ← ENNReal.ofReal_mul hK]
  have h8 : 0 ≤ I8 := integral_nonneg (he0 8)
  have h10 : 0 ≤ I10 := integral_nonneg (he0 10)
  calc _ ≤ ∫⁻ τ : ℝ, ∫⁻ y1 : ℝ, ∫⁻ y2 : ℝ,
        ENNReal.ofReal (K * e 8 τ) * (ENNReal.ofReal (e 10 y1) * ENNReal.ofReal (e 10 y2)) := by
        refine lintegral_mono fun τ => lintegral_mono fun y1 => lintegral_mono fun y2 => ?_
        rw [← ENNReal.ofReal_mul (he0 10 y1), ← ENNReal.ofReal_mul (mul_nonneg hK (he0 8 τ))]
        apply ENNReal.ofReal_le_ofReal
        have := heightMajorant_le τ y1 y2
        calc K * heightMajorant τ y1 y2 ≤ K * (e 8 τ * (e 10 y1 * e 10 y2)) :=
              mul_le_mul_of_nonneg_left this hK
          _ = _ := by ring
    _ = ENNReal.ofReal (K * I8) * (ENNReal.ofReal I10 * ENNReal.ofReal I10) := by
        simp_rw [hA, hB, hC]
    _ = ENNReal.ofReal (K * heightConst) := by
        rw [← ENNReal.ofReal_mul h10, ← ENNReal.ofReal_mul (mul_nonneg hK h8)]
        congr 1
        unfold heightConst
        rw [hI8, hI10, he]
        ring

/-! ### Numerator weights: finiteness of the seminorm and conjugation -/

private lemma logDeriv_iterate_eq_zero {H : ℝ → ℂ} {a b : ℝ}
    (hH : ∀ x : ℝ, x ∉ Icc a b → H x = 0) (m : ℕ) :
    ∀ x : ℝ, x ∉ Icc a b → (logarithmicDerivative^[m] H) x = 0 := by
  induction m with
  | zero => simpa using hH
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    change (x : ℂ) * deriv (logarithmicDerivative^[m] H) x = 0
    have hev : (logarithmicDerivative^[m] H) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact ih y hy
    rw [hev.deriv_eq, deriv_const, mul_zero]

/-- The set defining `numeratorSeminorm H` is bounded above when `H` is smooth and supported in
`[1/2, 2N]`. -/
lemma bddAbove_numeratorSeminorm {H : ℝ → ℂ} {N : ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hs : ∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) (2 * N) → H x = 0) :
    BddAbove {a : ℝ | ∃ m : ℕ, m ≤ 12 ∧ ∃ x : ℝ, 0 < x ∧
      a = ‖(logarithmicDerivative^[m] H) x‖} := by
  have hb : ∀ m : ℕ, ∃ B : ℝ, ∀ x, ‖(logarithmicDerivative^[m] H) x‖ ≤ B := by
    intro m
    have hc : Continuous (logarithmicDerivative^[m] H) :=
      (LogJet.logarithmicDerivative_iterate_contDiff hH m).continuous
    have hcs : HasCompactSupport (logarithmicDerivative^[m] H) :=
      HasCompactSupport.intro isCompact_Icc (logDeriv_iterate_eq_zero hs m)
    exact hc.bounded_above_of_compact_support hcs
  choose B hB using hb
  refine ⟨∑ m ∈ Finset.range 13, |B m|, ?_⟩
  rintro a ⟨m, hm, x, _, rfl⟩
  calc ‖(logarithmicDerivative^[m] H) x‖ ≤ |B m| := (hB m x).trans (le_abs_self _)
    _ ≤ ∑ m ∈ Finset.range 13, |B m| :=
        Finset.single_le_sum (f := fun m => |B m|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))

private lemma logDeriv_conj (G : ℝ → ℂ) :
    logarithmicDerivative (fun x => (starRingEnd ℂ) (G x)) =
      fun x => (starRingEnd ℂ) (logarithmicDerivative G x) := by
  funext x
  unfold logarithmicDerivative
  simp only [starRingEnd_apply]
  rw [deriv.star]
  simp [Complex.conj_ofReal, mul_comm]

private lemma logDeriv_iterate_conj (H : ℝ → ℂ) (m : ℕ) :
    (logarithmicDerivative^[m] (fun x => (starRingEnd ℂ) (H x))) =
      fun x => (starRingEnd ℂ) ((logarithmicDerivative^[m] H) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, logDeriv_conj]

lemma numeratorSeminorm_conj (H : ℝ → ℂ) :
    numeratorSeminorm (fun x => (starRingEnd ℂ) (H x)) = numeratorSeminorm H := by
  unfold numeratorSeminorm
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, logDeriv_iterate_conj, Complex.norm_conj]

lemma numeratorSeminorm_nonneg (H : ℝ → ℂ) : 0 ≤ numeratorSeminorm H := by
  unfold numeratorSeminorm
  apply Real.sSup_nonneg
  rintro a ⟨m, _, x, _, rfl⟩
  exact norm_nonneg _


end AnalyticRankExpDecay

end
