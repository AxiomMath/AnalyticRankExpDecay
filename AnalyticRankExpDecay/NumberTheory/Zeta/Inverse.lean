module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Analysis.ODE.Gronwall

import PrimeNumberTheoremAnd.StrongPNT
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

/-!
# The reciprocal of `ζ` near the line `Re s = 1` (Titchmarsh, Theorem 3.11)

There is an absolute `b > 0` such that, for `|t| ≥ 1` and `σ ≥ 1 - b / log (3 + |t|)`,
`ζ(σ+it) ≠ 0` and `|1/ζ(σ+it)| ≪ log (3 + |t|)`.

The ingredients come from PrimeNumberTheoremAnd (`PrimeNumberTheoremAnd/StrongPNT.lean`): the
zero-free region `ZeroInequalitySpec` with its constant `E` and `δ_t = DeltaT t = E / log |t|`,
the local partial-fraction bounds `SumBoundI`,
`SumBoundII` (`ζ'/ζ(z) = ∑_{ρ ∈ 𝒵_t} m_ρ/(z-ρ) + O(log |t|)`), the gap `GapSize`
(`|z - ρ| ≥ δ_t/6`), `ShiftZeroBound`, `ZetaNear1BndExact` and `norm_zeta_strict_mono_ofReal`.

Proof (Titchmarsh §3.11), for `|t| ≥ 3`:
* `ζ'/ζ(σ+it) ≪ log |t|` for `1 - δ_t/3 ≤ σ ≤ 1 + δ_t`: compare the partial-fraction sums at
  `z = σ+it` and `s₁ = 1+δ_t+it`; each difference `m_ρ (s₁-z)/((z-ρ)(s₁-ρ))` is at most
  `12 m_ρ Re 1/(s₁-ρ)` by the gap, and `∑ m_ρ Re 1/(s₁-ρ) ≤ |ζ'/ζ(s₁)| + O(log|t|) ≪ log |t|`.
* Gronwall's inequality for `v ↦ 1/ζ(1+δ_t-v+it)` turns this into
  `|1/ζ(σ+it)| ≤ e^{4KE/3} |1/ζ(1+δ_t+it)|`, and `|1/ζ(s)| ≤ ζ(Re s) ≪ 1/δ_t ≪ log |t|` for
  `Re s > 1` (Möbius series).
For `1 ≤ |t| ≤ 3` compactness and `ζ ≠ 0` on `Re s ≥ 1` give the zero-free margin and the bound.

## Main results

* `exists_riemannZeta_ne_zero_inv_uniformBound`: the zero-free region and the reciprocal bound.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., revised by D. R.
  Heath-Brown, Oxford University Press, Oxford, 1986, §3.11.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace AnalyticRankExpDecay

section

open Complex

lemma norm_eq_re_of_nonneg {w : ℂ} (hw : 0 ≤ w) : ‖w‖ = w.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp hw
  rw [Complex.norm_eq_sqrt_sq_add_sq, ← h2]
  simp [Real.sqrt_sq h1]

lemma norm_inv_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hσ : 1 < ((s.re : ℂ)).re := by simpa using hs
  have h1 : riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_one_mul_Lseries_moebius hs
  rw [inv_eq_of_mul_eq_one_right h1, ← LSeries_one_eq_riemannZeta hσ]
  have hsum1 : Summable fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).norm
  have hsum2 : Summable fun n => ‖LSeries.term 1 (s.re : ℂ) n‖ :=
    (LSeriesSummable_one_iff.mpr hσ).norm
  have hnn : 0 ≤ LSeries 1 (s.re : ℂ) :=
    tsum_nonneg fun n => LSeries.term_nonneg (by simp) _
  calc ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsum1
    _ ≤ ∑' n, ‖LSeries.term 1 (s.re : ℂ) n‖ := by
        refine hsum1.tsum_le_tsum (fun n => ?_) hsum2
        refine (LSeries.norm_term_le (g := 1) s ?_).trans (le_of_eq ?_)
        · show ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ ‖(1 : ℕ → ℂ) n‖
          have := ArithmeticFunction.abs_moebius_le_one (n := n)
          simp only [Pi.one_apply, norm_one, Complex.norm_intCast]
          exact_mod_cast this
        · simp [LSeries.norm_term_eq]
    _ = ‖LSeries 1 (s.re : ℂ)‖ := by
        rw [norm_eq_re_of_nonneg hnn, LSeries, Complex.re_tsum (LSeriesSummable_one_iff.mpr hσ)]
        congr 1; funext n
        exact (norm_eq_re_of_nonneg (LSeries.term_nonneg (by simp) _))

private lemma logDeriv_zeta_real_norm {x : ℝ} (hx : 1 < x) :
    ‖deriv riemannZeta (x : ℂ) / riemannZeta x‖ =
      -(deriv riemannZeta (x : ℂ) / riemannZeta x).re := by
  have hx' : 1 < ((x : ℂ)).re := by simpa using hx
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hx'
  have hnn : 0 ≤ LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x :=
    tsum_nonneg fun n => LSeries.term_nonneg (by simp [ArithmeticFunction.vonMangoldt_nonneg]) _
  rw [h, neg_div] at hnn
  rw [← norm_neg, norm_eq_re_of_nonneg hnn, neg_re]

private lemma one_le_log_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- `ζ` has no zero `z` with `Im z = t`, `|t| ≥ 3`, `1 - δ_t/3 ≤ Re z ≤ 3/2`. -/
private lemma zeta_ne_zero_strip {t : ℝ} (ht : 3 ≤ |t|) {z : ℂ} (hzt : z.im = t)
    (hz : z.re ∈ Set.Icc (1 - DeltaT t / 3) (3 / 2)) : riemannZeta z ≠ 0 := by
  intro h0
  have hδ : DeltaT t < 1 / 9 := DeltaRange t (by linarith)
  have hδpos : 0 < DeltaT t := div_pos EinIoo.1 (Real.log_pos (by linarith))
  have hmem : z ∈ ZeroWindow t := by
    refine ⟨h0, ?_⟩
    have e : z - (3 / 2 + I * t) = ((z.re - 3 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzt]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have := GapSize t ht z hz z hmem
  simp only [sub_self, norm_zero] at this
  linarith

/-- The logarithmic derivative bound `ζ'/ζ(z) ≪ log |t|` (Titchmarsh, §3.11) on
`1 - δ_t/3 ≤ Re z ≤ 1 + δ_t`, `Im z = t`, `|t| ≥ 3`. -/
private lemma logDeriv_zeta_bound :
    ∃ K > 0, ∀ t : ℝ, 3 ≤ |t| → ∀ z : ℂ, z.im = t →
      z.re ∈ Set.Icc (1 - DeltaT t / 3) (1 + DeltaT t) →
      ‖deriv riemannZeta z / riemannZeta z‖ ≤ K * Real.log |t| := by
  obtain ⟨C1, hC1, hS1⟩ := SumBoundI
  obtain ⟨C2, hC2, hS2⟩ := SumBoundII
  obtain ⟨A, hA, hSZ⟩ := ShiftZeroBound
  obtain ⟨hE0, hE1⟩ := EinIoo
  refine ⟨C2 + 13 * C1 + 13 / E + 13 * A, by positivity, ?_⟩
  intro t ht z hzt hz
  have ht2 : |t| ≥ 2 := by linarith
  have hL1 : 1 ≤ Real.log |t| := one_le_log_three_le ht
  set L := Real.log |t| with hL
  set δ := DeltaT t with hδ
  have hδpos : 0 < δ := div_pos hE0 (by linarith)
  have hδlt : δ < 1 / 9 := DeltaRange t ht2
  have hδL : 1 / δ = L / E := by
    rw [hδ, DeltaT, hL]; field_simp
  have fin := ZeroWindowFinite ht2
  set W := fin.toFinset with hW
  set S : ℂ → ℂ := fun w => ∑ ρ ∈ W, (analyticOrderNatAt riemannZeta ρ : ℂ) / (w - ρ) with hS
  set s1 : ℂ := 1 + δ + I * t with hs1
  have h1 : ‖deriv riemannZeta s1 / riemannZeta s1 - S s1‖ ≤ C1 * L :=
    hS1 δ ⟨hδpos, by linarith⟩ t ht2 fin
  have h2 : ‖deriv riemannZeta z / riemannZeta z - S z‖ ≤ C2 * L :=
    hS2 t ht2 z hzt.symm ⟨hz.1, by linarith [hz.2]⟩ fin
  have h3 : ‖deriv riemannZeta s1 / riemannZeta s1‖ ≤ 1 / δ + A := by
    have := dlog_riemannZeta_bdd_on_vertical_lines_generalized (1 + δ) (1 + δ) t
      (by linarith) le_rfl
    have e : (((1 + δ : ℝ) : ℂ) + t * I) = s1 := by rw [hs1]; push_cast; ring
    rw [e, neg_div, norm_neg] at this
    refine this.trans ?_
    rw [logDeriv_zeta_real_norm (by linarith)]
    have := hSZ δ ⟨hδpos, by linarith⟩
    push_cast
    linarith
  have hgap : ∀ ρ ∈ W, δ / 6 ≤ ‖z - ρ‖ := fun ρ hρ =>
    GapSize t ht z ⟨hz.1, by linarith [hz.2]⟩ ρ (fin.mem_toFinset.mp hρ)
  have hre : ∀ ρ ∈ W, ρ.re < 1 := by
    intro ρ hρ
    have h0 : riemannZeta ρ = 0 := (fin.mem_toFinset.mp hρ).1
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) h0
  have hs1z : ‖s1 - z‖ ≤ 4 * δ / 3 := by
    have e : s1 - z = ((1 + δ - z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs1, hzt]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have hterm : ∀ ρ ∈ W, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ) -
      (analyticOrderNatAt riemannZeta ρ : ℂ) / (s1 - ρ)‖ ≤
      12 * ((analyticOrderNatAt riemannZeta ρ : ℂ) / (s1 - ρ)).re := by
    intro ρ hρ
    set m : ℝ := (analyticOrderNatAt riemannZeta ρ : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmC : (analyticOrderNatAt riemannZeta ρ : ℂ) = (m : ℂ) := by simp [hm]
    rw [hmC]
    set a := z - ρ with ha
    set b := s1 - ρ with hb
    have hapos : δ / 6 ≤ ‖a‖ := hgap ρ hρ
    have hbre : δ < b.re := by
      have := hre ρ hρ
      simp only [hb, hs1, sub_re, add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
      linarith
    have hbn : b.re ≤ ‖b‖ := Complex.re_le_norm b
    have ha0 : 0 < ‖a‖ := by linarith
    have hb0 : 0 < ‖b‖ := by linarith
    have hba : b - a = s1 - z := by rw [ha, hb]; ring
    have hbnorm : ‖b‖ ≤ 9 * ‖a‖ := by
      have : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
        simpa using norm_add_le (b - a) a
      rw [hba] at this
      linarith
    have ha0' : a ≠ 0 := norm_pos_iff.mp ha0
    have hb0' : b ≠ 0 := norm_pos_iff.mp hb0
    have e : (m : ℂ) / a - (m : ℂ) / b = (m : ℂ) * (b - a) / (a * b) := by
      field_simp
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0,
      hba]
    have hre_eq : ((m : ℂ) / b).re = m * b.re / ‖b‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      simp
    rw [hre_eq]
    rw [div_le_iff₀ (by positivity)]
    have key : m * ‖s1 - z‖ * ‖b‖ ≤ 12 * m * δ * ‖a‖ := by
      have h1' : m * ‖s1 - z‖ ≤ m * (4 * δ / 3) := mul_le_mul_of_nonneg_left hs1z hm0
      have h2' : m * ‖s1 - z‖ * ‖b‖ ≤ m * (4 * δ / 3) * (9 * ‖a‖) :=
        mul_le_mul h1' hbnorm hb0.le (by positivity)
      linarith
    have : 12 * (m * b.re / ‖b‖ ^ 2) * (‖a‖ * ‖b‖) = 12 * m * b.re * ‖a‖ / ‖b‖ := by
      field_simp
    rw [this, le_div_iff₀ hb0]
    have : 12 * m * δ * ‖a‖ ≤ 12 * m * b.re * ‖a‖ := by
      have := mul_le_mul_of_nonneg_left hbre.le (by positivity : 0 ≤ 12 * m)
      nlinarith
    nlinarith
  have hdiff : ‖S z - S s1‖ ≤ 12 * (S s1).re := by
    have e : S z - S s1 = ∑ ρ ∈ W, ((analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ) -
        (analyticOrderNatAt riemannZeta ρ : ℂ) / (s1 - ρ)) := by
      simp only [hS, Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    simp only [hS, Complex.re_sum, Finset.mul_sum]
  have hSs1 : ‖S s1‖ ≤ C1 * L + (1 / δ + A) := by
    have : ‖S s1‖ ≤ ‖S s1 - deriv riemannZeta s1 / riemannZeta s1‖ +
        ‖deriv riemannZeta s1 / riemannZeta s1‖ := by
      simpa using norm_add_le (S s1 - deriv riemannZeta s1 / riemannZeta s1)
        (deriv riemannZeta s1 / riemannZeta s1)
    rw [norm_sub_rev] at this
    linarith
  have hreS : (S s1).re ≤ ‖S s1‖ := Complex.re_le_norm _
  have htri : ‖deriv riemannZeta z / riemannZeta z‖ ≤
      ‖deriv riemannZeta z / riemannZeta z - S z‖ + ‖S z - S s1‖ + ‖S s1‖ := by
    have := norm_add₃_le (a := deriv riemannZeta z / riemannZeta z - S z) (b := S z - S s1)
      (c := S s1)
    simpa using this
  rw [hδL] at hSs1
  have hAL : A ≤ A * L := le_mul_of_one_le_right (by linarith) hL1
  have : L / E = (1 / E) * L := by ring
  rw [this] at hSs1
  have e2 : (C2 + 13 * C1 + 13 / E + 13 * A) * L =
      C2 * L + 13 * (C1 * L) + 13 * ((1 / E) * L) + 13 * (A * L) := by ring
  rw [e2]
  linarith

/-- Gronwall step: integrating `ζ'/ζ ≪ log |t|` leftwards from `1 + δ_t`. -/
private lemma inv_zeta_gronwall {K : ℝ}
    (hLD : ∀ t : ℝ, 3 ≤ |t| → ∀ z : ℂ, z.im = t →
      z.re ∈ Set.Icc (1 - DeltaT t / 3) (1 + DeltaT t) →
      ‖deriv riemannZeta z / riemannZeta z‖ ≤ K * Real.log |t|)
    {t : ℝ} (ht : 3 ≤ |t|) {σ : ℝ} (hσ : σ ∈ Set.Icc (1 - DeltaT t / 3) (1 + DeltaT t)) :
    ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ≤
      ‖(riemannZeta (((1 + DeltaT t : ℝ) : ℂ) + t * I))⁻¹‖ *
        Real.exp (K * Real.log |t| * (1 + DeltaT t - σ)) := by
  set δ := DeltaT t with hδ
  have hδlt : δ < 1 / 9 := DeltaRange t (by linarith)
  set w : ℝ → ℂ := fun v => ((1 + δ - v : ℝ) : ℂ) + t * I with hw
  have hwre : ∀ v, (w v).re = 1 + δ - v := by intro v; simp [hw]
  have hwim : ∀ v, (w v).im = t := by intro v; simp [hw]
  set b := 1 + δ - σ with hb
  have hb0 : 0 ≤ b := by linarith [hσ.2]
  have hwin : ∀ v ∈ Set.Icc 0 b, (w v).re ∈ Set.Icc (1 - δ / 3) (1 + δ) := by
    intro v hv; rw [hwre]; constructor <;> linarith [hv.1, hv.2, hσ.1]
  have hne : ∀ v ∈ Set.Icc 0 b, riemannZeta (w v) ≠ 0 := by
    intro v hv
    exact zeta_ne_zero_strip ht (hwim v) ⟨(hwin v hv).1, by linarith [(hwin v hv).2]⟩
  have hne1 : ∀ v, w v ≠ 1 := by
    intro v h
    have := congrArg Complex.im h
    rw [hwim, Complex.one_im] at this
    rw [this] at ht; norm_num at ht
  set f : ℝ → ℂ := fun v => (riemannZeta (w v))⁻¹ with hf
  set f' : ℝ → ℂ := fun v => -(deriv riemannZeta (w v) * (-1 : ℂ)) / (riemannZeta (w v)) ^ 2
    with hf'
  have hderiv : ∀ v ∈ Set.Icc 0 b, HasDerivAt f (f' v) v := by
    intro v hv
    have hw' : HasDerivAt w (-1 : ℂ) v := by
      have h1 : HasDerivAt (fun x : ℝ => (1 + δ - x : ℝ)) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 + δ)
      have h2 := h1.ofReal_comp
      simpa [hw] using h2.add_const ((t : ℂ) * I)
    have hz : HasDerivAt riemannZeta (deriv riemannZeta (w v)) (w v) :=
      (differentiableAt_riemannZeta (hne1 v)).hasDerivAt
    have hc := hz.comp v hw'
    exact hc.inv (hne v hv)
  have hcont : ContinuousOn f (Set.Icc 0 b) := fun v hv =>
    (hderiv v hv).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ Set.Ico 0 b, ‖f' v‖ ≤ (K * Real.log |t|) * ‖f v‖ + 0 := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 b := Set.Ico_subset_Icc_self hv
    have e : f' v = (deriv riemannZeta (w v) / riemannZeta (w v)) * f v := by
      simp only [hf', hf]
      field_simp [hne v hv']
    rw [e, norm_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hLD t ht (w v) (hwim v) (hwin v hv')) (norm_nonneg _)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun v hv => (hderiv v (Set.Ico_subset_Icc_self hv)).hasDerivWithinAt) le_rfl hbound
    b ⟨hb0, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hg
  have e1 : f b = (riemannZeta ((σ : ℂ) + t * I))⁻¹ := by
    simp only [hf, hw, hb]; congr 3; push_cast; ring
  have e0 : f 0 = (riemannZeta (((1 + δ : ℝ) : ℂ) + t * I))⁻¹ := by
    simp [hf, hw]
  rw [e1, e0] at hg
  linarith [hg]

/-- The heights `1 ≤ |t| ≤ 3`. -/
private def smallHeights : Set ℝ := {y : ℝ | 1 ≤ |y| ∧ |y| ≤ 3}

private lemma isCompact_smallHeights : IsCompact smallHeights := by
  have hcl : IsClosed smallHeights :=
    (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  refine (isCompact_Icc (a := -3) (b := 3)).of_isClosed_subset hcl ?_
  intro y hy
  exact abs_le.mp hy.2

private lemma zeta_continuousOn_heights (s : Set ℝ) :
    ContinuousOn riemannZeta (s ×ℂ smallHeights) := by
  intro z hz
  refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
  intro h
  have him : z.im ∈ smallHeights := hz.2
  rw [h] at him
  have := him.1
  simp at this
  linarith

/-- Compactness at bounded height: for `1 ≤ |t| ≤ 3` there is `ε > 0` with `ζ(σ+it) ≠ 0` and
`|1/ζ(σ+it)| ≤ M` for `σ ≥ 1 - ε`. -/
private lemma small_height_bound :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ σ t : ℝ, 1 ≤ |t| → |t| ≤ 3 → 1 - ε ≤ σ →
      riemannZeta ((σ : ℂ) + t * I) ≠ 0 ∧ ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ≤ M := by
  set K0 : Set ℂ := Set.Icc (1 / 2 : ℝ) 2 ×ℂ smallHeights with hK0
  have hK0c : IsCompact K0 := isCompact_Icc.reProdIm isCompact_smallHeights
  set Z : Set ℂ := K0 ∩ riemannZeta ⁻¹' {0} with hZ
  have hZcl : IsClosed Z :=
    (zeta_continuousOn_heights _).preimage_isClosed_of_isClosed hK0c.isClosed isClosed_singleton
  have hZc : IsCompact Z := hK0c.of_isClosed_subset hZcl Set.inter_subset_left
  -- a margin `ε` to the left of `Re s = 1` free of zeros in `K0`
  obtain ⟨ε, hε, hε2, hfree⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ z ∈ Z, z.re < 1 - ε := by
    rcases Z.eq_empty_or_nonempty with hE | hne
    · exact ⟨1 / 2, by norm_num, le_rfl, fun z hz => by simp [hE] at hz⟩
    · obtain ⟨z0, hz0, hmax⟩ := hZc.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have hz0re : z0.re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz0.2
      refine ⟨min (1 / 2) ((1 - z0.re) / 2), lt_min (by norm_num) (by linarith),
        min_le_left _ _, fun z hz => ?_⟩
      have := hmax hz
      have h2 : min (1 / 2) ((1 - z0.re) / 2) ≤ (1 - z0.re) / 2 := min_le_right _ _
      simp only [Set.mem_ofPred_eq] at this
      linarith
  have hnz : ∀ σ t : ℝ, 1 ≤ |t| → |t| ≤ 3 → 1 - ε ≤ σ →
      riemannZeta ((σ : ℂ) + t * I) ≠ 0 := by
    intro σ t ht1 ht3 hσ h0
    by_cases h1 : 1 ≤ σ
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1) h0
    · have hmem : ((σ : ℂ) + t * I) ∈ Z := by
        refine ⟨⟨?_, ?_⟩, h0⟩
        · simp only [Set.mem_preimage, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
            mul_zero, sub_zero, mul_one, add_zero, Set.mem_Icc]
          constructor <;> linarith [not_le.mp h1]
        · simp only [Set.mem_preimage, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
            mul_zero, mul_one, zero_add, add_zero]
          exact ⟨ht1, ht3⟩
      have := hfree _ hmem
      simp at this
      linarith
  set K1 : Set ℂ := Set.Icc (1 - ε) 2 ×ℂ smallHeights with hK1
  have hK1c : IsCompact K1 := isCompact_Icc.reProdIm isCompact_smallHeights
  have hcont1 : ContinuousOn (fun z => (riemannZeta z)⁻¹) K1 := by
    refine (zeta_continuousOn_heights _).inv₀ ?_
    intro z hz
    have hzeq : z = ((z.re : ℂ) + (z.im : ℂ) * I) := (Complex.re_add_im z).symm
    rw [hzeq]
    exact hnz z.re z.im hz.2.1 hz.2.2 hz.1.1
  obtain ⟨C, hC⟩ := hK1c.exists_bound_of_continuousOn hcont1
  refine ⟨ε, hε, hε2, max (max C 0) ‖riemannZeta 2‖, by positivity, ?_⟩
  intro σ t ht1 ht3 hσ
  refine ⟨hnz σ t ht1 ht3 hσ, ?_⟩
  by_cases h2 : σ ≤ 2
  · have hmem : ((σ : ℂ) + t * I) ∈ K1 := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_preimage, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
          mul_zero, sub_zero, mul_one, add_zero, Set.mem_Icc]
        exact ⟨hσ, h2⟩
      · simp only [Set.mem_preimage, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
          mul_zero, mul_one, zero_add, add_zero]
        exact ⟨ht1, ht3⟩
    exact (hC _ hmem).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hre : 1 < ((σ : ℂ) + t * I).re := by simp; linarith [not_le.mp h2]
    refine (norm_inv_riemannZeta_le hre).trans ?_
    have hmono := norm_zeta_strict_mono_ofReal (a := σ) (b := 2) (by norm_num) (not_le.mp h2)
    have e : ((σ : ℂ) + t * I).re = σ := by simp
    rw [e]
    refine hmono.le.trans ?_
    push_cast
    exact le_max_right _ _

/-- Large heights `|t| ≥ 3`: no zeros and `|1/ζ(σ+it)| ≪ log |t|` for `σ ≥ 1 - δ_t/3`. -/
private lemma large_height_bound :
    ∃ C₀ > 0, ∀ σ t : ℝ, 3 ≤ |t| → 1 - DeltaT t / 3 ≤ σ →
      riemannZeta ((σ : ℂ) + t * I) ≠ 0 ∧
      ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ≤ C₀ * Real.log |t| := by
  obtain ⟨K, hK, hLD⟩ := logDeriv_zeta_bound
  obtain ⟨c, hc, hc'⟩ := ZetaNear1BndExact
  obtain ⟨hE0, hE1⟩ := EinIoo
  refine ⟨c / E * Real.exp (4 / 3 * K * E), by positivity, ?_⟩
  intro σ t ht hσ
  have hL1 : 1 ≤ Real.log |t| := one_le_log_three_le ht
  have hLpos : 0 < Real.log |t| := by linarith
  set δ := DeltaT t with hδ
  have hδpos : 0 < δ := div_pos hE0 hLpos
  have hδlt : δ < 1 / 9 := DeltaRange t (by linarith)
  have hδE : δ * Real.log |t| = E := by rw [hδ, DeltaT]; field_simp
  have h1δ : ‖riemannZeta ((1 + δ : ℝ) : ℂ)‖ ≤ c / δ := by
    have := hc' (1 + δ) ⟨by linarith, by linarith⟩
    rwa [add_sub_cancel_left] at this
  have hcδ : c / δ = c / E * Real.log |t| := by
    rw [← hδE]; field_simp
  have hexp1 : 1 ≤ Real.exp (4 / 3 * K * E) := Real.one_le_exp (by positivity)
  constructor
  · by_cases h32 : σ ≤ 3 / 2
    · exact zeta_ne_zero_strip ht (by simp) ⟨by simpa using hσ, by simpa using h32⟩
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · by_cases h1 : σ ≤ 1 + δ
    · have hg := inv_zeta_gronwall hLD ht ⟨hσ, h1⟩
      have hre : 1 < (((1 + δ : ℝ) : ℂ) + t * I).re := by simp; linarith
      have hA := norm_inv_riemannZeta_le hre
      have e : (((1 + δ : ℝ) : ℂ) + t * I).re = 1 + δ := by simp
      rw [e] at hA
      have hexp : Real.exp (K * Real.log |t| * (1 + δ - σ)) ≤ Real.exp (4 / 3 * K * E) := by
        apply Real.exp_le_exp.mpr
        have h1' : K * Real.log |t| * (1 + δ - σ) ≤ K * Real.log |t| * (4 / 3 * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2' : K * Real.log |t| * (4 / 3 * δ) = 4 / 3 * K * E := by rw [← hδE]; ring
        linarith
      calc ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖
          ≤ ‖(riemannZeta (((1 + δ : ℝ) : ℂ) + t * I))⁻¹‖ *
              Real.exp (K * Real.log |t| * (1 + δ - σ)) := hg
        _ ≤ (c / δ) * Real.exp (4 / 3 * K * E) :=
            mul_le_mul (hA.trans h1δ) hexp (by positivity) (by positivity)
        _ = c / E * Real.exp (4 / 3 * K * E) * Real.log |t| := by rw [hcδ]; ring
    · have hre : 1 < ((σ : ℂ) + t * I).re := by simp; linarith
      refine (norm_inv_riemannZeta_le hre).trans ?_
      have e : ((σ : ℂ) + t * I).re = σ := by simp
      rw [e]
      have hmono : ‖riemannZeta (σ : ℂ)‖ ≤ ‖riemannZeta ((1 + δ : ℝ) : ℂ)‖ :=
        (norm_zeta_strict_mono_ofReal (by linarith) (not_le.mp h1)).le
      calc ‖riemannZeta (σ : ℂ)‖ ≤ c / δ := hmono.trans h1δ
        _ = c / E * Real.log |t| := hcδ
        _ ≤ c / E * Real.exp (4 / 3 * K * E) * Real.log |t| := by
            have : c / E * Real.log |t| * 1 ≤ c / E * Real.log |t| * Real.exp (4 / 3 * K * E) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
            linarith

/-- **Titchmarsh, Theorem 3.11.** There is an absolute `b > 0` such that, for `|t| ≥ 1` and
`σ ≥ 1 - b / log (3+|t|)`, `ζ(σ+it) ≠ 0` and `|1/ζ(σ+it)| ≪ log (3+|t|)`. -/
theorem exists_riemannZeta_ne_zero_inv_uniformBound :
    ∃ b : ℝ, 0 < b ∧
      (∀ σ t : ℝ, 1 ≤ |t| → 1 - b / Real.log (3 + |t|) ≤ σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      UniformBound {z : ℝ × ℝ | 1 ≤ |z.2| ∧ 1 - b / Real.log (3 + |z.2|) ≤ z.1}
        (fun z : ℝ × ℝ => (riemannZeta ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹)
        (fun z : ℝ × ℝ => Real.log (3 + |z.2|)) := by
  obtain ⟨C₀, hC₀, hlarge⟩ := large_height_bound
  obtain ⟨ε, hε, -, M, hM0, hsmall⟩ := small_height_bound
  obtain ⟨hE0, -⟩ := EinIoo
  set b := min (E / 3) ε with hb
  have hb0 : 0 < b := lt_min (by positivity) hε
  set C := max M C₀ with hC
  have key : ∀ σ t : ℝ, 1 ≤ |t| → 1 - b / Real.log (3 + |t|) ≤ σ →
      riemannZeta ((σ : ℂ) + t * I) ≠ 0 ∧
      ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ≤ C * Real.log (3 + |t|) := by
    intro σ t ht hσ
    have hlog : 1 ≤ Real.log (3 + |t|) := one_le_log_three_le (by linarith [abs_nonneg t])
    by_cases h3 : |t| ≤ 3
    · have hbε : b / Real.log (3 + |t|) ≤ ε :=
        (div_le_self hb0.le hlog).trans (min_le_right _ _)
      obtain ⟨hne, hbd⟩ := hsmall σ t ht h3 (by linarith)
      refine ⟨hne, hbd.trans ?_⟩
      have : M * 1 ≤ C * Real.log (3 + |t|) :=
        mul_le_mul (le_max_left _ _) hlog zero_le_one (by positivity)
      linarith
    · have ht3 : 3 ≤ |t| := (not_le.mp h3).le
      have hLpos : 0 < Real.log |t| := Real.log_pos (by linarith)
      have hLle : Real.log |t| ≤ Real.log (3 + |t|) := Real.log_le_log (by linarith) (by linarith)
      have hσ' : 1 - DeltaT t / 3 ≤ σ := by
        have h1 : b / Real.log (3 + |t|) ≤ b / Real.log |t| :=
          div_le_div_of_nonneg_left hb0.le hLpos hLle
        have h2 : b / Real.log |t| ≤ (E / 3) / Real.log |t| :=
          div_le_div_of_nonneg_right (min_le_left _ _) hLpos.le
        have h3' : DeltaT t / 3 = (E / 3) / Real.log |t| := by rw [DeltaT]; ring
        linarith
      obtain ⟨hne, hbd⟩ := hlarge σ t ht3 hσ'
      refine ⟨hne, hbd.trans ?_⟩
      exact mul_le_mul (le_max_right _ _) hLle hLpos.le (by positivity)
  refine ⟨b, hb0, fun σ t ht hσ => (key σ t ht hσ).1, C, by positivity, ?_⟩
  rintro ⟨σ, t⟩ ⟨ht, hσ⟩
  exact (key σ t ht hσ).2

end

end AnalyticRankExpDecay
