module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Count.BandSum
import AnalyticRankExpDecay.Count.QuadraticState
import AnalyticRankExpDecay.DerivativeKernel.CapWeight
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import Mathlib.Tactic.Lemma

/-!
# The native matching-parity rank count

`nativeParityRankCount_le` bounds the weighted number of `Δ` in the native family
`𝒜_{f,s₀,r₀}(D)` with root number `(-1)^j` and analytic rank `> j + 2 ⌊ϱ j⌋` by `C D e^{-ϱ j}`.
For such `Δ` the derivative detector vanishes, so the scalar detection inequality
`1 ≤ |z - 1|² + 2 |z|` at the normalized full-square value bounds the count by a centred second
moment, a truncation error, the band first moments (`detectorBandSum_le`) and the cap, each
`≪ D e^{-ϱ j}`.

## Main results

* `one_le_norm_sub_one_sq_add_two_mul_norm`: `1 ≤ |z - 1|² + 2 |z|` for every `z ∈ ℂ`.
* `nativeParityRankCount_le`: the native matching-parity rank count.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.4, bound (119).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Finset

/-- For every complex number `z`, `1 ≤ |z - 1|² + 2|z|`. -/
theorem one_le_norm_sub_one_sq_add_two_mul_norm (z : ℂ) :
    1 ≤ ‖z - 1‖ ^ 2 + 2 * ‖z‖ := by
  -- Expansion: |z - 1|² = |z|² + 1 - 2 * Re z
  have hnorm : ‖z - 1‖ ^ 2 = Complex.normSq z + 1 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub]
    norm_num
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnz : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  nlinarith

private lemma bandUpper_succ (i : ℕ) : bandUpper (i + 1) = bandUpper i / 2 := by
  unfold bandUpper
  rw [pow_succ]
  field_simp

/-- Dyadic telescoping of the polynomial short sums over the bands. The shortened last interval
is the second term on the right. Holds for every `n ≤ M`; at `n = M` it reads
`R^P_b = R^P_{v_*} + Σ_i (R^P_{u_i} - R^P_{w_i})`. -/
private lemma polynomialShort_band_telescope_aux (f : HolomorphicNewform) (ρ D a₀ : ℝ)
    (j J : ℕ) (Δ : ℤ) (hM : 1 ≤ bandCount D J) :
    ∀ n : ℕ, n ≤ bandCount D J →
      (∑ i ∈ Finset.range n, (polynomialShort f ρ D a₀ (bandUpper i) j Δ -
        polynomialShort f ρ D a₀ (bandLower D J i) j Δ)) =
        polynomialShort f ρ D a₀ bandTop j Δ -
          polynomialShort f ρ D a₀ (if n <
              bandCount D J then bandUpper n else bandBottom D J) j Δ := by
  intro n
  induction n with
  | zero =>
      intro _
      have h00 : 0 < bandCount D J := lt_of_lt_of_le (by norm_num) hM
      simp [ite_eq_left h00, Finset.range_zero, bandUpper]
  | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      have hnm : n ≤ bandCount D J := by omega
      rw [ih hnm]
      by_cases hlt : n + 1 < bandCount D J
      · have hnc : n < bandCount D J := by omega
        rw [ite_eq_left hnc]
        have hbl : bandLower D J n = bandUpper (n + 1) := by
          unfold bandLower
          rw [ite_eq_left hlt]
          exact (bandUpper_succ n).symm
        rw [hbl]
        rw [ite_eq_left hlt]
        ring
      · have hnc : n < bandCount D J := by omega
        rw [ite_eq_left hnc]
        have hbl : bandLower D J n = bandBottom D J := by
          unfold bandLower
          rw [ite_eq_right hlt]
        rw [hbl]
        rw [ite_eq_right hlt]
        ring

/-- `R^P_b = R^P_{v_*} + Σ_{i<M} (R^P_{u_i} - R^P_{w_i})` in the nonempty-band regime. -/
private lemma polynomialShort_band_top (f : HolomorphicNewform) (ρ D a₀ : ℝ)
    (j J : ℕ) (Δ : ℤ) (hM : 1 ≤ bandCount D J) :
    polynomialShort f ρ D a₀ bandTop j Δ =
      polynomialShort f ρ D a₀ (bandBottom D J) j Δ +
        ∑ i ∈ Finset.range (bandCount D J),
          (polynomialShort f ρ D a₀ (bandUpper i) j Δ -
            polynomialShort f ρ D a₀ (bandLower D J i) j Δ) := by
  have h := polynomialShort_band_telescope_aux f ρ D a₀ j J Δ hM (bandCount D J) (le_rfl)
  have hnd : ¬ bandCount D J < bandCount D J := by omega
  rw [ite_eq_right hnd] at h
  simpa [add_comm] using (sub_eq_iff_eq_add.mp h.symm)

/-- For `J ≥ 1` and `log D > 16^{J/8}` the (shortened) last band sits strictly below the top
band, so there is at least one band. -/
private lemma bandCount_one_le (J : ℕ) (hJ : 1 ≤ J) {D : ℝ} (hL : 16 ^ ((J : ℝ) / 8) < logScale D) :
    1 ≤ bandCount D J := by
  unfold bandCount
  let L : ℝ := logScale D
  have hJne : (J : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num) hJ))
  have hL0 : 0 < L := lt_trans
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < (16 : ℝ)) ((J : ℝ) / 8)) hL
  have hL16 : 16 < L ^ (8 / (J : ℝ)) := by
    have hb0 : 0 ≤ (16 : ℝ) ^ ((J : ℝ) / 8) := Real.rpow_nonneg (by norm_num) _
    have hJρ : 0 < 8 / (J : ℝ) := by positivity
    have hh := Real.rpow_lt_rpow hb0 hL hJρ
    have hJJ : ((J : ℝ) / 8) * (8 / (J : ℝ)) = 1 := by field_simp [hJne]
    have hide : ((16 : ℝ) ^ ((J : ℝ) / 8)) ^ (8 / (J : ℝ)) = 16 := by
      calc
        ((16 : ℝ) ^ ((J : ℝ) / 8)) ^ (8 / (J : ℝ)) =
            (16 : ℝ) ^ (((J : ℝ) / 8) * (8 / (J : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (16 : ℝ))]
        _ = 16 := by
          rw [hJJ]
          norm_num
    calc
      (16 : ℝ) ≤ ((16 : ℝ) ^ ((J : ℝ) / 8)) ^ (8 / (J : ℝ)) := by rw [hide]
      _ < L ^ (8 / (J : ℝ)) := hh
  have hbot : bandBottom D J < 1 / 16 := by
    have hL16pos : 0 < L ^ (8 / (J : ℝ)) := Real.rpow_pos_of_pos hL0 (8 / (J : ℝ))
    have hx16 : 16 < L ^ (8 / (J : ℝ)) := hL16
    have hi : (L ^ (8 / (J : ℝ)))⁻¹ < (16 : ℝ)⁻¹ :=
      (inv_lt_inv₀ hL16pos (by norm_num : (0 : ℝ) < (16 : ℝ))).2 hx16
    calc
      bandBottom D J = L ^ (-(8 / (J : ℝ))) := by
        unfold bandBottom
        congr 1
        field_simp
      _ = (L ^ (8 / (J : ℝ)))⁻¹ := Real.rpow_neg hL0.le (8 / (J : ℝ))
      _ < 1 / 16 := by simpa using hi
  have hratio : 1 < bandTop / bandBottom D J := by
    have hbpos : 0 < bandBottom D J := by
      unfold bandBottom
      exact Real.rpow_pos_of_pos hL0 _
    unfold bandTop
    exact (lt_div_iff₀ hbpos).2 (by simpa using hbot)
  have hpo : 0 < Real.log (bandTop / bandBottom D J) := Real.log_pos hratio
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℝ))
  have hq : 0 < Real.log (bandTop / bandBottom D J) / Real.log 2 := div_pos hpo hlog2
  have hc0 : (0 : ℕ) < Nat.ceil (Real.log (bandTop / bandBottom D J) / Real.log 2) := by
    exact Nat.ceil_pos.mpr hq
  exact Nat.succ_le_of_lt hc0

/-- `ϱ > 0`. -/
theorem orderFraction_pos : 0 < orderFraction := by
  rw [orderFraction]
  norm_num

private lemma orderFraction_le_one : orderFraction ≤ 1 := by
  rw [orderFraction]
  norm_num

private lemma exp_neg_j_le_orderFraction (j : ℕ) :
    Real.exp (-(j : ℝ)) ≤ Real.exp (-(orderFraction * (j : ℝ))) := by
  refine Real.exp_le_exp.mpr ?_
  have h : 0 ≤ (j : ℝ) := by positivity
  have hϱ : 0 ≤ orderFraction := orderFraction_pos.le
  have hϱj : orderFraction * (j : ℝ) ≤ (j : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right orderFraction_le_one h
  nlinarith

open scoped Classical in
/-- Weighted vanishing count over a finite set: if `A t + B t = 0` on the filtered subset and the
weights are nonnegative, the weighted size of the subset is at most the weighted centered second
moment over the whole set plus twice the weighted first moment of `B` on the subset. -/
private lemma vanishing_count_finset (F : Finset ℤ) (p : ℤ → Prop) [DecidablePred p]
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t) (A B : ℤ → ℂ) (hAB : ∀ t ∈ F, p t → A t + B t = 0) :
    ∑ t ∈ F.filter p, w t ≤ ∑ t ∈ F, w t * ‖A t - 1‖ ^ 2 + 2 * ∑ t ∈ F.filter p, w t * ‖B t‖ := by
  have hmain : ∑ t ∈ F.filter p, w t ≤
      ∑ t ∈ F.filter p, (w t * ‖A t - 1‖ ^ 2 + 2 * (w t * ‖B t‖)) := by
    refine sum_le_sum ?_
    intro t ht
    have htF : t ∈ F := (Finset.mem_filter.mp ht).1
    have htp : p t := (Finset.mem_filter.mp ht).2
    have hdet := one_le_norm_sub_one_sq_add_two_mul_norm (A t)
    have hAbs : ‖B t‖ = ‖A t‖ := by
      rw [← norm_neg (A t)]
      congr
      exact eq_neg_of_add_eq_zero_right (hAB t htF htp)
    calc
      w t ≤ w t * (‖A t - 1‖ ^ 2 + 2 * ‖B t‖) := by
        nlinarith [hw t, hdet, hAbs]
      _ = w t * ‖A t - 1‖ ^ 2 + 2 * (w t * ‖B t‖) := by ring
  calc
    ∑ t ∈ F.filter p, w t ≤ ∑ t ∈ F.filter p, (w t * ‖A t - 1‖ ^ 2 + 2 * (w t * ‖B t‖)) := hmain
    _ = (∑ t ∈ F.filter p, w t * ‖A t - 1‖ ^ 2) + 2 * (∑ t ∈ F.filter p, w t * ‖B t‖) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ t ∈ F, w t * ‖A t - 1‖ ^ 2) + 2 * (∑ t ∈ F.filter p, w t * ‖B t‖) := by
      have hsub : (∑ t ∈ F.filter p, w t * ‖A t - 1‖ ^ 2) ≤ ∑ t ∈ F, w t * ‖A t - 1‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (F.filter_subset p) (by
          intro t ht hnot
          exact mul_nonneg (hw t) (sq_nonneg _))
      exact add_le_add_left hsub (2 * ∑ t ∈ F.filter p, w t * ‖B t‖)

private lemma smooth_support_bounded (a b : ℝ) (Φ : ℝ → ℝ) (hcont : Continuous Φ)
    (ht : tsupport Φ ⊆ Set.Icc a b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |Φ x| ≤ M := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc (a := a) (b := b))
    hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc a b
  · exact le_trans (hM x hx) (le_max_left M 0)
  · have hx' : x ∉ tsupport Φ := fun h => hx (ht h)
    have hs : x ∉ Function.support Φ := by
      intro hsupp
      exact hx' (subset_closure hsupp)
    have hz : Φ x = 0 := by
      by_contra hnz
      exact hs (by simpa [Function.support] using hnz)
    simp [hz]

private lemma card_nativeAveragingFamily_le (f : HolomorphicNewform) (s₀ r₀ : ℤ) (a₀ : ℝ) {a₁ : ℝ}
    (ha₁ : 0 ≤ a₁) {D : ℝ} (hD : 1 ≤ D) :
    ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).card : ℝ) ≤ (2 * a₁ + 3) * D := by
  classical
  have hsub : nativeAveragingFamily f s₀ r₀ D a₀ a₁ ⊆
      Finset.Icc (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉ := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hcard : (nativeAveragingFamily f s₀ r₀ D a₀ a₁).card ≤
      (Finset.Icc (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉).card :=
    Finset.card_le_card hsub
  have hicc' : ((Finset.Icc (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉).card : ℝ) = 2 * (⌈a₁ * D⌉ : ℝ) + 1 := by
    have hceil0 : (0 : ℤ) ≤ ⌈a₁ * D⌉ := Int.ceil_nonneg (mul_nonneg ha₁ (by positivity))
    have hc : ((Finset.Icc (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉).card : ℤ) = 2 * ⌈a₁ * D⌉ + 1 := by
      have h₁ := Int.card_Icc_of_le (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉ (by omega)
      rw [h₁]
      omega
    exact_mod_cast hc
  calc
    ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).card : ℝ) ≤
        ((Finset.Icc (-⌈a₁ * D⌉ : ℤ) ⌈a₁ * D⌉).card : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * (⌈a₁ * D⌉ : ℝ) + 1 := by rw [hicc']
    _ ≤ (2 * a₁ + 3) * D := by
      have h₁ : (⌈a₁ * D⌉ : ℝ) ≤ a₁ * D + 1 := by nlinarith [Int.ceil_lt_add_one (a₁ * D)]
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      have hpos : (0 : ℝ) ≤ a₁ * D := mul_nonneg ha₁ (by positivity)
      nlinarith

/-- Positivity of the full-square value at a quadratic character: `M_full(χ_Δ) ≥ 0` for every
integer `Δ` and `D > 1`. -/
private lemma fullSquareCharacterValue_nonneg (f : HolomorphicNewform)
    (S : Finset ℕ) (eta : ℕ → ℂ) {D : ℝ} (hD : 1 < D) (j : ℕ) (Δ : ℤ) :
    0 ≤ fullSquareCharacterValue f S eta D j Δ := by
  classical
  unfold fullSquareCharacterValue
  have hpos := fullSquare_eval_nonneg f S eta D j (fun p : ℕ => quadraticCharacter Δ (p : ℤ))
    (by intro p; exact im_quadraticCharacter_natCast Δ p)
  have hsupport := fullSquare_support_subset f S eta D j hD
  have heqev : finitePolynomialEval (fullSquare f S eta D j)
      (fun n : ℕ => quadraticCharacter Δ (n : ℤ))
      = finitePolynomialEval (fullSquare f S eta D j)
          (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) := by
    exact (finitePolynomialEval_multiplicativeState_quadraticCharacter _
      (fun n hn => Nat.one_le_iff_ne_zero.mp (hsupport n hn).1) Δ).symm
  rw [heqev]
  exact hpos.2

/-- The real-part full-square value is no larger in norm than the complex full-square evaluation. -/
private lemma norm_fullSquareCharacterValue_div_le (f : HolomorphicNewform) (s₀ r₀ : ℤ) (D : ℝ)
    (j : ℕ) (Δ : ℤ) :
    ‖((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
      ((gammaNormalizer f D j : ℝ) : ℂ)‖ ≤
      ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
          (fun n : ℕ => quadraticCharacter Δ (n : ℤ))) / (gammaNormalizer f D j : ℂ)‖ := by
  let G : ℂ := (gammaNormalizer f D j : ℂ)
  let M : ℂ := finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
    (fun n : ℕ => quadraticCharacter Δ (n : ℤ))
  have hle : |(fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ)|
      ≤ ‖M‖ := by
    unfold fullSquareCharacterValue
    exact Complex.abs_re_le_norm M
  calc
    ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) / G)‖ =
        ‖((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ)‖
            / ‖G‖ := by
      rw [norm_div]
    _ = |(fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ)| / ‖G‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖M‖ / ‖G‖ := div_le_div_of_nonneg_right hle (norm_nonneg G)
    _ = ‖M / G‖ := by rw [norm_div]

/-- Super-polynomial decay: `B e^{K L - L²/4} ≤ 1` once `L = log D` is large. -/
private lemma exists_mul_exp_sub_sq_le_one (K B : ℝ) :
    ∃ D₁ : ℝ, ∀ D : ℝ, D₁ ≤ D → B * Real.exp (K * logScale D - logScale D ^ 2 / 4) ≤ 1 := by
  set B' : ℝ := |B| + 1 with hB'
  have hB'1 : 1 ≤ B' := by rw [hB']; linarith [abs_nonneg B]
  have hB'pos : 0 < B' := by linarith
  have hlogB' : 0 ≤ Real.log B' := Real.log_nonneg hB'1
  refine ⟨Real.exp (4 * (|K| + Real.log B' + 1)), ?_⟩
  intro D hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hL : 4 * (|K| + Real.log B' + 1) ≤ logScale D := by
    unfold logScale
    have := Real.log_le_log (Real.exp_pos _) hD
    rwa [Real.log_exp] at this
  set L := logScale D with hLdef
  have hK : K ≤ |K| := le_abs_self K
  have hL1 : 1 ≤ L := by nlinarith [abs_nonneg K]
  have hexp : K * L - L ^ 2 / 4 ≤ -Real.log B' := by
    nlinarith [abs_nonneg K, mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_left hL1 hlogB']
  have h1 : Real.exp (K * L - L ^ 2 / 4) ≤ B'⁻¹ := by
    calc Real.exp (K * L - L ^ 2 / 4) ≤ Real.exp (-Real.log B') := Real.exp_le_exp.mpr hexp
      _ = B'⁻¹ := by rw [Real.exp_neg, Real.exp_log hB'pos]
  have hE0 : 0 ≤ Real.exp (K * L - L ^ 2 / 4) := (Real.exp_pos _).le
  calc B * Real.exp (K * L - L ^ 2 / 4) ≤ |B| * Real.exp (K * L - L ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) hE0
    _ ≤ |B| * B'⁻¹ := mul_le_mul_of_nonneg_left h1 (abs_nonneg B)
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hB'pos]
        linarith

/-- The exponential factors of the truncation error combine into a single `e^{K L - L²/4}`. -/
private lemma truncation_exponent_le (a A : ℝ) {D : ℝ} (hD : 1 < D) {j : ℕ}
    (hj : (j : ℝ) ≤ logScale D) :
    logScale D ^ 3 * Real.exp ((j : ℝ) / 100) * Real.exp (a * j) * D ^ A *
        Real.exp (-(logScale D) ^ 2 / 4) * Real.exp (orderFraction * j) ≤
      Real.exp ((3 + 1 / 100 + |a| + orderFraction + |A|) * logScale D - logScale D ^ 2 / 4) := by
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < logScale D := Real.log_pos hD
  set L := logScale D with hLdef
  have hL3 : L ^ 3 ≤ Real.exp (3 * L) := by
    have h1 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    calc L ^ 3 ≤ Real.exp L ^ 3 := pow_le_pow_left₀ hLpos.le h1 3
      _ = Real.exp (3 * L) := by rw [← Real.exp_nat_mul]; norm_num
  have hDA : D ^ A = Real.exp (L * A) := by
    rw [Real.rpow_def_of_pos hDpos, hLdef]; rfl
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hϱ : 0 < orderFraction := orderFraction_pos
  have hexp : 3 * L + (j : ℝ) / 100 + a * j + L * A + (-(L) ^ 2 / 4) + orderFraction * j ≤
      (3 + 1 / 100 + |a| + orderFraction + |A|) * L - L ^ 2 / 4 := by
    have ha : a * j ≤ |a| * L := by
      calc a * j ≤ |a| * j := mul_le_mul_of_nonneg_right (le_abs_self a) hj0
        _ ≤ |a| * L := mul_le_mul_of_nonneg_left hj (abs_nonneg a)
    have hA : L * A ≤ L * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hLpos.le
    have hϱj : orderFraction * j ≤ orderFraction * L := mul_le_mul_of_nonneg_left hj hϱ.le
    nlinarith
  have hpos1 : 0 ≤ Real.exp ((j : ℝ) / 100) * Real.exp (a * j) * D ^ A *
      Real.exp (-(L) ^ 2 / 4) * Real.exp (orderFraction * j) := by positivity
  calc L ^ 3 * Real.exp ((j : ℝ) / 100) * Real.exp (a * j) * D ^ A *
        Real.exp (-(L) ^ 2 / 4) * Real.exp (orderFraction * j)
      = L ^ 3 * (Real.exp ((j : ℝ) / 100) * Real.exp (a * j) * D ^ A *
        Real.exp (-(L) ^ 2 / 4) * Real.exp (orderFraction * j)) := by ring
    _ ≤ Real.exp (3 * L) * (Real.exp ((j : ℝ) / 100) * Real.exp (a * j) * D ^ A *
        Real.exp (-(L) ^ 2 / 4) * Real.exp (orderFraction * j)) :=
        mul_le_mul_of_nonneg_right hL3 hpos1
    _ = Real.exp (3 * L + (j : ℝ) / 100 + a * j + L * A + (-(L) ^ 2 / 4) + orderFraction * j) := by
        rw [hDA]; simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.mpr hexp

/-- Triangle inequality for the companion `z (R_b + (S^sm - S^fin))` after the telescope. -/
private lemma norm_mul_band_decomposition_le (z Rv Ssm Sfin Rb : ℂ) (M : ℕ) (X : ℕ → ℂ)
    (hRb : Rb = Rv + ∑ i ∈ Finset.range M, X i) :
    ‖z * (Rb + (Ssm - Sfin))‖ ≤
      ‖z * Rv‖ + ∑ i ∈ Finset.range M, ‖z * X i‖ + ‖z‖ * ‖Ssm - Sfin‖ := by
  rw [hRb]
  have h : z * (Rv + ∑ i ∈ Finset.range M, X i + (Ssm - Sfin)) =
      z * Rv + ∑ i ∈ Finset.range M, z * X i + z * (Ssm - Sfin) := by
    rw [mul_add, mul_add, Finset.mul_sum]
  rw [h]
  calc ‖z * Rv + ∑ i ∈ Finset.range M, z * X i + z * (Ssm - Sfin)‖
      ≤ ‖z * Rv + ∑ i ∈ Finset.range M, z * X i‖ + ‖z * (Ssm - Sfin)‖ := norm_add_le _ _
    _ ≤ ‖z * Rv‖ + ‖∑ i ∈ Finset.range M, z * X i‖ + ‖z * (Ssm - Sfin)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖z * Rv‖ + ∑ i ∈ Finset.range M, ‖z * X i‖ + ‖z * (Ssm - Sfin)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = _ := by rw [norm_mul z, norm_mul z]

/-- The band part of the companion's first moment, over any subfamily `S`, is dominated by the
band sum (the real-part full-square value is no larger than the complex one). -/
private lemma band_part_le (f : HolomorphicNewform) (s₀ r₀ : ℤ) (D a₀ a₁ : ℝ) (Φ : ℝ → ℝ)
    (j J₀ : ℕ) (S : Finset ℤ) (hS : S ⊆ nativeAveragingFamily f s₀ r₀ D a₀ a₁)
    (hw : ∀ Δ : ℤ, 0 ≤ Φ (|(Δ : ℝ)| / D)) (K : ℝ)
    (hb : ∑ i ∈ Finset.range (bandCount D J₀), ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖ ≤ K) :
    ∑ Δ ∈ S, Φ (|(Δ : ℝ)| / D) * ∑ i ∈ Finset.range (bandCount D J₀),
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖ ≤ K := by
  have hstep1 : ∑ Δ ∈ S, Φ (|(Δ : ℝ)| / D) * ∑ i ∈ Finset.range (bandCount D J₀),
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖ ≤
        ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) * ∑ i ∈ Finset.range (bandCount D J₀),
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖ := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hS ?_)
    · intro Δ _
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (hw Δ)
      intro i _
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_fullSquareCharacterValue_div_le f s₀ r₀ D j Δ)
          (norm_nonneg _)
    · intro Δ _ _
      exact mul_nonneg (hw Δ) (Finset.sum_nonneg (fun i _ => norm_nonneg _))
  refine le_trans hstep1 ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact hb

/-- The common gamma truncation over any good subfamily `S` is negligible: at most `D e^{-ϱ j}`
once the super-polynomial decay `e^{-L²/4}` beats every fixed power. -/
private lemma truncation_part_le (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (D ae a₀ a₁ af : ℝ) (ha1pos : 0 ≤ a₁) (Φ : ℝ → ℝ) (MΦ : ℝ)
    (hMΦ0 : 0 ≤ MΦ) (hMΦ : ∀ x, |Φ x| ≤ MΦ) (C6 : ℝ) (hC6 : 0 < C6) (j : ℕ) (hD1 : 1 < D)
    (hjL1 : (j : ℝ) ≤ logScale D) (hGpos : 0 < gammaNormalizer f D j)
    (hGinv : (gammaNormalizer f D j)⁻¹ ≤ C6) (Ctr' Atr : ℝ) (hCtr'0 : 0 ≤ Ctr')
    (htr : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
          polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖ ≤
        Ctr' * Real.exp (coefficientCost orderFraction * j) * D ^ Atr *
          Real.exp (-(logScale D) ^ 2 / 4))
    (hneg : (2 * a₁ + 3) * MΦ * C6 * Ctr' *
      Real.exp ((3 + 1 / 100 + |coefficientCost orderFraction| + orderFraction + |Atr|) *
        logScale D - logScale D ^ 2 / 4) ≤ 1)
    (S : Finset ℤ) (hS : S ⊆ nativeAveragingFamily f s₀ r₀ D a₀ a₁)
    (hgood : ∀ Δ ∈ S, fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
      (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)) :
    ∑ Δ ∈ S, Φ (|(Δ : ℝ)| / D) *
          (‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ))‖ *
            ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖) ≤
        1 * D * Real.exp (-(orderFraction * j)) := by
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < logScale D := Real.log_pos hD1
  have hEpos : 0 < Real.exp (-(orderFraction * (j : ℝ))) := Real.exp_pos _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = MΦ * (C6 * ((logScale D) ^ 3 * Real.exp ((j : ℝ) / 100))) *
      (Ctr' * Real.exp (coefficientCost orderFraction * j) * D ^ Atr *
        Real.exp (-(logScale D) ^ 2 / 4)) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hpt3 : ∀ Δ ∈ S, Φ (|(Δ : ℝ)| / D) *
          (‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ))‖ *
            ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖) ≤ T := by
    intro Δ hΔ
    have hM0 := fullSquareCharacterValue_nonneg f (badPrimes f) (fixedClassState f s₀ r₀)
      hD1 j Δ
    have hwle : Φ (|(Δ : ℝ)| / D) ≤ MΦ := le_trans (le_abs_self _) (hMΦ _)
    have hzle : ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ :
          ℝ) : ℂ) / ((gammaNormalizer f D j : ℝ) : ℂ))‖ ≤
        C6 * ((logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)) := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM0, abs_of_pos hGpos, div_eq_mul_inv, mul_comm C6]
      exact mul_le_mul (hgood Δ hΔ) hGinv (inv_nonneg.2 hGpos.le) (by positivity)
    rw [← mul_assoc, hT]
    exact mul_le_mul (mul_le_mul hwle hzle (norm_nonneg _) hMΦ0) (htr Δ (hS hΔ)) (norm_nonneg _)
      (by positivity)
  refine le_trans (Finset.sum_le_sum hpt3) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ (2 * a₁ + 3) * D := by
    refine le_trans ?_ (card_nativeAveragingFamily_le f s₀ r₀ a₀ ha1pos hD1.le)
    exact_mod_cast Finset.card_le_card hS
  have hexpo := truncation_exponent_le (coefficientCost orderFraction) Atr hD1 hjL1
  have hBneg0 : 0 ≤ (2 * a₁ + 3) * MΦ * C6 * Ctr' := by positivity
  have hkey : (2 * a₁ + 3) * T * Real.exp (orderFraction * j) ≤ 1 := by
    have h1 : (2 * a₁ + 3) * T * Real.exp (orderFraction * j) =
        ((2 * a₁ + 3) * MΦ * C6 * Ctr') * ((logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) *
          Real.exp (coefficientCost orderFraction * j) * D ^ Atr *
          Real.exp (-(logScale D) ^ 2 / 4) * Real.exp (orderFraction * j)) := by
      rw [hT]; ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left hexpo hBneg0) hneg
  have hkey' : (2 * a₁ + 3) * T ≤ Real.exp (-(orderFraction * j)) := by
    have he : Real.exp (orderFraction * j) * Real.exp (-(orderFraction * j)) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right hkey hEpos.le
    rw [mul_assoc, he, mul_one, one_mul] at this
    exact this
  calc (S.card : ℝ) * T ≤ (2 * a₁ + 3) * D * T := mul_le_mul_of_nonneg_right hcard hT0
    _ = D * ((2 * a₁ + 3) * T) := by ring
    _ ≤ D * Real.exp (-(orderFraction * j)) := mul_le_mul_of_nonneg_left hkey' hDpos.le
    _ = 1 * D * Real.exp (-(orderFraction * j)) := by ring

open scoped Classical in
/-- The native parity count at one scale `D` and one order `j`: the centred second moment, the
shortest-interval bound outside the cap, the cap weight, the band sum and the gamma truncation
together bound the weighted number of matching-parity `Δ` of rank `> j + 2 ⌊ϱ j⌋`. -/
private lemma nativeParityRankCount_le_at_scale (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hr₀ : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) (ae a₀ a₁ af : ℝ)
    (ha1pos : 0 ≤ a₁) (Φ : ℝ → ℝ) (hΦn : ∀ x, 0 ≤ Φ x) (MΦ : ℝ) (hMΦ0 : 0 ≤ MΦ)
    (hMΦ : ∀ x, |Φ x| ≤ MΦ) (C6 : ℝ) (hC6 : 0 < C6) (D : ℝ) (j J₀ : ℕ) (hD1 : 1 < D)
    (hjL1 : (j : ℝ) ≤ logScale D) (hMband : 1 ≤ bandCount D J₀)
    (hGpos : 0 < gammaNormalizer f D j) (hGinv : (gammaNormalizer f D j)⁻¹ ≤ C6)
    (Cc Ct Cb Cp Ctr' Atr : ℝ) (hCtr'0 : 0 ≤ Ctr')
    (hcemD : ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ - 1‖ ^ 2 ≤
        Cc * D * Real.exp (-(orderFraction * j)))
    (htinD : ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter (fun Δ =>
          fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
              (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j),
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialShort f orderFraction D a₀ (bandBottom D J₀) j Δ‖ ≤
        Ct * D * Real.exp (-(orderFraction * j)))
    (hcapD : ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter (fun Δ =>
          (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
            fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ),
          Φ (|(Δ : ℝ)| / D) ≤ Cp * D * Real.exp (-(orderFraction * j)))
    (hbD : ∑ i ∈ Finset.range (bandCount D J₀), ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖
        ≤ Cb * D * Real.exp (-(orderFraction * j)))
    (htr : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
          polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖ ≤
        Ctr' * Real.exp (coefficientCost orderFraction * j) * D ^ Atr *
          Real.exp (-(logScale D) ^ 2 / 4))
    (hneg : (2 * a₁ + 3) * MΦ * C6 * Ctr' *
      Real.exp ((3 + 1 / 100 + |coefficientCost orderFraction| + orderFraction + |Atr|) *
        logScale D - logScale D ^ 2 / 4) ≤ 1) :
    ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j),
          Φ (|(Δ : ℝ)| / D)
        ≤ (Cc + 2 * (Ct + Cb + 1) + Cp) * D * Real.exp (-(orderFraction * j)) := by
  have hw : ∀ Δ : ℤ, 0 ≤ Φ (|(Δ : ℝ)| / D) := fun Δ => hΦn _
  -- Split the counted family into the good event and the cap event.
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun Δ =>
    fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
      (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100))]
  -- The cap part.
  have hcap_part :
      ∑ Δ ∈ ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
          (fun Δ => ¬ fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
            (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)),
        Φ (|(Δ : ℝ)| / D) ≤ Cp * D * Real.exp (-(orderFraction * j)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun Δ _ _ => hw Δ)) hcapD
    intro Δ hΔ
    simp only [Finset.mem_filter] at hΔ ⊢
    exact ⟨hΔ.1.1, lt_of_not_ge hΔ.2⟩
  -- The good part: the weighted vanishing count.
  have hvan := vanishing_count_finset
    ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j))
    (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
      (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100))
    (fun Δ => Φ (|(Δ : ℝ)| / D)) hw
    (fun Δ => (((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ
        : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ)
    (fun Δ => (((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ
        : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                (polynomialShort f orderFraction D a₀ bandTop j Δ +
                  (polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ)))
    (by
      intro Δ hΔ _
      have hΔ' := Finset.mem_filter.mp hΔ
      have hloc : Δ ∈ localClass f s₀ r₀ := (Finset.mem_filter.mp hΔ'.1).2.1
      have h0 : polynomialDerivative f orderFraction D j Δ = 0 :=
        polynomialDerivative_eq_zero_of_lt_analyticRank hRP f s₀ r₀ hs₀ hr₀ hsr orderFraction D j Δ
            hloc hΔ'.2.1 hΔ'.2.2
      simp only [polynomialSmooth, h0]
      ring)
  -- The centred second moment.
  have hcent :
      ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j),
          Φ (|(Δ : ℝ)| / D) *
            ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialFinite f orderFraction D a₀ ae af bandTop j Δ - 1‖ ^ 2 ≤
        Cc * D * Real.exp (-(orderFraction * j)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hcemD
    intro Δ _ _
    exact mul_nonneg (hw Δ) (sq_nonneg _)
  -- The companion's first moment on the good event.
  have hsub : ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
          (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
            (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)) ⊆
        nativeAveragingFamily f s₀ r₀ D a₀ a₁ :=
    le_trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hgood : ∀ Δ ∈ ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
          (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
            (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)),
        fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
          (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) :=
    fun Δ hΔ => (Finset.mem_filter.mp hΔ).2
  have hi : ∑ Δ ∈ ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
        (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
          primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
        (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
          (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)),
      Φ (|(Δ : ℝ)| / D) *
        ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                ((gammaNormalizer f D j : ℝ) : ℂ)) *
              polynomialShort f orderFraction D a₀ (bandBottom D J₀) j Δ‖ ≤
      Ct * D * Real.exp (-(orderFraction * j)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) htinD
    · intro Δ hΔ
      simp only [Finset.mem_filter] at hΔ ⊢
      exact ⟨hΔ.1.1, hΔ.2, hΔ.1.2.2⟩
    · intro Δ _ _
      exact mul_nonneg (hw Δ) (norm_nonneg _)
  have hii := band_part_le f s₀ r₀ D a₀ a₁ Φ j J₀ _ hsub hw _ hbD
  have hiii := truncation_part_le f s₀ r₀ D ae a₀ a₁ af ha1pos Φ MΦ hMΦ0 hMΦ C6 hC6 j hD1
    hjL1 hGpos hGinv Ctr' Atr hCtr'0 htr hneg _ hsub hgood
  have hBsum :
      ∑ Δ ∈ ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
          (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
            (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)),
        Φ (|(Δ : ℝ)| / D) *
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                (polynomialShort f orderFraction D a₀ bandTop j Δ +
                  (polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ))‖ ≤
        (Ct + Cb + 1) * D * Real.exp (-(orderFraction * j)) := by
    have hpt : ∀ Δ ∈ ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j)).filter
          (fun Δ => fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ ≤
            (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)),
        Φ (|(Δ : ℝ)| / D) *
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                (polynomialShort f orderFraction D a₀ bandTop j Δ +
                  (polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ))‖ ≤
        Φ (|(Δ : ℝ)| / D) *
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
                polynomialShort f orderFraction D a₀ (bandBottom D J₀) j Δ‖ +
        Φ (|(Δ : ℝ)| / D) * ∑ i ∈ Finset.range (bandCount D J₀),
          ‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖ +
        Φ (|(Δ : ℝ)| / D) *
          (‖(((fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ r₀) D j Δ : ℝ) : ℂ) /
                  ((gammaNormalizer f D j : ℝ) : ℂ))‖ *
            ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
                    polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖) := by
      intro Δ _
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw Δ)
      exact norm_mul_band_decomposition_le _ _ _ _ _ _ _
          (polynomialShort_band_top f orderFraction D a₀ j J₀ Δ hMband)
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum3 := add_le_add (add_le_add hi hii) hiii
    refine le_trans hsum3 (le_of_eq ?_)
    ring
  have hCexp : (Cc + 2 * (Ct + Cb + 1) + Cp) * D * Real.exp (-(orderFraction * j)) =
      Cc * D * Real.exp (-(orderFraction * j)) +
        2 * ((Ct + Cb + 1) * D * Real.exp (-(orderFraction * j))) +
        Cp * D * Real.exp (-(orderFraction * j)) := by ring
  rw [hCexp]
  linarith [hvan, hcent, hBsum, hcap_part]

open scoped Classical in
/-- **Native matching-parity rank count.** Fix a newform `f`, a local class `(s₀, r₀)`,
`0 < aₑ < a₀ < a₁ < a_f` and a smooth nonnegative weight `Φ` with support in `[a₀, a₁]`. For
sufficiently large `J`, there is `C > 0` such that for all sufficiently large `D` and every
`J ≤ j ≤ L / 64` (`L = log D`),
`∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D), r_{f,Δ} > j + 2 ⌊ϱ j⌋, ε_Δ = (-1)^j} Φ(|Δ|/D) ≤ C D e^{-ϱ j}`. -/
theorem nativeParityRankCount_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hr₀ : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦn : ∀ x, 0 ≤ Φ x) (hΦt : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, J₀ ≤ J → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ,
      J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
          (fun Δ => j + 2 * ⌊orderFraction * j⌋₊ < analyticRank f Δ ∧
            primitiveRootNumber f Δ = (-1 : ℂ) ^ j),
          Φ (|(Δ : ℝ)| / D)
        ≤ C * D * Real.exp (-(orderFraction * j)) := by
  classical
  -- Fixed data: the band sum's threshold and the fixed anchor.
  obtain ⟨Jb, hJb⟩ := detectorBandSum_le hRP f s₀ r₀ hs₀ hr₀ hsr ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f
    Φ hΦs hΦn hΦt
  let J₀ : ℕ := max (initialDerivativeOrder f) Jb
  have hJ₀i : initialDerivativeOrder f ≤ J₀ := le_max_left _ _
  have hJ₀b : Jb ≤ J₀ := le_max_right _ _
  have hJ₀one : (1 : ℕ) ≤ J₀ := by
    have hpos : 0 < initialDerivativeOrder f := by
      unfold initialDerivativeOrder
      omega
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos hJ₀i)
  -- The counting bounds, all at the fixed anchor `J₀` (their constants do not depend on `J`).
  obtain ⟨Dc, Cc, hCc, hcem⟩ := centeredDetector_actual_le hRP f s₀ r₀ hs₀ hr₀ hsr ae a₀ a₁ af hae
      hea₀
    ha₀₁ ha₁f Φ hΦs hΦn hΦt J₀ hJ₀i
  obtain ⟨Dt, Ct, hCt, htin⟩ := sum_norm_polynomialShort_outside_cap_le hRP f s₀ r₀ hs₀ hr₀ hsr a₀
      a₁
    (by nlinarith [hae, hea₀]) ha₀₁ Φ hΦs hΦn hΦt J₀ hJ₀i
  obtain ⟨Dp, Cp, hCp, hcap⟩ := sum_weight_cap_le hRP f s₀ r₀ hs₀ hr₀ hsr a₀ a₁
    (by nlinarith [hae, hea₀]) ha₀₁ Φ hΦs hΦn hΦt J₀ hJ₀i
  obtain ⟨Cb, hCb, Db, hbnd⟩ := hJb J₀ hJ₀b
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := smooth_support_bounded a₀ a₁ Φ (hΦs.continuous) hΦt
  obtain ⟨C6, hC6, hG⟩ := gammaNormalizer_bounds f
  have ha0pos : 0 < a₀ := by nlinarith [hae, hea₀]
  have ha1pos : 0 ≤ a₁ := by nlinarith [ha₀₁, ha0pos]
  -- The polynomial Gamma-tail error (truncation of `S^{P,sm}` to `S^{P,fin}`).
  obtain ⟨Dtr, Atr, htr⟩ := norm_polynomialSmooth_sub_polynomialFinite_le hRP f hae hea₀ ha₀₁ ha₁f
  obtain ⟨Ctr, htr'⟩ := htr orderFraction orderFraction_pos le_rfl
  -- The negligibility threshold for the truncation contribution.
  obtain ⟨Dn, hDn⟩ := exists_mul_exp_sub_sq_le_one
    (3 + 1 / 100 + |coefficientCost orderFraction| + orderFraction + |Atr|)
    ((2 * a₁ + 3) * MΦ * C6 * max Ctr 0)
  -- The common lower bound `D₀`, large enough for the last band to be nonempty and for all the
  -- thresholds above; it depends only on the fixed data, not on `J`, `D` or `j`.
  refine ⟨J₀, Cc + 2 * (Ct + Cb + 1) + Cp, by positivity, ?_⟩
  intro J hJ
  refine ⟨max (Real.exp (16 ^ ((J₀ : ℝ) / 8) * 2))
    (max Dc (max Dt (max Dp (max Db (max Dtr (max Dn 3)))))), ?_⟩
  intro D hD j hjJ hjL
  -- The claim at one scale `D` and one order `j`.
  have hDe : Real.exp (16 ^ ((J₀ : ℝ) / 8) * 2) ≤ D := le_trans (le_max_left _ _) hD
  have hD1' : max Dc (max Dt (max Dp (max Db (max Dtr (max Dn 3))))) ≤ D :=
    le_trans (le_max_right _ _) hD
  have hDc : Dc ≤ D := le_trans (le_max_left _ _) hD1'
  have hDt : Dt ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD1'
  have hD2' : max Dp (max Db (max Dtr (max Dn 3))) ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD1'
  have hDp : Dp ≤ D := le_trans (le_max_left _ _) hD2'
  have hDb : Db ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD2'
  have hD3' : max Dtr (max Dn 3) ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD2'
  have hDtr : Dtr ≤ D := le_trans (le_max_left _ _) hD3'
  have hDn' : Dn ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD3'
  have hD3 : 3 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD3'
  have hD1 : 1 < D := by linarith
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < logScale D := Real.log_pos hD1
  have hrp : 0 < (16 : ℝ) ^ ((J₀ : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
  have hLbig : 16 ^ ((J₀ : ℝ) / 8) < logScale D := by
    have h1 : 16 ^ ((J₀ : ℝ) / 8) * 2 ≤ logScale D := by
      unfold logScale
      have := Real.log_le_log (Real.exp_pos _) hDe
      rwa [Real.log_exp] at this
    linarith
  have hMband : 1 ≤ bandCount D J₀ := bandCount_one_le J₀ hJ₀one hLbig
  have hjJ₀ : J₀ ≤ j := le_trans hJ hjJ
  have hj32 : (j : ℝ) ≤ logScale D / 32 := by linarith
  have hjL1 : (j : ℝ) ≤ logScale D := by linarith
  have hJi : initialDerivativeOrder f ≤ j := le_trans hJ₀i hjJ₀
  have hGb := hG D j (by unfold modelShift; positivity) (by
    unfold modelShift
    rw [div_le_iff₀ hLpos]; linarith)
  have hGpos : 0 < gammaNormalizer f D j := lt_of_lt_of_le (inv_pos.2 hC6) hGb.1
  have hGinv : (gammaNormalizer f D j)⁻¹ ≤ C6 := by
    have := inv_anti₀ (inv_pos.2 hC6) hGb.1
    rwa [inv_inv] at this
  have hbD : ∑ i ∈ Finset.range (bandCount D J₀), ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J₀ i) j Δ)‖
        ≤ Cb * D * Real.exp (-(orderFraction * j)) := by
    refine le_trans (hbnd D hDb j hjJ₀ hjL) ?_
    exact mul_le_mul_of_nonneg_left (exp_neg_j_le_orderFraction j) (by positivity)
  have htrD : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      ‖polynomialSmooth f orderFraction D a₀ bandTop j Δ -
          polynomialFinite f orderFraction D a₀ ae af bandTop j Δ‖ ≤
        max Ctr 0 * Real.exp (coefficientCost orderFraction * j) * D ^ Atr *
          Real.exp (-(logScale D) ^ 2 / 4) := by
    intro Δ hΔ
    have hF := (Finset.mem_filter.mp hΔ).2
    have hlo : ae * D ≤ |(Δ : ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_right hea₀.le hDpos.le) hF.2.1
    have hhi : |(Δ : ℝ)| ≤ af * D :=
      le_trans hF.2.2 (mul_le_mul_of_nonneg_right ha₁f.le hDpos.le)
    refine le_trans (htr' D hDtr j hJi hj32 bandTop (by norm_num [bandTop])
      (by norm_num [bandTop]) Δ hlo hhi) ?_
    gcongr
    exact le_max_left _ _
  have hneg := hDn D hDn'
  exact nativeParityRankCount_le_at_scale hRP f s₀ r₀ hs₀ hr₀ hsr ae a₀ a₁ af ha1pos Φ hΦn
      MΦ hMΦ0 hMΦ C6 hC6
    D j J₀ hD1 hjL1 hMband hGpos hGinv Cc Ct Cb Cp (max Ctr 0) Atr (le_max_right _ _)
    (hcem D hDc j hjJ₀ hjL) (htin D hDt j hjJ₀ hjL) (hcap D hDp j hjJ₀ hjL) hbD htrD hneg

end AnalyticRankExpDecay

end
