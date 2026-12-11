module

public import AnalyticRankExpDecay.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SecondMoment.SmoothWeightNorm
import AnalyticRankExpDecay.Twists.Associativity
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.NativeClasses
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The primitive shifted second norm

For a newform `g`, `B ≥ 1`, `0 < x ≤ 1/8` and `τ ∈ ℝ`,
`(∑_{|Δ| ≤ B} |L(1/2 + x + iτ, g ⊗ χ_Δ)|²)^{1/2} ≤ C B^{1/2} x⁻¹ (1 + |τ|)²`, the sum running
over the fundamental discriminants `Δ`; by Cauchy–Schwarz the same bound controls the product
moment `∑_Δ |L(z₁, g ⊗ χ_Δ) L(z₂, g ⊗ χ_Δ)|` off the critical line.

Write `Δ = δ e` with `δ` the bad part and `g_δ` the primitive seed, so that the coefficients of the
primitive twist are `λ_{g_δ}(n) χ_e(n)`. The dyadic partition of unity `∑_j G(n/2^j) = 1` of the
Li cutoff `G` splits the twisted series into blocks
`b_j(s) = ∑_n λ_{g_δ}(n) χ_e(n) n^{-s} G(n/2^j)`. For `s = 1/2 + y + it` each block is `2^{-jy}`
times a smooth sum with weight `u^{-y} G(u)`, whose `C⁴` norm is bounded uniformly in
`0 < y ≤ 3`, so the length-independent bound `liSmoothWeight_norm_le` applies over each dyadic
range of discriminants. The block series is holomorphic on `Re s > 1/2` and equals the Dirichlet
series (`hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL`) on `Re s > 1`, hence equals
`L(s, g ⊗ χ_Δ)` there by the identity theorem. Minkowski's inequality in `ℓ²` and the geometric
sums over `j` (`≤ 3/x`) and over the dyadic ranges (`≤ 4 √B`) finish the bound.

## Main results

* `primitive_shifted_second_norm`: the `ℓ²` bound of `L(1/2 + x + iτ, g ⊗ χ_Δ)` over `|Δ| ≤ B`.
* `primitive_shifted_product_moment`: `∑_{|Δ| ≤ B} |L(z₁, g ⊗ χ_Δ) L(z₂, g ⊗ χ_Δ)| ≤
  C B ε⁻² (1 + |τ₁|)² (1 + |τ₂|)²` for `ε ≤ Re zᵢ - 1/2 ≤ 1/8`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Smoothness of the Li cutoff -/

/-- Every derivative of `G` is bounded. -/
private lemma liCutoff_iteratedDeriv_bounded (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |iteratedDeriv k liCutoff u| ≤ B := by
  have hcont := ContDiff.continuous_iteratedDeriv' k (liCutoff_contDiff.of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (3 / 4 : ℝ) 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|B|, abs_nonneg _, fun u => ?_⟩
  by_cases h1 : u < 3 / 4
  · have he : Set.EqOn liCutoff (fun _ => 0) (Set.Iio (3 / 4)) := fun x hx =>
      liCutoff_eq_zero_of_le (le_of_lt hx)
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio k h1]
    simp
  · by_cases h2 : 2 < u
    · have he : Set.EqOn liCutoff (fun _ => 0) (Set.Ioi 2) := fun x hx =>
        liCutoff_eq_zero_of_ge (le_of_lt hx)
      rw [he.iteratedDeriv_of_isOpen isOpen_Ioi k h2]
      simp
    · have := hB u ⟨le_of_not_gt h1, le_of_not_gt h2⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self B)

/-! ### The shifted weights `W_y(u) = u^{-y} G(u)` -/

/-- Real part of the shifted weight. -/
private noncomputable def shiftedWeight (y u : ℝ) : ℝ := u ^ (-y) * liCutoff u

/-- The shifted weight `W_y(u) = u^{-y} G(u)` as a complex function. -/
private noncomputable def shiftedWeightComplex (y : ℝ) (u : ℝ) : ℂ := ((shiftedWeight y u : ℝ) : ℂ)

private lemma shiftedWeight_eq_zero_of_le {y u : ℝ} (hu : u ≤ 3 / 4) : shiftedWeight y u = 0 := by
  rw [shiftedWeight, liCutoff_eq_zero_of_le hu, mul_zero]

private lemma shiftedWeight_eq_zero_of_ge {y u : ℝ} (hu : 2 ≤ u) : shiftedWeight y u = 0 := by
  rw [shiftedWeight, liCutoff_eq_zero_of_ge hu, mul_zero]

private lemma shiftedWeight_contDiff (y : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shiftedWeight y) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : 1 / 2 < u
  · exact (Real.contDiffAt_rpow_const_of_ne (by linarith)).mul liCutoff_contDiff.contDiffAt
  · push Not at hu
    have hev : shiftedWeight y =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show u < 3 / 4 by linarith)] with v hv
      exact shiftedWeight_eq_zero_of_le (le_of_lt hv)
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma shiftedWeightComplex_contDiff (y : ℝ) : ContDiff ℝ (⊤ : ℕ∞)
    (shiftedWeightComplex y) :=
  Complex.ofRealCLM.contDiff.comp (shiftedWeight_contDiff y)

private lemma shiftedWeightComplex_support (y : ℝ) : Function.support (shiftedWeightComplex y) ⊆
    Set.Icc (3 / 4 : ℝ) 2 := by
  intro u hu
  by_contra h
  apply hu
  rcases not_and_or.mp h with h | h
  · simp [shiftedWeightComplex, shiftedWeight_eq_zero_of_le (le_of_lt (not_le.mp h))]
  · simp [shiftedWeightComplex, shiftedWeight_eq_zero_of_ge (le_of_lt (not_le.mp h))]

private lemma shiftedWeightComplex_hasCompactSupport (y : ℝ) : HasCompactSupport
    (shiftedWeightComplex y) :=
  HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (3 / 4 : ℝ) 2)) (fun u hu => by
    by_contra h
    exact hu (shiftedWeightComplex_support y h))

/-- Uniform `C⁴` bound for the shifted weights, `0 < y ≤ 3`. -/
private lemma shiftedWeightComplex_smoothFourNorm_le :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y : ℝ, 0 < y → y ≤ 3 → smoothFourNorm (shiftedWeightComplex y) ≤ S := by
  choose B hB0 hB using liCutoff_iteratedDeriv_bounded
  set B' : ℝ := ∑ k ∈ Finset.range 5, B k with hB'
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun k _ => hB0 k
  have hBk : ∀ k ≤ 4, B k ≤ B' := fun k hk =>
    Finset.single_le_sum (f := B) (fun k _ => hB0 k) (Finset.mem_range.mpr (by omega))
  set S : ℝ := 16 * (7 : ℝ) ^ 4 * (2 : ℝ) ^ (7 : ℝ) * B' with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨S, hS0, fun y hy0 hy3 => ?_⟩
  have hpt : ∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j (shiftedWeight y) u| ≤ S := by
    intro j hj u
    by_cases hu : 1 / 2 < u
    · have hu0 : 0 < u := by linarith
      have hEq : Set.EqOn (shiftedWeight y) (fun v => v ^ (-y) * liCutoff v) (Set.Ioi 0) :=
          fun v _ => rfl
      have hra : ContDiffAt ℝ j (fun v : ℝ => v ^ (-y)) u :=
          Real.contDiffAt_rpow_const_of_ne hu0.ne'
      have hwa : ContDiffAt ℝ j liCutoff u :=
        (liCutoff_contDiff.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffAt
      rw [show shiftedWeight y = fun v => v ^ (-y) * liCutoff v from rfl,
          iteratedDeriv_fun_mul hra hwa]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i (fun v : ℝ => v ^ (-y)) u *
            iteratedDeriv (j - i) liCutoff u| ≤ (j.choose i : ℝ) *
                ((7 : ℝ) ^ 4 * (2 : ℝ) ^ (7 : ℝ) * B') := by
        intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hr : |iteratedDeriv i (fun v : ℝ => v ^ (-y)) u| ≤ (7 : ℝ) ^ 4 *
            (2 : ℝ) ^ (7 : ℝ) := by
          rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const,
              descPochhammer_eval_eq_prod_range,
            abs_mul, Finset.abs_prod]
          have hprod : ∏ l ∈ Finset.range i, |-y - (l : ℝ)| ≤ (7 : ℝ) ^ 4 := by
            calc
              ∏ l ∈ Finset.range i, |-y - (l : ℝ)| ≤ ∏ _l ∈ Finset.range i, (7 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l hl => by
                  have hl' : (l : ℝ) ≤ 4 := by
                    have : l < i := Finset.mem_range.mp hl
                    exact_mod_cast (show l ≤ 4 by omega)
                  rw [show -y - (l : ℝ) = -(y + l) by ring, abs_neg,
                    abs_of_nonneg (by positivity)]
                  linarith)
              _ = (7 : ℝ) ^ i := by simp
              _ ≤ (7 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
          have hpw : |u ^ (-y - (i : ℝ))| ≤ (2 : ℝ) ^ (7 : ℝ) := by
            rw [abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
            calc
              u ^ (-y - (i : ℝ)) ≤ (1 / 2 : ℝ) ^ (-y - (i : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hu.le
                  (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
              _ = (2 : ℝ) ^ (y + (i : ℝ)) := by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                ring_nf
              _ ≤ (2 : ℝ) ^ (7 : ℝ) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have : (i : ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
                linarith
          exact mul_le_mul hprod hpw (abs_nonneg _) (by positivity)
        have hw : |iteratedDeriv (j - i) liCutoff u| ≤ B' := (hB _ u).trans (hBk _ (by omega))
        calc
          (j.choose i : ℝ) * |iteratedDeriv i (fun v : ℝ => v ^ (-y)) u| *
              |iteratedDeriv (j - i) liCutoff u|
              ≤ (j.choose i : ℝ) * ((7 : ℝ) ^ 4 * (2 : ℝ) ^ (7 : ℝ)) * B' :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) hw (abs_nonneg _)
                  (by positivity)
          _ = (j.choose i : ℝ) * ((7 : ℝ) ^ 4 * (2 : ℝ) ^ (7 : ℝ) * B') := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hsum, hS]
      have h2j : (2 : ℝ) ^ j ≤ 16 := by
        calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
          _ = 16 := by norm_num
      have : 0 ≤ (7 : ℝ) ^ 4 * (2 : ℝ) ^ (7 : ℝ) * B' := by positivity
      nlinarith
    · push Not at hu
      have he : Set.EqOn (shiftedWeight y) (fun _ => 0) (Set.Iio (3 / 4)) := fun v hv =>
        shiftedWeight_eq_zero_of_le (le_of_lt hv)
      rw [he.iteratedDeriv_of_isOpen isOpen_Iio j (show u < 3 / 4 by linarith)]
      simp only [iteratedDeriv_const]
      split_ifs <;> simp [hS0]
  unfold smoothFourNorm
  refine csSup_le ⟨‖iteratedDeriv 0 (shiftedWeightComplex y) 0‖, 0, by norm_num, 0, rfl⟩ ?_
  rintro a ⟨j, hj, u, rfl⟩
  rw [show shiftedWeightComplex y = fun u => ((shiftedWeight y u : ℝ) : ℂ) from rfl,
      iteratedDeriv_ofReal_comp,
    Complex.norm_real, Real.norm_eq_abs]
  exact hpt j hj u

/-! ### Dyadic blocks of the twisted series -/

/-- The dyadic block `b_j(s) = ∑_{1 ≤ n ≤ 2^{j+1}} λ_h(n) χ_e(n) n^{-s} G(n / 2^j)`. -/
private noncomputable def dyadicBlock (h : HolomorphicNewform) (e : ℤ) (j : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊, ((normalizedHeckeCoeff h n : ℝ) : ℂ) *
    quadraticCharacter e (n : ℤ) * (n : ℂ) ^ (-s) * ((liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ)

/-- `n^{-s} G(n/N) = N^{-y} n^{-1/2 - it} W_y(n/N)` for `s = 1/2 + y + it`, `n ≥ 1`, `N > 0`. -/
private lemma cpow_mul_liCutoff_eq {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) (y t : ℝ) :
    (n : ℂ) ^ (-((((1 / 2 + y : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) *
        ((liCutoff ((n : ℝ) / N) : ℝ) : ℂ) =
      ((N ^ (-y) : ℝ) : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        shiftedWeightComplex y ((n : ℝ) / N)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit : -((((1 / 2 + y : ℝ)) : ℂ) + (t : ℂ) * Complex.I) =
      (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) + (((-y : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.cpow_add _ _ hn0]
  have hc : (n : ℂ) ^ (((-y : ℝ)) : ℂ) = (((n : ℝ) ^ (-y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hnR.le]; push_cast; ring_nf
  rw [hc]
  have hr : (n : ℝ) ^ (-y) = N ^ (-y) * ((n : ℝ) / N) ^ (-y) := by
    rw [Real.div_rpow hnR.le hN.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hN _).ne']
  rw [hr]
  simp only [shiftedWeightComplex, shiftedWeight]
  push_cast
  ring

/-- The block rewritten with the shifted weight. -/
private lemma dyadicBlock_eq (h : HolomorphicNewform) (e : ℤ) (j : ℕ) (y t : ℝ) :
    dyadicBlock h e j ((((1 / 2 + y : ℝ)) : ℂ) + (t : ℂ) * Complex.I) =
      ((((2 : ℝ) ^ j) ^ (-y) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊, ((normalizedHeckeCoeff h n : ℝ) : ℂ) *
          quadraticCharacter e (n : ℤ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
            shiftedWeightComplex y ((n : ℝ) / (2 : ℝ) ^ j) := by
  unfold dyadicBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [mul_assoc _ ((n : ℂ) ^ _), cpow_mul_liCutoff_eq hn1 (by positivity) y t]
  ring

open scoped Classical in
/-- The `ℓ²` bound of a dyadic block over a dyadic range of discriminants (from the smooth Li weight
bound), for `s = 1/2 + y + it`, `0 < y ≤ 3`. -/
private lemma dyadicBlock_l2_le (hRP : RamanujanPetersson) (h : HolomorphicNewform) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y t M : ℝ) (j : ℕ), 0 < y → y ≤ 3 → 1 ≤ M →
      Real.sqrt (∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
          ‖dyadicBlock h m j ((((1 / 2 + y : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        ((2 : ℝ) ^ j) ^ (-y) * (K * Real.sqrt M * (1 + |t|) ^ 2) := by
  obtain ⟨C, hC0, hCb⟩ := liSmoothWeight_norm_le hRP h
  obtain ⟨S, hS0, hS⟩ := shiftedWeightComplex_smoothFourNorm_le
  refine ⟨C * S, mul_nonneg hC0 hS0, fun y t M j hy0 hy3 hM => ?_⟩
  set N : ℝ := (2 : ℝ) ^ j with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hNy : 0 < N ^ (-y) := Real.rpow_pos_of_pos (by linarith) _
  have hb := hCb (shiftedWeightComplex y) (shiftedWeightComplex_contDiff y)
      (shiftedWeightComplex_hasCompactSupport y) (shiftedWeightComplex_support y) M N t hM hN1
  have hsum : ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
        ‖dyadicBlock h m j ((((1 / 2 + y : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      (N ^ (-y)) ^ 2 * ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
        ‖∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((normalizedHeckeCoeff h n : ℝ) : ℂ) *
          quadraticCharacter m (n : ℤ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
            shiftedWeightComplex y ((n : ℝ) / N)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [dyadicBlock_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNy, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNy.le]
  apply mul_le_mul_of_nonneg_left _ hNy.le
  refine hb.trans ?_
  have hsf := hS y hy0 hy3
  have : 0 ≤ Real.sqrt M * (1 + |t|) ^ 2 := by positivity
  calc
    C * (smoothFourNorm (shiftedWeightComplex y) * Real.sqrt M * (1 + |t|) ^ 2)
        = C * (smoothFourNorm (shiftedWeightComplex y) * (Real.sqrt M * (1 + |t|) ^ 2)) := by ring
    _ ≤ C * (S * (Real.sqrt M * (1 + |t|) ^ 2)) := by gcongr
    _ = C * S * Real.sqrt M * (1 + |t|) ^ 2 := by ring

/-- A nonzero integer lies in the dyadic range `[2^i, 2^{i+1})`, `i = ⌊log₂ |e|⌋`. -/
private lemma mem_liDyadicRange_log {e : ℤ} (he : e ≠ 0) :
    e ∈ liDyadicRange ((2 : ℝ) ^ (Nat.log 2 e.natAbs)) := by
  have hpos : e.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr he
  have h1 : 2 ^ Nat.log 2 e.natAbs ≤ e.natAbs := Nat.pow_log_le_self 2 hpos
  have h2 : e.natAbs < 2 ^ (Nat.log 2 e.natAbs).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  have habs : |(e : ℝ)| = (e.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h1' : (2 : ℝ) ^ Nat.log 2 e.natAbs ≤ |(e : ℝ)| := by rw [habs]; exact_mod_cast h1
  have h2' : |(e : ℝ)| < 2 * (2 : ℝ) ^ Nat.log 2 e.natAbs := by
    rw [habs, ← pow_succ']; exact_mod_cast h2
  unfold liDyadicRange
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, h1', h2'⟩
  · have := (abs_le.mp (le_of_lt (lt_of_lt_of_le h2' (Int.le_ceil _)))).1
    exact_mod_cast this
  · have := (abs_le.mp (le_of_lt (lt_of_lt_of_le h2' (Int.le_ceil _)))).2
    exact_mod_cast this

/-- A single block is bounded by the `ℓ²` sum over its dyadic range. -/
private lemma norm_le_sqrt_sum {S : Finset ℤ} {F : ℤ → ℂ} {m : ℤ} (hm : m ∈ S) :
    ‖F m‖ ≤ Real.sqrt (∑ m' ∈ S, ‖F m'‖ ^ 2) := by
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun m' => ‖F m'‖ ^ 2) (fun _ _ => sq_nonneg _) hm

/-! ### The blocks sum to the Dirichlet series for `Re s > 1` -/

/-- The dyadic partition of unity at an integer, `0` at `n = 0`. -/
private lemma liCutoff_dyadic_hasSum_natCast (n : ℕ) :
    HasSum (fun j : ℕ => liCutoff ((n : ℝ) / 2 ^ j)) (if n = 0 then 0 else 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [ite_true, Nat.cast_zero, zero_div]
    rw [show liCutoff 0 = 0 from liCutoff_eq_zero_of_le (by norm_num)]
    exact hasSum_zero
  · rw [ite_eq_right (by omega)]
    exact liCutoff_dyadic_hasSum (by exact_mod_cast hn)

/-- For `Re s > 1` the dyadic blocks of `λ_h χ_e` sum to `L(s, H)` when `λ_H = λ_h χ_e`. -/
private lemma tsum_dyadicBlock_eq (hRP : RamanujanPetersson) (h H : HolomorphicNewform) (e : ℤ)
    (hcoef : ∀ n : ℕ, 1 ≤ n → ((normalizedHeckeCoeff H n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ))
    {s : ℂ} (hs : 1 < s.re) :
    ∑' j : ℕ, dyadicBlock h e j s = unitaryL H s := by
  obtain ⟨hsumm, hHas⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP H s hs
  set a : ℕ → ℂ := fun n => ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) *
    (n : ℂ) ^ (-s) with hadef
  have hs0 : -s ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have ha : ∀ n, a n = ((normalizedHeckeCoeff H n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a, Complex.zero_cpow hs0]
    · simp only [a]; rw [hcoef n hn]
  have ha0 : a 0 = 0 := by simp [a, Complex.zero_cpow hs0]
  set f : ℕ → ℕ → ℂ := fun j n => a n * ((liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) with hfdef
  have hf0 : ∀ j, ∀ n ∉ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊, f j n = 0 := by
    intro j n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    simp only [f]
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this
      rw [ha0, zero_mul]
    · push Not at hn
      have hlt : 2 * (2 : ℝ) ^ j < n := (Nat.floor_lt (by positivity)).mp hn
      have h2 : 2 ≤ (n : ℝ) / (2 : ℝ) ^ j := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [liCutoff_eq_zero_of_ge h2]
      simp
  have hblock : ∀ j, dyadicBlock h e j s = ∑' n, f j n := by
    intro j
    rw [tsum_eq_sum (hf0 j)]
    unfold dyadicBlock
    apply Finset.sum_congr rfl
    intro n _
    simp only [f, a]
  have hrow : ∀ j, Summable (f j) := fun j => summable_of_ne_finset_zero (hf0 j)
  have hcol : ∀ n, HasSum (fun j => f j n) (a n) := by
    intro n
    have hW := (liCutoff_dyadic_hasSum_natCast n)
    have hWc : HasSum (fun j : ℕ => ((liCutoff ((n : ℝ) / 2 ^ j) : ℝ) : ℂ))
        (((if n = 0 then 0 else 1 : ℝ)) : ℂ) := Complex.hasSum_ofReal.mpr hW
    have := hWc.mul_left (a n)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [f, ha0, zero_mul]
      exact hasSum_zero
    · simpa [ite_eq_right (show n ≠ 0 by omega)] using this
  have hnorm_a : Summable (fun n => ‖a n‖) := by
    refine hsumm.congr (fun n => ?_)
    rw [ha n]
  -- absolute summability on `ℕ × ℕ`
  have hg : ∀ j n, ‖f j n‖ = ‖a n‖ * liCutoff ((n : ℝ) / (2 : ℝ) ^ j) := by
    intro j n
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg _)]
  have hswap : Summable (fun p : ℕ × ℕ => ‖f p.2 p.1‖) := by
    rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · simp only [hg]
      exact ((liCutoff_dyadic_hasSum_natCast n).mul_left ‖a n‖).summable
    · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => norm_nonneg _) (fun n => ?_)
        hnorm_a
      simp only [hg]
      rw [((liCutoff_dyadic_hasSum_natCast n).mul_left ‖a n‖).tsum_eq]
      split_ifs <;> simp [norm_nonneg]
  have hprod : Summable (Function.uncurry f) := by
    refine Summable.of_norm ?_
    have := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hswap
    refine this.congr (fun p => ?_)
    rfl
  have hcomm := hprod.tsum_comm' hrow (fun n => (hcol n).summable)
  simp_rw [hblock]
  rw [← hcomm]
  simp_rw [(hcol _).tsum_eq]
  rw [← hHas.tsum_eq]
  exact tsum_congr ha

/-! ### Analytic continuation of the block series -/

private lemma mul_div_mul_mul_inv_inv_cancel {A B C L : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    A * (B / C) * L * C * B⁻¹ * A⁻¹ = L := by
  field_simp

/-- `L(s, g ⊗ χ_Δ)` is holomorphic on `Re s > 1/2` (from the entire completion). -/
private lemma twistL_differentiableOn (g : HolomorphicNewform) {Δ : ℤ} :
    DifferentiableOn ℂ (twistL g Δ) {s : ℂ | 1 / 2 < s.re} := by
  set κ : ℂ := (weight g : ℂ) / 2 with hκ
  set r : ℝ := Real.sqrt (level (primitiveTwist g Δ) : ℝ) / (2 * Real.pi) with hr
  have hr0 : 0 < r := by
    apply div_pos _ (by positivity)
    apply Real.sqrt_pos.mpr
    exact_mod_cast (primitiveTwist g Δ).one_le_q
  have hκre : 0 ≤ κ.re := by
    rw [hκ, Complex.div_ofNat_re, Complex.natCast_re]; positivity
  set Φ : ℂ → ℂ := fun s => primitiveCentralCompletion g Δ (s - 1 / 2) * Complex.Gamma κ *
    (Complex.Gamma (κ + (s - 1 / 2)))⁻¹ * ((r : ℂ) ^ (-(s - 1 / 2))) with hΦ
  have hΦd : Differentiable ℂ Φ := by
    have h1 : Differentiable ℂ (fun s : ℂ => primitiveCentralCompletion g Δ (s - 1 / 2)) :=
      (differentiable_primitiveCentralCompletion g Δ).comp (differentiable_id.sub_const _)
    have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma (κ + (s - 1 / 2)))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const _).add (differentiable_id.sub_const _))
    have h3 : Differentiable ℂ (fun s : ℂ => (r : ℂ) ^ (-(s - 1 / 2))) :=
      (differentiable_id.sub_const _).neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hr0.ne'))
    exact ((h1.mul (differentiable_const _)).mul h2).mul h3
  refine hΦd.differentiableOn.congr ?_
  intro s hs
  have hs : 1 / 2 < s.re := hs
  have hz : 0 < (κ + (s - 1 / 2)).re := by
    simp only [Complex.add_re, Complex.sub_re]
    norm_num
    linarith
  have hE := primitiveCentralCompletion_eq_gamma_mul_twistL g (Delta := Δ) (z := s - 1 / 2) hz
  rw [show (1 : ℂ) / 2 + (s - 1 / 2) = s by ring] at hE
  have hΓ : Complex.Gamma (κ + (s - 1 / 2)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hΓκ : Complex.Gamma κ ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    have : (0 : ℝ) < (weight g : ℝ) := by
      have h2 := g.two_le_k
      have : 0 < weight g := by unfold weight; omega
      exact_mod_cast this
    have hre : ((weight g : ℂ) / 2).re = (weight g : ℝ) / 2 := by
      rw [Complex.div_ofNat_re]; simp
    rw [hκ, hre]
    exact div_pos this two_pos
  have hrz : ((r : ℂ) ^ (s - 1 / 2)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')]
    exact Complex.exp_ne_zero _
  simp only [hΦ]
  rw [hE, Complex.cpow_neg]
  exact (mul_div_mul_mul_inv_inv_cancel hrz hΓ hΓκ).symm

private lemma dyadicBlock_differentiable (h : HolomorphicNewform) (e : ℤ) (j : ℕ) :
    Differentiable ℂ (dyadicBlock h e j) := by
  change Differentiable ℂ (fun s => dyadicBlock h e j s)
  simp only [dyadicBlock]
  apply Differentiable.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  exact (((differentiable_const _).mul (differentiable_const _)).mul
    (differentiable_id.neg.const_cpow (Or.inl hn0))).mul (differentiable_const _)

/-- `2^{-j y} ≤ (2^{-x/2})^j` for `y ≥ x/2`. -/
private lemma two_pow_rpow_le {x y : ℝ} (hxy : x / 2 ≤ y) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (-y) ≤ ((2 : ℝ) ^ (-(x / 2))) ^ j := by
  rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(x / 2))) j, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- For `s = 1/2 + x + iτ` with `0 < x ≤ 1`, `L(s, g ⊗ χ_Δ)` is the sum of the dyadic blocks of
`λ_h χ_e`, whenever `λ_{(g ⊗ χ_Δ)^new} = λ_h χ_e` and `e` is fundamental. -/
private lemma twistL_eq_tsum_dyadicBlock (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {Δ e : ℤ} (hefund : IsFundamental e)
    (hcoef : ∀ n : ℕ, 1 ≤ n → ((normalizedHeckeCoeff (primitiveTwist g Δ) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ))
    {x τ : ℝ} (hx : 0 < x) (hx3 : x ≤ 1) :
    twistL g Δ ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I) =
      ∑' j : ℕ, dyadicBlock h e j ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I) := by
  classical
  obtain ⟨K, hK0, hK⟩ := dyadicBlock_l2_le hRP h
  set T : ℝ := |τ| + 1 with hT
  set V : Set ℂ := {s : ℂ | 1 / 2 + x / 2 < s.re} ∩ {s : ℂ | s.re < 7 / 2} ∩
    {s : ℂ | s.im < T} ∩ {s : ℂ | -T < s.im} with hV
  have hVopen : IsOpen V :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
        (isOpen_lt Complex.continuous_im continuous_const)).inter
          (isOpen_lt continuous_const Complex.continuous_im)
  have hVconv : Convex ℝ V :=
    (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      (convex_halfSpace_im_lt _)).inter (convex_halfSpace_im_gt _)
  have hVhalf : V ⊆ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have := hs.1.1.1
    change 1 / 2 < s.re
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hF : DifferentiableOn ℂ (twistL g Δ) V := (twistL_differentiableOn g).mono hVhalf
  set M : ℝ := (2 : ℝ) ^ (Nat.log 2 e.natAbs) with hMdef
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hemem : e ∈ (liDyadicRange M).filter (fun m => IsFundamental m) :=
    Finset.mem_filter.mpr ⟨mem_liDyadicRange_log hefund.ne_zero, hefund⟩
  set r : ℝ := (2 : ℝ) ^ (-(x / 2)) with hr
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set u : ℕ → ℝ := fun j => r ^ j * (K * Real.sqrt M * (1 + T) ^ 2) with hu
  have hus : Summable u := (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have hblk_le : ∀ j, ∀ s ∈ V, ‖dyadicBlock h e j s‖ ≤ u j := by
    intro j s hs
    set y : ℝ := s.re - 1 / 2 with hy
    have hs1 : 1 / 2 + x / 2 < s.re := hs.1.1.1
    have hs2 : s.re < 7 / 2 := hs.1.1.2
    have hs3 : s.im < T := hs.1.2
    have hs4 : -T < s.im := hs.2
    have hs_eq : s = (((1 / 2 + y : ℝ)) : ℂ) + (s.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [y]
    have hy0 : 0 < y := by rw [hy]; linarith
    have hy3 : y ≤ 3 := by rw [hy]; linarith
    rw [hs_eq]
    refine (norm_le_sqrt_sum hemem).trans ((hK y s.im M j hy0 hy3 hM).trans ?_)
    have him : |s.im| ≤ T := abs_le.mpr ⟨hs4.le, hs3.le⟩
    apply mul_le_mul (two_pow_rpow_le (by rw [hy]; linarith) j) _ (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hG : DifferentiableOn ℂ (fun s => ∑' j : ℕ, dyadicBlock h e j s) V :=
    Complex.differentiableOn_tsum_of_summable_norm hus
      (fun j => (dyadicBlock_differentiable h e j).differentiableOn) hVopen hblk_le
  have h3 : (3 : ℂ) ∈ V := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change 1 / 2 + x / 2 < (3 : ℂ).re
      simp only [Complex.re_ofNat]; linarith
    · change (3 : ℂ).re < 7 / 2
      simp only [Complex.re_ofNat]; norm_num
    · change (3 : ℂ).im < T
      simp only [Complex.im_ofNat]; positivity
    · change -T < (3 : ℂ).im
      simp only [Complex.im_ofNat]; linarith [abs_nonneg τ]
  have hev : twistL g Δ =ᶠ[nhds (3 : ℂ)] fun s => ∑' j : ℕ, dyadicBlock h e j s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3 : ℂ) ∈ {s : ℂ | 1 < s.re} by
        change (1 : ℝ) < (3 : ℂ).re
        simp only [Complex.re_ofNat]; norm_num)] with s hs
    exact (tsum_dyadicBlock_eq hRP h (primitiveTwist g Δ) e hcoef hs).symm
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hVopen)
    (hG.analyticOnNhd hVopen) hVconv.isPreconnected h3 hev
  apply heq
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change 1 / 2 + x / 2 < ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I).re
    simp; linarith
  · change ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I).re < 7 / 2
    simp; linarith
  · change ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I).im < T
    simp [hT]; linarith [le_abs_self τ]
  · change -T < ((((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I).im
    simp [hT]; linarith [neg_abs_le τ]

/-! ### Finite `ℓ²` bookkeeping -/

/-- Minkowski for a series of vectors indexed by a finite set. -/
private lemma l2_tsum_le {E : Finset ℤ} (v : ℕ → ℤ → ℂ)
    (hs : Summable (fun j => Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2))) :
    Real.sqrt (∑ e ∈ E, ‖∑' j, v j e‖ ^ 2) ≤ ∑' j, Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2) := by
  set V : ℕ → EuclideanSpace ℂ E := fun j => WithLp.toLp 2 (fun e : E => v j e) with hVdef
  have hnorm : ∀ j, ‖V j‖ = Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2) := by
    intro j
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_coe_sort E]
  have hsV : Summable (fun j => ‖V j‖) := hs.congr (fun j => (hnorm j).symm)
  have hV : Summable V := hsV.of_norm
  have happ : ∀ e : E, (∑' j, V j).ofLp e = ∑' j, v j e := by
    intro e
    have := (EuclideanSpace.proj e : EuclideanSpace ℂ E →L[ℂ] ℂ).map_tsum hV
    simpa [V] using this
  calc
    Real.sqrt (∑ e ∈ E, ‖∑' j, v j e‖ ^ 2) = ‖∑' j, V j‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      rw [← Finset.sum_coe_sort E]
      apply Finset.sum_congr rfl
      intro e _
      rw [happ e]
    _ ≤ ∑' j, ‖V j‖ := norm_tsum_le_tsum_norm hsV
    _ = ∑' j, Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2) := tsum_congr hnorm

/-- `√(∑ a_k) ≤ ∑ √a_k` for nonnegative terms. -/
private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.sqrt (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have ih' := ih hs
    have hS : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg hs
    have hT : 0 ≤ ∑ j ∈ s, Real.sqrt (a j) := Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
    rw [Real.sqrt_le_left (by positivity)]
    · have h1 := Real.sq_sqrt hai
      have h2 : Real.sqrt (∑ j ∈ s, a j) ^ 2 = ∑ j ∈ s, a j := Real.sq_sqrt hS
      nlinarith [Real.sqrt_nonneg (a i), Real.sqrt_nonneg (∑ j ∈ s, a j)]

private lemma sum_sqrt_two_pow_le (I : ℕ) :
    ∑ i ∈ Finset.range (I + 1), Real.sqrt ((2 : ℝ) ^ i) ≤ 4 * Real.sqrt ((2 : ℝ) ^ I) := by
  have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ]
    have hs : Real.sqrt ((2 : ℝ) ^ (I + 1)) = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ I) := by
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]
    rw [hs]
    have h0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ I) := Real.sqrt_nonneg _
    nlinarith

private lemma inv_one_sub_two_rpow_le {x : ℝ} (hx : 0 < x) (hx8 : x ≤ 1 / 8) :
    (1 - (2 : ℝ) ^ (-x))⁻¹ ≤ 3 / x := by
  have hlog : (2 / 3 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set u : ℝ := x * Real.log 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu]; nlinarith
  have hr : (2 : ℝ) ^ (-x) = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos (by norm_num), hu]; ring_nf
  have hexp : Real.exp (-u) ≤ 1 - u / 2 := by
    have h1 := Real.add_one_le_exp u
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
    nlinarith
  have hpos : x / 3 ≤ 1 - (2 : ℝ) ^ (-x) := by
    rw [hr]; nlinarith
  calc
    (1 - (2 : ℝ) ^ (-x))⁻¹ ≤ (x / 3)⁻¹ := inv_anti₀ (by positivity) hpos
    _ = 3 / x := by rw [inv_div]

/-- The coefficients of `(g ⊗ χ_{δ e})^new` are `λ_{g_δ}(n) χ_e(n)`. -/
private lemma coeff_primitiveTwist_decomp (g : HolomorphicNewform)
    {δ e : ℤ}
    (hδ : δ ∈ fixedDiscriminants g) (he : IsFundamental e)
    (hcop : Nat.Coprime e.natAbs (2 * level g)) (hD : IsFundamental (δ * e)) :
    ∀ n : ℕ, 1 ≤ n → ((normalizedHeckeCoeff (primitiveTwist g (δ * e)) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff (primitiveSeed g δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) := by
  intro n hn
  rw [← primitiveTwist_primitiveSeed_eq_primitiveTwist g hδ he hD]
  exact normalizedHeckeCoeff_primitiveTwist_of_coprime (primitiveSeed g δ)
    he (coprime_two_mul_level_primitiveSeed g hδ hcop) hn

open scoped Classical in
/-- **Primitive shifted second norm.** For every newform `g` there is a constant `C > 0` such that
for all `B ≥ 1`, `0 < x ≤ 1/8` and `τ ∈ ℝ`,
`(∑_{|Δ| ≤ B, Fund(Δ)} |L(1/2 + x + iτ, g ⊗ χ_Δ)|²)^{1/2} ≤ C B^{1/2} x⁻¹ (1 + |τ|)²`.
The sum runs over all fundamental discriminants `Δ` (including `Δ = 1`) with `|Δ| ≤ B`. -/
theorem primitive_shifted_second_norm (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B x τ : ℝ), 1 ≤ B → 0 < x → x ≤ 1 / 8 →
      Real.sqrt
          (∑ Δ ∈ (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun Δ : ℤ => IsFundamental Δ ∧ |(Δ : ℝ)| ≤ B),
            ‖twistL g Δ ((1 / 2 + x : ℝ) + (τ : ℂ) * Complex.I)‖ ^ 2) ≤
        C * B ^ (1 / 2 : ℝ) * x⁻¹ * (1 + |τ|) ^ 2 := by
  choose K hK0 hKb using fun δ : ℤ => dyadicBlock_l2_le hRP (primitiveSeed g δ)
  set FD : Finset ℤ := fixedDiscriminants g with hFD
  set Ksum : ℝ := ∑ δ ∈ FD, K δ with hKsum
  have hKsum0 : 0 ≤ Ksum := Finset.sum_nonneg fun δ _ => hK0 δ
  refine ⟨12 * Ksum + 1, by positivity, ?_⟩
  intro B x τ hB hx hx8
  set s : ℂ := (((1 / 2 + x : ℝ)) : ℂ) + (τ : ℂ) * Complex.I with hs
  set T : ℝ := (1 + |τ|) ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  set F : Finset ℤ := (Finset.Icc (-⌊B⌋) ⌊B⌋).filter
    (fun Δ : ℤ => IsFundamental Δ ∧ |(Δ : ℝ)| ≤ B) with hF
  -- the bad decomposition `Δ = δ e`
  have hdec0 : ∀ Δ : ℤ, ∃ p : ℤ × ℤ, IsFundamental Δ → (p.1 ∈ FD ∧ IsFundamental p.2 ∧
      Odd p.2 ∧ Nat.Coprime p.2.natAbs (2 * level g) ∧ Δ = p.1 * p.2) := by
    intro Δ
    by_cases hΔ : IsFundamental Δ
    · obtain ⟨p, hp, _⟩ := fundamental_bad_decomposition g hΔ
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun h => absurd h hΔ⟩
  choose dec hdec using hdec0
  have hFfund : ∀ Δ ∈ F, IsFundamental Δ := fun Δ hΔ => (Finset.mem_filter.mp hΔ).2.1
  -- the block series identity for every counted `Δ`
  have hL : ∀ Δ ∈ F, twistL g Δ s =
      ∑' j : ℕ, dyadicBlock (primitiveSeed g (dec Δ).1) (dec Δ).2 j s := by
    intro Δ hΔ
    have hfund := hFfund Δ hΔ
    obtain ⟨hδ, hefund, hodd, hcop, hΔeq⟩ := hdec Δ hfund
    have hD : IsFundamental ((dec Δ).1 * (dec Δ).2) := hΔeq ▸ hfund
    have hcoef := coeff_primitiveTwist_decomp g hδ hefund hcop hD
    rw [← hΔeq] at hcoef
    exact twistL_eq_tsum_dyadicBlock hRP g _ hefund hcoef hx (by linarith)
  -- dyadic data
  set E : Finset ℤ := (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun e : ℤ => IsFundamental e) with hE
  set I : ℕ := Nat.log 2 ⌊B⌋₊ with hI
  set D : ℕ → Finset ℤ := fun i => (liDyadicRange ((2 : ℝ) ^ i)).filter
    (fun m => IsFundamental m) with hD
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hfloor : ((⌊B⌋₊ : ℕ) : ℤ) = ⌊B⌋ := Int.natCast_floor_eq_floor hB0
  have hflpos : ⌊B⌋₊ ≠ 0 := (Nat.floor_pos.mpr hB).ne'
  have h2I : Real.sqrt ((2 : ℝ) ^ I) ≤ Real.sqrt B := by
    apply Real.sqrt_le_sqrt
    have h1 : 2 ^ I ≤ ⌊B⌋₊ := Nat.pow_log_le_self 2 hflpos
    have h2 : ((2 ^ I : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le hB0)
  set r : ℝ := (2 : ℝ) ^ (-x) with hr
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpowr : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-x) = r ^ j := by
    intro j
    rw [hr, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-x)) j, ← Real.rpow_mul (by norm_num), mul_comm]
  -- per-`δ` bound
  have hper : ∀ δ ∈ FD,
      Real.sqrt (∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖twistL g Δ s‖ ^ 2) ≤
        K δ * T * (4 * Real.sqrt B) * (3 / x) := by
    intro δ hδFD
    have hδfund : IsFundamental δ := isFundamental_mem_fixedDiscriminants hδFD
    have hδ0 : δ ≠ 0 := hδfund.ne_zero
    set v : ℕ → ℤ → ℂ := fun j e => dyadicBlock (primitiveSeed g δ) e j s with hv
    -- rewrite each `L(s, g ⊗ χ_Δ)` as a block series and reindex by `e`
    have hstep : ∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖twistL g Δ s‖ ^ 2 ≤
        ∑ e ∈ E, ‖∑' j : ℕ, v j e‖ ^ 2 := by
      have h1 : ∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖twistL g Δ s‖ ^ 2 =
          ∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖∑' j : ℕ, v j (dec Δ).2‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro Δ hΔ
        rw [Finset.mem_filter] at hΔ
        rw [hL Δ hΔ.1, hΔ.2]
      rw [h1, ← Finset.sum_image (f := fun e => ‖∑' j : ℕ, v j e‖ ^ 2)
        (s := F.filter (fun Δ => (dec Δ).1 = δ)) (g := fun Δ => (dec Δ).2)]
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          rw [Finset.mem_image] at he
          obtain ⟨Δ, hΔ, rfl⟩ := he
          rw [Finset.mem_filter] at hΔ
          have hΔF := hΔ.1
          have hfund := hFfund Δ hΔF
          obtain ⟨_, hefund, _, _, hΔeq⟩ := hdec Δ hfund
          rw [hE, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨?_, hefund⟩
          have hΔI := (Finset.mem_Icc.mp (Finset.mem_filter.mp hΔF).1)
          have habsΔ : |Δ| ≤ ⌊B⌋ := abs_le.mpr ⟨hΔI.1, hΔI.2⟩
          have hd1 : 1 ≤ |(dec Δ).1| := by rw [hΔ.2]; exact Int.one_le_abs hδ0
          have habse : |(dec Δ).2| ≤ |Δ| := by
            have hm : |Δ| = |(dec Δ).1| * |(dec Δ).2| := by rw [← abs_mul, ← hΔeq]
            rw [hm]
            nlinarith [abs_nonneg (dec Δ).2]
          exact abs_le.mp (habse.trans habsΔ)
        · intro e _ _
          positivity
      · intro Δ₁ h₁ Δ₂ h₂ h12
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at h₁ h₂
        obtain ⟨_, _, _, _, hΔ₁⟩ := hdec Δ₁ (hFfund Δ₁ h₁.1)
        obtain ⟨_, _, _, _, hΔ₂⟩ := hdec Δ₂ (hFfund Δ₂ h₂.1)
        rw [hΔ₁, hΔ₂, h₁.2, h₂.2]
        simp only at h12
        rw [h12]
    -- the `ℓ²` bound of each block over `E`
    have hblk : ∀ j : ℕ, Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2) ≤
        r ^ j * (K δ * T * (4 * Real.sqrt B)) := by
      intro j
      have hfib : ∑ e ∈ E, ‖v j e‖ ^ 2 ≤ ∑ i ∈ Finset.range (I + 1), ∑ e ∈ D i, ‖v j e‖ ^ 2 := by
        have hmaps : ∀ e ∈ E, Nat.log 2 e.natAbs ∈ Finset.range (I + 1) := by
          intro e he
          rw [Finset.mem_range, Nat.lt_succ_iff, hI]
          apply Nat.log_mono_right
          rw [hE, Finset.mem_filter, Finset.mem_Icc] at he
          have h1 : |e| ≤ ⌊B⌋ := abs_le.mpr ⟨he.1.1, he.1.2⟩
          have h2 : ((e.natAbs : ℕ) : ℤ) ≤ ((⌊B⌋₊ : ℕ) : ℤ) := by
            rw [hfloor, Int.natCast_natAbs]; exact h1
          exact_mod_cast h2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          rw [Finset.mem_filter] at he
          obtain ⟨heE, hei⟩ := he
          rw [hE, Finset.mem_filter] at heE
          rw [hD, Finset.mem_filter, ← hei]
          exact ⟨mem_liDyadicRange_log heE.2.ne_zero, heE.2⟩
        · intro e _ _
          positivity
      calc
        Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2)
            ≤ Real.sqrt (∑ i ∈ Finset.range (I + 1), ∑ e ∈ D i, ‖v j e‖ ^ 2) :=
              Real.sqrt_le_sqrt hfib
        _ ≤ ∑ i ∈ Finset.range (I + 1), Real.sqrt (∑ e ∈ D i, ‖v j e‖ ^ 2) :=
              sqrt_sum_le_sum_sqrt _ _ fun i _ => Finset.sum_nonneg fun e _ => sq_nonneg _
        _ ≤ ∑ i ∈ Finset.range (I + 1),
              ((2 : ℝ) ^ j) ^ (-x) * (K δ * Real.sqrt ((2 : ℝ) ^ i) * (1 + |τ|) ^ 2) := by
              apply Finset.sum_le_sum
              intro i _
              exact hKb δ x τ ((2 : ℝ) ^ i) j hx (by linarith) (one_le_pow₀ (by norm_num))
        _ = r ^ j * (K δ * T * ∑ i ∈ Finset.range (I + 1), Real.sqrt ((2 : ℝ) ^ i)) := by
              rw [hpowr, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [hT]; ring
        _ ≤ r ^ j * (K δ * T * (4 * Real.sqrt B)) := by
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 j)
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hK0 δ) hT0)
              exact (sum_sqrt_two_pow_le I).trans (by linarith)
    have hY0 : 0 ≤ K δ * T * (4 * Real.sqrt B) := by
      have := hK0 δ; positivity
    have hgeo : Summable (fun j : ℕ => r ^ j * (K δ * T * (4 * Real.sqrt B))) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_right _
    have hsumm : Summable (fun j => Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2)) :=
      Summable.of_nonneg_of_le (fun j => Real.sqrt_nonneg _) hblk hgeo
    calc
      Real.sqrt (∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖twistL g Δ s‖ ^ 2)
          ≤ Real.sqrt (∑ e ∈ E, ‖∑' j : ℕ, v j e‖ ^ 2) := Real.sqrt_le_sqrt hstep
      _ ≤ ∑' j, Real.sqrt (∑ e ∈ E, ‖v j e‖ ^ 2) := l2_tsum_le v hsumm
      _ ≤ ∑' j : ℕ, r ^ j * (K δ * T * (4 * Real.sqrt B)) := hsumm.tsum_le_tsum hblk hgeo
      _ = K δ * T * (4 * Real.sqrt B) * (1 - r)⁻¹ := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, mul_comm]
      _ ≤ K δ * T * (4 * Real.sqrt B) * (3 / x) :=
          mul_le_mul_of_nonneg_left (inv_one_sub_two_rpow_le hx hx8) hY0
  -- assemble over `δ`
  have hmapsδ : ∀ Δ ∈ F, (dec Δ).1 ∈ FD := fun Δ hΔ => (hdec Δ (hFfund Δ hΔ)).1
  have hsplit : ∑ Δ ∈ F, ‖twistL g Δ s‖ ^ 2 =
      ∑ δ ∈ FD, ∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ), ‖twistL g Δ s‖ ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to hmapsδ _).symm
  have hsqrtB : B ^ (1 / 2 : ℝ) = Real.sqrt B := (Real.sqrt_eq_rpow B).symm
  calc
    Real.sqrt (∑ Δ ∈ F, ‖twistL g Δ s‖ ^ 2)
        = Real.sqrt (∑ δ ∈ FD, ∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ),
            ‖twistL g Δ s‖ ^ 2) := by rw [hsplit]
    _ ≤ ∑ δ ∈ FD, Real.sqrt (∑ Δ ∈ F.filter (fun Δ => (dec Δ).1 = δ),
            ‖twistL g Δ s‖ ^ 2) :=
          sqrt_sum_le_sum_sqrt _ _ fun δ _ => Finset.sum_nonneg fun Δ _ => sq_nonneg _
    _ ≤ ∑ δ ∈ FD, K δ * T * (4 * Real.sqrt B) * (3 / x) := Finset.sum_le_sum hper
    _ = 12 * Ksum * Real.sqrt B * x⁻¹ * T := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← hKsum]
          field_simp
          ring
    _ ≤ (12 * Ksum + 1) * B ^ (1 / 2 : ℝ) * x⁻¹ * (1 + |τ|) ^ 2 := by
          rw [hsqrtB, ← hT]
          have : 0 ≤ Real.sqrt B * x⁻¹ * T := by positivity
          nlinarith

open scoped Classical in
/-- **Primitive shifted product moment.** For every newform `g` there is a constant `C > 0` such
that for all `B ≥ 1`, `0 < ε ≤ x₁, x₂ ≤ 1/8` and `τ₁, τ₂ ∈ ℝ`, with `zᵢ = 1/2 + xᵢ + iτᵢ`,
`∑_{|Δ| ≤ B, Fund(Δ)} |L(z₁, g ⊗ χ_Δ) L(z₂, g ⊗ χ_Δ)| ≤ C B ε⁻² (1 + |τ₁|)² (1 + |τ₂|)²`. -/
theorem primitive_shifted_product_moment (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B ε x₁ x₂ τ₁ τ₂ : ℝ), 1 ≤ B → 0 < ε → ε ≤ x₁ → x₁ ≤ 1 / 8 →
      ε ≤ x₂ → x₂ ≤ 1 / 8 →
      ∑ Δ ∈ (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun Δ : ℤ => IsFundamental Δ ∧ |(Δ : ℝ)| ≤ B),
          ‖twistL g Δ ((1 / 2 + x₁ : ℝ) + (τ₁ : ℂ) * Complex.I) *
            twistL g Δ ((1 / 2 + x₂ : ℝ) + (τ₂ : ℂ) * Complex.I)‖ ≤
        C * B * ε⁻¹ ^ 2 * ((1 + |τ₁|) ^ 2 * (1 + |τ₂|) ^ 2) := by
  classical
  obtain ⟨C, hC0, hCb⟩ := primitive_shifted_second_norm hRP g
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro B ε x₁ x₂ τ₁ τ₂ hB hε hx₁ hx₁' hx₂ hx₂'
  set S := (Finset.Icc (-⌊B⌋) ⌊B⌋).filter (fun Δ : ℤ => IsFundamental Δ ∧ |(Δ : ℝ)| ≤ B)
  set a : ℤ → ℝ := fun Δ => ‖twistL g Δ ((1 / 2 + x₁ : ℝ) + (τ₁ : ℂ) * Complex.I)‖
  set b : ℤ → ℝ := fun Δ => ‖twistL g Δ ((1 / 2 + x₂ : ℝ) + (τ₂ : ℂ) * Complex.I)‖
  have h1 := hCb B x₁ τ₁ hB (hε.trans_le hx₁) hx₁'
  have h2 := hCb B x₂ τ₂ hB (hε.trans_le hx₂) hx₂'
  have hx₁0 : 0 < x₁ := hε.trans_le hx₁
  have hx₂0 : 0 < x₂ := hε.trans_le hx₂
  -- Cauchy–Schwarz
  have hCS : ∑ Δ ∈ S, a Δ * b Δ ≤ Real.sqrt (∑ Δ ∈ S, a Δ ^ 2) * Real.sqrt (∑ Δ ∈ S, b Δ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt S a b
  have hsum : ∑ Δ ∈ S, ‖twistL g Δ ((1 / 2 + x₁ : ℝ) + (τ₁ : ℂ) * Complex.I) *
      twistL g Δ ((1 / 2 + x₂ : ℝ) + (τ₂ : ℂ) * Complex.I)‖ = ∑ Δ ∈ S, a Δ * b Δ := by
    refine Finset.sum_congr rfl fun Δ _ => ?_
    simp only [a, b, norm_mul]
  rw [hsum]
  refine hCS.trans ?_
  have hBh : B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) = B := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hinv₁ : x₁⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hx₁
  have hinv₂ : x₂⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hx₂
  have hBp : 0 ≤ B ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have ht₁ : 0 ≤ (1 + |τ₁|) ^ 2 := by positivity
  have ht₂ : 0 ≤ (1 + |τ₂|) ^ 2 := by positivity
  calc Real.sqrt (∑ Δ ∈ S, a Δ ^ 2) * Real.sqrt (∑ Δ ∈ S, b Δ ^ 2)
      ≤ (C * B ^ (1 / 2 : ℝ) * x₁⁻¹ * (1 + |τ₁|) ^ 2) *
          (C * B ^ (1 / 2 : ℝ) * x₂⁻¹ * (1 + |τ₂|) ^ 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = C ^ 2 * (B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * (x₁⁻¹ * x₂⁻¹) *
          ((1 + |τ₁|) ^ 2 * (1 + |τ₂|) ^ 2) := by ring
    _ ≤ C ^ 2 * B * ε⁻¹ ^ 2 * ((1 + |τ₁|) ^ 2 * (1 + |τ₂|) ^ 2) := by
        rw [hBh, sq ε⁻¹]
        have : x₁⁻¹ * x₂⁻¹ ≤ ε⁻¹ * ε⁻¹ :=
          mul_le_mul hinv₁ hinv₂ (by positivity) (by positivity)
        have hB0 : 0 ≤ C ^ 2 * B := by positivity
        have := mul_le_mul_of_nonneg_left this hB0
        nlinarith [mul_nonneg ht₁ ht₂]

end AnalyticRankExpDecay
