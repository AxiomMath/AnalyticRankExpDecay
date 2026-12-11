module

public import AnalyticRankExpDecay.SecondMoment.Separated.Integrand

import AnalyticRankExpDecay.Analysis.Complex.LineIntegrals
import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.SecondMoment.DeletedFE.ContourShift
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.ResidualSmoothing.Series
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The separated identity: the inner integrals

This file carries out the first part of the proof of the exact separated Poisson–Mellin identity
`liNonzeroTerm_eq_separated`. The residual smoothing `ℛ_h` is written as a finite sum
over `r₁, r₂ ≤ B` of Dirichlet series in the residual coefficients, and the powers of `N`, `X`,
`|k₁|`, `rᵢ`, `nᵢ` on the lines `Re u = Re v = -1/2` are collected. For fixed `s` the inner `u, v`
integrals are then finite sums of Mellin inversions, indexed by `q = (k₁, r₁, r₂, n₁, n₂)`
(`separated_innerIntegral_eq`), and the `s`-integral collapses through the cosine Mellin identity
to values of `ℱ₂(F_Li)` (`separated_tripleIntegral_eq`).

## Main results

* `separatedCoefficient`, `separatedArgument`: the coefficient and the argument of `ℱ₂(F_Li)` in
  the `q`-th term.
* `separated_innerIntegral_eq`: the inner double integral for fixed `s` on `Re s ≥ 3/5`.
* `separated_tripleIntegral_eq`: one separated triple integral as a sum of `ℱ₂(F_Li)` values.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-! ### The residual smoothing as a finite sum of Dirichlet series -/

private lemma norm_one_div_natCast_succ_cpow (n : ℕ) (s : ℂ) :
    ‖1 / (((n + 1 : ℕ) : ℂ) ^ (2 * s))‖ = ((n : ℝ) + 1) ^ (-(2 * s.re)) := by
  rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
  push_cast
  rw [Real.rpow_neg (by positivity)]
  simp

private lemma summable_gaussResidualCoeff_div_cpow (g h : HolomorphicNewform) (k1 : ℤ) {r1 r2 : ℕ}
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ => gaussResidualCoeff g h k1 r1 r2 (n + 1) /
      (((n + 1 : ℕ) : ℂ) ^ (2 * s))) := by
  have := summable_norm_gaussResidualCoeff_mul g h k1 h1 h2 (σ := 2 * s.re) (by linarith)
    (fun n => 1 / (((n + 1 : ℕ) : ℂ) ^ (2 * s))) (fun n => (norm_one_div_natCast_succ_cpow n s).le)
  refine Summable.of_norm (this.congr fun n => ?_)
  rw [div_eq_mul_one_div (gaussResidualCoeff g h k1 r1 r2 (n + 1)), norm_mul]

/-- `ℛ_h` as a finite sum over `r₁, r₂ ≤ B` of the `r₃`-series. -/
private lemma gaussResidualSmoothing_eq_sum_tsum (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    {R1 R2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (B : ℕ) (hB1 : 2 * R1 ≤ B) (hB2 : 2 * R2 ≤ B)
    (t y1 y2 : ℝ) {s : ℂ} (hs : 3 / 5 ≤ s.re) :
    gaussResidualSmoothing g h k1 R1 R2 t y1 y2 s =
      ∑ r1 ∈ Finset.Icc 1 B, ∑ r2 ∈ Finset.Icc 1 B,
        ((liCutoff ((r1 : ℝ) / R1) : ℂ) * (liCutoff ((r2 : ℝ) / R2) : ℂ) /
          (((r1 : ℂ) ^ (Complex.I * ((y1 + t : ℝ) : ℂ))) *
            ((r2 : ℂ) ^ (Complex.I * ((y2 - t : ℝ) : ℂ))))) *
                gaussResidualDirichlet g h k1 r1 r2 s := by
  rw [gaussResidualSmoothing_eq_tsum hRP g h hh k1 hk1 hsq R1 R2 hR1 hR2 t y1 y2 s hs]
  rw [tsum_pnat_triple_eq_sum_Icc (fun a b c => gaussResidualCoeff g h k1 a b c *
      (liCutoff ((a : ℝ) / R1) : ℂ) * (liCutoff ((b : ℝ) / R2) : ℂ) /
      (((a : ℂ) ^ (Complex.I * ((y1 + t : ℝ) : ℂ))) * ((b : ℂ) ^ (Complex.I * ((y2 - t : ℝ) : ℂ))) *
        ((c : ℂ) ^ (2 * s)))) B B]
  · refine Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun r2 hr2 => ?_
    unfold gaussResidualDirichlet
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  · intro a b c ha hb hc hne
    constructor
    · by_contra hlt
      push Not at hlt
      apply hne
      have : (B : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      rw [liCutoff_eq_zero_of_ge (by rw [le_div_iff₀ (by linarith)]; linarith)]
      simp
    · by_contra hlt
      push Not at hlt
      apply hne
      have : (B : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      rw [liCutoff_eq_zero_of_ge (x := (b : ℝ) / R2) (by rw [le_div_iff₀ (by linarith)]; linarith)]
      simp
  · intro a b
    rcases eq_or_ne a 0 with rfl | ha
    · simp [gaussResidualCoeff]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [gaussResidualCoeff]
    have := (summable_gaussResidualCoeff_div_cpow g h k1 ha hb (s := s) (by linarith)).mul_left
      ((liCutoff ((a : ℝ) / R1) : ℂ) * (liCutoff ((b : ℝ) / R2) : ℂ) /
          (((a : ℂ) ^ (Complex.I * ((y1 + t : ℝ) : ℂ))) *
            ((b : ℂ) ^ (Complex.I * ((y2 - t : ℝ) : ℂ)))))
    refine this.congr fun n => ?_
    push_cast
    ring

/-! ### Bookkeeping of the powers -/

/-- The power bookkeeping on the lines `Re u = Re v = -1/2`. -/
private lemma separated_uvPowers_eq {N : ℝ} (hN : 0 < N) {r1 n1 r2 n2 : ℕ} (h1 : 0 < r1)
    (h2 : 0 < n1)
    (h3 : 0 < r2) (h4 : 0 < n2) (t y1 y2 : ℝ) (s : ℂ) :
    (N : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I + (((-1 / 2 : ℝ) : ℂ) +
        (y2 : ℂ) * Complex.I) + 2 * s) /
      (((r1 : ℂ) ^ (Complex.I * ((y1 + t : ℝ) : ℂ))) *
          ((r2 : ℂ) ^ (Complex.I * ((y2 - t : ℝ) : ℂ)))) *
      ((n1 : ℂ) ^ (-(1 / 2 : ℂ) - ((t + y1 : ℝ) : ℂ) * Complex.I)) *
      ((n2 : ℂ) ^ (-(1 / 2 : ℂ) - ((-t + y2 : ℝ) : ℂ) * Complex.I)) =
    ((((r1 : ℝ) * n1 / N : ℝ) : ℂ) ^ (-((((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) + s))) *
      ((((r2 : ℝ) * n2 / N : ℝ) : ℂ) ^ (-((((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) + s))) *
      ((r1 : ℂ) ^ (s - 1 / 2 - (t : ℂ) * Complex.I) * (n1 : ℂ) ^ (s - 1 - (t : ℂ) * Complex.I) *
        (r2 : ℂ) ^ (s - 1 / 2 + (t : ℂ) * Complex.I) * (n2 : ℂ) ^
            (s - 1 + (t : ℂ) * Complex.I)) := by
  have hp : 0 < (r1 : ℝ) * n1 / N := by positivity
  have hq : 0 < (r2 : ℝ) * n2 / N := by positivity
  rw [ofReal_cpow_eq_exp_log_mul hN, ofReal_cpow_eq_exp_log_mul hp, ofReal_cpow_eq_exp_log_mul hq,
      natCast_cpow_eq_exp h1, natCast_cpow_eq_exp h2,
    natCast_cpow_eq_exp h3, natCast_cpow_eq_exp h4, natCast_cpow_eq_exp h1,
        natCast_cpow_eq_exp h2,
    natCast_cpow_eq_exp h3, natCast_cpow_eq_exp h4]
  simp only [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  have e1 : Real.log ((r1 : ℝ) * n1 * N⁻¹) = Real.log r1 + Real.log n1 - Real.log N := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv]; ring
  have e2 : Real.log ((r2 : ℝ) * n2 * N⁻¹) = Real.log r2 + Real.log n2 - Real.log N := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv]; ring
  rw [e1, e2]
  push_cast
  ring

/-- The `s`-power bookkeeping. -/
private lemma separated_sPowers_eq {X : ℝ} (hX : 0 < X) {k1 : ℤ} (hk : k1 ≠ 0) {r1 n1 r2 n2 n : ℕ}
    (h1 : 0 < r1) (h2 : 0 < n1) (h3 : 0 < r2) (h4 : 0 < n2) (t : ℝ) (s : ℂ) :
    (X : ℂ) ^ (-s) * ((|(k1 : ℝ)| : ℝ) : ℂ) ^ (-s) * (1 / ((n + 1 : ℕ) : ℂ) ^ (2 * s)) *
      ((r1 : ℂ) ^ (s - 1 / 2 - (t : ℂ) * Complex.I) * (n1 : ℂ) ^ (s - 1 - (t : ℂ) * Complex.I) *
        (r2 : ℂ) ^ (s - 1 / 2 + (t : ℂ) * Complex.I) * (n2 : ℂ) ^ (s - 1 + (t : ℂ) * Complex.I)) =
    (((X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((r1 : ℝ) * n1 * r2 * n2)) : ℝ) : ℂ) ^ (-s) *
      ((r1 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (n1 : ℂ) ^ (-1 - (t : ℂ) * Complex.I) *
        (r2 : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) * (n2 : ℂ) ^
            (-1 + (t : ℂ) * Complex.I)) := by
  have hk' : 0 < |(k1 : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hx : 0 < X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((r1 : ℝ) * n1 * r2 * n2) := by positivity
  rw [ofReal_cpow_eq_exp_log_mul hX, ofReal_cpow_eq_exp_log_mul hk', ofReal_cpow_eq_exp_log_mul hx,
      natCast_cpow_eq_exp (Nat.succ_pos n),
    natCast_cpow_eq_exp h1, natCast_cpow_eq_exp h2, natCast_cpow_eq_exp h3,
        natCast_cpow_eq_exp h4,
    natCast_cpow_eq_exp h1, natCast_cpow_eq_exp h2, natCast_cpow_eq_exp h3,
        natCast_cpow_eq_exp h4]
  simp only [one_div, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  have e : Real.log (X * |(k1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 / ((r1 : ℝ) * n1 * r2 * n2)) =
      Real.log X + Real.log |(k1 : ℝ)| + 2 * Real.log ((n + 1 : ℕ) : ℝ) -
        (Real.log r1 + Real.log n1 + Real.log r2 + Real.log n2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring
  rw [e]
  push_cast
  ring

/-! ### The inner double integral -/

/-- The index `q = (k₁, r₁, r₂, n₁, n₂)`. -/
abbrev SeparatedIndex := ℤ × ℕ × ℕ × ℕ × ℕ

/-- The finite index set `S × [1, B]⁴`. -/
noncomputable def separatedIndexSet (S : Finset ℤ) (B : ℕ) : Finset SeparatedIndex :=
  S ×ˢ (Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)))

/-- The cutoff weight `G(r₁/R₁)G(r₂/R₂) χλ(n₁)G(n₁/L₁) χλ(n₂)G(n₂/L₂)`. -/
noncomputable def separatedCutoffWeight (g h : HolomorphicNewform) (R1 R2 L1 L2 : ℝ)
    (q : SeparatedIndex) : ℂ :=
  (liCutoff ((q.2.1 : ℝ) / R1) : ℂ) * (liCutoff ((q.2.2.1 : ℝ) / R2) : ℂ) *
    liPolynomialCoeff g h (frequencyDiscriminant q.1) q.2.2.2.1 *
        (liCutoff ((q.2.2.2.1 : ℝ) / L1) : ℂ) *
    liPolynomialCoeff g h (frequencyDiscriminant q.1) q.2.2.2.2 *
        (liCutoff ((q.2.2.2.2 : ℝ) / L2) : ℂ)

/-- The argument `X |k₁| (n + 1)² / (r₁ n₁ r₂ n₂)` of `ℱ₂(F_Li)` in the `q`-th term. -/
noncomputable def separatedArgument (X : ℝ) (q : SeparatedIndex) (n : ℕ) : ℝ :=
  X * |(q.1 : ℝ)| * ((n + 1 : ℕ) : ℝ) ^ 2 /
    ((q.2.1 : ℝ) * q.2.2.2.1 * q.2.2.1 * q.2.2.2.2)

/-- The powers `r₁^{-1/2-it} n₁^{-1-it} r₂^{-1/2+it} n₂^{-1+it}`. -/
noncomputable def separatedPowers (t : ℝ) (q : SeparatedIndex) : ℂ :=
  (q.2.1 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (q.2.2.2.1 : ℂ) ^
      (-1 - (t : ℂ) * Complex.I) *
    (q.2.2.1 : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
    (q.2.2.2.2 : ℂ) ^ (-1 + (t : ℂ) * Complex.I)

/-- The coefficient of `ℱ₂(F_Li)(separatedArgument X q n)` in the `q`-th term: residual
coefficient, cutoff weights and powers. -/
noncomputable def separatedCoefficient (g h : HolomorphicNewform) (N t R1 R2 L1 L2 : ℝ)
    (q : SeparatedIndex)
    (n : ℕ) : ℂ :=
  gaussResidualCoeff g h q.1 q.2.1 q.2.2.1 (n + 1) * separatedCutoffWeight g h R1 R2 L1 L2 q *
    (liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) : ℂ) * (liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) : ℂ) *
    separatedPowers t q

private lemma sum_sum_mul_sum_mul_sum (I : Finset ℕ) (ρ : ℕ → ℕ → ℂ) (π1 π2 : ℕ → ℂ) :
    (∑ a ∈ I, ∑ b ∈ I, ρ a b) * (∑ c ∈ I, π1 c) * (∑ d ∈ I, π2 d) =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, ρ a b * π1 c * π2 d := by
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The coordinates of an index in `separatedIndexSet S B`. -/
lemma of_mem_separatedIndexSet {S : Finset ℤ} {B : ℕ} {q : SeparatedIndex}
    (hq : q ∈ separatedIndexSet S B) :
    q.1 ∈ S ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2.1 ∧ 1 ≤ q.2.2.2.2 := by
  simp only [separatedIndexSet, Finset.mem_product, Finset.mem_Icc] at hq
  exact ⟨hq.1, hq.2.1.1, hq.2.2.1.1, hq.2.2.2.1.1, hq.2.2.2.2.1⟩

/-- **The inner double integral** for fixed `s` on `Re s = 3/5`. -/
lemma separated_innerIntegral_eq (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g)
    {X N : ℝ} (hX : 0 < X) (hN : 0 < N) (t : ℝ) {R1 R2 L1 L2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (B : ℕ) (hB1 : 2 * R1 ≤ B) (hB2 : 2 * R2 ≤ B)
    (hB3 : 2 * L1 ≤ B) (hB4 : 2 * L2 ≤ B) (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k)
    {s : ℂ} (hs : 3 / 5 ≤ s.re) :
    verticalIntegral (-1 / 2) (fun u => verticalIntegral (-1 / 2) (fun v =>
      liCosineMellinKernel s * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ R1 R2 t u.im v.im s *
          liPolynomialG g h (frequencyDiscriminant k₁) L1 (t + u.im) *
          liPolynomialG g h (frequencyDiscriminant k₁) L2 (-t + v.im))) =
      liCosineMellinKernel s * ∑ q ∈ separatedIndexSet S B, ∑' n : ℕ,
        separatedCoefficient g h N t R1 R2 L1 L2 q n * ((separatedArgument X q n : ℝ) : ℂ) ^
            (-s) := by
  set M : ℂ → ℂ := mellinTransform (fun x => (liCutoff x : ℂ)) with hM
  set A := liCosineMellinKernel s with hA
  let a : SeparatedIndex → ℂ := fun q => A * (X : ℂ) ^ (-s) * ((|(q.1 : ℝ)| : ℝ) : ℂ) ^ (-s) *
    gaussResidualDirichlet g h q.1 q.2.1 q.2.2.1 s * separatedCutoffWeight g h R1 R2 L1 L2 q *
    ((q.2.1 : ℂ) ^ (s - 1 / 2 - (t : ℂ) * Complex.I) * (q.2.2.2.1 : ℂ) ^
        (s - 1 - (t : ℂ) * Complex.I) *
      (q.2.2.1 : ℂ) ^ (s - 1 / 2 + (t : ℂ) * Complex.I) *
      (q.2.2.2.2 : ℂ) ^ (s - 1 + (t : ℂ) * Complex.I))
  let pp : SeparatedIndex → ℝ := fun q => (q.2.1 : ℝ) * q.2.2.2.1 / N
  let qq : SeparatedIndex → ℝ := fun q => (q.2.2.1 : ℝ) * q.2.2.2.2 / N
  have hpp : ∀ q ∈ separatedIndexSet S B, 0 < pp q := by
    intro q hq
    obtain ⟨-, h1, -, h3, -⟩ := of_mem_separatedIndexSet hq
    simp only [pp]
    have : (0 : ℝ) < q.2.1 := by exact_mod_cast h1
    have : (0 : ℝ) < q.2.2.2.1 := by exact_mod_cast h3
    positivity
  have hqq : ∀ q ∈ separatedIndexSet S B, 0 < qq q := by
    intro q hq
    obtain ⟨-, -, h2, -, h4⟩ := of_mem_separatedIndexSet hq
    simp only [qq]
    have : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h2
    have : (0 : ℝ) < q.2.2.2.2 := by exact_mod_cast h4
    positivity
  have hpt : ∀ y1 y2 : ℝ,
      A * (X : ℂ) ^ (-s) * (N : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I +
        (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) + 2 * s) *
        M (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I + s) *
        M (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ R1 R2 t y1 y2 s *
          liPolynomialG g h (frequencyDiscriminant k₁) L1 (t + y1) *
          liPolynomialG g h (frequencyDiscriminant k₁) L2 (-t + y2) =
      ∑ q ∈ separatedIndexSet S B, a q *
        (M (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I + s) *
          ((pp q : ℝ) : ℂ) ^ (-((((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) + s))) *
        (M (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I + s) *
          ((qq q : ℝ) : ℂ) ^ (-((((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) + s))) := by
    intro y1 y2
    have hR : ∀ k ∈ S, gaussResidualSmoothing g h k R1 R2 t y1 y2 s = _ := fun k hk =>
      gaussResidualSmoothing_eq_sum_tsum hRP g h hh (hS k hk).1
          (hS k hk).2 hR1 hR2 B hB1 hB2 t y1 y2 hs
    rw [Finset.mul_sum]
    simp only [separatedIndexSet, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    rw [hR k1 hk1, liPolynomialG_eq_sum_Icc g h _ hL1 (t + y1) B hB3,
      liPolynomialG_eq_sum_Icc g h _ hL2 (-t + y2) B hB4]
    set C0 := A * (X : ℂ) ^ (-s) * (N : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I +
        (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I) + 2 * s) *
        M (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I + s) *
        M (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I + s) with hC0
    rw [show ∀ x R P1 P2 : ℂ, C0 * (x * R * P1 * P2) = x * C0 * (R * P1 * P2) from
      fun _ _ _ _ => by ring, sum_sum_mul_sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun r2 hr2 =>
      Finset.sum_congr rfl fun n1 hn1 => Finset.sum_congr rfl fun n2 hn2 => ?_
    simp only [Finset.mem_Icc] at hr1 hr2 hn1 hn2
    have hE := separated_uvPowers_eq hN (r1 := r1) (n1 := n1) (r2 := r2) (n2 := n2) (by omega)
        (by omega)
      (by omega) (by omega) t y1 y2 s
    simp only [a, pp, qq, separatedCutoffWeight, hC0]
    linear_combination (A * (X : ℂ) ^ (-s) * M (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I + s) *
      M (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I + s) * ((|(k1 : ℝ)| : ℝ) : ℂ) ^ (-s) *
      gaussResidualDirichlet g h k1 r1 r2 s * (liCutoff ((r1 : ℝ) / R1) : ℂ) *
          (liCutoff ((r2 : ℝ) / R2) : ℂ) *
      liPolynomialCoeff g h (frequencyDiscriminant k1) n1 * (liCutoff ((n1 : ℝ) / L1) : ℂ) *
      liPolynomialCoeff g h (frequencyDiscriminant k1) n2 * (liCutoff ((n2 : ℝ) / L2) : ℂ)) * hE
  have hcongr : verticalIntegral (-1 / 2) (fun u => verticalIntegral (-1 / 2) (fun v =>
      A * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) * M (u + s) * M (v + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ R1 R2 t u.im v.im s *
          liPolynomialG g h (frequencyDiscriminant k₁) L1 (t + u.im) *
          liPolynomialG g h (frequencyDiscriminant k₁) L2 (-t + v.im))) =
      verticalIntegral (-1 / 2) (fun u => verticalIntegral (-1 / 2) (fun v =>
        ∑ q ∈ separatedIndexSet S B, a q * (M (u + s) * ((pp q : ℝ) : ℂ) ^ (-(u + s))) *
          (M (v + s) * ((qq q : ℝ) : ℂ) ^ (-(v + s))))) := by
    apply verticalIntegral_congr
    intro y1
    apply verticalIntegral_congr
    intro y2
    have h1 : (((-1 / 2 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I).im = y1 := by simp
    have h2 : (((-1 / 2 : ℝ) : ℂ) + (y2 : ℂ) * Complex.I).im = y2 := by simp
    rw [h1, h2]
    exact hpt y1 y2
  rw [hcongr, verticalIntegral_verticalIntegral_sum_liCutoffMellin (separatedIndexSet S B) (-1 / 2)
      (-1 / 2) s a pp qq hpp hqq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hk, h1, h2, h3, h4⟩ := of_mem_separatedIndexSet hq
  simp only [a, gaussResidualDirichlet]
  rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
  conv_rhs => rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hE := separated_sPowers_eq hX (hS q.1 hk).1 (r1 := q.2.1) (n1 := q.2.2.2.1) (r2 := q.2.2.1)
    (n2 := q.2.2.2.2) (n := n) (by omega) (by omega) (by omega) (by omega) t s
  simp only [separatedCoefficient, separatedArgument, separatedPowers, pp, qq]
  linear_combination (A * gaussResidualCoeff g h q.1 q.2.1 q.2.2.1 (n + 1) *
    separatedCutoffWeight g h R1 R2 L1 L2 q * (liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) : ℂ) *
    (liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) : ℂ)) * hE

/-! ### One separated term -/

lemma separatedArgument_pos {X : ℝ} (hX : 0 < X) {S : Finset ℤ} (hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k)
    {B : ℕ} {q : SeparatedIndex} (hq : q ∈ separatedIndexSet S B)
        (n : ℕ) : 0 < separatedArgument X q n := by
  obtain ⟨hk, h1, h2, h3, h4⟩ := of_mem_separatedIndexSet hq
  have hk' : 0 < |(q.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (hS _ hk).1)
  unfold separatedArgument
  have : (0 : ℝ) < q.2.1 := by exact_mod_cast h1
  have : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h2
  have : (0 : ℝ) < q.2.2.2.1 := by exact_mod_cast h3
  have : (0 : ℝ) < q.2.2.2.2 := by exact_mod_cast h4
  have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  positivity

private lemma summable_norm_separatedCoefficient_mul_rpow (g h : HolomorphicNewform) {X : ℝ}
    (hX : 0 < X) (N t R1 R2 L1 L2 : ℝ)
    {S : Finset ℤ} (hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k) {B : ℕ} {q : SeparatedIndex}
        (hq : q ∈ separatedIndexSet S B) :
    Summable (fun n => ‖separatedCoefficient g h N t R1 R2 L1 L2 q n‖ * (separatedArgument X q n) ^
        (-(3 / 5 : ℝ))) := by
  obtain ⟨hk, h1, h2, h3, h4⟩ := of_mem_separatedIndexSet hq
  obtain ⟨K, hK0, hK⟩ := exists_norm_gaussResidualCoeff_le g h q.1 (r1 := q.2.1) (r2 := q.2.2.1)
    (by omega) (by omega)
  set D := separatedCutoffWeight g h R1 R2 L1 L2 q * (liCutoff ((q.2.1 : ℝ) * q.2.2.2.1 / N) : ℂ) *
    (liCutoff ((q.2.2.1 : ℝ) * q.2.2.2.2 / N) : ℂ) * separatedPowers t q with hD
  set a : ℝ := X * |(q.1 : ℝ)| / ((q.2.1 : ℝ) * q.2.2.2.1 * q.2.2.1 * q.2.2.2.2) with ha
  have ha0 : 0 < a := by
    have hk' : 0 < |(q.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast (hS _ hk).1)
    have : (0 : ℝ) < q.2.1 := by exact_mod_cast h1
    have : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h2
    have : (0 : ℝ) < q.2.2.2.1 := by exact_mod_cast h3
    have : (0 : ℝ) < q.2.2.2.2 := by exact_mod_cast h4
    positivity
  have hx : ∀ n : ℕ, (separatedArgument X q n) ^ (-(3 / 5 : ℝ)) = a ^ (-(3 / 5 : ℝ)) *
      ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) := by
    intro n
    have : separatedArgument X q n = a * ((n : ℝ) + 1) ^ (2 : ℝ) := by
      unfold separatedArgument; rw [ha]; push_cast; rw [Real.rpow_two]; ring
    rw [this, Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ))) := by
    have := (Real.summable_nat_rpow.mpr (show -(6 / 5 : ℝ) < -1 by norm_num))
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; ring_nf
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (separatedArgument_pos hX hS hq n).le _))
    (fun n => ?_) (hs.mul_left (K * ‖D‖ * a ^ (-(3 / 5 : ℝ))))
  rw [hx n]
  have hb : separatedCoefficient g h N t R1 R2 L1 L2 q n = gaussResidualCoeff g h q.1 q.2.1 q.2.2.1
      (n + 1) * D := by
    unfold separatedCoefficient; rw [hD]; ring
  rw [hb, norm_mul]
  have := hK (n + 1)
  have : 0 ≤ a ^ (-(3 / 5 : ℝ)) := by positivity
  have : 0 ≤ ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)) := by positivity
  calc ‖gaussResidualCoeff g h q.1 q.2.1 q.2.2.1 (n + 1)‖ * ‖D‖ *
        (a ^ (-(3 / 5 : ℝ)) * ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ)))
      ≤ K * ‖D‖ * (a ^ (-(3 / 5 : ℝ)) * ((n : ℝ) + 1) ^ (-(6 / 5 : ℝ))) := by gcongr
    _ = _ := by ring

/-- **One separated term**: the triple integral collapses to `ℱ₂(F_Li)` values. -/
lemma separated_tripleIntegral_eq (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g)
    {X N : ℝ} (hX : 0 < X) (hN : 0 < N) (t : ℝ) {R1 R2 L1 L2 : ℝ} (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (B : ℕ) (hB1 : 2 * R1 ≤ B) (hB2 : 2 * R2 ≤ B)
    (hB3 : 2 * L1 ≤ B) (hB4 : 2 * L2 ≤ B) (S : Finset ℤ) (hS : ∀ k ∈ S, k ≠ 0 ∧ Squarefree k) :
    verticalIntegral (3 / 5) (fun s => verticalIntegral (-1 / 2) (fun u =>
      verticalIntegral (-1 / 2) (fun v =>
      liCosineMellinKernel s * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ R1 R2 t u.im v.im s *
          liPolynomialG g h (frequencyDiscriminant k₁) L1 (t + u.im) *
          liPolynomialG g h (frequencyDiscriminant k₁) L2 (-t + v.im)))) =
      ∑ q ∈ separatedIndexSet S B, ∑' n : ℕ,
        separatedCoefficient g h N t R1 R2 L1 L2 q n * liMajorantFourier
            (separatedArgument X q n) := by
  have hcongr := verticalIntegral_congr (α := 3 / 5)
      (F := fun s => verticalIntegral (-1 / 2) (fun u =>
      verticalIntegral (-1 / 2) (fun v =>
      liCosineMellinKernel s * (X : ℂ) ^ (-s) * (N : ℂ) ^ (u + v + 2 * s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (u + s) *
        mellinTransform (fun x => (liCutoff x : ℂ)) (v + s) *
        ∑ k₁ ∈ S, ((|(k₁ : ℝ)| : ℝ) : ℂ) ^ (-s) *
          gaussResidualSmoothing g h k₁ R1 R2 t u.im v.im s *
          liPolynomialG g h (frequencyDiscriminant k₁) L1 (t + u.im) *
          liPolynomialG g h (frequencyDiscriminant k₁) L2 (-t + v.im))))
    (H := fun s => liCosineMellinKernel s * ∑ q ∈ separatedIndexSet S B, ∑' n : ℕ,
        separatedCoefficient g h N t R1 R2 L1 L2 q n * ((separatedArgument X q n : ℝ) : ℂ) ^ (-s))
    (fun y => separated_innerIntegral_eq hRP g h hh hX hN t hR1 hR2 hL1 hL2 B hB1 hB2 hB3 hB4 S hS
      (by norm_num))
  rw [hcongr]
  exact verticalIntegral_liCosineMellinKernel_mul_sum_tsum (separatedIndexSet S B)
      (by norm_num) (by norm_num) _ _
    (fun q hq n => separatedArgument_pos hX hS hq n)
    (fun q hq => summable_norm_separatedCoefficient_mul_rpow g h hX N t R1 R2 L1 L2 hS hq)

end AnalyticRankExpDecay

end
