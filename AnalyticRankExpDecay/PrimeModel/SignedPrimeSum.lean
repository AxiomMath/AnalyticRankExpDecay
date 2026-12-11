module

public import AnalyticRankExpDecay.Twists.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Topology.Algebra.InfiniteSum.Field

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.PrimeModel.MertensRemainder
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SymmetricSquare.EulerProduct
import AnalyticRankExpDecay.SymmetricSquare.GoodPrime
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Category.Init

/-!
# The signed prime sum is bounded

For a newform `f` with bad primes `S = S_f`, the sums `∑_{x < p ≤ z, p ∉ S} λ_f(p²) p^{-1-ω}`
are bounded uniformly in `2 ≤ x < z` and `ω ≥ 0`. The proof compares `log |L(σ, f × f)|`, through
the Euler product `ζ(σ) L(σ, sym² f)`, with `∑_{p ∉ S} λ_f(p)² p^{-σ}`; the simple pole of the
Rankin–Selberg function at `σ = 1` gives `∑_{p ≤ N, p ∉ S} λ_f(p)²/p = log log N + O_f(1)`, and
with Mertens' theorem and `λ_f(p²) = λ_f(p)² - 1` the partial sums of `λ_f(p²)/p` are bounded.
Abel summation against the decreasing weights `p^{-ω}` then gives the claim.

## Main results

* `signed_prime_sum_bounded`: the signed prime sum `∑_{x < p ≤ z, p ∉ S} λ_f(p²) p^{-1-ω}` is
  bounded.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I, II*, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen
  nahe verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
* F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. 78 (1874),
  46–62.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The Rankin–Selberg local factors -/

section RankinSelberg

open Filter Topology

variable (f : HolomorphicNewform)

/-- Hecke recurrence at a prime square: `λ_f(p²) = λ_f(p)² - 1` for `p ∤ q_f`. -/
private theorem normalizedHeckeCoeff_prime_sq_of_not_dvd {p : ℕ}
    (hp : p.Prime) (hpnd : ¬ p ∣ level f) :
    normalizedHeckeCoeff f (p ^ 2) = normalizedHeckeCoeff f p ^ 2 - 1 := by
  rw [normalizedHeckeCoeff_prime_sq f hp, ite_eq_right hpnd]

/-- Bounds for a polynomial with `P(0) = 1`, degree `≤ 4` and no zero in the open unit disc, on
`‖X‖ ≤ 1/2`. -/
private lemma norm_eval_bounds_of_no_roots_in_disc {P : Polynomial ℂ} (hdeg : P.natDegree ≤ 4)
    (h0 : P.eval 0 = 1) (hroots : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {X : ℂ}
    (hX : ‖X‖ ≤ 1 / 2) : (1 / 16 : ℝ) ≤ ‖P.eval X‖ ∧ ‖P.eval X‖ ≤ 1 + 9 * ‖X‖ := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  have hcard : Multiset.card P.roots = P.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hr : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    exact hroots r hlt ((Polynomial.mem_roots hP0).mp hr)
  have hev : ∀ Y : ℂ, P.eval Y = P.leadingCoeff * (P.roots.map (fun r => Y - r)).prod := by
    intro Y
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_multiset_prod]
  have hprod : P.eval X = (P.roots.map (fun r => 1 - X / r)).prod := by
    have e0 := hev 0
    have eX := hev X
    rw [h0] at e0
    have hsplit : (P.roots.map (fun r => X - r)).prod =
        (P.roots.map (fun r => 0 - r)).prod * (P.roots.map (fun r => 1 - X / r)).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      apply Multiset.map_congr rfl
      intro r hr0
      have : r ≠ 0 := by
        intro h
        have := hr r hr0
        rw [h, norm_zero] at this
        linarith
      field_simp
      ring
    rw [eX, hsplit, ← mul_assoc, ← e0, one_mul]
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 ≤ ‖r‖) →
      (1 - ‖X‖) ^ (Multiset.card s) ≤ ‖(s.map (fun r => 1 - X / r)).prod‖ ∧
      ‖(s.map (fun r => 1 - X / r)).prod - 1‖ ≤ (1 + ‖X‖) ^ (Multiset.card s) - 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha : 1 ≤ ‖a‖ := hs a (Multiset.mem_cons_self a s)
      obtain ⟨ih1, ih2⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      have hXa : ‖X / a‖ ≤ ‖X‖ := by
        rw [norm_div]
        exact div_le_self (norm_nonneg _) ha
      have hX0 := norm_nonneg X
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      set Q := (s.map (fun r => 1 - X / r)).prod
      have hpow : 1 ≤ (1 + ‖X‖) ^ Multiset.card s := one_le_pow₀ (by linarith)
      constructor
      · rw [norm_mul]
        have h1 : 1 - ‖X‖ ≤ ‖1 - X / a‖ := by
          have := norm_sub_norm_le (1 : ℂ) (X / a)
          rw [norm_one] at this
          linarith
        have hX1 : 0 ≤ 1 - ‖X‖ := by linarith
        rw [mul_comm ‖1 - X / a‖]
        exact mul_le_mul ih1 h1 hX1 (norm_nonneg _)
      · have h2 : ‖1 - X / a‖ ≤ 1 + ‖X‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith
        have he : (1 - X / a) * Q - 1 = (Q - 1) * (1 - X / a) - X / a := by ring
        rw [he]
        calc ‖(Q - 1) * (1 - X / a) - X / a‖ ≤ ‖Q - 1‖ * ‖1 - X / a‖ + ‖X / a‖ := by
              rw [← norm_mul]
              exact norm_sub_le _ _
          _ ≤ ((1 + ‖X‖) ^ Multiset.card s - 1) * (1 + ‖X‖) + ‖X‖ :=
              add_le_add (mul_le_mul ih2 h2 (norm_nonneg _) (by linarith)) hXa
          _ = (1 + ‖X‖) ^ Multiset.card s * (1 + ‖X‖) - 1 := by ring
  obtain ⟨k1, k2⟩ := key P.roots hr
  rw [← hprod, hcard] at k1 k2
  have hX0 := norm_nonneg X
  have hlow : (1 / 16 : ℝ) ≤ ‖P.eval X‖ := by
    have h1 : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ P.natDegree :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg
    have h2 : (1 / 2 : ℝ) ^ P.natDegree ≤ (1 - ‖X‖) ^ P.natDegree :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at h1
    linarith
  have hup : ‖P.eval X - 1‖ ≤ 9 * ‖X‖ := by
    have h1 : (1 + ‖X‖) ^ P.natDegree ≤ (1 + ‖X‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith) hdeg
    nlinarith [pow_two_nonneg ‖X‖, mul_nonneg hX0 (pow_two_nonneg ‖X‖)]
  refine ⟨hlow, ?_⟩
  calc ‖P.eval X‖ = ‖(P.eval X - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖P.eval X - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 9 * ‖X‖ := by rw [norm_one]; linarith

/-- The local factor `ζ_p(σ) L_p(σ, sym² f)` of `L(σ, f × f)`. -/
private noncomputable def rankinLocalFactor (p : ℕ) (σ : ℝ) : ℂ :=
  (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ * symmetricSquareLocalFactor f p σ

private theorem hasProd_rankinLocalFactor (hRP : RamanujanPetersson) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes => rankinLocalFactor f p σ) (rankinL f σ) := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  exact (riemannZeta_eulerProduct_hasProd h1).mul (symmetricSquareL_hasProd_euler hRP f h1)

private theorem natCast_cpow_neg_ofReal {p : ℕ} (σ : ℝ) :
    (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]
  push_cast
  rfl

/-- At a bad prime the local factor is bounded above and below. -/
private theorem rankinLocalFactor_bad_bound (hRP : RamanujanPetersson) {p : ℕ} (hp : p.Prime)
    {σ : ℝ} (hσ : 1 < σ) :
    rankinLocalFactor f p σ ≠ 0 ∧
      |Real.log ‖rankinLocalFactor f p σ‖| ≤ Real.log 32 + Real.log (11 / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd, h0, hr⟩ := symSquareLocalPolynomial_degree_eval_zero_roots hRP f hp
  set t : ℝ := (p : ℝ) ^ (-σ) with ht
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    have : t ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at this
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  have htn : ‖((t : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  obtain ⟨hlo, hhi⟩ := norm_eval_bounds_of_no_roots_in_disc hd h0 hr htn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hhi
  have hP : symmetricSquareLocalFactor f p σ =
      (((formParameterSystem f (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval ((t : ℝ) : ℂ))⁻¹ := by
    unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
    rw [dite_eq_left hp, natCast_cpow_neg_ofReal]
  set Pv :=
    ((formParameterSystem f (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval ((t : ℝ) : ℂ) with hPv
  have hPv0 : 0 < ‖Pv‖ := by linarith
  have h1t : ‖1 - (p : ℂ) ^ (-(σ : ℂ))‖ = 1 - t := by
    rw [natCast_cpow_neg_ofReal, ← ht, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hnorm : ‖rankinLocalFactor f p σ‖ = ((1 - t) * ‖Pv‖)⁻¹ := by
    unfold rankinLocalFactor
    rw [hP, norm_mul, norm_inv, norm_inv, h1t, mul_inv]
  have hpos : 0 < (1 - t) * ‖Pv‖ := mul_pos (by linarith) hPv0
  refine ⟨?_, ?_⟩
  · intro h0'
    rw [h0', norm_zero] at hnorm
    exact (inv_pos.2 hpos).ne' hnorm.symm
  rw [hnorm, Real.log_inv, abs_neg, abs_le]
  have hl32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hl11 : 0 < Real.log (11 / 2) := Real.log_pos (by norm_num)
  constructor
  · -- `(1-t)‖P‖ ≥ 1/32`
    have hlow : (1 / 32 : ℝ) ≤ (1 - t) * ‖Pv‖ := by nlinarith
    have := Real.log_le_log (by norm_num) hlow
    rw [one_div, Real.log_inv] at this
    linarith
  · have hupp : (1 - t) * ‖Pv‖ ≤ 11 / 2 := by nlinarith
    have := Real.log_le_log hpos hupp
    linarith

/-- `|log(1 - x) + x| ≤ x² / (1 - |x|)` for `|x| < 1`. -/
private theorem abs_log_one_sub_add_le {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 - x) + x| ≤ |x| ^ 2 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  rw [add_comm] at h
  simpa using h

/-- At a good prime, `log |ζ_p(σ) L_p(σ, sym² f)| = λ_f(p)² p^{-σ} + O(p^{-2})`. -/
private theorem rankinLocalFactor_good_bound (hRP : RamanujanPetersson) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes f) {σ : ℝ} (hσ : 1 < σ) :
    rankinLocalFactor f p σ ≠ 0 ∧
      |Real.log ‖rankinLocalFactor f p σ‖ - normalizedHeckeCoeff f p ^ 2 * (p : ℝ) ^ (-σ)| ≤
        30 * (p : ℝ) ^ (-2 : ℝ) := by
  have hph := f.not_dvd_level_of_not_mem_badPrimes hp hpS
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast f.three_le_of_not_mem_badPrimes hp hpS
  set t : ℝ := (p : ℝ) ^ (-σ) with ht
  set lam : ℝ := normalizedHeckeCoeff f p with hlam
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 3 := by
    have : t ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at this
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
    linarith
  have ht2 : t ^ 2 ≤ (p : ℝ) ^ (-2 : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hlam2 : lam ^ 2 ≤ 4 := by
    have := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
    nlinarith [abs_nonneg lam, sq_abs lam]
  have hlam0 : 0 ≤ lam ^ 2 := sq_nonneg _
  set D : ℝ := 1 - (lam ^ 2 - 2) * t + t ^ 2 with hD
  have hDpos : 0 < D := by nlinarith
  have h1t : 0 < 1 - t := by linarith
  -- the local factor as a real number
  have hprod : satakeAlpha f p * satakeBeta f p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hph]
  have hsum : satakeAlpha f p + satakeBeta f p = (lam : ℂ) := satakeAlpha_add_satakeBeta_eq f p
  have hR : rankinLocalFactor f p σ = ((((1 - t) ^ 2 * D)⁻¹ : ℝ) : ℂ) := by
    unfold rankinLocalFactor
    rw [symmetricSquareLocalFactor_of_not_dvd f hp hph, natCast_cpow_neg_ofReal, ← ht]
    have e : (1 - satakeAlpha f p ^ 2 * (t : ℂ)) * (1 - (t : ℂ)) *
        (1 - satakeBeta f p ^ 2 * (t : ℂ)) = (((1 - t) * D : ℝ) : ℂ) := by
      push_cast
      rw [hD]
      push_cast
      rw [← hsum]
      linear_combination (1 - (t : ℂ)) * (2 * (t : ℂ) + (satakeAlpha f p * satakeBeta f p + 1) *
        (t : ℂ) ^ 2) * hprod
    rw [e]
    push_cast
    field_simp
  have hRpos : 0 < ((1 - t) ^ 2 * D)⁻¹ := by positivity
  have hnorm : ‖rankinLocalFactor f p σ‖ = ((1 - t) ^ 2 * D)⁻¹ := by
    rw [hR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  refine ⟨?_, ?_⟩
  · rw [hR]
    exact_mod_cast hRpos.ne'
  rw [hnorm, Real.log_inv, Real.log_mul (by positivity) hDpos.ne', Real.log_pow]
  -- Taylor bounds
  have hta : |t| < 1 := by rw [abs_of_pos ht0]; linarith
  have r1 := abs_log_one_sub_add_le hta
  rw [abs_of_pos ht0] at r1
  set u : ℝ := (lam ^ 2 - 2) * t - t ^ 2 with hu
  have hDu : D = 1 - u := by rw [hD, hu]; ring
  have hu1 : |u| ≤ 7 / 3 * t := by
    rw [abs_le]
    constructor <;> nlinarith
  have hua : |u| < 1 := by linarith
  have r2 := abs_log_one_sub_add_le hua
  rw [← hDu] at r2
  have hr1 : |Real.log (1 - t) + t| ≤ 3 / 2 * t ^ 2 := by
    refine r1.trans ?_
    rw [div_le_iff₀ h1t]
    nlinarith
  have hr2 : |Real.log D + u| ≤ 25 * t ^ 2 := by
    refine r2.trans ?_
    have hu0 : 0 < 1 - |u| := by linarith
    rw [div_le_iff₀ hu0]
    have hsq : |u| ^ 2 ≤ (7 / 3 * t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    nlinarith [abs_nonneg u]
  have e : -((2 : ℕ) * Real.log (1 - t) + Real.log D) - lam ^ 2 * t =
      -t ^ 2 - 2 * (Real.log (1 - t) + t) - (Real.log D + u) := by
    rw [hu]; push_cast; ring
  rw [e]
  calc |-t ^ 2 - 2 * (Real.log (1 - t) + t) - (Real.log D + u)|
      ≤ |-t ^ 2| + |2 * (Real.log (1 - t) + t)| + |Real.log D + u| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ t ^ 2 + 2 * (3 / 2 * t ^ 2) + 25 * t ^ 2 := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg t), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        gcongr
    _ ≤ 30 * (p : ℝ) ^ (-2 : ℝ) := by nlinarith

/-! ### The logarithm of the Rankin–Selberg function -/

/-- The main term `λ_f(p)² p^{-σ}` at good primes. -/
private noncomputable def rankinMainTerm (p : ℕ) (σ : ℝ) : ℝ :=
  if p ∈ badPrimes f then 0 else normalizedHeckeCoeff f p ^ 2 * (p : ℝ) ^ (-σ)

/-- The uniform bound for the logarithmic error. -/
private noncomputable def rankinErrorBound (p : ℕ) : ℝ :=
  30 * (p : ℝ) ^ (-2 : ℝ) + if p ∈ badPrimes f then Real.log 32 + Real.log (11 / 2) else 0

private theorem rankinLocalFactor_log_error_le (hRP : RamanujanPetersson) (p : Nat.Primes)
    {σ : ℝ} (hσ : 1 < σ) :
    rankinLocalFactor f p σ ≠ 0 ∧
      |Real.log ‖rankinLocalFactor f p σ‖ - rankinMainTerm f p σ| ≤ rankinErrorBound f p := by
  have hpos : 0 ≤ 30 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by positivity
  unfold rankinMainTerm rankinErrorBound
  by_cases hb : (p : ℕ) ∈ badPrimes f
  · rw [ite_eq_left hb, ite_eq_left hb, sub_zero]
    obtain ⟨h1, h2⟩ := rankinLocalFactor_bad_bound f hRP p.2 hσ
    exact ⟨h1, by linarith⟩
  · rw [ite_eq_right hb, ite_eq_right hb, add_zero]
    exact rankinLocalFactor_good_bound f hRP p.2 hb hσ

private theorem summable_rankinErrorBound :
    Summable fun p : Nat.Primes => rankinErrorBound f p := by
  unfold rankinErrorBound
  set K : ℝ := Real.log 32 + Real.log (11 / 2)
  have hK : 0 ≤ K := add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  set Q : ℝ := ((2 * level f : ℕ) : ℝ)
  refine ((Nat.Primes.summable_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left 30).add ?_
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [hK]) (fun p => ?_)
    ((Nat.Primes.summable_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left (K * Q ^ 2))
  split_ifs with hb
  · have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hpQ : ((p : ℕ) : ℝ) ≤ Q := by
      have := Nat.le_of_dvd (by have := f.level_ne_zero; omega)
        (Nat.dvd_of_mem_primeFactors hb)
      simp only [Q]
      exact_mod_cast this
    have h1 : 1 ≤ Q ^ 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hp0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem summable_rankinMainTerm {σ : ℝ} (hσ : 1 < σ) (hRP : RamanujanPetersson) :
    Summable fun p : Nat.Primes => rankinMainTerm f p σ := by
  refine Summable.of_norm_bounded ((Nat.Primes.summable_rpow.2 (by linarith :
    -σ < -1)).mul_left 4) fun p => ?_
  unfold rankinMainTerm
  split_ifs
  · simp only [norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos : (0 : ℝ) < ((p : ℕ) : ℝ)) (-σ))]
    have := abs_normalizedHeckeCoeff_prime_le_two hRP f p.2
    have h4 : normalizedHeckeCoeff f p ^ 2 ≤ 4 := by
      nlinarith [abs_nonneg (normalizedHeckeCoeff f p), sq_abs (normalizedHeckeCoeff f p)]
    gcongr

/-- `log |L(σ, f × f)| = ∑_{p ∉ S} λ_f(p)² p^{-σ} + O_f(1)` for `σ > 1`. -/
private theorem abs_log_rankinL_sub_tsum_le (hRP : RamanujanPetersson) {σ : ℝ} (hσ : 1 < σ) :
    |Real.log ‖rankinL f σ‖ - ∑' p : Nat.Primes, rankinMainTerm f p σ| ≤
      ∑' p : Nat.Primes, rankinErrorBound f p := by
  have hM := summable_rankinMainTerm f hσ hRP
  have hB := summable_rankinErrorBound f
  have hE : Summable fun p : Nat.Primes =>
      Real.log ‖rankinLocalFactor f p σ‖ - rankinMainTerm f p σ :=
    Summable.of_norm_bounded hB fun p => by
      rw [Real.norm_eq_abs]; exact (rankinLocalFactor_log_error_le f hRP p hσ).2
  have hA : Summable fun p : Nat.Primes => Real.log ‖rankinLocalFactor f p σ‖ := by
    have := hE.add hM
    simpa using this
  have hexp := hA.hasSum.rexp
  have hnorm := HasProd.norm (hasProd_rankinLocalFactor f hRP hσ)
  have hcongr : (Real.exp ∘ fun p : Nat.Primes => Real.log ‖rankinLocalFactor f p σ‖) =
      fun p : Nat.Primes => ‖rankinLocalFactor f p σ‖ := by
    funext p
    simp only [Function.comp_apply]
    exact Real.exp_log (norm_pos_iff.2 (rankinLocalFactor_log_error_le f hRP p hσ).1)
  rw [hcongr] at hexp
  have heq : ‖rankinL f σ‖ = Real.exp (∑' p : Nat.Primes, Real.log ‖rankinLocalFactor f p σ‖) :=
    HasProd.unique hnorm hexp
  rw [heq, Real.log_exp]
  have hsplit : ∑' p : Nat.Primes, Real.log ‖rankinLocalFactor f p σ‖ =
      ∑' p : Nat.Primes, (Real.log ‖rankinLocalFactor f p σ‖ - rankinMainTerm f p σ) +
        ∑' p : Nat.Primes, rankinMainTerm f p σ := by
    rw [← hE.tsum_add hM]
    congr 1
    funext p
    ring
  rw [hsplit, add_sub_cancel_right]
  calc |∑' p : Nat.Primes, (Real.log ‖rankinLocalFactor f p σ‖ - rankinMainTerm f p σ)|
      ≤ ∑' p : Nat.Primes, |Real.log ‖rankinLocalFactor f p σ‖ - rankinMainTerm f p σ| := by
        have := norm_tsum_le_tsum_norm (hE.norm)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' p : Nat.Primes, rankinErrorBound f p :=
        Summable.tsum_le_tsum (fun p => (rankinLocalFactor_log_error_le f hRP p hσ).2) hE.abs hB

/-- `∑_{p ∉ S} λ_f(p)² p^{-σ} = log(1/(σ - 1)) + O_f(1)` for `1 < σ < 1 + δ`. -/
private theorem rankinMainTerm_tsum_asymp (hRP : RamanujanPetersson) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → σ < 1 + δ →
      |∑' p : Nat.Primes, rankinMainTerm f p σ - Real.log (1 / (σ - 1))| ≤ K := by
  obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_sub_one_mul_rankinL hRP f
  have hlim' : Tendsto (fun σ : ℝ => (σ - 1) * ‖rankinL f σ‖) (𝓝[>] 1) (𝓝 c) := by
    have h1 := hlim.norm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by simpa using hσ)]
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (σ - 1) * ‖rankinL f σ‖ ∈ Set.Ioo (c / 2) (2 * c) :=
    hlim'.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, ∑' p : Nat.Primes, rankinErrorBound f p + (|Real.log c| + Real.log 2),
    fun σ hσ1 hσ2 => ?_⟩
  have hmem := hball (show dist σ 1 < δ by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    (show σ ∈ Set.Ioi 1 from hσ1)
  obtain ⟨hlo, hhi⟩ := hmem
  have hs : 0 < σ - 1 := by linarith
  have hy : 0 < (σ - 1) * ‖rankinL f σ‖ := by linarith
  have hL : 0 < ‖rankinL f σ‖ := by
    by_contra hn
    push Not at hn
    have : (σ - 1) * ‖rankinL f σ‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hn
    linarith
  have hlog : Real.log ‖rankinL f σ‖ =
      Real.log ((σ - 1) * ‖rankinL f σ‖) + Real.log (1 / (σ - 1)) := by
    rw [← Real.log_mul hy.ne' (by positivity)]
    congr 1
    field_simp
  have hly : |Real.log ((σ - 1) * ‖rankinL f σ‖)| ≤ |Real.log c| + Real.log 2 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by positivity) hlo.le
      rw [Real.log_div hc.ne' (by norm_num)] at this
      have := neg_abs_le (Real.log c)
      linarith
    · have := Real.log_le_log hy hhi.le
      rw [Real.log_mul (by norm_num) hc.ne'] at this
      have := le_abs_self (Real.log c)
      linarith
  have hmain := abs_log_rankinL_sub_tsum_le f hRP hσ1
  rw [hlog] at hmain
  calc |∑' p : Nat.Primes, rankinMainTerm f p σ - Real.log (1 / (σ - 1))|
      = |(Real.log ((σ - 1) * ‖rankinL f σ‖) + Real.log (1 / (σ - 1)) -
          ∑' p : Nat.Primes, rankinMainTerm f p σ) - Real.log ((σ - 1) * ‖rankinL f σ‖)| := by
        rw [abs_sub_comm]; ring_nf
    _ ≤ |Real.log ((σ - 1) * ‖rankinL f σ‖) + Real.log (1 / (σ - 1)) -
          ∑' p : Nat.Primes, rankinMainTerm f p σ| + |Real.log ((σ - 1) * ‖rankinL f σ‖)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add hmain hly

/-! ### The prime sum `∑_{p ≤ N, p ∉ S} λ_f(p)² / p` -/

/-- The `ℕ`-indexed main term. -/
private noncomputable def rankinMainTermNat (n : ℕ) (σ : ℝ) : ℝ :=
  if n.Prime then rankinMainTerm f n σ else 0

private theorem hasSum_rankinMainTermNat (hRP : RamanujanPetersson) {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n => rankinMainTermNat f n σ) (∑' p : Nat.Primes, rankinMainTerm f p σ) := by
  have h := (summable_rankinMainTerm f hσ hRP).hasSum
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Subtype.val_injective
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext p
    simp [rankinMainTermNat, p.2]
  · intro n hn
    simp only [rankinMainTermNat]
    rw [ite_eq_right]
    intro hp
    exact hn ⟨⟨n, hp⟩, rfl⟩

private theorem rankinMainTermNat_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ rankinMainTermNat f n σ := by
  unfold rankinMainTermNat rankinMainTerm
  split_ifs <;> first | exact le_rfl | positivity

private theorem rankinMainTermNat_le (hRP : RamanujanPetersson) (n : ℕ) (σ : ℝ) :
    rankinMainTermNat f n σ ≤ 4 * (if n.Prime then (n : ℝ) ^ (-σ) else 0) := by
  unfold rankinMainTermNat rankinMainTerm
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left hp]
    split_ifs
    · positivity
    · have := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
      have h4 : normalizedHeckeCoeff f n ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg (normalizedHeckeCoeff f n), sq_abs (normalizedHeckeCoeff f n)]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · rw [ite_eq_right hp, ite_eq_right hp]
    norm_num

private theorem range_succ_eq_Iic (N : ℕ) : Finset.range (N + 1) = Finset.Iic N := by
  ext n
  simp

/-- `∑_{p ≤ N, p ∉ S} λ_f(p)²/p = log log N + O_f(1)`. -/
private theorem sum_sq_normalizedHeckeCoeff_div_asymp (hRP : RamanujanPetersson) :
    ∃ Z₀ : ℝ, 3 ≤ Z₀ ∧ ∃ K : ℝ, ∀ N : ℕ, Z₀ ≤ N →
      |∑ n ∈ (Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∉ badPrimes f),
          normalizedHeckeCoeff f n ^ 2 / n - Real.log (Real.log N)| ≤ K := by
  obtain ⟨δ, hδ, K₂, hG⟩ := rankinMainTerm_tsum_asymp f hRP
  obtain ⟨Ct, hCt⟩ := exists_tsum_prime_rpow_le
  obtain ⟨CM, hCM0, hCM⟩ := log_prime_harmonic_sub_log_le
  refine ⟨max 3 (Real.exp (2 / δ)), le_max_left _ _,
    K₂ + 4 * (1 + CM) + 4 * (Real.log 2 + Ct), fun N hN => ?_⟩
  set z : ℝ := (N : ℝ) with hzdef
  have hz3 : 3 ≤ z := le_trans (le_max_left _ _) hN
  have hzexp : Real.exp (2 / δ) ≤ z := le_trans (le_max_right _ _) hN
  have hz0 : 0 < z := by linarith
  have hlogz : 2 / δ ≤ Real.log z := by
    rw [← Real.log_exp (2 / δ)]
    exact Real.log_le_log (Real.exp_pos _) hzexp
  have hlog1 : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log z := by linarith
  set h : ℝ := 1 / Real.log z with hhdef
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hlogpos]
    have : 2 ≤ δ * Real.log z := by
      have := mul_le_mul_of_nonneg_left hlogz hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  set σ : ℝ := 1 + h with hσdef
  have hσ1 : 1 < σ := by linarith
  have hGσ := hG σ hσ1 (by linarith)
  have hσh : σ - 1 = h := by ring
  rw [hσh, hhdef, one_div_one_div] at hGσ
  -- split the series at `N`
  have hsumMN := hasSum_rankinMainTermNat f hRP hσ1
  have hsplit := hsumMN.summable.sum_add_tsum_nat_add (N + 1)
  rw [hsumMN.tsum_eq] at hsplit
  set tail : ℝ := ∑' n, rankinMainTermNat f (n + (N + 1)) σ with htail
  have htail0 : 0 ≤ tail := tsum_nonneg fun n => rankinMainTermNat_nonneg f _ _
  -- the tail bound from `exists_tsum_prime_rpow_le`
  have htailB : tail ≤ 4 * (Real.log 2 + Ct) := by
    obtain ⟨hTs, hTb⟩ := hCt z 1 1 (by linarith) le_rfl one_pos (by rw [Real.rpow_one]; exact hz3)
    have hexp : -1 - 1 / logScale z = -σ := by
      rw [hσdef, hhdef]; unfold logScale; ring
    rw [hexp, Real.rpow_one] at hTs hTb
    norm_num at hTb
    set T : ℕ → ℝ := fun n => if n.Prime ∧ z < n then (n : ℝ) ^ (-σ) else 0 with hT
    have hinj : Function.Injective
        (fun p : {p : ℕ // p.Prime ∧ z < (p : ℝ)} => (p : ℕ)) := Subtype.val_injective
    have hTsum : HasSum T (∑' p : {p : ℕ // p.Prime ∧ z < (p : ℝ)}, ((p : ℕ) : ℝ) ^ (-σ)) := by
      rw [← hinj.hasSum_iff]
      · convert hTs.hasSum using 1
        funext p
        simp [hT, p.2.1, p.2.2]
      · intro n hn
        simp only [hT]
        rw [ite_eq_right]
        intro hp
        exact hn ⟨⟨n, hp⟩, rfl⟩
    have hT0 : ∀ n, 0 ≤ T n := fun n => by
      simp only [hT]; split_ifs <;> first | exact le_rfl | positivity
    have hTsplit := hTsum.summable.sum_add_tsum_nat_add (N + 1)
    rw [hTsum.tsum_eq] at hTsplit
    have hle : ∀ n, rankinMainTermNat f (n + (N + 1)) σ ≤ 4 * T (n + (N + 1)) := by
      intro n
      have hzn : z < ((n + (N + 1) : ℕ) : ℝ) := by
        rw [hzdef]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hb := rankinMainTermNat_le f hRP (n + (N + 1)) σ
      simp only [hT]
      by_cases hp : (n + (N + 1)).Prime
      · rw [ite_eq_left hp] at hb
        rw [ite_eq_left (show (n + (N + 1)).Prime ∧ z < ((n + (N + 1) : ℕ) : ℝ) from ⟨hp, hzn⟩)]
        exact hb
      · rw [ite_eq_right hp] at hb
        rw [ite_eq_right (fun h => hp h.1)]
        exact hb
    have hTsh : Summable fun n => T (n + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).2 hTsum.summable
    calc tail ≤ ∑' n, 4 * T (n + (N + 1)) :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff (N + 1)).2 hsumMN.summable)
            (hTsh.mul_left 4)
      _ = 4 * ∑' n, T (n + (N + 1)) := tsum_mul_left
      _ ≤ 4 * (∑' p : {p : ℕ // p.Prime ∧ z < (p : ℝ)}, ((p : ℕ) : ℝ) ^ (-σ)) := by
          gcongr
          rw [← hTsplit]
          have : 0 ≤ ∑ i ∈ Finset.range (N + 1), T i := Finset.sum_nonneg fun i _ => hT0 i
          linarith
      _ ≤ 4 * (Real.log 2 + Ct) := by linarith [hTb]
  -- the finite part
  set F := (Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∉ badPrimes f) with hF
  have hfin : ∑ n ∈ Finset.range (N + 1), rankinMainTermNat f n σ =
      ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) := by
    rw [hF, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    unfold rankinMainTermNat rankinMainTerm
    by_cases hp : n.Prime <;> by_cases hb : n ∈ badPrimes f <;> simp [hp, hb]
  have hterm : ∀ n ∈ F, 0 ≤ normalizedHeckeCoeff f n ^ 2 / n -
        normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) ∧
      normalizedHeckeCoeff f n ^ 2 / n - normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) ≤
        4 * h * (Real.log n / n) := by
    intro n hn
    rw [hF, Finset.mem_filter] at hn
    have hp := hn.2.1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
    have hsplit' : (n : ℝ) ^ (-σ) = (n : ℝ)⁻¹ * (n : ℝ) ^ (-h) := by
      rw [hσdef, neg_add, Real.rpow_add hn0, Real.rpow_neg_one]
    have hnh1 : (n : ℝ) ^ (-h) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hnh2 : 1 - h * Real.log n ≤ (n : ℝ) ^ (-h) := by
      rw [Real.rpow_def_of_pos hn0]
      have := Real.add_one_le_exp (Real.log n * -h)
      linarith
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlam := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
    have h4 : normalizedHeckeCoeff f n ^ 2 ≤ 4 := by
      nlinarith [abs_nonneg (normalizedHeckeCoeff f n), sq_abs (normalizedHeckeCoeff f n)]
    have hl2 : 0 ≤ normalizedHeckeCoeff f n ^ 2 := sq_nonneg _
    have e : normalizedHeckeCoeff f n ^ 2 / n - normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) =
        normalizedHeckeCoeff f n ^ 2 * (n : ℝ)⁻¹ * (1 - (n : ℝ) ^ (-h)) := by
      rw [hsplit']; ring
    rw [e]
    have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
    constructor
    · exact mul_nonneg (mul_nonneg hl2 hinv.le) (by linarith)
    · have h1 : 1 - (n : ℝ) ^ (-h) ≤ h * Real.log n := by linarith
      calc normalizedHeckeCoeff f n ^ 2 * (n : ℝ)⁻¹ * (1 - (n : ℝ) ^ (-h))
          ≤ 4 * (n : ℝ)⁻¹ * (h * Real.log n) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h4 hinv.le) h1 (by linarith)
            positivity
        _ = 4 * h * (Real.log n / n) := by ring
  have hdiff0 : 0 ≤ ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 / n -
      ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun n hn => (hterm n hn).1
  have hdiff1 : ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 / n -
      ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ) ≤ 4 * (1 + CM) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ n ∈ F, (normalizedHeckeCoeff f n ^ 2 / n -
          normalizedHeckeCoeff f n ^ 2 * (n : ℝ) ^ (-σ))
        ≤ ∑ n ∈ F, 4 * h * (Real.log n / n) := Finset.sum_le_sum fun n hn => (hterm n hn).2
      _ = 4 * h * ∑ n ∈ F, Real.log n / n := by rw [Finset.mul_sum]
      _ ≤ 4 * h * ∑ n ∈ (Finset.Iic ⌊z⌋₊).filter Nat.Prime, Real.log n / n := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (by positivity)
          · intro n hn
            rw [hF, Finset.mem_filter] at hn
            rw [Finset.mem_filter, hzdef, Nat.floor_natCast, ← range_succ_eq_Iic]
            exact ⟨hn.1, hn.2.1⟩
          · intro n _ _
            positivity
      _ ≤ 4 * h * (Real.log z + CM) := by
          gcongr
          have := hCM z (by linarith)
          linarith [le_abs_self ((∑ p ∈ (Finset.Iic ⌊z⌋₊).filter Nat.Prime,
            Real.log p / p) - Real.log z)]
      _ = 4 * (1 + CM / Real.log z) := by rw [hhdef]; field_simp
      _ ≤ 4 * (1 + CM) := by
          gcongr
          exact div_le_self hCM0.le hlog1
  -- combine
  rw [← hfin] at hdiff0 hdiff1
  have hG' : |∑' p : Nat.Primes, rankinMainTerm f p σ - Real.log (Real.log z)| ≤ K₂ := hGσ
  rw [← hsplit] at hG'
  have e : ∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 / n - Real.log (Real.log z) =
      (∑ n ∈ F, normalizedHeckeCoeff f n ^ 2 / n -
          ∑ n ∈ Finset.range (N + 1), rankinMainTermNat f n σ) - tail +
        ((∑ n ∈ Finset.range (N + 1), rankinMainTermNat f n σ + tail) -
          Real.log (Real.log z)) := by
    ring
  rw [e]
  have hab := abs_le.1 hG'
  rw [abs_le]
  constructor <;> linarith

/-! ### Abel summation and the signed prime sum -/

/-- Abel's inequality: with antitone nonnegative weights, `|∑ uᵢ vᵢ| ≤ M v₀` when every partial
sum of `u` is bounded by `M`. -/
private theorem abs_sum_mul_antitone_le (u v : ℕ → ℝ) (M : ℝ) (N : ℕ) (hv : ∀ i, v (i + 1) ≤ v i)
    (hv0 : ∀ i, 0 ≤ v i) (hM : ∀ k ≤ N, |∑ i ∈ Finset.range k, u i| ≤ M) :
    |∑ i ∈ Finset.range N, u i * v i| ≤ M * v 0 := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, u i with hS
  have hparts : ∀ n, ∑ i ∈ Finset.range n, u i * v i =
      S n * v n + ∑ i ∈ Finset.range n, S (i + 1) * (v i - v (i + 1)) := by
    intro n
    induction n with
    | zero => simp [hS]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [hS, Finset.sum_range_succ]
      ring
  rw [hparts N]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (Nat.zero_le _))
  calc |S N * v N + ∑ i ∈ Finset.range N, S (i + 1) * (v i - v (i + 1))|
      ≤ |S N * v N| + |∑ i ∈ Finset.range N, S (i + 1) * (v i - v (i + 1))| := abs_add_le _ _
    _ ≤ M * v N + ∑ i ∈ Finset.range N, M * (v i - v (i + 1)) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (hv0 N)]
          exact mul_le_mul_of_nonneg_right (hM N le_rfl) (hv0 N)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ v i - v (i + 1) by linarith [hv i])]
          exact mul_le_mul_of_nonneg_right
            (hM (i + 1) (by rw [Finset.mem_range] at hi; omega)) (by linarith [hv i])
    _ = M * v 0 := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' v N]
        ring

/-- `c(n) = λ_f(n²)/n` at primes outside `S`, and `0` elsewhere. -/
private noncomputable def primeSquareCoeff (n : ℕ) : ℝ :=
  if n.Prime ∧ n ∉ badPrimes f then normalizedHeckeCoeff f (n ^ 2) / n else 0

private theorem abs_primeSquareCoeff_le (hRP : RamanujanPetersson) (n : ℕ) :
    |primeSquareCoeff f n| ≤ 3 := by
  unfold primeSquareCoeff
  split_ifs with h
  · rw [normalizedHeckeCoeff_prime_sq_of_not_dvd f h.1
      (f.not_dvd_level_of_not_mem_badPrimes h.1 h.2)]
    have hl := abs_normalizedHeckeCoeff_prime_le_two hRP f h.1
    have h4 : normalizedHeckeCoeff f n ^ 2 ≤ 4 := by
      nlinarith [abs_nonneg (normalizedHeckeCoeff f n), sq_abs (normalizedHeckeCoeff f n)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1.one_lt.le
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n), div_le_iff₀ (by linarith)]
    have : |normalizedHeckeCoeff f n ^ 2 - 1| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (normalizedHeckeCoeff f n)]
    nlinarith
  · simp

/-- The partial sums of `λ_f(p²)/p` over `p ∉ S` are bounded. -/
private theorem primeSquareCoeff_partial_sums_bounded (hRP : RamanujanPetersson) :
    ∃ C₁ : ℝ, ∀ N : ℕ, |∑ n ∈ Finset.range (N + 1), primeSquareCoeff f n| ≤ C₁ := by
  obtain ⟨Z₀, hZ₀, K, hK⟩ := sum_sq_normalizedHeckeCoeff_div_asymp f hRP
  obtain ⟨B, Cm, hCm, hm⟩ := prime_harmonic_remainder
  refine ⟨max (3 * (Z₀ + 1)) (K + Cm + |B| + (badPrimes f).card), fun N => ?_⟩
  by_cases hN : Z₀ ≤ N
  · refine le_trans ?_ (le_max_right _ _)
    set A : ℕ → ℝ := fun n => if n.Prime ∧ n ∉ badPrimes f then normalizedHeckeCoeff f n ^ 2 / n
      else 0 with hA
    set P : ℕ → ℝ := fun n => if n.Prime then 1 / (n : ℝ) else 0 with hP
    set Bs : ℕ → ℝ := fun n => if n.Prime ∧ n ∈ badPrimes f then 1 / (n : ℝ) else 0 with hBs
    have hterm : ∀ n, primeSquareCoeff f n = A n - P n + Bs n := by
      intro n
      simp only [primeSquareCoeff, hA, hP, hBs]
      by_cases hp : n.Prime <;> by_cases hb : n ∈ badPrimes f
      · simp [hp, hb]
      · simp only [hp, hb, not_false_eq_true, and_self, ite_true, and_false, ite_false, add_zero]
        rw [normalizedHeckeCoeff_prime_sq_of_not_dvd f hp
          (f.not_dvd_level_of_not_mem_badPrimes hp hb)]
        ring
      · simp [hp, hb]
      · simp [hp, hb]
    have hsum : ∑ n ∈ Finset.range (N + 1), primeSquareCoeff f n =
        ∑ n ∈ Finset.range (N + 1), A n - ∑ n ∈ Finset.range (N + 1), P n +
          ∑ n ∈ Finset.range (N + 1), Bs n := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => hterm n
    have hAeq : ∑ n ∈ Finset.range (N + 1), A n =
        ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∉ badPrimes f),
          normalizedHeckeCoeff f n ^ 2 / n := by
      rw [Finset.sum_filter]
    have hPeq : ∑ n ∈ Finset.range (N + 1), P n =
        ∑ p ∈ (Finset.Iic ⌊(N : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
      rw [Finset.sum_filter, Nat.floor_natCast, range_succ_eq_Iic]
    have hB0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), Bs n :=
      Finset.sum_nonneg fun n _ => by
        simp only [hBs]; split_ifs <;> first | exact le_rfl | positivity
    have hB1 : ∑ n ∈ Finset.range (N + 1), Bs n ≤ (badPrimes f).card := by
      rw [hBs, ← Finset.sum_filter]
      calc ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∈ badPrimes f), 1 / (n : ℝ)
          ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∈ badPrimes f), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_filter] at hn
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.1.one_lt.le
            rw [div_le_one (by linarith)]
            exact this
        _ = ((Finset.range (N + 1)).filter (fun n => n.Prime ∧ n ∈ badPrimes f)).card := by simp
        _ ≤ (badPrimes f).card := by
            refine Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_)
            rw [Finset.mem_filter] at hn
            exact hn.2.2
    have hN2 : (2 : ℝ) ≤ N := by linarith
    have hlog1 : 1 ≤ Real.log N := by
      rw [← Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      have := Real.exp_one_lt_d9
      linarith
    have hm' := hm N hN2
    have hCmlog : Cm / Real.log N ≤ Cm := div_le_self hCm.le hlog1
    have hKN := hK N hN
    rw [← hAeq] at hKN
    rw [← hPeq] at hm'
    rw [hsum]
    have h1 := abs_le.1 hKN
    have h2 := abs_le.1 hm'
    have h3 := abs_le.1 (le_refl |B|)
    have h4 := neg_abs_le B
    have h5 := le_abs_self B
    rw [abs_le]
    constructor <;> linarith
  · refine le_trans ?_ (le_max_left _ _)
    push Not at hN
    calc |∑ n ∈ Finset.range (N + 1), primeSquareCoeff f n|
        ≤ ∑ n ∈ Finset.range (N + 1), |primeSquareCoeff f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (N + 1), (3 : ℝ) :=
          Finset.sum_le_sum fun n _ => abs_primeSquareCoeff_le f hRP n
      _ = 3 * ((N : ℝ) + 1) := by simp; ring
      _ ≤ 3 * (Z₀ + 1) := by linarith

open scoped Classical in
/-- For a fixed newform `f` (with `S = S_f` its bad primes) there is `C_f` such that for
`2 ≤ x < z` and `ω ≥ 0`, `|∑_{x < p ≤ z, p ∉ S} λ_f(p²) p^{-1-ω}| ≤ C_f`. -/
theorem signed_prime_sum_bounded (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ C : ℝ, ∀ x z ω : ℝ, 2 ≤ x → x < z → 0 ≤ ω →
      |∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
          (fun p => p.Prime ∧ p ∉ badPrimes f ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ z),
        normalizedHeckeCoeff f (p ^ 2) * (p : ℝ) ^ (-1 - ω)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := primeSquareCoeff_partial_sums_bounded f hRP
  refine ⟨2 * C₁, fun x z ω hx hxz hω => ?_⟩
  set N := ⌊z⌋₊ with hNdef
  have hz0 : 0 ≤ z := by linarith
  set b : ℕ → ℝ := fun n => if x < (n : ℝ) then primeSquareCoeff f n else 0 with hb
  set w : ℕ → ℝ := fun n => (n : ℝ) ^ (-ω) with hw
  have hmain : ∑ p ∈ (Finset.range (N + 1)).filter
        (fun p => p.Prime ∧ p ∉ badPrimes f ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ z),
        normalizedHeckeCoeff f (p ^ 2) * (p : ℝ) ^ (-1 - ω) =
      ∑ n ∈ Finset.range (N + 1), b n * w n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hnz : (n : ℝ) ≤ z := by
      rw [Finset.mem_range] at hn
      have : n ≤ N := by omega
      calc (n : ℝ) ≤ N := by exact_mod_cast this
        _ ≤ z := Nat.floor_le hz0
    have key (hp : n.Prime) : normalizedHeckeCoeff f (n ^ 2) * (n : ℝ) ^ (-1 - ω) =
        normalizedHeckeCoeff f (n ^ 2) / n * (n : ℝ) ^ (-ω) := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_neg_one]
      ring
    simp only [hb, hw, primeSquareCoeff]
    by_cases hp : n.Prime <;> by_cases hS : n ∈ badPrimes f <;> by_cases hxn : x < (n : ℝ) <;>
      simp [hp, hS, hxn, hnz, key]
  rw [hmain]
  have hb0 : b 0 = 0 := by simp [hb, primeSquareCoeff, Nat.not_prime_zero]
  rw [Finset.sum_range_succ', hb0, zero_mul, add_zero]
  -- Abel summation with `u i = b (i+1)`, `v i = w (i+1)`
  have hv : ∀ i, w (i + 1 + 1) ≤ w (i + 1) := by
    intro i
    simp only [hw]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have hv0 : ∀ i, 0 ≤ w (i + 1) := fun i => by simp only [hw]; positivity
  have hpart : ∀ k ≤ N, |∑ i ∈ Finset.range k, b (i + 1)| ≤ 2 * C₁ := by
    intro k _
    have e1 : ∑ i ∈ Finset.range k, b (i + 1) = ∑ n ∈ Finset.range (k + 1), b n := by
      rw [Finset.sum_range_succ' b k, hb0, add_zero]
    have e2 : ∑ n ∈ Finset.range (k + 1), b n = ∑ n ∈ Finset.range (k + 1), primeSquareCoeff f n -
        ∑ n ∈ Finset.range (min k ⌊x⌋₊ + 1), primeSquareCoeff f n := by
      have hfil : (Finset.range (k + 1)).filter (fun n : ℕ => ¬ x < (n : ℝ)) =
          Finset.range (min k ⌊x⌋₊ + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, not_lt]
        rw [← Nat.le_floor_iff (by linarith)]
        omega
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun n : ℕ => x < (n : ℝ))
        (primeSquareCoeff f), hfil, hb, Finset.sum_filter]
      ring
    rw [e1, e2]
    calc |∑ n ∈ Finset.range (k + 1), primeSquareCoeff f n -
          ∑ n ∈ Finset.range (min k ⌊x⌋₊ + 1), primeSquareCoeff f n|
        ≤ |∑ n ∈ Finset.range (k + 1), primeSquareCoeff f n| +
          |∑ n ∈ Finset.range (min k ⌊x⌋₊ + 1), primeSquareCoeff f n| := abs_sub _ _
      _ ≤ C₁ + C₁ := add_le_add (hC₁ k) (hC₁ _)
      _ = 2 * C₁ := by ring
  have habel :=
    abs_sum_mul_antitone_le (fun i => b (i + 1)) (fun i => w (i + 1)) (2 * C₁) N hv hv0 hpart
  have hw1 : w (0 + 1) = 1 := by simp [hw]
  rw [hw1, mul_one] at habel
  exact habel

end RankinSelberg

end AnalyticRankExpDecay
