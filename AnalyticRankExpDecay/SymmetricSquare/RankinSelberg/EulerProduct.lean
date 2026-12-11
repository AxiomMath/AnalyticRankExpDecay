module

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.InfiniteSum.Field

import AnalyticRankExpDecay.LocalParameters.GeometricFrobenius
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.SymmetricSquare.GoodPrimeParameter
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Euler product of `ζ(s) L(s, sym² g)` for an arbitrary parameter system

For a parameter system `Φ` (`IsFormParameterSystem Φ`) whose symmetric squares have real local
polynomials without zeros in the open unit disc and an entire continuation (bundled, with the
convexity bound and the pole, as `SymSquareBase Φ`), we study the Rankin–Selberg function
`F(s) = ζ(s) L(s, sym² g)` (`rankinOf Φ g`) on `Re s > 1`.

The local polynomials have constant term one, degree at most four and roots of modulus at most one
(`GoodPoly`), which gives the absolutely convergent Euler product `F = ∏_p F_p`,
`F_p(s) = (1 - p^{-s})⁻¹ L_p(s, sym² g)`, and its logarithmic derivative `F'/F = ∑_p F_p'/F_p`.
At a prime `p ∤ q_g` the local roots are `α², 1, β²` with `|α| = 1`, `β = ᾱ`, so
`F_p'/F_p(s) = -log p · ∑_{k ≥ 1} (2 + 2 Re α^{2k}) p^{-ks}` has nonnegative coefficients
(the nonnegativity of `Λ_{π × π̃}` in Humphries–Thorner); at the finitely many `p ∣ q_g` only
boundedness is used. This positivity drives the proof of the zero-free region.

## Main results

* `RankinSelberg.SymSquareBase`: the hypotheses on `Φ` used throughout `RankinSelberg`.
* `RankinSelberg.rankinOf_hasProd`, `RankinSelberg.rankinOf_ne_zero`: the Euler product of `F`
  and its nonvanishing on `Re s > 1`.
* `RankinSelberg.norm_symmetricSquareLOf_le_and_norm_inv_le`: `‖L(s, sym² g)‖` and
  `‖L(s, sym² g)⁻¹‖` are at most `ζ(σ)⁴` on `σ = Re s > 1`.
* `RankinSelberg.logDeriv_rankinOf_eq_tsum`: `F'/F` as a sum of local logarithmic derivatives.
* `RankinSelberg.re_weighted_logDeriv_le`: **positivity** — if `∑_j w_j cos(t_j θ) ≥ 0` for all
  `θ`, then `Re ∑_j w_j F'/F(σ + i t_j) ≤ K ∑_j |w_j|` for `σ > 1`, with `K` depending on `g`.
* `RankinSelberg.norm_logDeriv_rankinOf_le`: `‖F'/F(s)‖ ≤ 10 (-ζ'/ζ)(Re s)`.

## References

* P. Humphries, J. Thorner, *Towards a GL_n variant of the Hoheisel phenomenon*, Trans. Amer. Math.
  Soc. 375 (2022), 1801–1824, arXiv:2004.09488, §5.1 (the positivity of `Λ_{π × π̃}` in the proof of
  Theorem 5.1).
-/

@[expose] public section

open Complex Filter Topology

namespace AnalyticRankExpDecay.RankinSelberg

/-- The analytic hypotheses of the zero-free region of `ζ(s) L(s, sym² g)`: the local polynomial
properties at *every* prime, the entire continuation, convexity and the pole.
(`RankinSelberg.symSquareBase_of` builds it from `HasSymSquareProperties`, which gives the local
properties only at `p² ∣ q_g`; the pole is derived.) -/
structure SymSquareBase
    (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2) : Prop where
  /-- The symmetric-square local polynomials have real coefficients. -/
  localReal : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime) (i : ℕ),
    haveI : Fact p.Prime := ⟨hp⟩
    (((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).coeff i).im = 0
  /-- The symmetric-square local polynomials have no zero in the open unit disc. -/
  localRoots : ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime) (z : ℂ), ‖z‖ < 1 →
    haveI : Fact p.Prime := ⟨hp⟩
    ((Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval z ≠ 0
  /-- The symmetric-square Euler product has an entire continuation. -/
  entire : ∀ g : HolomorphicNewform, ∃ f : ℂ → ℂ, IsSymmetricSquareContinuationOf Φ g f
  /-- The degree-three convexity bound for the symmetric-square `L`-function. -/
  convexity : ∀ g : HolomorphicNewform, ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖symmetricSquareLOf Φ g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (3 * (1 - σ) / 2 + η)
  /-- `ζ(s) L(s, sym² g)` has a simple pole at `s = 1`. -/
  rankinPole : ∀ g : HolomorphicNewform, ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun s : ℂ => (s - 1) * (riemannZeta s * symmetricSquareLOf Φ g s)) (𝓝[≠] 1) (𝓝 c)

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-! ### Polynomials with constant term one and no zero in the open unit disc -/

/-- A polynomial with constant term one, degree at most four, real coefficients and no zero in
the open unit disc; the symmetric-square local polynomials have these properties. -/
structure GoodPoly (P : Polynomial ℂ) : Prop where
  natDegree_le : P.natDegree ≤ 4
  eval_zero : P.eval 0 = 1
  eval_ne : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0
  coeff_im : ∀ i : ℕ, (P.coeff i).im = 0

namespace GoodPoly

variable {P : Polynomial ℂ}

theorem ne_zero (hP : GoodPoly P) : P ≠ 0 := by
  intro h; have := hP.eval_zero; rw [h] at this; simp at this

theorem root_norm (hP : GoodPoly P) {r : ℂ} (hr : r ∈ P.roots) : 1 ≤ ‖r‖ := by
  by_contra hlt
  push Not at hlt
  exact hP.eval_ne r hlt ((Polynomial.mem_roots hP.ne_zero).mp hr)

/-- `P(X) = ∏_{r} (1 - X/r)` over the roots. -/
theorem eval_eq_prod (hP : GoodPoly P) (X : ℂ) :
    P.eval X = (P.roots.map (fun r => 1 - X / r)).prod := by
  have hcard : Multiset.card P.roots = P.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hev : ∀ Y : ℂ, P.eval Y = P.leadingCoeff * (P.roots.map (fun r => Y - r)).prod := by
    intro Y
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_multiset_prod]
  have e0 := hev 0
  rw [hP.eval_zero] at e0
  have hsplit : (P.roots.map (fun r => X - r)).prod =
      (P.roots.map (fun r => 0 - r)).prod * (P.roots.map (fun r => 1 - X / r)).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr0
    have : r ≠ 0 := by
      intro h
      have := hP.root_norm hr0
      rw [h, norm_zero] at this
      linarith
    field_simp
    ring
  rw [hev X, hsplit, ← mul_assoc, ← e0, one_mul]

private theorem prod_bounds {X : ℂ} (hX : ‖X‖ ≤ 1) : ∀ s : Multiset ℂ, (∀ r ∈ s, 1 ≤ ‖r‖) →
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

/-- `(1 - ‖X‖)⁴ ≤ ‖P(X)‖ ≤ (1 + ‖X‖)⁴` for `‖X‖ ≤ 1`. -/
theorem norm_bounds (hP : GoodPoly P) {X : ℂ} (hX : ‖X‖ ≤ 1) :
    (1 - ‖X‖) ^ 4 ≤ ‖P.eval X‖ ∧ ‖P.eval X‖ ≤ (1 + ‖X‖) ^ 4 := by
  have hcard : Multiset.card P.roots ≤ 4 := (Polynomial.card_roots' P).trans hP.natDegree_le
  obtain ⟨k1, k2⟩ := prod_bounds hX P.roots (fun r hr => hP.root_norm hr)
  rw [← hP.eval_eq_prod] at k1 k2
  have hX0 := norm_nonneg X
  constructor
  · exact (pow_le_pow_of_le_one (by linarith) (by linarith) hcard).trans k1
  · have : ‖P.eval X‖ ≤ (1 + ‖X‖) ^ Multiset.card P.roots := by
      have := norm_sub_norm_le (P.eval X) 1
      rw [norm_one] at this
      linarith
    exact this.trans (pow_le_pow_right₀ (by linarith) hcard)

/-- `P(X) ≠ 0` and `‖P(X)⁻¹ - 1‖ ≤ 144 ‖X‖` for `‖X‖ ≤ 1/2`. -/
theorem inv_sub_one (hP : GoodPoly P) {X : ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    P.eval X ≠ 0 ∧ ‖(P.eval X)⁻¹ - 1‖ ≤ 144 * ‖X‖ := by
  have hcard : Multiset.card P.roots ≤ 4 := (Polynomial.card_roots' P).trans hP.natDegree_le
  obtain ⟨k1, k2⟩ := prod_bounds (by linarith) P.roots (fun r hr => hP.root_norm hr)
  rw [← hP.eval_eq_prod] at k1 k2
  have hX0 := norm_nonneg X
  have hlow : (1 / 16 : ℝ) ≤ ‖P.eval X‖ := by
    have h1 : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ Multiset.card P.roots :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    have h2 : (1 / 2 : ℝ) ^ Multiset.card P.roots ≤ (1 - ‖X‖) ^ Multiset.card P.roots :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at h1
    linarith
  have hup : ‖P.eval X - 1‖ ≤ 9 * ‖X‖ := by
    have h1 : (1 + ‖X‖) ^ Multiset.card P.roots ≤ (1 + ‖X‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith) hcard
    nlinarith [pow_two_nonneg ‖X‖, mul_nonneg hX0 (pow_two_nonneg ‖X‖)]
  have hne : P.eval X ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlow
    linarith
  refine ⟨hne, ?_⟩
  have hpos : 0 < ‖P.eval X‖ := norm_pos_iff.mpr hne
  have he : (P.eval X)⁻¹ - 1 = (1 - P.eval X) / P.eval X := by field_simp
  rw [he, norm_div, norm_sub_rev, div_le_iff₀ hpos]
  nlinarith

/-- Real coefficients: `P(X̄) = conj P(X)`. -/
theorem eval_conj (hP : GoodPoly P) (X : ℂ) :
    P.eval ((starRingEnd ℂ) X) = (starRingEnd ℂ) (P.eval X) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact (Complex.conj_eq_iff_im.mpr (hP.coeff_im i)).symm

end GoodPoly

/-! ### The local polynomials of `Φ` -/

/-- The symmetric-square local polynomial of `Φ g` at `p` (and `1` if `p` is not prime). -/
noncomputable def symPoly (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (p : ℕ) : Polynomial ℂ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    (Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)
  else 1

theorem localFactorOf_eq (g : HolomorphicNewform) (p : ℕ) (s : ℂ) :
    symmetricSquareLocalFactorOf Φ g p s = ((symPoly Φ g p).eval ((p : ℂ) ^ (-s)))⁻¹ := by
  unfold symmetricSquareLocalFactorOf symPoly
  split_ifs <;> simp

theorem symPoly_good (hB : SymSquareBase Φ) (g : HolomorphicNewform) (p : ℕ) :
    GoodPoly (symPoly Φ g p) := by
  unfold symPoly
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    have hroots := hB.localRoots g p hp
    have h0ne := hroots 0 (by simp)
    refine ⟨?_, ?_, hroots, hB.localReal g p hp⟩
    · unfold PadicLocalParameter.symSquareLocalPolynomial
      split_ifs with hinv
      · refine (Polynomial.reverse_natDegree_le _).trans ?_
        rw [LinearMap.charpoly_natDegree]
        refine (Submodule.finrank_le _).trans ?_
        rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
      · simp
    · unfold PadicLocalParameter.symSquareLocalPolynomial at h0ne ⊢
      split_ifs with hinv
      · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
          (LinearMap.charpoly_monic _).leadingCoeff]
      · rw [dite_eq_right hinv] at h0ne
        simp at h0ne
  · refine ⟨by simp, by simp, fun z _ => by simp, fun i => ?_⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

/-! ### The Euler product on `Re s > 1` -/

/-- `‖p^{-s}‖ = p^{-Re s}`. -/
theorem norm_prime_cpow (p : Nat.Primes) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]

/-- `‖p^{-s}‖ ≤ 1/2` for `Re s ≥ 1`. -/
theorem norm_prime_cpow_le_half (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  rw [norm_prime_cpow]
  have hp1 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have h1 : ((p : ℕ) : ℝ) ^ (-s.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp1
  linarith

/-- The Euler factor `F_p(s) = (1 - p^{-s})⁻¹ L_p(s, sym² g)` of `F = ζ · L(·, sym² g)`. -/
noncomputable def rFac (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s))⁻¹ * symmetricSquareLocalFactorOf Φ g p s

/-- `F(s) = ζ(s) L(s, sym² g)`. -/
noncomputable def rankinOf (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2)
    (g : HolomorphicNewform) (s : ℂ) : ℂ :=
  riemannZeta s * symmetricSquareLOf Φ g s

/-- `‖x‖ ≤ 1/2` gives `‖(1 - x)⁻¹ - 1‖ ≤ 2 ‖x‖`. -/
private theorem inv_one_sub_sub_one {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    1 - x ≠ 0 ∧ ‖(1 - x)⁻¹ - 1‖ ≤ 2 * ‖x‖ := by
  have h1 : 1 / 2 ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this
    linarith
  have hne : 1 - x ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  refine ⟨hne, ?_⟩
  have he : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  rw [he, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg x]

theorem rFac_ne_zero_and_norm_sub_one_le (hB : SymSquareBase Φ) (g : HolomorphicNewform)
    (p : Nat.Primes) {s : ℂ}
    (hs : 1 ≤ s.re) :
    rFac Φ g p s ≠ 0 ∧ ‖rFac Φ g p s - 1‖ ≤ 300 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
  set x := ((p : ℕ) : ℂ) ^ (-s) with hx
  have hxh := norm_prime_cpow_le_half p hs
  obtain ⟨h1, h2⟩ := inv_one_sub_sub_one hxh
  obtain ⟨h3, h4⟩ := (symPoly_good hB g p).inv_sub_one hxh
  unfold rFac
  rw [localFactorOf_eq]
  refine ⟨mul_ne_zero (inv_ne_zero h1) (inv_ne_zero h3), ?_⟩
  set a := (1 - x)⁻¹
  set b := ((symPoly Φ g p).eval x)⁻¹
  have hb : ‖b‖ ≤ 1 + 144 * ‖x‖ := by
    have := norm_le_norm_add_norm_sub' b 1
    rw [norm_one] at this
    linarith
  have he : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [he]
  calc ‖(a - 1) * b + (b - 1)‖ ≤ ‖a - 1‖ * ‖b‖ + ‖b - 1‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ (2 * ‖x‖) * (1 + 144 * ‖x‖) + 144 * ‖x‖ :=
        add_le_add (mul_le_mul h2 hb (norm_nonneg _) (by positivity)) h4
    _ ≤ 300 * ‖x‖ := by nlinarith [norm_nonneg x]

theorem differentiable_symmetricSquareLOf (hB : SymSquareBase Φ) (g : HolomorphicNewform) :
    Differentiable ℂ (symmetricSquareLOf Φ g) := by
  unfold symmetricSquareLOf
  rw [dite_eq_left (hB.entire g)]
  exact (hB.entire g).choose_spec.1

theorem symmetricSquareLOf_eq_tprod (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    symmetricSquareLOf Φ g s = ∏' p : Nat.Primes, symmetricSquareLocalFactorOf Φ g p s := by
  unfold symmetricSquareLOf
  rw [dite_eq_left (hB.entire g)]
  exact (hB.entire g).choose_spec.2 s hs

theorem summable_prime_rpow {r : ℝ} (hr : 1 < r) :
    Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-r) :=
  Nat.Primes.summable_rpow.mpr (by linarith)

theorem hasProd_symmetricSquareLOf (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => symmetricSquareLocalFactorOf Φ g p s)
      (symmetricSquareLOf Φ g s) := by
  have hb : ∀ p : Nat.Primes, ‖symmetricSquareLocalFactorOf Φ g p s - 1‖ ≤
      144 * ((p : ℕ) : ℝ) ^ (-s.re) := by
    intro p
    rw [localFactorOf_eq, ← norm_prime_cpow]
    exact ((symPoly_good hB g p).inv_sub_one (norm_prime_cpow_le_half p hs.le)).2
  have hsum : Summable fun p : Nat.Primes => ‖symmetricSquareLocalFactorOf Φ g p s - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ((summable_prime_rpow hs).mul_left 144)
  have := multipliable_one_add_of_summable hsum
  simp only [add_sub_cancel] at this
  rw [symmetricSquareLOf_eq_tprod hB g hs]
  exact this.hasProd

theorem symmetricSquareLOf_ne_zero (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    symmetricSquareLOf Φ g s ≠ 0 := by
  have hb : ∀ p : Nat.Primes, symmetricSquareLocalFactorOf Φ g p s ≠ 0 ∧
      ‖symmetricSquareLocalFactorOf Φ g p s - 1‖ ≤ 144 * ((p : ℕ) : ℝ) ^ (-s.re) := by
    intro p
    rw [localFactorOf_eq, ← norm_prime_cpow]
    obtain ⟨h1, h2⟩ := (symPoly_good hB g p).inv_sub_one (norm_prime_cpow_le_half p hs.le)
    exact ⟨inv_ne_zero h1, h2⟩
  have hsum : Summable fun p : Nat.Primes => ‖symmetricSquareLocalFactorOf Φ g p s - 1‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (hb p).2)
      ((summable_prime_rpow hs).mul_left 144)
  rw [symmetricSquareLOf_eq_tprod hB g hs]
  have := tprod_one_add_ne_zero_of_summable
    (f := fun p : Nat.Primes => symmetricSquareLocalFactorOf Φ g p s - 1)
    (by simpa using fun p => (hb p).1) hsum
  simpa using this

theorem rankinOf_ne_zero (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) : rankinOf Φ g s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (symmetricSquareLOf_ne_zero hB g hs)

theorem rankinOf_hasProd (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => rFac Φ g p s) (rankinOf Φ g s) :=
  (riemannZeta_eulerProduct_hasProd hs).mul (hasProd_symmetricSquareLOf hB g hs)

/-- If `HasProd f a` and `‖f p‖ ≤ ‖(1 - p^{-σ})⁻¹‖^k`, then `‖a‖ ≤ ‖ζ(σ)‖^k`. -/
theorem norm_le_zeta_pow_of_hasProd {f : Nat.Primes → ℂ} {a : ℂ} (hf : HasProd f a) {σ : ℝ}
    (hσ : 1 < σ) (k : ℕ)
    (hpt : ∀ p : Nat.Primes, ‖f p‖ ≤ ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ ^ k) :
    ‖a‖ ≤ ‖riemannZeta (σ : ℂ)‖ ^ k := by
  have hZr : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hZ := (riemannZeta_eulerProduct_hasProd hZr).norm
  refine hasProd_le_of_prod_le hf.norm fun s => ?_
  have hpart : ∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ ≤ ‖riemannZeta (σ : ℂ)‖ := by
    set c : Nat.Primes → ℝ := fun p => ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ with hcdef
    have hc1 : ∀ p, 1 ≤ c p := by
      intro p
      change (1 : ℝ) ≤ ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖
      have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
      set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hx
      have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hx0 : 0 < x := by positivity
      have hreal : (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) = ((1 - x : ℝ) : ℂ) := by
        rw [hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
        push_cast; ring_nf
      rw [hreal, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
    refine ge_of_tendsto hZ (Filter.eventually_ge_atTop s |>.mono fun t hst => ?_)
    change ∏ p ∈ s, c p ≤ ∏ p ∈ t, c p
    rw [← Finset.prod_sdiff hst]
    have h1 : 1 ≤ ∏ p ∈ t \ s, c p :=
      calc (1 : ℝ) = ∏ p ∈ t \ s, (1 : ℝ) := by simp
        _ ≤ ∏ p ∈ t \ s, c p := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => hc1 p
    have h0 : 0 ≤ ∏ p ∈ s, c p := Finset.prod_nonneg fun p _ => (zero_le_one.trans (hc1 p))
    nlinarith
  calc ∏ p ∈ s, ‖f p‖
      ≤ ∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ ^ k :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hpt p
    _ = (∏ p ∈ s, ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖) ^ k := Finset.prod_pow _ _ _
    _ ≤ ‖riemannZeta (σ : ℂ)‖ ^ k :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hpart k

/-- `‖(1 - p^{-σ})⁻¹‖ = (1 - p^{-σ})⁻¹`, and `‖p^{-s}‖ = p^{-σ}` is the real `x`. -/
private theorem zeta_factor_norm (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    ‖(1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹‖ = (1 - ((p : ℕ) : ℝ) ^ (-σ))⁻¹ ∧
      ((p : ℕ) : ℝ) ^ (-σ) < 1 := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hx
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hreal : (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ))) = ((1 - x : ℝ) : ℂ) := by
    rw [hx, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  refine ⟨?_, hx1⟩
  rw [hreal, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- `‖L(s)‖ ≤ ‖ζ(σ)‖⁴` and `‖L(s)⁻¹‖ ≤ ‖ζ(σ)‖⁴` for `σ = Re s > 1`. -/
theorem norm_symmetricSquareLOf_le_and_norm_inv_le (hB : SymSquareBase Φ) (g : HolomorphicNewform)
    {s : ℂ} (hs : 1 < s.re) :
    ‖symmetricSquareLOf Φ g s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ ^ 4 ∧
      ‖(symmetricSquareLOf Φ g s)⁻¹‖ ≤ ‖riemannZeta (s.re : ℂ)‖ ^ 4 := by
  have hpt : ∀ p : Nat.Primes, (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖) ^ 4 ≤
        ‖(symPoly Φ g p).eval (((p : ℕ) : ℂ) ^ (-s))‖ ∧
      ‖(symPoly Φ g p).eval (((p : ℕ) : ℂ) ^ (-s))‖ ≤ (1 + ‖((p : ℕ) : ℂ) ^ (-s)‖) ^ 4 :=
    fun p => (symPoly_good hB g p).norm_bounds (by linarith [norm_prime_cpow_le_half p hs.le])
  have hz : ∀ p : Nat.Primes, ‖(1 - ((p : ℕ) : ℂ) ^ (-((s.re : ℝ) : ℂ)))⁻¹‖ =
      (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)⁻¹ ∧ ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    intro p
    obtain ⟨h1, h2⟩ := zeta_factor_norm p (σ := s.re) (by linarith)
    rw [norm_prime_cpow]
    exact ⟨h1, h2⟩
  constructor
  · refine norm_le_zeta_pow_of_hasProd (hasProd_symmetricSquareLOf hB g hs) hs 4 fun p => ?_
    rw [localFactorOf_eq, norm_inv, (hz p).1, inv_pow]
    have hx0 : 0 < 1 - ‖((p : ℕ) : ℂ) ^ (-s)‖ := by linarith [(hz p).2]
    exact inv_anti₀ (by positivity) (hpt p).1
  · refine norm_le_zeta_pow_of_hasProd
      ((hasProd_symmetricSquareLOf hB g hs).inv₀ (symmetricSquareLOf_ne_zero hB g hs)) hs 4
      fun p => ?_
    rw [localFactorOf_eq, inv_inv, (hz p).1, inv_pow]
    have hx0 : 0 < 1 - ‖((p : ℕ) : ℂ) ^ (-s)‖ := by linarith [(hz p).2]
    have hx1 : 0 ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
    refine (hpt p).2.trans ?_
    rw [le_inv_comm₀ (by positivity) (by positivity), ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    set u := ‖((p : ℕ) : ℂ) ^ (-s)‖
    calc 1 - u = (1 - u ^ 2) / (1 + u) := by field_simp; ring
      _ ≤ 1 / (1 + u) := by gcongr; nlinarith
      _ = (1 + u)⁻¹ := one_div _

/-! ### The logarithmic derivative -/

/-- `F_p'/F_p(s) = -log p · (x/(1-x) - x P'(x)/P(x))`, `x = p^{-s}`. -/
noncomputable def ldOf (P : Polynomial ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  -Complex.log (p : ℂ) * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) -
    (p : ℂ) ^ (-s) * P.derivative.eval ((p : ℂ) ^ (-s)) / P.eval ((p : ℂ) ^ (-s)))

theorem hasDerivAt_prime_cpow (p : Nat.Primes) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z))
      (-(((p : ℕ) : ℂ) ^ (-s) * Complex.log ((p : ℕ) : ℂ))) s := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have := (hasDerivAt_neg s).const_cpow (c := ((p : ℕ) : ℂ)) (Or.inl hp0)
  convert this using 1
  ring

theorem rFac_eq (g : HolomorphicNewform) (p : ℕ) :
    rFac Φ g p = fun z => (1 - (p : ℂ) ^ (-z))⁻¹ * ((symPoly Φ g p).eval ((p : ℂ) ^ (-z)))⁻¹ := by
  funext z
  rw [rFac, localFactorOf_eq]

theorem rFac_hasDerivAt (hB : SymSquareBase Φ) (g : HolomorphicNewform) (p : Nat.Primes)
    {s : ℂ} (hs : 1 ≤ s.re) :
    HasDerivAt (rFac Φ g p) (ldOf (symPoly Φ g p) p s * rFac Φ g p s) s := by
  set P := symPoly Φ g p with hPdef
  set x := ((p : ℕ) : ℂ) ^ (-s) with hx
  have hxh : ‖x‖ ≤ 1 / 2 := norm_prime_cpow_le_half p hs
  have h1 : 1 - x ≠ 0 := (inv_one_sub_sub_one hxh).1
  have h3 : P.eval x ≠ 0 := ((symPoly_good hB g p).inv_sub_one hxh).1
  have hX := hasDerivAt_prime_cpow p s
  have hA := ((hasDerivAt_const s (1 : ℂ)).sub hX).inv h1
  have hPd := (P.hasDerivAt x).comp s hX
  have hP := hPd.inv h3
  have hprod := hA.mul hP
  rw [rFac_eq]
  convert hprod using 1
  · funext z
    simp only [Pi.sub_apply, Pi.inv_apply, Pi.mul_apply, Function.comp_apply, hPdef]
  · simp only [ldOf, ← hx, ← hPdef, Pi.sub_apply, Pi.inv_apply, Function.comp_apply]
    field_simp
    ring

theorem logDeriv_rFac (hB : SymSquareBase Φ) (g : HolomorphicNewform) (p : Nat.Primes)
    {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (rFac Φ g p) s = ldOf (symPoly Φ g p) p s := by
  rw [logDeriv_apply, (rFac_hasDerivAt hB g p hs).deriv,
    mul_div_cancel_right₀ _ (rFac_ne_zero_and_norm_sub_one_le hB g p hs).1]

/-- `‖x P'(x)/P(x)‖ ≤ 8 ‖x‖` for `‖x‖ ≤ 1/2`. -/
theorem GoodPoly.norm_logDeriv_le {P : Polynomial ℂ} (hP : GoodPoly P) {x : ℂ}
    (hx : ‖x‖ ≤ 1 / 2) : ‖x * P.derivative.eval x / P.eval x‖ ≤ 8 * ‖x‖ := by
  have hne := (hP.inv_sub_one hx).1
  have hsp : P.Splits := IsAlgClosed.splits P
  rw [mul_div_assoc, hsp.eval_derivative_div_eval_of_ne_zero hne, ← Multiset.sum_map_mul_left]
  have hcard : Multiset.card P.roots ≤ 4 := (Polynomial.card_roots' P).trans hP.natDegree_le
  have hterm : ∀ r ∈ P.roots, ‖x * (1 / (x - r))‖ ≤ 2 * ‖x‖ := by
    intro r hr
    have h1 := hP.root_norm hr
    have h2 : 1 / 2 ≤ ‖x - r‖ := by
      have := norm_sub_norm_le r x
      rw [norm_sub_rev] at this
      linarith
    rw [norm_mul, one_div, norm_inv]
    rw [mul_inv_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg x]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc (P.roots.map (fun r => ‖x * (1 / (x - r))‖)).sum
      ≤ (P.roots.map (fun _ => 2 * ‖x‖)).sum :=
        Multiset.sum_map_le_sum_map _ _ hterm
    _ = Multiset.card P.roots * (2 * ‖x‖) := by simp
    _ ≤ 4 * (2 * ‖x‖) := by
        gcongr
        exact_mod_cast hcard
    _ = 8 * ‖x‖ := by ring

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log ((p : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

theorem complex_log_prime (p : Nat.Primes) :
    Complex.log ((p : ℕ) : ℂ) = ((Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]

/-- `‖F_p'/F_p(s)‖ ≤ 10 log p · p^{-σ}` for `σ ≥ 1`. -/
theorem norm_ldOf_le (hB : SymSquareBase Φ) (g : HolomorphicNewform) (p : Nat.Primes)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖ldOf (symPoly Φ g p) p s‖ ≤ 10 * Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re) := by
  set x := ((p : ℕ) : ℂ) ^ (-s) with hx
  have hxh := norm_prime_cpow_le_half p hs
  have hxn : ‖x‖ = ((p : ℕ) : ℝ) ^ (-s.re) := norm_prime_cpow p s
  obtain ⟨h1, -⟩ := inv_one_sub_sub_one hxh
  have h2 : ‖x / (1 - x)‖ ≤ 2 * ‖x‖ := by
    have : 1 / 2 ≤ ‖1 - x‖ := by
      have := norm_sub_norm_le (1 : ℂ) x
      rw [norm_one] at this
      linarith
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg x]
  have h3 := (symPoly_good hB g p).norm_logDeriv_le hxh
  unfold ldOf
  rw [← hx, norm_mul, norm_neg, complex_log_prime, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (log_prime_pos p), ← hxn]
  have h4 : ‖x / (1 - x) - x * (symPoly Φ g p).derivative.eval x / (symPoly Φ g p).eval x‖
      ≤ 10 * ‖x‖ := (norm_sub_le _ _).trans (by linarith)
  have := mul_le_mul_of_nonneg_left h4 (log_prime_pos p).le
  linarith

theorem summable_log_mul_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) := by
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (log_prime_pos p).le (by positivity))
    (fun p => ?_) ((summable_prime_rpow (r := σ - ε) (by rw [hε]; linarith)).mul_left (1 / ε))
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  have hlog := Real.log_le_rpow_div hp0.le hε0
  calc Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ)
      ≤ ((p : ℕ) : ℝ) ^ ε / ε * ((p : ℕ) : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 1 / ε * ((p : ℕ) : ℝ) ^ (-(σ - ε)) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hp0]
        ring_nf

theorem rankinOf_differentiableAt (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : s ≠ 1) : DifferentiableAt ℂ (rankinOf Φ g) s :=
  (differentiableAt_riemannZeta hs).mul ((differentiable_symmetricSquareLOf hB g) s)

/-- `F'/F(s) = ∑_p F_p'/F_p(s)` for `Re s > 1`. -/
theorem logDeriv_rankinOf_eq_tsum (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (rankinOf Φ g) s = ∑' p : Nat.Primes, ldOf (symPoly Φ g p) p s := by
  set σ0 := (1 + s.re) / 2 with hσ0
  have hσ01 : 1 < σ0 := by rw [hσ0]; linarith
  set U : Set ℂ := {z | σ0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by change σ0 < s.re; rw [hσ0]; linarith
  have hre : ∀ z ∈ U, 1 ≤ z.re := fun z hz => by
    have : σ0 < z.re := hz
    linarith
  have hmul : MultipliableLocallyUniformlyOn (fun (p : Nat.Primes) z => rFac Φ g p z) U := by
    have := Summable.multipliableLocallyUniformlyOn_one_add (K := U) hUo
      ((summable_prime_rpow hσ01).mul_left 300)
      (f := fun (p : Nat.Primes) z => rFac Φ g p z - 1)
      (Eventually.of_forall fun p z hz => by
        refine (rFac_ne_zero_and_norm_sub_one_le hB g p (hre z hz)).2.trans ?_
        rw [norm_prime_cpow]
        have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt.le
        have : ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-σ0) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by have : σ0 < z.re := hz; linarith)
        linarith)
      (fun p => fun z hz =>
        ((rFac_hasDerivAt hB g p (hre z hz)).continuousAt.sub
          continuousAt_const).continuousWithinAt)
    simpa using this
  have htsum := logDeriv_tprod_eq_tsum hUo hsU (f := fun (p : Nat.Primes) z => rFac Φ g p z)
    (fun p => (rFac_ne_zero_and_norm_sub_one_le hB g p hs.le).1)
    (fun p => fun z hz =>
      (rFac_hasDerivAt hB g p (hre z hz)).differentiableAt.differentiableWithinAt)
    (by
      simp_rw [logDeriv_rFac hB g _ hs.le]
      refine Summable.of_norm_bounded ((summable_log_mul_rpow hs).mul_left 10) (fun p => ?_)
      have := norm_ldOf_le hB g p hs.le
      linarith)
    hmul
    (by rw [(rankinOf_hasProd hB g hs).tprod_eq]; exact rankinOf_ne_zero hB g hs)
  have heq : (fun z => ∏' p : Nat.Primes, rFac Φ g p z) =ᶠ[𝓝 s] rankinOf Φ g := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    exact (rankinOf_hasProd hB g (by have : σ0 < z.re := hz; linarith)).tprod_eq
  have hld : logDeriv (rankinOf Φ g) s = logDeriv (fun z => ∏' p : Nat.Primes, rFac Φ g p z) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  rw [hld, htsum]
  exact tsum_congr fun p => logDeriv_rFac hB g p hs.le

/-! ### Good primes: the symmetric-square roots `α², 1, β²` -/

private theorem satake_mul (g : HolomorphicNewform) (p : ℕ) :
    satakeAlpha g p * satakeBeta g p = if p ∣ level g then 0 else 1 := by
  set L : ℂ := ((normalizedHeckeCoeff g p : ℝ) : ℂ)
  set e : ℂ := if p ∣ level g then 0 else 1
  set S : ℂ := (L ^ 2 - 4 * e) ^ (1 / 2 : ℂ) with hSdef
  have hS : S ^ 2 = L ^ 2 - 4 * e := by
    rw [hSdef, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ (by norm_num)
  have hα : satakeAlpha g p = (L + S) / 2 := rfl
  have hβ : satakeBeta g p = (L - S) / 2 := rfl
  rw [hα, hβ]
  linear_combination -hS / 4

/-- At `p ∤ q_g`: `P_p = (1 - α² X)(1 - X)(1 - β² X)`. -/
theorem symPoly_good_prime (hΦ : IsFormParameterSystem Φ) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    symPoly Φ g p = (1 - Polynomial.C (satakeAlpha g p ^ 2) * Polynomial.X) *
      (1 - Polynomial.C 1 * Polynomial.X) *
      (1 - Polynomial.C (satakeBeta g p ^ 2) * Polynomial.X) := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by rw [satake_mul, ite_eq_right hpq]
  obtain ⟨hdet, hloc⟩ := hΦ g (.prime p hp)
  have hl := hloc (geometricFrobeniusLift p) geometricFrobeniusLift_hasFrobeniusDegree
  unfold symPoly
  rw [dite_eq_left hp, ← hprod]
  refine PadicLocalParameter.symSquareLocalPolynomial_eq_of_localFactorPolynomial _ _
    ((normalizedHeckeCoeff g p : ℝ) : ℂ) _ _ ?_ (hdet _) (satakeAlpha_add_satakeBeta g p) hprod
  rw [hl, reciprocalLocalPolynomial, ite_eq_right hpq, one_mul]

/-- At `p ∤ q_g`, with `|α|, |β| ≤ 1`: `|α| = 1` and `β = ᾱ`. -/
theorem satake_unit (hRP : RamanujanPetersson) (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ level g) :
    ‖satakeAlpha g p‖ = 1 ∧ satakeBeta g p = (starRingEnd ℂ) (satakeAlpha g p) := by
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by rw [satake_mul, ite_eq_right hpq]
  obtain ⟨h1, h2⟩ := hRP.norm_satake_le_one g p hp
  have hn : ‖satakeAlpha g p‖ * ‖satakeBeta g p‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have ha : ‖satakeAlpha g p‖ = 1 := by
    by_contra hne
    have hlt : ‖satakeAlpha g p‖ < 1 := lt_of_le_of_ne h1 hne
    nlinarith [norm_nonneg (satakeAlpha g p), norm_nonneg (satakeBeta g p)]
  refine ⟨ha, ?_⟩
  have hα0 : satakeAlpha g p ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hc : satakeAlpha g p * (starRingEnd ℂ) (satakeAlpha g p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  exact mul_left_cancel₀ hα0 (hprod.trans hc.symm)

/-- `E_c(x) = c x/(1 - c x) = ∑_{k ≥ 0} (c x)^{k+1}` for `‖c x‖ < 1`. -/
theorem hasSum_geom_succ {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun k : ℕ => y ^ (k + 1)) (y / (1 - y)) := by
  have := (hasSum_geometric_of_norm_lt_one hy).mul_left y
  convert this using 1
  · funext k; ring
  · rw [div_eq_mul_inv]

private theorem bracket_id {x a b A B C : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    x / B - x * (-a * B * C - A * C - b * A * B) / (A * B * C) =
      2 * (x / B) + a * x / A + b * x / C := by
  field_simp
  ring

/-- At a good prime, `F_p'/F_p(s) = -log p · (2x/(1-x) + a x/(1-a x) + b x/(1-b x))` with
`a = α²`, `b = β²`, `x = p^{-s}`. -/
theorem ldOf_good (hΦ : IsFormParameterSystem Φ) (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (p : Nat.Primes) (hpq : ¬ (p : ℕ) ∣ level g) {s : ℂ}
    (hs : 1 ≤ s.re) :
    ldOf (symPoly Φ g p) p s = -Complex.log ((p : ℕ) : ℂ) *
      (2 * (((p : ℕ) : ℂ) ^ (-s) / (1 - ((p : ℕ) : ℂ) ^ (-s))) +
        satakeAlpha g p ^ 2 * ((p : ℕ) : ℂ) ^ (-s) /
          (1 - satakeAlpha g p ^ 2 * ((p : ℕ) : ℂ) ^ (-s)) +
        satakeBeta g p ^ 2 * ((p : ℕ) : ℂ) ^ (-s) /
          (1 - satakeBeta g p ^ 2 * ((p : ℕ) : ℂ) ^ (-s))) := by
  set x := ((p : ℕ) : ℂ) ^ (-s) with hx
  set a := satakeAlpha g p ^ 2 with ha
  set b := satakeBeta g p ^ 2 with hb
  have hxh : ‖x‖ ≤ 1 / 2 := norm_prime_cpow_le_half p hs
  obtain ⟨hα1, hβ⟩ := satake_unit hRP g p.2 hpq
  have hna : ‖a‖ = 1 := by rw [ha, norm_pow, hα1, one_pow]
  have hnb : ‖b‖ = 1 := by rw [hb, hβ, norm_pow, Complex.norm_conj, hα1, one_pow]
  have hne : ∀ c : ℂ, ‖c‖ = 1 → 1 - c * x ≠ 0 := by
    intro c hc h
    have : ‖c * x‖ ≤ 1 / 2 := by rw [norm_mul, hc, one_mul]; exact hxh
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at this
    linarith
  have h1 := hne 1 norm_one
  have h2 := hne a hna
  have h3 := hne b hnb
  rw [one_mul] at h1
  unfold ldOf
  rw [← hx, symPoly_good_prime hΦ g p.2 hpq, ← ha, ← hb]
  have hPx : ((1 - Polynomial.C a * Polynomial.X) * (1 - Polynomial.C 1 * Polynomial.X) *
      (1 - Polynomial.C b * Polynomial.X)).eval x = (1 - a * x) * (1 - x) * (1 - b * x) := by
    simp
  have hDx : (Polynomial.derivative ((1 - Polynomial.C a * Polynomial.X) *
      (1 - Polynomial.C 1 * Polynomial.X) * (1 - Polynomial.C b * Polynomial.X))).eval x =
      -a * (1 - x) * (1 - b * x) - (1 - a * x) * (1 - b * x) - b * (1 - a * x) * (1 - x) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
      zero_sub, Polynomial.eval_neg, Polynomial.eval_zero]
    ring
  rw [hPx, hDx]
  congr 1
  exact bracket_id h2 h1 h3

/-- Nonnegative trigonometric polynomials `θ ↦ ∑_j w_j cos(t_j θ)`. -/
def TrigNonneg {n : ℕ} (w t : Fin n → ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ ∑ j, w j * Real.cos (t j * θ)

/-- `Re (p^{-(σ + i t)})^n = p^{-nσ} cos(t · n log p)`. -/
theorem re_prime_cpow_pow (p : Nat.Primes) (σ t : ℝ) (n : ℕ) :
    ((((p : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) ^ n).re =
      Real.exp (-(n * Real.log ((p : ℕ) : ℝ) * σ)) *
        Real.cos (t * (n * Real.log ((p : ℕ) : ℝ))) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp0, complex_log_prime, ← Complex.exp_nat_mul, Complex.exp_re]
  congr 1
  · congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im]
    ring
  · rw [← Real.cos_neg]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im]
    ring

/-- At a good prime, `Re ∑_j w_j F_p'/F_p(σ + i t_j) ≤ 0` for a nonnegative trigonometric
polynomial. -/
theorem re_sum_ldOf_good_nonpos (hΦ : IsFormParameterSystem Φ) (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (p : Nat.Primes) (hpq : ¬ (p : ℕ) ∣ level g) {n : ℕ}
    (w t : Fin n → ℝ) (hw : TrigNonneg w t) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ j, (w j : ℂ) * ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I)).re ≤ 0 := by
  obtain ⟨hα1, hβ⟩ := satake_unit hRP g p.2 hpq
  set a := satakeAlpha g p ^ 2 with ha
  have hna : ‖a‖ = 1 := by rw [ha, norm_pow, hα1, one_pow]
  have hb : satakeBeta g p ^ 2 = (starRingEnd ℂ) a := by rw [hβ, ha, map_pow]
  set x : Fin n → ℂ := fun j => ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + (t j : ℂ) * I)) with hx
  have hre : ∀ j, 1 ≤ ((σ : ℂ) + (t j : ℂ) * I).re := fun j => by simpa using hσ
  have hxh : ∀ j, ‖x j‖ ≤ 1 / 2 := fun j => norm_prime_cpow_le_half p (hre j)
  have hlt : ∀ c : ℂ, ‖c‖ = 1 → ∀ j, ‖c * x j‖ < 1 := by
    intro c hc j
    rw [norm_mul, hc, one_mul]
    linarith [hxh j]
  -- the expansion of the bracket
  set E : ℂ → ℂ := fun y => 2 * (y / (1 - y)) + a * y / (1 - a * y) +
    (starRingEnd ℂ) a * y / (1 - (starRingEnd ℂ) a * y) with hE
  set c : ℕ → ℂ := fun k => 2 + a ^ (k + 1) + (starRingEnd ℂ) a ^ (k + 1) with hc
  have hexp : ∀ j, HasSum (fun k : ℕ => c k * x j ^ (k + 1)) (E (x j)) := by
    intro j
    have h1 := (hasSum_geom_succ (y := x j) (by simpa using hlt 1 norm_one j)).mul_left 2
    have h2 := hasSum_geom_succ (hlt a hna j)
    have h3 := hasSum_geom_succ (hlt ((starRingEnd ℂ) a) (by rw [Complex.norm_conj, hna]) j)
    convert (h1.add h2).add h3 using 1
    · funext k; simp only [hc]; ring
  have hld : ∀ j, ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I) =
      -Complex.log ((p : ℕ) : ℂ) * E (x j) := by
    intro j
    rw [ldOf_good hΦ hRP g p hpq (hre j), hb]
  simp_rw [hld]
  have hsum : HasSum (fun k : ℕ => ∑ j, (w j : ℂ) * (-Complex.log ((p : ℕ) : ℂ) *
      (c k * x j ^ (k + 1))))
      (∑ j, (w j : ℂ) * (-Complex.log ((p : ℕ) : ℂ) * E (x j))) :=
    hasSum_sum fun j _ => ((hexp j).mul_left _).mul_left _
  have hsumre := Complex.hasSum_re hsum
  rw [← hsumre.tsum_eq]
  refine tsum_nonpos fun k => ?_
  -- each term
  have hck : c k = ((2 + 2 * (a ^ (k + 1)).re : ℝ) : ℂ) := by
    simp only [hc, ← map_pow]
    rw [show (2 : ℂ) + a ^ (k + 1) + (starRingEnd ℂ) (a ^ (k + 1)) =
      2 + (a ^ (k + 1) + (starRingEnd ℂ) (a ^ (k + 1))) by ring, Complex.add_conj]
    push_cast
    ring
  have hck0 : 0 ≤ 2 + 2 * (a ^ (k + 1)).re := by
    have h1 : |(a ^ (k + 1)).re| ≤ ‖a ^ (k + 1)‖ := Complex.abs_re_le_norm _
    rw [norm_pow, hna, one_pow] at h1
    linarith [abs_le.mp h1]
  have hterm : (∑ j, (w j : ℂ) * (-Complex.log ((p : ℕ) : ℂ) * (c k * x j ^ (k + 1)))).re =
      -(Real.log ((p : ℕ) : ℝ) * (2 + 2 * (a ^ (k + 1)).re) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ) * σ)) *
        ∑ j, w j * Real.cos (t j * (((k + 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ)))) := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hck, complex_log_prime]
    have := re_prime_cpow_pow p σ (t j) (k + 1)
    simp only [hx] at this ⊢
    rw [show ((w j : ℂ) * (-((Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) *
        (((2 + 2 * (a ^ (k + 1)).re : ℝ) : ℂ) *
          (((p : ℕ) : ℂ) ^ (-((σ : ℂ) + (t j : ℂ) * I))) ^ (k + 1)))) =
        ((-(w j * Real.log ((p : ℕ) : ℝ) * (2 + 2 * (a ^ (k + 1)).re)) : ℝ) : ℂ) *
          (((p : ℕ) : ℂ) ^ (-((σ : ℂ) + (t j : ℂ) * I))) ^ (k + 1) by push_cast; ring]
    rw [Complex.re_ofReal_mul, this]
    ring
  rw [hterm, neg_nonpos]
  have := hw (((k + 1 : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ))
  have := log_prime_pos p
  positivity

/-! ### Positivity and the bound for `F'/F` on `Re s > 1` -/

theorem summable_ldOf (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => ldOf (symPoly Φ g p) p s :=
  Summable.of_norm_bounded ((summable_log_mul_rpow hs).mul_left 10) (fun p => by
    have := norm_ldOf_le hB g p hs.le
    linarith)

/-- The bad-prime constant `∑_{p ∣ q_g} 10 log p`. -/
noncomputable def badConst (g : HolomorphicNewform) : ℝ :=
  ∑' p : Nat.Primes, if (p : ℕ) ∣ level g then 10 * Real.log ((p : ℕ) : ℝ) else 0

theorem summable_badTerm (g : HolomorphicNewform) :
    Summable fun p : Nat.Primes =>
      if (p : ℕ) ∣ level g then 10 * Real.log ((p : ℕ) : ℝ) else 0 := by
  have hq : level g ≠ 0 := by have := g.one_le_q; simp only [level]; omega
  apply summable_of_ne_finset_zero
    (s := (level g).divisors.preimage (fun p : Nat.Primes => (p : ℕ))
      (Nat.Primes.coe_nat_injective.injOn))
  intro p hp
  rw [ite_eq_right]
  intro hd
  exact hp (Finset.mem_preimage.mpr (Nat.mem_divisors.mpr ⟨hd, hq⟩))

theorem badConst_nonneg (g : HolomorphicNewform) : 0 ≤ badConst g :=
  tsum_nonneg fun p => by
    split_ifs
    · exact mul_nonneg (by norm_num) (log_prime_pos p).le
    · exact le_rfl

/-- **Positivity** (de la Vallée Poussin; Humphries–Thorner's `Λ_{π×π̃} ≥ 0`): for a nonnegative
trigonometric polynomial `∑_j w_j cos(t_j θ)` and `σ > 1`,
`Re ∑_j w_j F'/F(σ + i t_j) ≤ K_g ∑_j |w_j|`. -/
theorem re_weighted_logDeriv_le (hΦ : IsFormParameterSystem Φ) (hB : SymSquareBase Φ)
    (hRP : RamanujanPetersson) (g : HolomorphicNewform) {n : ℕ} (w t : Fin n → ℝ)
    (hw : TrigNonneg w t) {σ : ℝ} (hσ : 1 < σ) :
    (∑ j, (w j : ℂ) * logDeriv (rankinOf Φ g) ((σ : ℂ) + (t j : ℂ) * I)).re ≤
      badConst g * ∑ j, |w j| := by
  have hre : ∀ j, 1 < ((σ : ℂ) + (t j : ℂ) * I).re := fun j => by simpa using hσ
  simp_rw [logDeriv_rankinOf_eq_tsum hB g (hre _)]
  have hsm : ∀ j, Summable fun p : Nat.Primes =>
      (w j : ℂ) * ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I) :=
    fun j => (summable_ldOf hB g (hre j)).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun j _ => hsm j)]
  have hsum : Summable fun p : Nat.Primes =>
      ∑ j, (w j : ℂ) * ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I) :=
    summable_sum fun j _ => hsm j
  rw [Complex.re_tsum hsum, badConst, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun p => ?_) (Complex.reCLM.summable hsum)
    ((summable_badTerm g).mul_right _)
  by_cases hpq : (p : ℕ) ∣ level g
  · rw [ite_eq_left hpq]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_ldOf_le hB g p (hre j).le
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt.le
    have h2 : ((p : ℕ) : ℝ) ^ (-((σ : ℂ) + (t j : ℂ) * I).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith [hre j])
    have h3 : ‖ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I)‖ ≤
        10 * Real.log ((p : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (by have := log_prime_pos p; positivity :
        0 ≤ 10 * Real.log ((p : ℕ) : ℝ))
      linarith
    calc |w j| * ‖ldOf (symPoly Φ g p) p ((σ : ℂ) + (t j : ℂ) * I)‖
        ≤ |w j| * (10 * Real.log ((p : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 10 * Real.log ((p : ℕ) : ℝ) * |w j| := by ring
  · rw [ite_eq_right hpq, zero_mul]
    exact re_sum_ldOf_good_nonpos hΦ hRP g p hpq w t hw hσ.le

/-- `∑_p log p · p^{-σ} ≤ -ζ'/ζ(σ)` for `σ > 1`. -/
theorem tsum_log_rpow_le (σ : ℝ) (hσ : 1 < σ) :
    ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) ≤
      -(deriv riemannZeta (σ : ℂ) / riemannZeta σ).re := by
  have hσ' : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ'
  have hsumL := ArithmeticFunction.LSeriesSummable_vonMangoldt hσ'
  set f : ℕ → ℝ := fun n => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    (σ : ℂ) n).re with hf
  have hterm : ∀ n : ℕ, (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n)
      = ((f n : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · simp only [f, LSeries.term_of_ne_zero hn]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
        ← Complex.ofReal_div, Complex.ofReal_re]
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · simp only [f, LSeries.term_of_ne_zero hn]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
        ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hfs : Summable f := Complex.reCLM.summable hsumL
  have hL : -(deriv riemannZeta (σ : ℂ) / riemannZeta σ).re = ∑' n, f n := by
    rw [← neg_re, ← neg_div, ← h, LSeries, Complex.re_tsum hsumL]
  rw [hL]
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Nat.Primes.coe_nat_injective
  refine (summable_log_mul_rpow hσ).tsum_le_tsum_of_inj (fun p : Nat.Primes => (p : ℕ)) hinj
    (fun c _ => hf0 c) (fun p => le_of_eq ?_) hfs
  have hp0 : (p : ℕ) ≠ 0 := p.2.ne_zero
  simp only [f, LSeries.term_of_ne_zero hp0]
  rw [ArithmeticFunction.vonMangoldt_apply_prime p.2, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_div, Complex.ofReal_re,
    Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- `‖F'/F(s)‖ ≤ 10 (-ζ'/ζ)(Re s)` for `Re s > 1`. -/
theorem norm_logDeriv_rankinOf_le (hB : SymSquareBase Φ) (g : HolomorphicNewform) {s : ℂ}
    (hs : 1 < s.re) :
    ‖logDeriv (rankinOf Φ g) s‖ ≤
      10 * -(deriv riemannZeta (s.re : ℂ) / riemannZeta s.re).re := by
  rw [logDeriv_rankinOf_eq_tsum hB g hs]
  have hb : ∀ p : Nat.Primes, ‖ldOf (symPoly Φ g p) p s‖ ≤
      10 * (Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re)) := fun p => by
    have := norm_ldOf_le hB g p hs.le; linarith
  refine (norm_tsum_le_tsum_norm (summable_ldOf hB g hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (summable_ldOf hB g hs).norm
    ((summable_log_mul_rpow hs).mul_left 10)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_log_rpow_le s.re hs) (by norm_num)

end AnalyticRankExpDecay.RankinSelberg

end
