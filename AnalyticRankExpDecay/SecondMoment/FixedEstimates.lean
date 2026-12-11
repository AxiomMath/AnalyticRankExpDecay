module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.LSeries.Dirichlet

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.Mollifier.QuadraticFourier
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.NumberTheory.Quadratic.GaussSums
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.SecondMoment.Li.Majorant
import AnalyticRankExpDecay.Twists.GaussTable

/-!
# Fixed estimates: the divisor bound, positivity of `L(σ, g × g)`, `G₀` and Poisson summation

Estimates of Li's second moment that do not depend on the lengths.

The Hecke relations and the prime-power bound give `|λ_g(n)| ≤ d₂(n)`. On the real axis
`σ > 1` each symmetric-square local factor is the inverse of a real polynomial with value `1` at
`0` and no zero in the unit disc (Ramanujan–Petersson), hence positive, so the Euler product, and
with it `L(σ, g × g) = ζ(σ) L(σ, sym² g)`, is a positive real number. The Gauss sum at frequency
zero is computed prime by prime: `G₀(m) = 𝟙_{m = □} φ(m)` for odd `m`. Finally, splitting
`ℤ` into the residue classes modulo `n` and applying Poisson summation to each class gives the
all-integer Poisson formula for `∑_m χ_m(n) F(m/X)`.

## Main results

* `abs_normalizedHeckeCoeff_le_divisorFunction`: `|λ_g(n)| ≤ d₂(n)`.
* `norm_eval_reverse_le`, `norm_eval_symSquareLocalPolynomial_le`: polynomials with no zero in
  the unit disc are bounded by `(1 + ‖x‖)^deg`.
* `exists_pos_rankinL_ofReal_eq`: `L(σ, g × g) > 0` for real `σ > 1`.
* `quadraticGauss_zero_eq`: `G₀(m) = 𝟙_{m = □} φ(m)` for odd `m`.
* `liMajorant_spec`: the fixed Li majorant satisfies `LiMajorant`.
* `tsum_quadraticCharacter_mul_eq_tsum_quadraticGauss`:
  `∑_{m ∈ ℤ} χ_m(n) F(m/X) = (X/n) ∑_{k ∈ ℤ} G_k(n) ℱ₂F(kX/n)` for even Schwartz `F` and odd `n`.
-/

@[expose] public section

open scoped FourierTransform SchwartzMap

namespace AnalyticRankExpDecay

/-- **Divisor bound.** For all `n ≥ 1`, `|λ_g(n)| ≤ d₂(n)`. -/
theorem abs_normalizedHeckeCoeff_le_divisorFunction (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) (n : ℕ)
    (hn : 1 ≤ n) :
    |normalizedHeckeCoeff g n| ≤ (divisorFunction 2 n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hfac : normalizedHeckeCoeff g n =
      ∏ p ∈ n.primeFactors, normalizedHeckeCoeff g (p ^ n.factorization p) :=
    normalizedHeckeCoeff_eq_prod_primeFactors g hn
  calc
    |normalizedHeckeCoeff g n|
        = |∏ p ∈ n.primeFactors, normalizedHeckeCoeff g (p ^ n.factorization p)| := by
          rw [hfac]
    _ = ∏ p ∈ n.primeFactors, |normalizedHeckeCoeff g (p ^ n.factorization p)| := by
          rw [Finset.abs_prod]
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact abs_nonneg _
      · intro p hp
        have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
        exact abs_normalizedHeckeCoeff_prime_pow_le hRP g p hpp (n.factorization p)
    _ = (divisorFunction 2 n : ℝ) := by
      rw [divisorFunction_two_eq_card_divisors n hn0]
      norm_cast
      exact (Nat.card_divisors hn0).symm

section RankinPositive

open Polynomial

/-- `‖∏_{a ∈ s} (y - a)‖ ≤ (‖y‖ + 1)^{#s}` when every `a ∈ s` has norm at most `1`. -/
theorem norm_multiset_prod_sub_le (y : ℂ) (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ‖(s.map (fun a => y - a)).prod‖ ≤ (‖y‖ + 1) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have h1 : ‖y - a‖ ≤ ‖y‖ + 1 := (norm_sub_le y a).trans (by linarith)
    rw [mul_comm (‖y - a‖)]
    exact mul_le_mul ih' h1 (norm_nonneg _) (by positivity)

/-- `q.reverse (y) = y^{deg q} q(y⁻¹)` for `y ≠ 0`. -/
theorem eval_reverse_eq_pow_mul_eval_inv (q : ℂ[X]) {y : ℂ} (hy : y ≠ 0) :
    q.reverse.eval y = y ^ q.natDegree * q.eval y⁻¹ := by
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) y⁻¹ q
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at h
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hy, one_pow, mul_one]

/-- A reversed monic complex polynomial with no zero in the open unit disc is bounded by
`(1 + ‖x‖)^deg`. -/
theorem norm_eval_reverse_le {q : ℂ[X]} (hq : q.Monic)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → q.reverse.eval z ≠ 0) (x : ℂ) :
    ‖q.reverse.eval x‖ ≤ (1 + ‖x‖) ^ q.natDegree := by
  have hcard : Multiset.card q.roots = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod : (q.roots.map (fun a => X - C a)).prod = q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq hcard
  have hevq : ∀ y : ℂ, q.eval y = (q.roots.map (fun a => y - a)).prod := by
    intro y
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hrt : ∀ r ∈ q.roots, ‖r‖ ≤ 1 := by
    intro r hr
    by_contra h
    push Not at h
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    apply hroots r⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    rw [eval_reverse_eq_pow_mul_eval_inv q (inv_ne_zero hr0), inv_inv,
      (isRoot_of_mem_roots hr).eq_zero, mul_zero]
  by_cases hx0 : x = 0
  · subst hx0
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hq.leadingCoeff]
    simp
  · rw [eval_reverse_eq_pow_mul_eval_inv q hx0, hevq, norm_mul, norm_pow, ← hcard]
    have hb := norm_multiset_prod_sub_le x⁻¹ q.roots hrt
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    calc ‖x‖ ^ Multiset.card q.roots * ‖(q.roots.map (fun a => x⁻¹ - a)).prod‖
        ≤ ‖x‖ ^ Multiset.card q.roots * (‖x⁻¹‖ + 1) ^ Multiset.card q.roots :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + ‖x‖) ^ Multiset.card q.roots := by
          rw [← mul_pow, norm_inv, mul_add, mul_inv_cancel₀ hxpos.ne', mul_one]

/-- The symmetric-square local polynomial is bounded by `(1 + ‖x‖)^4` and takes the value `1`
at `0`, provided it has no zero in the open unit disc. -/
private theorem symSquareLocalPolynomial_eval_zero_and_le {p : ℕ} [Fact p.Prime]
    (ρ : PadicLocalParameter p 2) (w : weilGroup p)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → (ρ.symSquareLocalPolynomial w).eval z ≠ 0) :
    (ρ.symSquareLocalPolynomial w).eval 0 = 1 ∧
      ∀ x : ℂ, ‖(ρ.symSquareLocalPolynomial w).eval x‖ ≤ (1 + ‖x‖) ^ 4 := by
  unfold PadicLocalParameter.symSquareLocalPolynomial at hroots ⊢
  split_ifs with h
  · rw [dite_eq_left h] at hroots
    refine ⟨?_, fun x => ?_⟩
    · rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, (LinearMap.charpoly_monic _).leadingCoeff]
    refine (norm_eval_reverse_le (LinearMap.charpoly_monic _) hroots x).trans ?_
    apply pow_le_pow_right₀ (by linarith [norm_nonneg x])
    rw [LinearMap.charpoly_natDegree]
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
  · rw [dite_eq_right h] at hroots
    exact absurd (by simp) (hroots 0 (by simp))

/-- The symmetric-square local polynomial of a two-dimensional parameter with no zero in the open
unit disc is bounded by `(1 + ‖x‖)^4`. -/
theorem norm_eval_symSquareLocalPolynomial_le {p : ℕ} [Fact p.Prime]
    (ρ : PadicLocalParameter p 2) (w : weilGroup p)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → (ρ.symSquareLocalPolynomial w).eval z ≠ 0) (x : ℂ) :
    ‖(ρ.symSquareLocalPolynomial w).eval x‖ ≤ (1 + ‖x‖) ^ 4 :=
  (symSquareLocalPolynomial_eval_zero_and_le ρ w hroots).2 x

/-- A complex polynomial with real coefficients, value `1` at `0` and no zero in the open unit
disc is a positive real number at every `x ∈ [0, 1)`. -/
private theorem eval_re_pos_of_real_coeff (P : ℂ[X]) (hreal : ∀ i : ℕ, (P.coeff i).im = 0)
    (h0 : P.eval 0 = 1) (hroots : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : (P.eval (x : ℂ)).im = 0 ∧ 0 < (P.eval (x : ℂ)).re := by
  have hmap : P.map (starRingEnd ℂ) = P := by
    ext i
    rw [coeff_map]
    exact Complex.conj_eq_iff_im.mpr (hreal i)
  have him : ∀ y : ℝ, (P.eval (y : ℂ)).im = 0 := by
    intro y
    have h1 : (starRingEnd ℂ) (P.eval (y : ℂ)) = P.eval (y : ℂ) := by
      conv_rhs => rw [← hmap]
      rw [eval_map, ← Complex.conj_ofReal y, eval₂_at_apply, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mp h1
  refine ⟨him x, ?_⟩
  set f : ℝ → ℝ := fun y => (P.eval (y : ℂ)).re with hf
  have hcont : Continuous f :=
    Complex.continuous_re.comp ((Polynomial.continuous P).comp Complex.continuous_ofReal)
  have hf0 : f 0 = 1 := by simp [hf, h0]
  by_contra hneg
  push Not at hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (f x) (f 0) := ⟨hneg, by rw [hf0]; norm_num⟩
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hx0 hcont.continuousOn hmem
  apply hroots (y : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]; exact lt_of_le_of_lt hy.2 hx1)
  apply Complex.ext
  · simpa [hf] using hfy
  · simpa using him y

/-- At a real point `σ > 1`, each symmetric-square local factor is a positive real number at
least `exp(-4 p^{-σ})`. -/
private theorem symmetricSquareLocalFactor_real_pos (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    ∃ u : ℝ, Real.exp (-(4 * (p : ℝ) ^ (-σ))) ≤ u ∧
      symmetricSquareLocalFactorOf formParameterSystem g p (σ : ℂ) = (u : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold symmetricSquareLocalFactorOf
  rw [dite_eq_left hp]
  set x : ℝ := (p : ℝ) ^ (-σ) with hxdef
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hcx : (p : ℂ) ^ (-(σ : ℂ)) = (x : ℂ) := by
    rw [hxdef, Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ p)]
    push_cast
    rfl
  rw [hcx]
  have hroots : ∀ z : ℂ, ‖z‖ < 1 →
      ((formParameterSystem g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval z ≠ 0 :=
            hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero g p hp
  have hreal : ∀ i : ℕ,
      (((formParameterSystem g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).coeff i).im = 0 :=
            hRP.im_coeff_symSquareLocalPolynomial_formParameter g p hp
  obtain ⟨h0, hbound⟩ := symSquareLocalPolynomial_eval_zero_and_le
    (formParameterSystem g (.prime p hp) : PadicLocalParameter p 2) (geometricFrobeniusLift p)
    hroots
  obtain ⟨him, hre⟩ := eval_re_pos_of_real_coeff _ hreal h0 hroots hx0.le hx1
  have hb := hbound (x : ℂ)
  generalize
      ((((formParameterSystem g (.prime p hp) : PadicLocalParameter p 2)).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval (x : ℂ)) = v at him hre hb ⊢
  have hvre : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨(v.re)⁻¹, ?_, ?_⟩
  · rw [hvre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hx0] at hb
    have he : (1 + x) ^ 4 ≤ Real.exp (4 * x) := by
      calc (1 + x) ^ 4 ≤ Real.exp x ^ 4 := by
            gcongr
            linarith [Real.add_one_le_exp x]
        _ = Real.exp (4 * x) := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    exact inv_anti₀ hre (hb.trans he)
  · rw [hvre]
    push_cast
    rfl

/-- The symmetric-square Euler product at a real point `σ > 1` is a positive real number. -/
private theorem symmetricSquareEulerProduct_real_pos (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) {σ : ℝ}
    (hσ : 1 < σ) : ∃ r : ℝ, 0 < r ∧ symmetricSquareEulerProduct g (σ : ℂ) = (r : ℂ) := by
  unfold symmetricSquareEulerProduct symmetricSquareEulerProductOf
  set F : {p : ℕ // p.Prime} → ℂ :=
    fun p => symmetricSquareLocalFactorOf formParameterSystem g p.1 (σ : ℂ) with hFdef
  choose u hu hFu using fun p : {p : ℕ // p.Prime} =>
      symmetricSquareLocalFactor_real_pos hRP g p.2 hσ
  let f : {p : ℕ // p.Prime} → ℝ := fun p => (p.1 : ℝ) ^ (-σ)
  have hf : Summable f :=
    (Real.summable_nat_rpow.2 (by linarith)).comp_injective Subtype.val_injective
  have hf0 : ∀ p, 0 ≤ f p := fun p => by positivity
  set S := ∑' p, f p with hS
  have hfin : ∀ T : Finset {p : ℕ // p.Prime},
      (∏ p ∈ T, F p).im = 0 ∧ Real.exp (-(4 * S)) ≤ (∏ p ∈ T, F p).re := by
    intro T
    have hprod : ∏ p ∈ T, F p = ((∏ p ∈ T, u p : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun p _ => hFu p)
    rw [hprod, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    calc Real.exp (-(4 * S)) ≤ Real.exp (-(4 * ∑ p ∈ T, f p)) :=
          Real.exp_le_exp.mpr (by linarith [hf.sum_le_tsum T (fun p _ => hf0 p)])
      _ = ∏ p ∈ T, Real.exp (-(4 * f p)) := by
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∏ p ∈ T, u p :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun p _ => hu p)
  by_cases hm : Multipliable F
  · have ht : Filter.Tendsto (fun T : Finset {p : ℕ // p.Prime} => ∏ p ∈ T, F p)
        Filter.atTop (nhds (∏' p, F p)) := hm.hasProd
    have hre : Real.exp (-(4 * S)) ≤ (∏' p, F p).re :=
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht)
        (Filter.Eventually.of_forall (fun T => (hfin T).2))
    have him : (∏' p, F p).im = 0 := by
      have h1 := (Complex.continuous_im.tendsto _).comp ht
      have h2 : (fun T : Finset {p : ℕ // p.Prime} => (∏ p ∈ T, F p).im) = fun _ => 0 :=
        funext fun T => (hfin T).1
      rw [Function.comp_def, h2] at h1
      exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
    exact ⟨(∏' p, F p).re, lt_of_lt_of_le (Real.exp_pos _) hre,
      Complex.ext (by simp) (by simp [him])⟩
  · exact ⟨1, one_pos, by rw [tprod_eq_one_of_not_multipliable hm]; simp⟩

end RankinPositive

/-- **Positivity of the Rankin–Selberg function on the real axis.** For every real `σ > 1`,
`L(σ, g × g)` is a positive real number (embedded in `ℂ`). -/
theorem exists_pos_rankinL_ofReal_eq (hRP : RamanujanPetersson) (g : HolomorphicNewform) (σ : ℝ)
    (hσ : 1 < σ) :
    ∃ r : ℝ, 0 < r ∧ rankinL g (σ : ℂ) = (r : ℂ) := by
  obtain ⟨r, hr, hL⟩ := symmetricSquareEulerProduct_real_pos hRP g hσ
  have hζ := riemannZeta_pos_of_one_lt hσ
  obtain ⟨hζre, hζim⟩ := Complex.pos_iff.mp hζ
  have hsym : symmetricSquareL g (σ : ℂ) = (r : ℂ) := by
    rw [(isSymmetricSquareContinuation_symmetricSquareL hRP g).2 (σ : ℂ) (by simpa using hσ)]
    exact hL
  refine ⟨(riemannZeta (σ : ℂ)).re * r, mul_pos hζre hr, ?_⟩
  rw [rankinL, hsym]
  have : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [← hζim])
  rw [this]
  push_cast
  simp

/-- **The Gauss sum at frequency zero.** For odd `m ≥ 1`, `G₀(m) = 𝟙_{m = □} φ(m)`. -/
theorem quadraticGauss_zero_eq (m : ℕ) (hm : Odd m) :
    quadraticGauss 0 m = if IsSquare m then ((Nat.totient m : ℕ) : ℂ) else 0 := by
  classical
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hfac : quadraticGauss 0 m =
      ∏ p ∈ m.primeFactors, quadraticGauss 0 (p ^ m.factorization p) := by
    have hmain : ∀ n : ℕ, Odd n → quadraticGauss 0 n =
        ∏ p ∈ n.primeFactors, quadraticGauss 0 (p ^ n.factorization p) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        by_cases hn0 : n = 0
        · subst n
          exfalso
          rcases hn with ⟨k, hk⟩
          omega
        by_cases hn1 : n = 1
        · subst n
          simpa using quadraticGauss_one 0
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
          have hp2 : p ≠ 2 := hn.ne_two_of_dvd_nat hpn
          have ha : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
          have hpodd : Odd (p ^ n.factorization p) := by
            apply Odd.pow
            exact (hp.eq_two_or_odd'.resolve_left hp2)
          have hdpos : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
          have hquot : Odd (n / p ^ n.factorization p) := by
            apply hn.of_dvd_nat
            exact Nat.div_dvd_of_dvd ((hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl)
          have hlt : n / p ^ n.factorization p < n := by
            apply Nat.div_lt_self (Nat.pos_of_ne_zero hn0)
            have h2 : 2 ≤ p ^ n.factorization p := by
              have hpa : p ≤ p ^ n.factorization p := Nat.le_of_dvd
                (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
                (by
                  refine ⟨p ^ (n.factorization p - 1), ?_⟩
                  rw [← pow_succ', Nat.sub_add_cancel ha])
              exact hp.two_le.trans hpa
            exact h2
          have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) := by
            simpa using ((Nat.coprime_ordCompl hp hn0).pow (n.factorization p) 1)
          have hmain' : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
            (Nat.ordProj_mul_ordCompl_eq_self n p).symm
          rw [hmain']
          rw [quadraticGauss_mul_of_coprime 0 (p ^ n.factorization p) (n / p ^ n.factorization p)
            hpodd hquot hcop]
          rw [ih (n / p ^ n.factorization p) hlt hquot]
          have hpfac : n.primeFactors = insert p (n / p ^ n.factorization p).primeFactors := by
            conv_lhs => rw [hmain']
            rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hdpos.ne',
              Nat.primeFactors_prime_pow (ne_of_gt ha) hp]
            rw [Finset.insert_eq]
          rw [← hmain']
          rw [hpfac]
          have hpmem : p ∉ (n / p ^ n.factorization p).primeFactors := by
            intro hq
            have hdvd : p ∣ n / p ^ n.factorization p := Nat.dvd_of_mem_primeFactors hq
            have hcop2 : Nat.Coprime p (n / p ^ n.factorization p) :=
              Nat.coprime_ordCompl hp hn0
            have hgcd : p ∣ Nat.gcd p (n / p ^ n.factorization p) :=
              Nat.dvd_gcd (dvd_refl p) hdvd
            have hp1 : p ∣ 1 := by simpa [hcop2] using hgcd
            exact hp.ne_one (Nat.dvd_one.mp hp1)
          rw [Finset.prod_insert hpmem]
          congr 1
          apply Finset.prod_congr rfl
          intro q hq
          have hqn : q ≠ p := by
            intro hqp
            subst q
            have hdvd : p ∣ n / p ^ n.factorization p := Nat.dvd_of_mem_primeFactors hq
            have hcop2 : Nat.Coprime p (n / p ^ n.factorization p) := Nat.coprime_ordCompl hp hn0
            have hgcd : p ∣ Nat.gcd p (n / p ^ n.factorization p) := Nat.dvd_gcd (dvd_refl p) hdvd
            have hp1 : p ∣ 1 := by simpa [hcop2] using hgcd
            exact hp.ne_one (Nat.dvd_one.mp hp1)
          have hfacq : n.factorization q = (n / p ^ n.factorization p).factorization q := by
            conv_lhs => rw [hmain']
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hdpos.ne', Finsupp.add_apply]
            have hpq : (p ^ n.factorization p).factorization q = 0 := by
              rw [hp.factorization_pow]
              simp [hqn]
            rw [hpq, zero_add]
          rw [hfacq]
    exact hmain m hm
  have hpp : ∀ p ∈ m.primeFactors,
      quadraticGauss 0 (p ^ m.factorization p) =
        (if Even (m.factorization p) then ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ) else
            0) := by
    intro p hp
    have hppp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : p ≠ 2 := hm.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hb : 1 ≤ m.factorization p := (hppp.dvd_iff_one_le_factorization hm0).mp
      (Nat.mem_primeFactors.mp hp).2.1
    exact quadraticGauss_zero_prime_pow p hppp hp2 (m.factorization p) hb
  have hfac' : quadraticGauss 0 m = ∏ p ∈ m.primeFactors,
      (if Even (m.factorization p) then ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ) else
          0) := by
    rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    exact hpp p hp
  by_cases hs : IsSquare m
  · have heven : ∀ p, p.Prime → Even (m.factorization p) :=
      Nat.isSquare_iff_even_factorization.mp hs
    have hfac'' : (∏ p ∈ m.primeFactors,
        (if Even (m.factorization p) then ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ) else 0)) =
        ∏ p ∈ m.primeFactors, ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [ite_eq_left (heven p (Nat.mem_primeFactors.mp hp).1)]
    have htot : (∏ p ∈ m.primeFactors, ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ)) =
        (Nat.totient m : ℂ) := by
      have hprod : (∏ p ∈ m.primeFactors, Nat.totient (p ^ m.factorization p)) = Nat.totient m := by
        rw [Nat.totient_eq_prod_factorization hm0]
        rw [Finsupp.prod]
        apply Finset.prod_congr rfl
        intro p hp
        have hppp : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hb : 0 < m.factorization p := by
          have h1 : 1 ≤ m.factorization p := (hppp.dvd_iff_one_le_factorization hm0).mp
            (Nat.mem_primeFactors.mp hp).2.1
          omega
        rw [Nat.totient_prime_pow hppp hb]
      exact_mod_cast hprod
    rw [hfac', hfac'', htot, ite_eq_left hs]
  · have hodd : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
      have hnot : ¬ ∀ p : ℕ, p.Prime → Even (m.factorization p) := by
        intro h
        exact hs (Nat.isSquare_iff_even_factorization.mpr h)
      push Not at hnot
      rcases hnot with ⟨p, hp, hpo⟩
      refine ⟨p, ?_, hpo⟩
      exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hm0).mpr
        (Nat.succ_le_of_lt (Odd.pos hpo)), hm0⟩
    rcases hodd with ⟨p, hp, hpo⟩
    have hfac'' : (∏ p ∈ m.primeFactors,
        (if Even (m.factorization p) then ((Nat.totient (p ^ m.factorization p) : ℕ) : ℂ) else 0))
            = 0 := by
      apply Finset.prod_eq_zero hp
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hpo)]
    rw [hfac', hfac'', ite_eq_right hs]

/-- The fixed Li majorant `F_Li = liMajorant` satisfies `LiMajorant`. -/
theorem liMajorant_spec : LiMajorant liMajorant := by
  classical
  unfold liMajorant
  rw [dite_eq_left exists_liMajorant]
  exact exists_liMajorant.choose_spec

/-- For `0 ≤ b < n`, `m ≡ b (mod n)` iff `m % n = b`. -/
private theorem int_modEq_natCast_iff_emod_eq {n : ℕ} (m : ℤ) {b : ℕ} (hb : b < n) :
    m ≡ (b : ℤ) [ZMOD n] ↔ m % n = b := by
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt (a := (b : ℤ)) (by positivity) (by exact_mod_cast hb)]

/-- Decomposition of a periodic coefficient into residue classes. -/
private theorem mul_eq_sum_indicator_residue {n : ℕ} (hn : 0 < n) (c : ℤ → ℂ)
    (hc : ∀ m : ℤ, c m = c (m % n)) (G : ℤ → ℂ) (m : ℤ) :
    c m * G m = ∑ b ∈ Finset.range n,
      c b * ({r : ℤ | r ≡ (b : ℤ) [ZMOD n]}.indicator G m) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ m % n := Int.emod_nonneg _ hn'.ne'
  have h1 : m % n < n := Int.emod_lt_of_pos _ hn'
  rw [Finset.sum_eq_single (m % n).toNat]
  · have hb : (m % n).toNat < n := by omega
    rw [Set.indicator_of_mem]
    · rw [hc m, Int.toNat_of_nonneg h0]
    · change m ≡ ((m % n).toNat : ℕ) [ZMOD n]
      rw [int_modEq_natCast_iff_emod_eq m hb, Int.toNat_of_nonneg h0]
  · intro b hb hne
    rw [Set.indicator_of_notMem, mul_zero]
    intro hmem
    have hmem' : m ≡ (b : ℤ) [ZMOD n] := hmem
    rw [int_modEq_natCast_iff_emod_eq m (Finset.mem_range.mp hb)] at hmem'
    apply hne
    omega
  · intro h
    exfalso
    exact h (Finset.mem_range.mpr (by omega))

private theorem norm_exp_of_re_eq_zero (x : ℂ) (hx : x.re = 0) : ‖Complex.exp x‖ = 1 := by
  rw [Complex.norm_exp, hx, Real.exp_zero]

/-- **All-integer Poisson summation.** For an even Schwartz function `F`, odd `n ≥ 1` and
`X > 0`, `∑_{m ∈ ℤ} χ_m(n) F(m/X) = (X/n) ∑_{k ∈ ℤ} G_k(n) ℱ₂(F)(kX/n)`, where `χ_m(n)` is the
Kronecker symbol `(m/n)`. -/
theorem tsum_quadraticCharacter_mul_eq_tsum_quadraticGauss (F : SchwartzMap ℝ ℂ)
    (hF : ∀ x : ℝ, F (-x) = F x)
    (n : ℕ) (hn : Odd n) (X : ℝ) (hX : 0 < X) :
    ∑' m : ℤ, quadraticCharacter m (n : ℤ) * F ((m : ℝ) / X) =
      ((X : ℂ) / (n : ℂ)) *
        ∑' k : ℤ, quadraticGauss k n * arithmeticFourier (F : ℝ → ℂ) ((k : ℝ) * X / (n : ℝ)) := by
  have hn0 : 0 < n := hn.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set c : ℤ → ℂ := fun m => quadraticCharacter m (n : ℤ) with hcdef
  set G : ℤ → ℂ := fun m => F ((m : ℝ) / X) with hGdef
  set A : ℤ → ℂ := fun k => arithmeticFourier (F : ℝ → ℂ) ((k : ℝ) * X / (n : ℝ)) with hAdef
  set e : ℤ → ℤ → ℂ := fun b k =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (n : ℂ)) with hedef
  -- summability
  have hGs : Summable G := by
    have := summable_schwartz_mul_int F (c := X⁻¹) (inv_ne_zero hX.ne')
    simpa [hGdef, div_eq_mul_inv] using this
  have hAs : Summable A := by
    have := summable_schwartz_mul_int (𝓕 F) (c := X / n) (div_ne_zero hX.ne' hnR.ne')
    refine this.congr fun k => ?_
    simp only [hAdef, arithmeticFourier_eq_fourier, SchwartzMap.fourier_coe]
    ring_nf
  have hne : ∀ b k : ℤ, ‖e b k‖ = 1 := by
    intro b k
    apply norm_exp_of_re_eq_zero
    have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (b : ℂ) / (n : ℂ) =
        ((2 * Real.pi * k * b / n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [this]
    simp
  have heAs : ∀ b : ℤ, Summable (fun k => e b k * A k) := by
    intro b
    refine Summable.of_norm_bounded hAs.norm (fun k => ?_)
    rw [norm_mul, hne, one_mul]
  -- the left side as a combination of residue classes
  have hc : ∀ m : ℤ, c m = c (m % n) := by
    intro m
    exact quadraticCharacter_natCast_modEq hn (Int.mod_modEq m n).symm
  have hL : ∑' m : ℤ, c m * G m = ((X / n : ℝ) : ℂ) * ∑' k : ℤ, quadraticGaussTau k n * A k := by
    simp_rw [mul_eq_sum_indicator_residue hn0 c hc G]
    rw [Summable.tsum_finsetSum (fun b _ => (hGs.indicator _).mul_left _)]
    have hclass : ∀ b ∈ Finset.range n, ∑' m : ℤ, c b *
        ({r : ℤ | r ≡ (b : ℤ) [ZMOD n]}.indicator G m)
        = c b * (((X / n : ℝ) : ℂ) * ∑' k : ℤ, e b k * A k) := by
      intro b _
      rw [tsum_mul_left, ← tsum_subtype]
      congr 1
      exact poisson_sum_residue_class F (b : ℤ) (q := n) (by omega) hX
    rw [Finset.sum_congr rfl hclass]
    have htau : ∀ k : ℤ, quadraticGaussTau k n * A k =
        ∑ b ∈ Finset.range n, c b * (e b k * A k) := by
      intro k
      rw [quadraticGaussTau, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hcdef, hedef]
      rw [mul_assoc]
      congr 2
      push_cast
      ring_nf
    simp_rw [htau]
    rw [Summable.tsum_finsetSum (f := fun (b : ℕ) (k : ℤ) => c b * (e b k * A k))
      (fun b _ => (heAs b).mul_left _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_mul_left]
    ring
  -- the normalizer
  have hχ : quadraticCharacter (-1) (n : ℤ) = 1 ∨ quadraticCharacter (-1) (n : ℤ) = -1 := by
    have h1 : quadraticCharacter (-1) (n : ℤ) * quadraticCharacter (-1) (n : ℤ) = 1 := by
      rw [← quadraticCharacter_natCast_mul_left _ _ hn,
          quadraticCharacter_natCast_eq_jacobiSym _ hn]
      norm_num [jacobiSym.one_left]
    have : (quadraticCharacter (-1) (n : ℤ) - 1) * (quadraticCharacter (-1) (n : ℤ) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have hR : ((X : ℂ) / (n : ℂ)) * ∑' k : ℤ, quadraticGauss k n * A k =
      gaussNormalizer n * (((X / n : ℝ) : ℂ) * ∑' k : ℤ, quadraticGaussTau k n * A k) := by
    simp only [quadraticGauss, mul_assoc]
    rw [tsum_mul_left]
    push_cast
    ring
  change ∑' m : ℤ, c m * G m = ((X : ℂ) / (n : ℂ)) * ∑' k : ℤ, quadraticGauss k n * A k
  rw [hR, ← hL]
  rcases hχ with h | h
  · rw [gaussNormalizer, h]
    ring
  · -- the left side vanishes
    have h0 : ∑' m : ℤ, c m * G m = 0 := by
      have hneg : ∑' m : ℤ, c m * G m = ∑' m : ℤ, c (-m) * G (-m) :=
        ((Equiv.neg ℤ).tsum_eq (fun m => c m * G m)).symm
      have hterm : ∀ m : ℤ, c (-m) * G (-m) = -(c m * G m) := by
        intro m
        simp only [hcdef, hGdef]
        rw [show -m = (-1) * m by ring, quadraticCharacter_natCast_mul_left _ _ hn, h,
          show (((-1) * m : ℤ) : ℝ) / X = -((m : ℝ) / X) by push_cast; ring, hF]
        ring
      simp_rw [hterm, tsum_neg] at hneg
      linear_combination hneg / 2
    rw [h0, mul_zero]

end AnalyticRankExpDecay
