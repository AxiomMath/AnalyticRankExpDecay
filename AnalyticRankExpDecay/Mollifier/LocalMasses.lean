module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.NumberTheory.Divisors.Convolution
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local masses, Kronecker symbols at odd primes and the Euler product of the legs series

Local statements for the mean square of the full finite mollifier.

* **Kronecker symbols.** At an odd prime `p`, `χ_{u²b}(p) = χ_b(p) 𝟙_{p ∤ u}` and
  `χ_{Δ(b)}(p) = χ_b(p)`. Hence for `ε c t = k₁ r²` and `k = (b²/c) ε t` (with `c ∣ b` odd),
  `χ_k(n) = χ_{Δ(k₁)}(n) 𝟙_{(n, (b/c) r) = 1}` for odd `n`: the frequency `k` defines, up to
  finitely many primes, the primitive character of the fundamental discriminant `Δ(k₁)`.
* **The legs series.** For `Re z₁, Re z₂ > 1` the squarefree legs series
  `ℒ_{g,d,S}(z₁, z₂)` is the product over `p ∉ S` of `1 + λ_g(p) χ_d(p) (p^{-z₁} + p^{-z₂})`:
  its summand is multiplicative, and it is absolutely summable since `|λ_g(r)| ≤ d(r)` on
  squarefree `r` (from the Ramanujan bound `|λ_g(p)| ≤ 2`).
* **Two elementary estimates**: `|(1 + λ(x + y))(1 - λx + x²)(1 - λy + y²) - 1| ≤ 71 r²` for
  `|λ| ≤ 2`, `|x|, |y| ≤ r ≤ 1`, and the exact modulus of the shifted prefactor of the contour
  integrals.
* **Local masses.** The summand of the squarepart mass `𝔅_H(v)` is multiplicative in the pair
  `(b, d)`; its `p`-part is `squarepartLocalSummand` (transcribed from the definition of
  `squarepartMass`), summed over the exponents `j = v_p(b)`, `e = v_p(d)`. Using
  `d₄(p^k) = C(k+3, 3)` and `∑ C(m+3, 3) w^m = (1 - w)^{-4}`, the local mass is at most
  `1 + 4096/p` at an odd prime `p ∤ v`, and at most `4096 p^{-r/2}` when `p^r ∥ v`, `r ≥ 1`.

## Main results

* `quadraticCharacter_primitive_frequency`: `χ_k(n) = χ_{Δ(k₁)}(n) 𝟙_{(n, (b/c) r) = 1}`.
* `squarefreeLegSeries_eq_tprod`: the Euler product of the squarefree legs series.
* `norm_residual_local_factor_sub_one_le`: the local inequality for the residual Euler factor.
* `norm_shifted_prefactor`: the modulus of the shifted prefactor.
* `squarepartLocalMass_inactive`, `squarepartLocalMass_active`: the local masses of `𝔅_H(v)`.
* `norm_quadraticCharacter_le_one`, `norm_normalizedHeckeCoeff_prime_le_two`: `|χ_Δ(n)| ≤ 1` and
  `|λ_g(p)| ≤ 2`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The `p`-part of the summand of `𝔅_H(v)` for a pair `(b, d)` with `v_p(v) = r`, `v_p(b) = j`,
`v_p(d) = e`, for an odd prime `p`; it is `0` when the pair is not admissible at `p`.

Admissibility at `p` is read off the definition of `squarepartMass`: `d ∣ rad b` means
`e ≤ 1` and `e = 1 → 1 ≤ j`; the pairs with `v_p(v) > 1` at `p ∤ b` are omitted (`j = 0 → r ≤ 1`);
and `v ∣ a₀ d b²` means `r ≤ a + e + 2j`, where `a = v_p(a₀(v,b)) = 1` if `p ∣ v`, `p ∤ b` and `0`
otherwise. The `p`-part of the summand
`(rad b / d) d₄(a₀ d b² / v) 72^{ω(vb)} / (b² √(a₀ d))` is then
`p^{[j ≥ 1] - e} d₄(p^{a+e+2j-r}) 72^{[r ≥ 1 ∨ j ≥ 1]} / (p^{2j} √(p^{a+e}))`. -/
noncomputable def squarepartLocalSummand (p r j e : ℕ) : ℝ :=
  let a : ℕ := if 0 < r ∧ j = 0 then 1 else 0
  if e ≤ 1 ∧ (e = 1 → 1 ≤ j) ∧ (j = 0 → r ≤ 1) ∧ r ≤ a + e + 2 * j then
    ((p : ℝ) ^ ((if 1 ≤ j then 1 else 0) - e)) *
      (divisorFunction 4 (p ^ (a + e + 2 * j - r)) : ℝ) *
      (if 0 < r ∨ 1 ≤ j then (72 : ℝ) else 1) /
      ((p : ℝ) ^ (2 * j) * Real.sqrt ((p : ℝ) ^ (a + e)))
  else 0

/-- The local sum at the prime `p` in `𝔅_H(v)`: the sum of `squarepartLocalSummand` over the
exponents `j = v_p(b)` and `e = v_p(d)` (the cutoff `b ≤ √(2H)` is not part of the local sum),
with `r = v_p(v)`. -/
noncomputable def squarepartLocalMass (p v : ℕ) : ℝ :=
  ∑' x : ℕ × ℕ, squarepartLocalSummand p (v.factorization p) x.1 x.2

/-! ### Divisor functions at prime powers and binomial series -/

/-- `d_{h+1}(p^k) = C(k+h, h)`. -/
private theorem divisorFunction_succ_prime_pow (h : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorFunction (h + 1) (p ^ k) = (k + h).choose h := by
  induction h generalizing k with
  | zero =>
    rw [divisorFunction_eq_zeta_pow, pow_one, ArithmeticFunction.zeta_apply,
      ite_eq_right (pow_ne_zero _ hp.ne_zero)]
    simp
  | succ h ih =>
    rw [divisorFunction_eq_zeta_pow, pow_succ,
      ← ArithmeticFunction.natCoe_nat (ArithmeticFunction.zeta : ArithmeticFunction ℕ),
      ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [ArithmeticFunction.natCoe_nat]
    simp_rw [← divisorFunction_eq_zeta_pow, ih]
    rw [Nat.sum_range_add_choose, add_assoc]

private theorem six_mul_choose_three (m : ℕ) :
    6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, Nat.choose_succ_succ', Nat.mul_add, ih,
      Nat.choose_two_right]
    have h2 : (m + 3) * (m + 3 - 1) = (m + 3) * (m + 2) := by
      rw [show m + 3 - 1 = m + 2 by omega]
    have hev : 2 ∣ (m + 3) * (m + 2) := by
      rw [mul_comm]; exact (Nat.even_mul_succ_self (m + 2)).two_dvd
    obtain ⟨c, hc⟩ := hev
    rw [h2, hc, Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith

/-- `d₄(p^k) = C(k+3, 3)`, as a real number. -/
private theorem divisorFunction_four_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (divisorFunction 4 (p ^ k) : ℝ) = ((k + 3).choose 3 : ℕ) :=
  by exact_mod_cast divisorFunction_succ_prime_pow 3 hp k

/-- `C(m+5, 3) ≤ 10 C(m+3, 3)`. -/
private theorem choose_add_five_le (m : ℕ) : (m + 5).choose 3 ≤ 10 * (m + 3).choose 3 := by
  have h1 := six_mul_choose_three m
  have h2 := six_mul_choose_three (m + 2)
  rw [show m + 2 + 3 = m + 5 by ring, show m + 2 + 2 = m + 4 by ring,
    show m + 2 + 1 = m + 3 by ring] at h2
  have h3 : (m + 5) * (m + 4) ≤ 10 * ((m + 2) * (m + 1)) := by nlinarith
  have h4 : (m + 5) * (m + 4) * (m + 3) ≤ 10 * ((m + 2) * (m + 1)) * (m + 3) :=
    Nat.mul_le_mul_right _ h3
  have h5 : (m + 5) * (m + 4) * (m + 3) = 6 * (m + 5).choose 3 := by rw [h2]
  have h6 : 10 * ((m + 2) * (m + 1)) * (m + 3) = 10 * (6 * (m + 3).choose 3) := by
    rw [h1]; ring
  omega

/-- A double series supported on `e ≤ 1`, dominated by `A (2j + e)`. -/
private theorem pair_summable_tsum_le {f : ℕ × ℕ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : ∀ j e, 2 ≤ e → f (j, e) = 0) {A : ℕ → ℝ} (hA : Summable A)
    (hfA : ∀ j e, e ≤ 1 → f (j, e) ≤ A (2 * j + e)) :
    Summable f ∧ ∑' x, f x ≤ ∑' n, A n := by
  have hfib : ∀ j, ∑' e, f (j, e) = f (j, 0) + f (j, 1) := by
    intro j
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro e he
      simp only [Finset.mem_range, not_lt] at he
      exact hf2 j e he
  have hfibs : ∀ j, Summable fun e => f (j, e) := by
    intro j
    apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    exact hf2 j e he
  have hA0 : Summable fun j => A (2 * j) :=
    hA.comp_injective (fun a b h => by simpa using h)
  have hA1 : Summable fun j => A (2 * j + 1) :=
    hA.comp_injective (fun a b h => by simpa using h)
  have hle : ∀ j, f (j, 0) + f (j, 1) ≤ A (2 * j) + A (2 * j + 1) := by
    intro j
    exact add_le_add (by simpa using hfA j 0 (by norm_num)) (hfA j 1 le_rfl)
  have hg : Summable fun j => f (j, 0) + f (j, 1) :=
    Summable.of_nonneg_of_le (fun j => add_nonneg (hf0 _) (hf0 _)) hle (hA0.add hA1)
  have hs : Summable f := by
    rw [summable_prod_of_nonneg (fun x => hf0 x)]
    refine ⟨hfibs, ?_⟩
    simp_rw [hfib]
    exact hg
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  simp_rw [hfib]
  calc ∑' j, (f (j, 0) + f (j, 1)) ≤ ∑' j, (A (2 * j) + A (2 * j + 1)) :=
        hg.tsum_le_tsum hle (hA0.add hA1)
    _ = ∑' n, A n := by rw [hA0.tsum_add hA1, tsum_even_add_odd hA0 hA1]

/-- `∑ C(m+3,3) w^m = (1-w)^{-4}` for `0 ≤ w < 1`. -/
private theorem hasSum_choose_three_geometric {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    HasSum (fun m : ℕ => (((m + 3).choose 3 : ℕ) : ℝ) * w ^ m) (1 / (1 - w) ^ 4) := by
  have := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3
    (r := w) (by rw [Real.norm_eq_abs, abs_of_nonneg hw0]; exact hw1)
  simpa using this

/-! ### Kronecker symbols at odd primes -/

private lemma kroneckerLocal_mul_sq_of_dvd {b u : ℤ} {p : ℕ} (hp2 : p ≠ 2)
    (hu : (p : ℤ) ∣ u) : kroneckerLocal (b * u ^ 2) p = 0 := by
  unfold kroneckerLocal
  rw [ite_eq_right hp2, ite_eq_left (dvd_mul_of_dvd_right (dvd_pow hu two_ne_zero) _)]

/-- At an odd prime, `χ_{m² b}` is `χ_b` times the indicator of `p ∤ m`. -/
private lemma kroneckerLocal_sq_mul (b u : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerLocal (u ^ 2 * b) p = (if (p : ℤ) ∣ u then 0 else 1) * kroneckerLocal b p := by
  rw [mul_comm (u ^ 2)]
  split_ifs with h
  · rw [kroneckerLocal_mul_sq_of_dvd hp2 h, zero_mul]
  · rw [kroneckerLocal_mul_sq hp hp2 h, one_mul]

private lemma kroneckerLocal_frequencyDiscriminant (b : ℤ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : kroneckerLocal (frequencyDiscriminant b) p = kroneckerLocal b p := by
  unfold frequencyDiscriminant
  split_ifs
  · rfl
  · have h2 : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    rw [show 4 * b = b * 2 ^ 2 by ring, kroneckerLocal_mul_sq hp hp2 h2]

/-- Let `b, c, t, r` be positive integers, `b, c` odd, `c ∣ b`, `ε ∈ {-1, 1}`, `k₁ ≠ 0` signed
squarefree. If `ε c t = k₁ r²` and `k = (b²/c) ε t`, then for every odd positive integer `n`,
`χ_k(n) = χ_{Δ(k₁)}(n) 𝟙_{(n, (b/c) r) = 1}`. -/
theorem quadraticCharacter_primitive_frequency
    (b c t r : ℕ) (hb : 0 < b) (hc : 0 < c) (hbodd : Odd b) (hcb : c ∣ b) (ε k₁ : ℤ)
    (hkr : ε * (c : ℤ) * (t : ℤ) = k₁ * (r : ℤ) ^ 2)
    (k : ℤ) (hk : k = ((b ^ 2 / c : ℕ) : ℤ) * ε * (t : ℤ))
    (n : ℕ) (hn : Odd n) :
    quadraticCharacter k (n : ℤ) =
      quadraticCharacter (frequencyDiscriminant k₁) (n : ℤ) *
        (if Nat.Coprime n (b / c * r) then 1 else 0) := by
  obtain ⟨q, rfl⟩ := hcb
  have hbc : c * q / c = q := Nat.mul_div_cancel_left q hc
  have hb2 : (c * q) ^ 2 / c = c * q ^ 2 := by
    rw [show (c * q) ^ 2 = c * (c * q ^ 2) by ring, Nat.mul_div_cancel_left _ hc]
  rw [hbc]
  rw [hb2] at hk
  have hkm : k = ((q * r : ℕ) : ℤ) ^ 2 * k₁ := by
    rw [hk]; push_cast
    linear_combination (q : ℤ) ^ 2 * hkr
  have hn0 : (n : ℤ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hn)
    exact_mod_cast this
  unfold quadraticCharacter
  rw [ite_eq_right hn0, ite_eq_right hn0]
  have hneg : ¬ ((n : ℤ) < 0) := by omega
  simp only [hneg, false_and, ite_false, one_mul, Int.natAbs_natCast]
  unfold Finsupp.prod
  have hfac : ∀ p ∈ n.factorization.support,
      kroneckerLocal k p ^ n.factorization p =
        kroneckerLocal (frequencyDiscriminant k₁) p ^ n.factorization p *
          (if ((p : ℤ) ∣ ((q * r : ℕ) : ℤ)) then 0 else 1) ^ n.factorization p := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpn)
    rw [hkm, kroneckerLocal_sq_mul _ _ hpp hp2,
      kroneckerLocal_frequencyDiscriminant _ hpp hp2, mul_pow, mul_comm]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  congr 1
  split_ifs with hcop
  · refine Finset.prod_eq_one fun p hp => ?_
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have : ¬ (p : ℤ) ∣ ((q * r : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro h
      exact hpp.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hpn h))
    rw [ite_eq_right this, one_pow]
  · obtain ⟨p, hpp, hpn, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hp : p ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpn, by rintro rfl; exact Nat.not_odd_zero hn⟩
    refine Finset.prod_eq_zero hp ?_
    have hpos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [ite_eq_left (by exact_mod_cast hpm), zero_pow hpos]

/-! ### The Euler product of the legs series -/

/-- `Q_{g,p}(X) = (1 - α_g(p) X)(1 - β_g(p) X)`, as polynomials. -/
lemma reciprocalLocalPolynomial_eq_mul (g : HolomorphicNewform) {p : ℕ} :
    reciprocalLocalPolynomial g p =
      (1 - Polynomial.C (satakeAlpha g p) * Polynomial.X) *
        (1 - Polynomial.C (satakeBeta g p) * Polynomial.X) := by
  apply Polynomial.funext
  intro X
  simpa using reciprocalLocalPolynomial_eval_eq g p X

/-- The Ramanujan bound `|λ_g(p)| ≤ 2` (Deligne, from the Satake bound). -/
lemma norm_normalizedHeckeCoeff_prime_le_two (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {p : ℕ}
    (hp : p.Prime) : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ ≤ 2 := by
  have hfac := reciprocalLocalPolynomial_eq_mul g (p := p)
  have hc1 : (reciprocalLocalPolynomial g p).coeff 1 = -(satakeAlpha g p + satakeBeta g p) := by
    have he : ((1 - Polynomial.C (satakeAlpha g p) * Polynomial.X) *
        (1 - Polynomial.C (satakeBeta g p) * Polynomial.X) : Polynomial ℂ) =
        1 - Polynomial.C (satakeAlpha g p + satakeBeta g p) * Polynomial.X +
          Polynomial.C (satakeAlpha g p * satakeBeta g p) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul]; ring
    rw [hfac, he]
    simp [Polynomial.coeff_one, Polynomial.coeff_mul_X_pow']
  have hlhs : (reciprocalLocalPolynomial g p).coeff 1 = -((normalizedHeckeCoeff g p : ℝ) : ℂ) := by
    unfold reciprocalLocalPolynomial
    by_cases hpdiv : p ∣ level g
    · simp [hpdiv, Polynomial.coeff_one]
    · simp [hpdiv, Polynomial.coeff_one]
  have hc : -((normalizedHeckeCoeff g p : ℝ) : ℂ) = -(satakeAlpha g p + satakeBeta g p) := by
    rw [← hlhs, hc1]
  have hci : (normalizedHeckeCoeff g p : ℝ) = satakeAlpha g p + satakeBeta g p := neg_injective hc
  have hnorm : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ ≤ ‖satakeAlpha g p‖ + ‖satakeBeta g p‖ := by
    rw [hci]
    exact norm_add_le _ _
  have hb := hRP.norm_satake_le_one g p hp
  have hle : ‖satakeAlpha g p‖ + ‖satakeBeta g p‖ ≤ 2 := by nlinarith [hb.1, hb.2]
  exact hnorm.trans hle

/-- `|λ_g(r)| ≤ d(r)` for squarefree `r`. -/
private lemma norm_normalizedHeckeCoeff_le_card_divisors (hRP : RamanujanPetersson)
    (g : HolomorphicNewform)
    {r : ℕ} (hr : Squarefree r) :
    ‖((normalizedHeckeCoeff g r : ℝ) : ℂ)‖ ≤ (r.divisors.card : ℝ) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  rw [normalizedHeckeCoeff_eq_prod_primeFactors g
      (Nat.one_le_iff_ne_zero.mpr hr0),
    Nat.card_divisors hr0]
  push_cast
  rw [norm_prod]
  gcongr with p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : r.factorization p = 1 := by
    have hle := (Nat.squarefree_iff_factorization_le_one hr0).mp hr p
    have hpos : 0 < r.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpp hr0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [h1, pow_one]
  have := norm_normalizedHeckeCoeff_prime_le_two hRP g hpp
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  norm_num
  exact this

/-- `∑_r d(r) r^{-σ} < ∞` for `σ > 1`. -/
private lemma summable_card_divisors_mul_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun r : ℕ => (r.divisors.card : ℝ) * (r : ℝ) ^ (-σ)) := by
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) σ :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by simpa using hσ)
  have hzz := ArithmeticFunction.LSeriesSummable_mul hz hz
  refine (hzz.norm).congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.coe_zeta_mul_apply]
  have hsum : ∑ i ∈ n.divisors, (ArithmeticFunction.zeta : ArithmeticFunction ℂ) i =
      (n.divisors.card : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ite_eq_right (Nat.pos_of_mem_divisors hi).ne']
  rw [hsum, norm_div, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp only [Complex.ofReal_re]
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- Regrouping a double series over `ℕ × ℕ` by the product `r₁ r₂`. -/
private lemma hasSum_sum_divisorsAntidiagonal {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ × ℕ → E} {a : E} (hf0 : ∀ r : ℕ × ℕ, r.1 * r.2 = 0 → f r = 0) (hs : HasSum f a) :
    HasSum (fun n : ℕ => ∑ x ∈ n.divisorsAntidiagonal, f x) a := by
  have h := hs.tsum_fiberwise (fun r : ℕ × ℕ => r.1 * r.2)
  convert h using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
    symm
    refine (tsum_congr fun b => ?_).trans tsum_zero
    exact hf0 b.1 b.2
  · rw [show (fun r : ℕ × ℕ => r.1 * r.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
      Finset.tsum_subtype' n.divisorsAntidiagonal f]

/-- `n ↦ n^{-z}` as a multiplicative arithmetic function. -/
private noncomputable def cpowArith (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ (-z), by simp⟩

private lemma cpowArith_apply (z : ℂ) {n : ℕ} (hn : n ≠ 0) :
    cpowArith z n = (n : ℂ) ^ (-z) := by
  simp [cpowArith, hn]

private lemma cpowArith_isMultiplicative (z : ℂ) : (cpowArith z).IsMultiplicative := by
  refine ⟨by simp [cpowArith], fun {m n} _ => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [cpowArith_apply z (mul_ne_zero hm hn), cpowArith_apply z hm, cpowArith_apply z hn,
    Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

/-- For fundamental `d`, a finite prime set `S_aux ⊇ S_g`, and `Re z₁, Re z₂ > 1`,
`ℒ_{g,d,S_aux}(z₁,z₂) = ∏_{p ∉ S_aux} [1 + λ_g(p) χ_d(p) (p^{-z₁} + p^{-z₂})]`. The product is the
unconditional infinite product over the primes (the factor is `1` at the primes of `S_aux`). -/
theorem squarefreeLegSeries_eq_tprod (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (d : ℤ) (Saux : Finset ℕ) (z₁ z₂ : ℂ)
    (h₁ : 1 < z₁.re) (h₂ : 1 < z₂.re) :
    squarefreeLegSeries g d Saux z₁ z₂ =
      ∏' p : Nat.Primes,
        (if (p : ℕ) ∈ Saux then (1 : ℂ)
         else 1 + ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
           ((p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂))) := by
  classical
  set P : ℕ := ∏ p ∈ Saux.filter Nat.Prime, p with hP
  set c : ℕ × ℕ → ℂ := fun r => if 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ Squarefree (r.1 * r.2) ∧
      Nat.Coprime (r.1 * r.2) P then
        ((normalizedHeckeCoeff g r.1 : ℝ) : ℂ) * quadraticCharacter d (r.1 : ℤ) *
          ((normalizedHeckeCoeff g r.2 : ℝ) : ℂ) * quadraticCharacter d (r.2 : ℤ) *
          (r.1 : ℂ) ^ (-z₁) * (r.2 : ℂ) ^ (-z₂) else 0 with hc
  have hseries : squarefreeLegSeries g d Saux z₁ z₂ = ∑' r, c r := by
    unfold squarefreeLegSeries
    rw [ite_eq_left ⟨h₁, h₂⟩]
  -- absolute convergence of the double series
  have hpow_norm : ∀ (n : ℕ) (z : ℂ), 1 ≤ n → ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := by
    intro n z hn
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  set b : ℂ → ℕ → ℝ := fun z n => (n.divisors.card : ℝ) * (n : ℝ) ^ (-z.re) with hb
  have hb0 : ∀ z n, 0 ≤ b z n := fun z n => by simp only [hb]; positivity
  have hcb : ∀ r, ‖c r‖ ≤ b z₁ r.1 * b z₂ r.2 := by
    intro r
    simp only [hc]
    split_ifs with h
    · obtain ⟨h1, h2, hsq, -⟩ := h
      have hsq1 : Squarefree r.1 := hsq.of_mul_left
      have hsq2 : Squarefree r.2 := hsq.of_mul_right
      simp only [norm_mul, hpow_norm _ _ h1, hpow_norm _ _ h2, hb]
      have l1 := norm_normalizedHeckeCoeff_le_card_divisors hRP g hsq1
      have l2 := norm_normalizedHeckeCoeff_le_card_divisors hRP g hsq2
      have q1 := norm_quadraticCharacter_le_one d (r.1 : ℤ)
      have q2 := norm_quadraticCharacter_le_one d (r.2 : ℤ)
      have p1 : 0 ≤ (r.1 : ℝ) ^ (-z₁.re) := by positivity
      have p2 : 0 ≤ (r.2 : ℝ) ^ (-z₂.re) := by positivity
      calc ‖((normalizedHeckeCoeff g r.1 : ℝ) : ℂ)‖ * ‖quadraticCharacter d (r.1 : ℤ)‖ *
            ‖((normalizedHeckeCoeff g r.2 : ℝ) : ℂ)‖ * ‖quadraticCharacter d (r.2 : ℤ)‖ *
            (r.1 : ℝ) ^ (-z₁.re) * (r.2 : ℝ) ^ (-z₂.re)
          ≤ (r.1.divisors.card : ℝ) * 1 * (r.2.divisors.card : ℝ) * 1 *
            (r.1 : ℝ) ^ (-z₁.re) * (r.2 : ℝ) ^ (-z₂.re) := by gcongr
        _ = _ := by ring
    · rw [norm_zero]
      exact mul_nonneg (hb0 _ _) (hb0 _ _)
  have hsumc : Summable fun r => ‖c r‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcb ?_
    exact Summable.mul_of_nonneg (summable_card_divisors_mul_rpow h₁)
      (summable_card_divisors_mul_rpow h₂) (fun n => hb0 _ _) (fun n => hb0 _ _)
  have hc0 : ∀ r : ℕ × ℕ, r.1 * r.2 = 0 → c r = 0 := by
    intro r hr
    simp only [hc]
    rw [ite_eq_right]
    rintro ⟨h1, h2, -⟩
    rcases Nat.mul_eq_zero.mp hr with h | h <;> omega
  -- the regrouped series
  set F : ℕ → ℂ := fun n => ∑ x ∈ n.divisorsAntidiagonal, c x with hF
  have hFsum : HasSum F (∑' r, c r) :=
    hasSum_sum_divisorsAntidiagonal hc0 hsumc.of_norm.hasSum
  have hFnorm : Summable fun n => ‖F n‖ := by
    have h := hasSum_sum_divisorsAntidiagonal (f := fun r => ‖c r‖)
      (fun r hr => by simp [hc0 r hr]) hsumc.hasSum
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h.summable
    exact norm_sum_le _ _
  -- the closed form of the regrouped coefficients
  set S : ArithmeticFunction ℂ := cpowArith z₁ * cpowArith z₂ with hSdef
  have hSmul : S.IsMultiplicative :=
    (cpowArith_isMultiplicative z₁).mul (cpowArith_isMultiplicative z₂)
  have hFclosed : ∀ n, F n = if Squarefree n ∧ n.Coprime P then
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter d (n : ℤ) * S n else 0 := by
    intro n
    simp only [hF]
    split_ifs with hn
    · obtain ⟨hsq, hcop⟩ := hn
      rw [hSdef, ArithmeticFunction.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : x.1 ≠ 0 := by
        rintro h; rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm
      have h2 : x.2 ≠ 0 := by
        rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
      have hsq' : Squarefree (x.1 * x.2) := hx'.1 ▸ hsq
      have hcop12 : Nat.Coprime x.1 x.2 := Nat.coprime_of_squarefree_mul hsq'
      simp only [hc]
      rw [ite_eq_left ⟨by omega, by omega, hsq', hx'.1 ▸ hcop⟩, cpowArith_apply _ h1,
        cpowArith_apply _ h2]
      have hl := ofReal_normalizedHeckeCoeff_mul_of_coprime g (by omega) (by omega) hcop12
      have hq := quadraticCharacter_natCast_mul d h1 h2
      rw [← hx'.1, hl, hq]
      ring
    · refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      simp only [hc]
      rw [ite_eq_right]
      rintro ⟨-, -, hsq, hcop⟩
      exact hn ⟨hx'.1 ▸ hsq, hx'.1 ▸ hcop⟩
  have hq1 : quadraticCharacter d ((1 : ℕ) : ℤ) = 1 := by
    rw [quadraticCharacter_natCast_of_ne_zero d one_ne_zero]
    simp
  have hF1 : F 1 = 1 := by
    rw [hFclosed, ite_eq_left ⟨squarefree_one, Nat.coprime_one_left _⟩, hSmul.map_one,
      normalizedHeckeCoeff_one, hq1]
    simp
  have hF0 : F 0 = 0 := by simp [hF]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n := by
    intro m n hmn
    rw [hFclosed, hFclosed m, hFclosed n]
    have hsqiff : Squarefree (m * n) ↔ Squarefree m ∧ Squarefree n := Nat.squarefree_mul hmn
    have hcopiff : (m * n).Coprime P ↔ m.Coprime P ∧ n.Coprime P := Nat.coprime_mul_iff_left
    by_cases hm : Squarefree m ∧ m.Coprime P
    · by_cases hn : Squarefree n ∧ n.Coprime P
      · rw [ite_eq_left (by tauto), ite_eq_left hm, ite_eq_left hn]
        have hm0 := hm.1.ne_zero
        have hn0 := hn.1.ne_zero
        rw [ofReal_normalizedHeckeCoeff_mul_of_coprime g (by omega) (by omega) hmn,
          quadraticCharacter_natCast_mul d hm0 hn0, hSmul.map_mul_of_coprime hmn]
        ring
      · rw [ite_eq_right (by tauto), ite_eq_right hn, mul_zero]
    · rw [ite_eq_right (by tauto), ite_eq_right hm, zero_mul]
  have heuler := EulerProduct.eulerProduct_tprod hF1 hmul hFnorm hF0
  -- the local factors
  have hlocal : ∀ p : Nat.Primes, ∑' e, F ((p : ℕ) ^ e) =
      if (p : ℕ) ∈ Saux then (1 : ℂ)
      else 1 + ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
        ((p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂)) := by
    intro p
    have hp := p.2
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, hF1]
      rw [hFclosed]
      have hcopP : Nat.Coprime (p : ℕ) P ↔ (p : ℕ) ∉ Saux := by
        rw [hP, Nat.coprime_prod_right_iff]
        constructor
        · intro h hmem
          have := h p (Finset.mem_filter.mpr ⟨hmem, hp⟩)
          exact hp.one_lt.ne' ((Nat.coprime_self _).mp this)
        · intro h q hq
          have hq' := Finset.mem_filter.mp hq
          rw [Nat.coprime_primes hp hq'.2]
          rintro rfl
          exact h hq'.1
      have hSp : S p = (p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂) := by
        rw [hSdef, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun a b => cpowArith z₁ a * cpowArith z₂ b),
          Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, Nat.div_one,
          Nat.div_self hp.pos, cpowArith_apply _ one_ne_zero, cpowArith_apply _ one_ne_zero,
          cpowArith_apply _ hp.ne_zero, cpowArith_apply _ hp.ne_zero]
        simp only [Nat.cast_one, Complex.one_cpow]
        ring
      by_cases hmem : (p : ℕ) ∈ Saux
      · rw [ite_eq_right (fun h => (hcopP.mp h.2) hmem), ite_eq_left hmem, add_zero]
      · rw [ite_eq_left ⟨hp.squarefree, hcopP.mpr hmem⟩, ite_eq_right hmem, hSp]
    · intro e he
      simp only [Finset.mem_range, not_lt] at he
      rw [hFclosed, ite_eq_right]
      rintro ⟨hsq, -⟩
      have hdvd : (p : ℕ) * p ∣ (p : ℕ) ^ e := by
        rw [← pow_two]; exact pow_dvd_pow _ he
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq _ hdvd))
  rw [hseries, ← hFsum.tsum_eq, ← heuler]
  exact tprod_congr hlocal

/-! ### Two elementary estimates -/

/-- If `λ, x, y ∈ ℂ`, `0 ≤ r ≤ 1`, `|λ| ≤ 2` and `|x|, |y| ≤ r`, then
`|(1 + λ(x+y))(1 - λx + x²)(1 - λy + y²) - 1| ≤ 71 r²`. -/
theorem norm_residual_local_factor_sub_one_le (lam x y : ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlam : ‖lam‖ ≤ 2) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(1 + lam * (x + y)) * (1 - lam * x + x ^ 2) * (1 - lam * y + y ^ 2) - 1‖ ≤ 71 * r ^ 2 := by
  have hl2 : ‖1 - lam ^ 2‖ ≤ 5 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖lam ^ 2‖ := norm_sub_le _ _
      _ = 1 + ‖lam‖ ^ 2 := by simp
      _ ≤ 5 := by nlinarith [norm_nonneg lam]
  have hl4 : ‖1 - 2 * lam ^ 2‖ ≤ 9 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖2 * lam ^ 2‖ := norm_sub_le _ _
      _ = 1 + 2 * ‖lam‖ ^ 2 := by simp [norm_pow]
      _ ≤ 9 := by nlinarith [norm_nonneg lam]
  have hsum (k : ℕ) : ‖x ^ k + y ^ k‖ ≤ r ^ k + r ^ k := by
    apply (norm_add_le _ _).trans
    simp only [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg x) hx k) (pow_le_pow_left₀ (norm_nonneg y) hy k)
  have h2 : r ^ 2 ≤ 1 := by nlinarith
  have h3 : r ^ 3 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg (r ^ 2)]
  have h5 : r ^ 5 ≤ r ^ 2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr h4)]
  calc
    _ = ‖(1 - lam ^ 2) * (x ^ 2 + y ^ 2) - lam ^ 2 * x * y + lam * (x ^ 3 + y ^ 3) +
        lam ^ 3 * x * y * (x + y) + (1 - 2 * lam ^ 2) * x ^ 2 * y ^ 2 -
        lam ^ 2 * x * y * (x ^ 2 + y ^ 2) + lam * x ^ 2 * y ^ 2 * (x + y)‖ := by
      congr 1
      ring
    _ ≤ ‖(1 - lam ^ 2) * (x ^ 2 + y ^ 2)‖ + ‖lam ^ 2 * x * y‖ + ‖lam * (x ^ 3 + y ^ 3)‖ +
        ‖lam ^ 3 * x * y * (x + y)‖ + ‖(1 - 2 * lam ^ 2) * x ^ 2 * y ^ 2‖ +
        ‖lam ^ 2 * x * y * (x ^ 2 + y ^ 2)‖ + ‖lam * x ^ 2 * y ^ 2 * (x + y)‖ := by
      repeat first | apply (norm_add_le _ _).trans | apply (norm_sub_le _ _).trans |
        apply add_le_add | exact le_rfl
    _ ≤ 5 * (r ^ 2 + r ^ 2) + 2 ^ 2 * r * r + 2 * (r ^ 3 + r ^ 3) + 2 ^ 3 * r * r * (r + r) +
        9 * r ^ 2 * r ^ 2 + 2 ^ 2 * r * r * (r ^ 2 + r ^ 2) + 2 * r ^ 2 * r ^ 2 * (r + r) := by
      simp only [norm_mul, norm_pow]
      gcongr <;> first
        | exact hsum _
        | exact (norm_add_le _ _).trans (add_le_add hx hy)
    _ ≤ 71 * r ^ 2 := by nlinarith

/-- Let `D ≥ e^16`, `L = log D`, `H₀ > 0`, `0 < ε ≤ 1/32`, and let `v, b, A, J, c, e₁, e₂` be
positive
integers with `vJ = Ab²` and `e₁e₂ = J`. For complex `s, w₁, w₂` with `Re s = -1/2 + ε` and
`Re wᵢ = 1/L`, and any complex coefficient `w_v`,
`|D w_v / (2c√(AJ)) e₁^{-w₁} e₂^{-w₂} (H₀/(Ab²))^s| =
  D H₀^{-1/2+ε} |w_v| √v / (2c√A) (Ab²)^{-ε} J^{-1/L}`. -/
theorem norm_shifted_prefactor (D H₀ ε : ℝ) (hD : Real.exp 16 ≤ D) (hH₀ : 0 < H₀)
    (v b A J c e₁ e₂ : ℕ) (hv : 0 < v) (hb : 0 < b) (hA : 0 < A) (hJ : 0 < J) (hc : 0 < c)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (hvJ : v * J = A * b ^ 2) (hee : e₁ * e₂ = J)
    (s w₁ w₂ wv : ℂ) (hs : s.re = -1 / 2 + ε) (hw₁ : w₁.re = 1 / Real.log D)
    (hw₂ : w₂.re = 1 / Real.log D) :
    ‖(D : ℂ) * wv / (2 * (c : ℂ) * ((Real.sqrt ((A : ℝ) * (J : ℝ)) : ℝ) : ℂ)) *
        (e₁ : ℂ) ^ (-w₁) * (e₂ : ℂ) ^ (-w₂) *
        (((H₀ / ((A : ℝ) * (b : ℝ) ^ 2) : ℝ) : ℂ)) ^ s‖ =
      D * H₀ ^ (-1 / 2 + ε) * ‖wv‖ * Real.sqrt (v : ℝ) /
          (2 * (c : ℝ) * Real.sqrt (A : ℝ)) *
        ((A : ℝ) * (b : ℝ) ^ 2) ^ (-ε) * (J : ℝ) ^ (-(1 / Real.log D)) := by
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have he₁r : 0 < (e₁ : ℝ) := by exact_mod_cast he₁
  have he₂r : 0 < (e₂ : ℝ) := by exact_mod_cast he₂
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have hcr : 0 < (c : ℝ) := by exact_mod_cast hc
  have hvr : 0 < (v : ℝ) := by exact_mod_cast hv
  have hrel : (v : ℝ) * (J : ℝ) = (A : ℝ) * (b : ℝ) ^ 2 := by
    exact_mod_cast hvJ
  have he : (e₁ : ℝ) * (e₂ : ℝ) = (J : ℝ) := by exact_mod_cast hee
  have hAB : 0 < (A : ℝ) * (b : ℝ) ^ 2 := mul_pos hAr (sq_pos_of_pos hbr)
  have hAJ : 0 < (A : ℝ) * (J : ℝ) := mul_pos hAr hJr
  have hnD : ‖(D : ℂ)‖ = D := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_of_pos hDpos
  have hcc : (c : ℂ) = (↑(c : ℝ) : ℂ) := by norm_num
  have hccR : ‖(↑(c : ℝ) : ℂ)‖ = (c : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcr]
  have hnsq : ‖(Real.sqrt ((A : ℝ) * (J : ℝ)) : ℂ)‖ = Real.sqrt ((A : ℝ) * (J : ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he₁c : (e₁ : ℂ) = (↑(e₁ : ℝ) : ℂ) := by norm_num
  have he₂c : (e₂ : ℂ) = (↑(e₂ : ℝ) : ℂ) := by norm_num
  rw [hcc, he₁c, he₂c]
  simp only [norm_mul, norm_div, hnD, hccR, hnsq, Complex.norm_ofNat,
    Complex.norm_cpow_eq_rpow_re_of_pos he₁r,
    Complex.norm_cpow_eq_rpow_re_of_pos he₂r,
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hH₀ hAB),
    Complex.neg_re, hw₁, hw₂, hs]
  have heprod : (e₁ : ℝ) ^ (-(1 / Real.log D)) * (e₂ : ℝ) ^ (-(1 / Real.log D)) =
      (J : ℝ) ^ (-(1 / Real.log D)) := by
    rw [← Real.mul_rpow he₁r.le he₂r.le, he]
  rw [mul_assoc (D * ‖wv‖ / (2 * (c : ℝ) * Real.sqrt ((A : ℝ) * (J : ℝ))))
      ((e₁ : ℝ) ^ (-(1 / Real.log D))) ((e₂ : ℝ) ^ (-(1 / Real.log D))), heprod]
  have hpower : (H₀ / ((A : ℝ) * (b : ℝ) ^ 2)) ^ (-1 / 2 + ε) =
      H₀ ^ (-1 / 2 + ε) * Real.sqrt ((A : ℝ) * (b : ℝ) ^ 2) * ((A : ℝ) * (b : ℝ) ^ 2) ^ (-ε) := by
    rw [Real.div_rpow hH₀.le hAB.le, div_eq_mul_inv, ← Real.rpow_neg hAB.le]
    rw [show -(-(1 : ℝ) / 2 + ε) = 1 / 2 + -ε by ring, Real.rpow_add hAB,
      ← Real.sqrt_eq_rpow]
    ring
  rw [hpower]
  have hroot : Real.sqrt ((A : ℝ) * (b : ℝ) ^ 2) * Real.sqrt (A : ℝ) =
      Real.sqrt ((A : ℝ) * (J : ℝ)) * Real.sqrt (v : ℝ) := by
    rw [← hrel, Real.sqrt_mul hvr.le, Real.sqrt_mul hAr.le]
    ring
  have hsa : Real.sqrt (A : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAr)
  have hsaj : Real.sqrt ((A : ℝ) * (J : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAJ)
  have hc0 : c ≠ 0 := ne_of_gt hc
  field_simp
  ring_nf
  calc
    ‖wv‖ * √(↑A * ↑b ^ 2) * √↑A = ‖wv‖ * (√(↑A * ↑b ^ 2) * √↑A) := by ring
    _ = ‖wv‖ * (√(↑A * ↑J) * √↑v) := by rw [hroot]
    _ = ‖wv‖ * √(↑A * ↑J) * √↑v := by ring

/-! ### The local masses of `𝔅_H(v)` -/

/-- The local summands of `𝔅_H(v)` are nonnegative. -/
theorem squarepartLocalSummand_nonneg (p r j e : ℕ) :
    0 ≤ squarepartLocalSummand p r j e := by
  unfold squarepartLocalSummand
  split_ifs <;> positivity

/-- The local summands vanish for `e = v_p(d) ≥ 2`. -/
private theorem squarepartLocalSummand_of_two_le (p r j e : ℕ) (he : 2 ≤ e) :
    squarepartLocalSummand p r j e = 0 := by
  unfold squarepartLocalSummand
  rw [ite_eq_right (by omega)]

/-- At an odd prime `p ∤ v`, the local sum in `𝔅_H(v)` is at most `1 + 4096 / p`. -/
theorem squarepartLocalMass_inactive (v p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpv : ¬ p ∣ v) :
    Summable (fun x : ℕ × ℕ => squarepartLocalSummand p (v.factorization p) x.1 x.2) ∧
      squarepartLocalMass p v ≤ 1 + 4096 / (p : ℝ) := by
  have hr : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpv
  simp only [squarepartLocalMass, hr]
  have hp3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  set w : ℝ := 1 / (p : ℝ) with hw
  have hw0 : 0 < w := by positivity
  have hw3 : w ≤ 1 / 3 := by rw [hw]; gcongr
  have hterm : ∀ j e, e ≤ 1 → squarepartLocalSummand p 0 (j + 1) e ≤
      72 * (((2 * j + e + 5).choose 3 : ℕ) : ℝ) * w ^ (2 * j + e + 1) := by
    intro j e he
    interval_cases e
    · simp only [squarepartLocalSummand, zero_le, zero_ne_one, le_add_iff_nonneg_left,
        implies_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, lt_self_iff_false, and_self,
        ↓reduceIte, add_zero, zero_add, tsub_zero, pow_one, or_true, pow_zero, Real.sqrt_one,
        mul_one]
      rw [divisorFunction_four_prime_pow hp, show 2 * (j + 1) + 3 = 2 * j + 5 by ring]
      apply le_of_eq
      rw [hw, one_div, inv_pow]
      field_simp
      ring
    · simp only [squarepartLocalSummand, Std.le_refl, le_add_iff_nonneg_left, zero_le, imp_self,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, implies_true, lt_self_iff_false, and_self,
        ↓reduceIte, zero_add, tsub_self, pow_zero, tsub_zero, one_mul, or_true, pow_one]
      rw [divisorFunction_four_prime_pow hp, show 1 + 2 * (j + 1) + 3 = 2 * j + 1 + 5 by ring]
      have hsq1 : 1 ≤ Real.sqrt (p : ℝ) := by
        rw [Real.one_le_sqrt]; linarith
      calc _ ≤ (((2 * j + 1 + 5).choose 3 : ℕ) : ℝ) * 72 / (p : ℝ) ^ (2 * (j + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (le_mul_of_one_le_right (by positivity) hsq1)
        _ = _ := by rw [hw, one_div, inv_pow]; field_simp; ring
  set A : ℕ → ℝ := fun n => (if n = 0 then 1 else 0) +
    (if 2 ≤ n then 720 * (((n - 2 + 3).choose 3 : ℕ) : ℝ) * w ^ (n - 2 + 1) else 0) with hA
  have hAsum : HasSum A (1 + 720 * w * (1 / (1 - w) ^ 4)) := by
    refine (hasSum_ite_eq 0 (1 : ℝ)).add ?_
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have := (hasSum_choose_three_geometric hw0.le (by linarith)).mul_left (720 * w)
    convert this using 1
    · funext n
      ring
    · ring
  have hmain := pair_summable_tsum_le (f := fun x : ℕ × ℕ => squarepartLocalSummand p 0 x.1 x.2)
    (fun x => squarepartLocalSummand_nonneg _ _ _ _)
    (fun j e he => squarepartLocalSummand_of_two_le _ _ _ _ he) hAsum.summable ?_
  · refine ⟨hmain.1, hmain.2.trans ?_⟩
    rw [hAsum.tsum_eq]
    have h23 : (2 / 3 : ℝ) ^ 4 ≤ (1 - w) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hpos : 0 < (1 - w) ^ 4 := by positivity
    have : 720 * w * (1 / (1 - w) ^ 4) ≤ 4096 * w := by
      rw [mul_one_div, div_le_iff₀ hpos]
      nlinarith
    have hw' : 4096 / (p : ℝ) = 4096 * w := by rw [hw]; ring
    linarith
  · intro j e he
    rcases j with _ | j
    · interval_cases e
      · have h1 := divisorFunction_four_prime_pow hp 0
        simp only [pow_zero] at h1
        simp [squarepartLocalSummand, hA, h1]
      · simp [squarepartLocalSummand, hA]
    · refine (hterm j e he).trans ?_
      simp only [hA]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
        show 2 * (j + 1) + e - 2 = 2 * j + e by omega]
      have hc : (((2 * j + e + 5).choose 3 : ℕ) : ℝ) ≤ 10 *
          (((2 * j + e + 3).choose 3 : ℕ) : ℝ) := by
        exact_mod_cast choose_add_five_le (2 * j + e)
      have hwp : 0 ≤ w ^ (2 * j + e + 1) := by positivity
      nlinarith

/-- At an odd prime `p` with `p^r ∥ v`, `r ≥ 1`, the local sum in `𝔅_H(v)` is at most
`4096 p^{-r/2}`. -/
theorem squarepartLocalMass_active (v p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (hpr : p ^ r ∣ v) (hpr' : ¬ p ^ (r + 1) ∣ v) :
    Summable (fun x : ℕ × ℕ => squarepartLocalSummand p (v.factorization p) x.1 x.2) ∧
      squarepartLocalMass p v ≤ 4096 * (p : ℝ) ^ (-(r : ℝ) / 2) := by
  have hv0 : v ≠ 0 := by rintro rfl; exact hpr' (dvd_zero _)
  have hr : v.factorization p = r := by
    have h1 := (hp.pow_dvd_iff_le_factorization hv0).mp hpr
    have h2 : ¬ r + 1 ≤ v.factorization p := fun h =>
      hpr' ((hp.pow_dvd_iff_le_factorization hv0).mpr h)
    omega
  simp only [squarepartLocalMass, hr]
  have hp3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have hs0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hss : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  set u : ℝ := 1 / Real.sqrt (p : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = 1 / (p : ℝ) := by rw [hu, div_pow, hss, one_pow]
  have hu1 : u ≤ 29 / 50 := by
    have : u ^ 2 ≤ (29 / 50) ^ 2 := by
      rw [hu2, div_le_iff₀ hp0]; nlinarith
    exact (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num)).mp this
  have hterm : ∀ j e, e ≤ 1 → r ≤ 2 * (j + 1) + e → squarepartLocalSummand p r (j + 1) e ≤
      72 * u ^ r * ((((2 * (j + 1) + e - r) + 3).choose 3 : ℕ) : ℝ) * u ^
          (2 * (j + 1) + e - r) := by
    intro j e he hre
    interval_cases e
    · simp only [squarepartLocalSummand, zero_le, zero_ne_one, le_add_iff_nonneg_left,
        implies_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, IsEmpty.forall_iff, ↓reduceIte,
        add_zero, zero_add, show r ≤ 2 * (j + 1) from by omega, and_self, tsub_zero, pow_one,
        or_true, pow_zero, Real.sqrt_one, mul_one]
      rw [divisorFunction_four_prime_pow hp]
      set C : ℝ := (((2 * (j + 1) - r + 3).choose 3 : ℕ) : ℝ)
      have hU : u ^ r * u ^ (2 * (j + 1) - r) = (1 / (p : ℝ)) ^ (j + 1) := by
        rw [← pow_add, show r + (2 * (j + 1) - r) = 2 * (j + 1) by omega, pow_mul, hu2]
      have hC : 0 ≤ C := by positivity
      calc (p : ℝ) * C * 72 / (p : ℝ) ^ (2 * (j + 1)) = 72 * C * ((p : ℝ) / p ^ (2 * (j + 1))) := by
            ring
        _ ≤ 72 * C * (1 / (p : ℝ)) ^ (j + 1) := by
            gcongr
            have h2 : (p : ℝ) ^ (2 * (j + 1)) = p ^ (j + 1) * p ^ (j + 1) := by ring
            rw [div_le_iff₀ (by positivity), h2, one_div_pow, ← mul_assoc,
              one_div_mul_cancel (pow_ne_zero _ hpne), one_mul]
            exact le_self_pow₀ (by linarith) (by omega)
        _ = _ := by rw [← hU]; ring
    · simp only [squarepartLocalSummand, Std.le_refl, le_add_iff_nonneg_left, zero_le, imp_self,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, IsEmpty.forall_iff, ↓reduceIte, zero_add,
        show r ≤ 1 + 2 * (j + 1) from by omega, and_self, tsub_self, pow_zero, one_mul, or_true,
        pow_one]
      rw [divisorFunction_four_prime_pow hp,
          show 1 + 2 * (j + 1) - r = 2 * (j + 1) + 1 - r by omega]
      set C : ℝ := (((2 * (j + 1) + 1 - r + 3).choose 3 : ℕ) : ℝ)
      have hU : u ^ r * u ^ (2 * (j + 1) + 1 - r) = (1 / (p : ℝ)) ^ (j + 1) * u := by
        rw [← pow_add, show r + (2 * (j + 1) + 1 - r) = 2 * (j + 1) + 1 by omega, pow_succ,
          pow_mul, hu2]
      have hC : 0 ≤ C := by positivity
      calc C * 72 / ((p : ℝ) ^ (2 * (j + 1)) * Real.sqrt p) =
            72 * C * (1 / (p : ℝ) ^ (2 * (j + 1)) * u) := by
            rw [hu]; field_simp
        _ ≤ 72 * C * ((1 / (p : ℝ)) ^ (j + 1) * u) := by
            gcongr
            rw [one_div_pow]
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by rw [← hU]; ring
  set B : ℕ → ℝ := fun n =>
    if r ≤ n then (((n - r + 3).choose 3 : ℕ) : ℝ) * u ^ (n - r) else 0 with hB
  have hBsum : HasSum B (1 / (1 - u) ^ 4) := by
    rw [← hasSum_nat_add_iff' r]
    have h0 : ∑ i ∈ Finset.range r, B i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [hB]; rw [ite_eq_right (by simp at hi; omega)]
    rw [h0, sub_zero]
    convert hasSum_choose_three_geometric hu0.le (by linarith) using 1
    funext n
    simp only [hB]
    rw [ite_eq_left (by omega), show n + r - r = n by omega]
  set A : ℕ → ℝ := fun n => 72 * u ^ r * ((if n = 0 then 1 else 0) + B n) with hA
  have hAsum : HasSum A (72 * u ^ r * (1 + 1 / (1 - u) ^ 4)) :=
    ((hasSum_ite_eq 0 (1 : ℝ)).add hBsum).mul_left _
  have hB0 : ∀ n, 0 ≤ B n := fun n => by
    simp only [hB]; split_ifs <;> positivity
  have hA0 : ∀ n, 0 ≤ A n := fun n => by
    simp only [hA]; have := hB0 n; split_ifs <;> positivity
  have hmain := pair_summable_tsum_le (f := fun x : ℕ × ℕ => squarepartLocalSummand p r x.1 x.2)
    (fun x => squarepartLocalSummand_nonneg _ _ _ _)
    (fun j e he => squarepartLocalSummand_of_two_le _ _ _ _ he) hAsum.summable ?_
  · refine ⟨hmain.1, hmain.2.trans ?_⟩
    rw [hAsum.tsum_eq]
    have hpr2 : (p : ℝ) ^ (-(r : ℝ) / 2) = u ^ r := by
      rw [show -(r : ℝ) / 2 = (-(1 / 2)) * r by ring, Real.rpow_mul hp0.le, Real.rpow_natCast,
        Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, hu, one_div]
    rw [hpr2]
    have h1u : (21 / 50 : ℝ) ≤ 1 - u := by linarith
    have h4 : (21 / 50 : ℝ) ^ 4 ≤ (1 - u) ^ 4 := pow_le_pow_left₀ (by norm_num) h1u 4
    have hpos : 0 < (1 - u) ^ 4 := by positivity
    have hq : 1 / (1 - u) ^ 4 ≤ 1 / (21 / 50) ^ 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hur : 0 ≤ u ^ r := by positivity
    have : 72 * (1 + 1 / (1 - u) ^ 4) ≤ 4096 := by
      have : (1 : ℝ) / (21 / 50) ^ 4 ≤ 33 := by norm_num
      nlinarith
    nlinarith
  · intro j e he
    rcases j with _ | j
    · interval_cases e
      · by_cases hr1 : r = 1
        · subst hr1
          have h1 := divisorFunction_four_prime_pow hp 0
          simp only [pow_zero] at h1
          simp [squarepartLocalSummand, hA, hB, h1, hu]
          ring_nf
          exact le_refl _
        · have : squarepartLocalSummand p r 0 0 = 0 := by
            unfold squarepartLocalSummand
            rw [ite_eq_right (by simp; omega)]
          simpa [this] using hA0 0
      · have : squarepartLocalSummand p r 0 1 = 0 := by
          unfold squarepartLocalSummand
          rw [ite_eq_right (by simp)]
        simpa [this] using hA0 1
    · by_cases hre : r ≤ 2 * (j + 1) + e
      · refine (hterm j e he hre).trans (le_of_eq ?_)
        simp only [hA, hB]
        rw [ite_eq_right (by omega), ite_eq_left hre]
        ring
      · have : squarepartLocalSummand p r (j + 1) e = 0 := by
          unfold squarepartLocalSummand
          rw [ite_eq_right (by simp; omega)]
        simpa [this] using hA0 (2 * (j + 1) + e)


end AnalyticRankExpDecay

end
