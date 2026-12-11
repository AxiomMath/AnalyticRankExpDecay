module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public import AnalyticRankExpDecay.LocalParameters.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.LocalFactor
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.LocalExact
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.Pole
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The symmetric-square Euler product is the imprimitive `L^imp`

For a parameter system `Φ` (`IsFormParameterSystem Φ`) whose symmetric-square local polynomials are
`1` at the primes `p² ∣ q_g`, and `Re s > 1`:

`∏_p L_p(s, sym² Φ g) = ζ(2s) ∏_{p ∣ q} (1 - p^{-2s}) ∑_{n ≥ 1} λ(n²) n^{-s}`
(`symmetricSquareEulerProductOf_eq_imprimitive`). The right side is the Dirichlet series that
Shimura's integral continues to an entire function.

Locally (`X = p^{-s}`): at `p ∤ q`, `∑_j λ(p^{2j}) X^j = (1 + X)/((1 - α²X)(1 - β²X))` (the
recurrence `λ(p^{2j+4}) = (λ(p)² - 2) λ(p^{2j+2}) - λ(p^{2j})`), and the `ζ(2s)` factor
`(1 - X²)⁻¹` completes it to `((1 - α²X)(1 - X)(1 - β²X))⁻¹`; at `p ∥ q`, `λ(p^j) = λ(p)^j`, so the
factor is `(1 - λ(p)²X)⁻¹`; at `p² ∣ q`, `λ(p) = 0` and the factor is `1`.

## Main results

* `AnalyticRankExpDecay.lamSq`: the sequence `n ↦ λ_g(n²)`, multiplicative (`AnalyticRankExpDecay.lamSq_mul`) and bounded
  by the ternary divisor function `AnalyticRankExpDecay.ternaryDivisorFunction` (`AnalyticRankExpDecay.abs_lamSq_le`).
* `AnalyticRankExpDecay.tsum_lamSq_good`, `AnalyticRankExpDecay.tsum_lamSq_bad`: its local Euler factors.
* `AnalyticRankExpDecay.SymSquareTrivialAtSq`: the symmetric-square local polynomials are `1` at `p² ∣ q_g`.
* `AnalyticRankExpDecay.symmetricSquareEulerProductOf_eq_imprimitive`: the Euler product identity.
-/

@[expose] public section

open Filter Topology Polynomial

namespace AnalyticRankExpDecay

/-! ### The coefficients `λ(n²)` -/

section Coeff

variable (g : HolomorphicNewform)

/-- `n ↦ λ(n²)`, as a complex sequence. -/
noncomputable def lamSq (n : ℕ) : ℂ := ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)

theorem lamSq_zero : lamSq g 0 = 0 := by simp [lamSq, normalizedHeckeCoeff]

theorem lamSq_one : lamSq g 1 = 1 := by simp [lamSq, normalizedHeckeCoeff, g.normalized]

theorem lamSq_mul {m n : ℕ} (h : Nat.Coprime m n) :
    lamSq g (m * n) = lamSq g m * lamSq g n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamSq_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lamSq_zero]
  simp only [lamSq, mul_pow]
  exact ofReal_normalizedHeckeCoeff_mul_of_coprime g (Nat.one_le_pow 2 m hm) (Nat.one_le_pow 2 n hn)
    (Nat.Coprime.pow 2 2 h)

/-- `d₃ = ζ * ζ * ζ`, the ternary divisor function. -/
noncomputable def ternaryDivisorFunction : ArithmeticFunction ℕ :=
  ArithmeticFunction.zeta * ArithmeticFunction.sigma 0

theorem ternaryDivisorFunction_isMultiplicative : ternaryDivisorFunction.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_sigma

theorem ternaryDivisorFunction_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : 2 * k + 1 ≤
    ternaryDivisorFunction (p ^ k) := by
  rw [ternaryDivisorFunction, ← ArithmeticFunction.natCoe_nat ArithmeticFunction.zeta,
    ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    omega

/-- `|λ(n²)| ≤ d₃(n)`. -/
theorem abs_lamSq_le (hRP : RamanujanPetersson) {n : ℕ} (hn : n ≠ 0) :
    |normalizedHeckeCoeff g (n ^ 2)| ≤ (ternaryDivisorFunction n : ℝ) := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
  have hR : (ternaryDivisorFunction n : ℝ) = ∏ p ∈ n.primeFactors,
      (ternaryDivisorFunction (p ^ n.factorization p) : ℝ) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization ternaryDivisorFunction
        ternaryDivisorFunction_isMultiplicative hn,
      Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [normalizedHeckeCoeff_eq_prod_primeFactors g hn2, Finset.abs_prod,
    Nat.primeFactors_pow _ (by norm_num), hR]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  have hpp := (Nat.mem_primeFactors.mp hp).1
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  calc |normalizedHeckeCoeff g (p ^ (2 * n.factorization p))|
      ≤ ((2 * n.factorization p : ℕ) : ℝ) + 1 := abs_normalizedHeckeCoeff_prime_pow_le hRP g p hpp _
    _ ≤ (ternaryDivisorFunction (p ^ n.factorization p) : ℝ) := by
        have := ternaryDivisorFunction_prime_pow hpp (n.factorization p)
        exact_mod_cast this

theorem lseriesSummable_ternaryDivisorFunction {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ternaryDivisorFunction n : ℕ) : ℂ)) s := by
  have hz : LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) s :=
    by simpa using ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hσ : (ArithmeticFunction.sigma 0 : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    push_cast
    rfl
  have h3 : ((ternaryDivisorFunction : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta) := by
    rw [ternaryDivisorFunction, ArithmeticFunction.natCoe_mul, ← hσ]
  have := ArithmeticFunction.LSeriesSummable_mul hz (ArithmeticFunction.LSeriesSummable_mul hz hz)
  rw [← h3] at this
  simpa using this

theorem lseriesSummable_lamSq (hRP : RamanujanPetersson) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (lamSq g) s := by
  have hd := (lseriesSummable_ternaryDivisorFunction hs).norm
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hd).of_norm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ite_eq_right hn, ite_eq_right hn]
  gcongr
  rw [lamSq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact abs_lamSq_le g hRP hn

end Coeff

/-! ### Local factors -/

section Local

variable (g : HolomorphicNewform)

theorem norm_prime_cpow_neg_lt_half {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 / 2 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    _ < (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

/-- The Euler factor of `λ(n²)` at a good prime, multiplied out. -/
theorem tsum_lamSq_good (hRP : RamanujanPetersson) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ level g)
    {s : ℂ} (hs : 1 < s.re) :
    (1 - satakeAlpha g p ^ 2 * (p : ℂ) ^ (-s)) * (1 - satakeBeta g p ^ 2 * (p : ℂ) ^ (-s)) *
      ∑' k, LSeries.term (lamSq g) s (p ^ k) = 1 + (p : ℂ) ^ (-s) := by
  set x : ℂ := (p : ℂ) ^ (-s) with hx
  have hx2 := norm_prime_cpow_neg_lt_half hp hs
  set lam : ℂ := ((normalizedHeckeCoeff g p : ℝ) : ℂ)
  set u : ℕ → ℂ := fun k => ((normalizedHeckeCoeff g (p ^ k) : ℝ) : ℂ) with hu
  have hrec : ∀ k, u (k + 2) = lam * u (k + 1) - u k := by
    intro k
    have h := ofReal_normalizedHeckeCoeff_prime_mul g hp (Nat.one_le_pow (k + 1) p hp.pos)
    rw [ite_eq_right hpq, one_mul, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k))] at h
    have e1 : p * p ^ (k + 1) = p ^ (k + 2) := by ring
    have e2 : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [e1, e2] at h
    simpa [hu] using h
  have h0 : u 0 = 1 := by simp [hu, normalizedHeckeCoeff, g.normalized]
  have h1 : u 1 = lam := by simp [hu, lam]
  set v : ℕ → ℂ := fun j => u (2 * j) with hv
  have hvrec : ∀ j, v (j + 2) = (lam ^ 2 - 2) * v (j + 1) - v j := by
    intro j
    have a := hrec (2 * j)
    have b := hrec (2 * j + 1)
    have c := hrec (2 * j + 2)
    rw [show 2 * j + 1 + 2 = 2 * j + 2 + 1 by ring, show 2 * j + 1 + 1 = 2 * j + 2 by ring] at b
    simp only [hv]
    rw [show 2 * (j + 2) = 2 * j + 2 + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
    linear_combination c + lam * b + a
  have hv0 : v 0 = 1 := by simp [hv, h0]
  have hv1 : v 1 = lam ^ 2 - 1 := by
    have a := hrec 0
    norm_num at a
    simp only [hv]
    norm_num
    rw [a, h1, h0]
    ring
  have hterm : ∀ k, LSeries.term (lamSq g) s (p ^ k) = v k * x ^ k := by
    intro k
    rw [term_prime_pow _ hp, lamSq, ← pow_mul, mul_comm k 2]
  simp_rw [hterm]
  -- summability
  have hsum : Summable fun k => v k * x ^ k := by
    refine Summable.of_norm_bounded (g := fun k => (2 * ‖x‖) ^ k * 2)
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_right 2) (fun k => ?_)
    have hb := abs_normalizedHeckeCoeff_prime_pow_le hRP g p hp (2 * k)
    have h2k : ((2 * k : ℕ) : ℝ) + 1 ≤ 2 ^ k * 2 := by
      have := Nat.lt_two_pow_self (n := k)
      have h' : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast this
      push_cast; nlinarith
    rw [norm_mul, norm_pow, mul_pow]
    have hvk : ‖v k‖ ≤ 2 ^ k * 2 := by
      simp only [hv, hu, Complex.norm_real, Real.norm_eq_abs]; linarith
    calc ‖v k‖ * ‖x‖ ^ k ≤ (2 ^ k * 2) * ‖x‖ ^ k := by gcongr
      _ = 2 ^ k * ‖x‖ ^ k * 2 := by ring
  -- the telescoping identity
  set T := ∑' k, v k * x ^ k
  set f : ℕ → ℂ := fun k => v k * x ^ k with hf
  have hs1 : Summable fun k => f (k + 1) := (summable_nat_add_iff 1).mpr hsum
  have hs2 : Summable fun k => f (k + 2) := (summable_nat_add_iff 2).mpr hsum
  have e1 : ∑' k, f (k + 1) = T - f 0 := by
    have := hsum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at this
    linear_combination this
  have e2 : ∑' k, f (k + 2) = T - f 0 - f 1 := by
    have := hsum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    linear_combination this
  have hrec' : (fun k => f (k + 2)) = fun k =>
      (lam ^ 2 - 2) * x * f (k + 1) - x ^ 2 * f k := by
    funext k
    simp only [hf]
    rw [hvrec k]
    ring
  have e2' : ∑' k, f (k + 2) = (lam ^ 2 - 2) * x * (T - f 0) - x ^ 2 * T := by
    have hA : Summable fun k => (lam ^ 2 - 2) * x * f (k + 1) := hs1.mul_left _
    have hB : Summable fun k => x ^ 2 * f k := hsum.mul_left _
    rw [hrec', hA.tsum_sub hB, tsum_mul_left, tsum_mul_left, e1]
  have hf0 : f 0 = 1 := by simp [hf, hv0]
  have hf1 : f 1 = (lam ^ 2 - 1) * x := by simp [hf, hv1]
  rw [e2, hf0, hf1] at e2'
  have hprod : satakeAlpha g p * satakeBeta g p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hpq]
  have hsumαβ := satakeAlpha_add_satakeBeta_eq g p
  have hc : (1 - satakeAlpha g p ^ 2 * x) * (1 - satakeBeta g p ^ 2 * x) =
      1 - (lam ^ 2 - 2) * x + x ^ 2 := by
    rw [show lam = satakeAlpha g p + satakeBeta g p from hsumαβ.symm]
    linear_combination (2 * x + (satakeAlpha g p * satakeBeta g p + 1) * x ^ 2) * hprod
  rw [hc]
  linear_combination e2'

/-- At `p ∥ q` (or any `p ∣ q`), `λ(p^k) = λ(p)^k`. -/
theorem lam_prime_pow_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g)
    (k : ℕ) : ((normalizedHeckeCoeff g (p ^ k) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ k := by
  induction k with
  | zero => simp [normalizedHeckeCoeff, g.normalized]
  | succ k ih =>
    have h := ofReal_normalizedHeckeCoeff_prime_mul g hp (Nat.one_le_pow k p hp.pos)
    rw [ite_eq_left hpq, zero_mul, sub_zero] at h
    rw [pow_succ', h, ih, pow_succ']

/-- The Euler factor of `λ(n²)` at a prime dividing the level. -/
theorem tsum_lamSq_bad {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g)
    {s : ℂ} (hs : 1 < s.re) :
    (1 - ((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s)) *
      ∑' k, LSeries.term (lamSq g) s (p ^ k) = 1 := by
  have hx2 := norm_prime_cpow_neg_lt_half hp hs
  have hlam : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases h2 : p ^ 2 ∣ level g
    · rw [normalizedHeckeCoeff_eq_zero_of_sq_dvd_level g hp h2]; simp
    · rw [abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd g hp hpq h2]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have hterm : ∀ k, LSeries.term (lamSq g) s (p ^ k) =
      (((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s)) ^ k := by
    intro k
    rw [term_prime_pow _ hp, lamSq, ← pow_mul, lam_prime_pow_bad g hp hpq]
    ring
  simp_rw [hterm]
  have hr : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ ^ 2 * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hlam
      _ < 1 := by linarith [norm_nonneg ((p : ℂ) ^ (-s))]
  rw [tsum_geometric_of_norm_lt_one hr, mul_inv_cancel₀]
  intro h
  have : ((normalizedHeckeCoeff g p : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-s) = 1 := by
    linear_combination -h
  rw [this, norm_one] at hr
  exact lt_irrefl _ hr

end Local

/-! ### The Euler product identity -/

section EulerProduct

variable {Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2}

/-- The hypothesis on `Φ` at the primes `p² ∣ q_g`: the symmetric-square local polynomial is `1`. -/
def SymSquareTrivialAtSq (Φ : HolomorphicNewform → (v : RationalPlace) → LocalParameter v 2) :
    Prop :=
  ∀ (g : HolomorphicNewform) (p : ℕ) (hp : p.Prime), p ^ 2 ∣ g.q →
    haveI : Fact p.Prime := ⟨hp⟩
    (Φ g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p) = 1

/-- **The imprimitive Euler product**: for `Re s > 1`,
`∏_p L_p(s, sym² Φ g) = ζ(2s) ∏_{p ∣ q} (1 - p^{-2s}) ∑ λ(n²) n^{-s}`. -/
theorem symmetricSquareEulerProductOf_eq_imprimitive (hRP : RamanujanPetersson)
    (hΦ : IsFormParameterSystem Φ) (h1 : SymSquareTrivialAtSq Φ) (g : HolomorphicNewform)
    {s : ℂ} (hs : 1 < s.re) :
    symmetricSquareEulerProductOf Φ g s =
      riemannZeta (2 * s) * (∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) *
        LSeries (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) s := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hB := EulerProduct.eulerProduct_hasProd (f := LSeries.term (lamSq g) s)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, lamSq_one]; simp)
    (fun {m n} h => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'),
        LSeries.term_of_ne_zero hm.ne', LSeries.term_of_ne_zero hn.ne', lamSq_mul g h,
        Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_div_mul_comm])
    (lseriesSummable_lamSq g hRP hs).norm (LSeries.term_zero _ _)
  have hζ := riemannZeta_eulerProduct_hasProd hs2
  set x : Nat.Primes → ℂ := fun p => ((p : ℕ) : ℂ) ^ (-s) with hx
  have hx2 : ∀ p : Nat.Primes, ‖x p‖ < 1 / 2 := fun p => norm_prime_cpow_neg_lt_half p.2 hs
  have hx2s : ∀ p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-(2 * s)) = x p ^ 2 := by
    intro p
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
  have h1x2 : ∀ p : Nat.Primes, 1 - x p ^ 2 ≠ 0 := by
    intro p h
    have : ‖x p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [hx2 p, norm_nonneg (x p)]
    rw [show x p ^ 2 = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  set c : Nat.Primes → ℂ := fun p => if (p : ℕ) ∣ level g then 1 - x p ^ 2 else 1 with hc
  have hcp : HasProd c (∏ p ∈ badPrimeSet g, c p) :=
    hasProd_prod_of_ne_finset_one fun p hp => by
      simp only [hc]; rw [ite_eq_right (fun h => hp (mem_badPrimeSet.mpr h))]
  have hcprod : ∏ p ∈ badPrimeSet g, c p =
      ∏ p ∈ (level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * s))) := by
    have hpt : ∀ p ∈ badPrimeSet g, c p = (fun n : ℕ => 1 - (n : ℂ) ^ (-(2 * s))) p := by
      intro p hp
      simp only [hc]
      rw [ite_eq_left (mem_badPrimeSet.mp hp), hx2s]
    rw [Finset.prod_congr rfl hpt, badPrimeSet]
    conv_rhs => rw [← Finset.filter_true_of_mem (p := Nat.Prime) (s := (level g).primeFactors)
      (fun n hn => Nat.prime_of_mem_primeFactors hn)]
    rw [← Finset.subtype_map, Finset.prod_map]
    rfl
  have htot := (hB.mul hζ).mul hcp
  have hpt : ∀ p : Nat.Primes, (∑' e, LSeries.term (lamSq g) s ((p : ℕ) ^ e)) *
      (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ * c p = symmetricSquareLocalFactorOf Φ g p s := by
    intro p
    rw [hx2s]
    have hxp := hx2 p
    have h1x2p := h1x2 p
    simp only [hx] at hxp h1x2p ⊢
    set y : ℂ := ((p : ℕ) : ℂ) ^ (-s) with hy
    have h1x : 1 - y ≠ 0 := by
      intro h; rw [show y = 1 by linear_combination -h, norm_one] at hxp; norm_num at hxp
    have h1x' : 1 + y ≠ 0 := by
      intro h; rw [show y = -1 by linear_combination h, norm_neg, norm_one] at hxp
      norm_num at hxp
    have hsq : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
    by_cases hpq : (p : ℕ) ∣ level g
    · -- bad prime
      have key := tsum_lamSq_bad g p.2 hpq hs
      rw [← hy] at key
      set T := ∑' e, LSeries.term (lamSq g) s ((p : ℕ) ^ e)
      set lam : ℂ := ((normalizedHeckeCoeff g p : ℝ) : ℂ) with hlam
      have hLFinv : (symmetricSquareLocalFactorOf Φ g p s)⁻¹ = 1 - lam ^ 2 * y := by
        rw [inv_localFactorOf (Φ := Φ) g p.2 s]
        by_cases h2 : (p : ℕ) ^ 2 ∣ level g
        · have hz : lam = 0 := by
            rw [hlam, normalizedHeckeCoeff_eq_zero_of_sq_dvd_level g p.2 h2]; simp
          rw [h1 g p p.2 h2, hz]
          simp
        · rw [symSquareLocalPolynomial_exact hΦ g p.2 hpq h2]
          simp [hlam, hy]
      have hLF : symmetricSquareLocalFactorOf Φ g p s = (1 - lam ^ 2 * y)⁻¹ := by
        rw [← hLFinv, inv_inv]
      have hT : T = (1 - lam ^ 2 * y)⁻¹ := eq_inv_of_mul_eq_one_right key
      rw [hLF, hT]
      simp only [hc, ite_eq_left hpq, hx]
      rw [← hy]
      field_simp
    · -- good prime
      have key := tsum_lamSq_good g hRP p.2 hpq hs
      rw [← hy] at key
      set T := ∑' e, LSeries.term (lamSq g) s ((p : ℕ) ^ e)
      obtain ⟨ha, hb⟩ := (hRP.norm_satake_le_one) g p p.2
      have hy1 : ‖y‖ < 1 := by linarith
      have hA : 1 - satakeAlpha g p ^ 2 * y ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
            hy1
      have hB' : 1 - satakeBeta g p ^ 2 * y ≠ 0 :=
        one_sub_mul_ne_zero_of_norm_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb)
            hy1
      have hT : T = (1 + y) / ((1 - satakeAlpha g p ^ 2 * y) *
          (1 - satakeBeta g p ^ 2 * y)) := by
        rw [eq_div_iff (mul_ne_zero hA hB'), mul_comm]; exact key
      rw [localFactorOf_good hΦ g p.2 hpq, ← hy, hT]
      simp only [hc, ite_eq_right hpq, mul_one]
      rw [hsq]
      field_simp
  have hfun : (fun p : Nat.Primes => (∑' e, LSeries.term (lamSq g) s ((p : ℕ) ^ e)) *
      (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ * c p) =
      fun p : Nat.Primes => symmetricSquareLocalFactorOf Φ g p s := funext hpt
  rw [hfun] at htot
  have heul : symmetricSquareEulerProductOf Φ g s =
      (∑' n, LSeries.term (lamSq g) s n) * riemannZeta (2 * s) * ∏ p ∈ badPrimeSet g, c p :=
    htot.tprod_eq
  rw [heul, hcprod, show (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) = lamSq g from rfl,
    LSeries]
  ring

end EulerProduct

end AnalyticRankExpDecay

end
