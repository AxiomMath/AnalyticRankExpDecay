module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Algebra.Order.Ring.Star

/-!
# Depleting a multiplicative sequence at the primes of `D`

Let `a : ℕ → ℂ` be multiplicative with `a 1 = 1` and the two-term recurrence
`a(p^{j+2}) = a(p) a(p^{j+1}) - c(p) a(p^j)` at every prime (the coefficients of a normalized
Hecke eigenform). For `R` whose prime factors divide `D`, with `v_p(R) ≤ 2` and suitable vanishing
conditions, the divisor sum with the local coefficients `1, -a(p), c(p)` at `p^0, p^1, p^2`
removes from `a` exactly the indices not prime to `D`:
`∑_{d ∣ R} e(d) 𝟙_{d ∣ m} a(m/d) = 𝟙_{(m, D) = 1} a(m)`.

## Main results

* `RootNumber.coef`: the depletion coefficients `e(d)`, and `coef_mul`: they are multiplicative.
* `RootNumber.sum_coef_mul_eq`: the depletion identity.
-/

@[expose] public section

open ArithmeticFunction

namespace AnalyticRankExpDecay.RootNumber

variable (a c : ℕ → ℂ)

/-- The local coefficients `1, -a(p), c(p)` at `p^0, p^1, p^2` (and `0` beyond). -/
def localCoeff (p j : ℕ) : ℂ :=
  if j = 0 then 1 else if j = 1 then -a p else if j = 2 then c p else 0

/-- The depletion coefficient of `d`: `∏_{p ∣ d} localCoeff p (v_p d)` for `d ∣ R`, and `0`
otherwise. -/
noncomputable def coef (R d : ℕ) : ℂ :=
  if d ∣ R then ∏ p ∈ d.primeFactors, localCoeff a c p (d.factorization p) else 0

theorem coef_one (R : ℕ) : coef a c R 1 = 1 := by
  simp [coef]

theorem coef_mul {R x y : ℕ} (hxy : Nat.Coprime x y) :
    coef a c R (x * y) = coef a c R x * coef a c R y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [(Nat.coprime_zero_left y).mp hxy, mul_one, coef_one, mul_one]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [(Nat.coprime_zero_right x).mp hxy, one_mul, coef_one, one_mul]
  unfold coef
  by_cases hxyR : x * y ∣ R
  · have hxR : x ∣ R := dvd_of_mul_right_dvd hxyR
    have hyR : y ∣ R := dvd_of_mul_left_dvd hxyR
    rw [ite_eq_left hxyR, ite_eq_left hxR, ite_eq_left hyR, Nat.Coprime.primeFactors_mul hxy,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hxy),
      Nat.factorization_mul_of_coprime hxy]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have : y.factorization p = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hpy => ?_
        have hpx := Nat.dvd_of_mem_primeFactors hp
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
          (Nat.eq_one_of_dvd_coprimes hxy hpx hpy)
      simp [this]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have : x.factorization p = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hpx => ?_
        have hpy := Nat.dvd_of_mem_primeFactors hp
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
          (Nat.eq_one_of_dvd_coprimes hxy hpx hpy)
      simp [this]
  · rw [ite_eq_right hxyR]
    by_cases hxR : x ∣ R
    · by_cases hyR : y ∣ R
      · exact absurd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hxy hxR hyR) hxyR
      · rw [ite_eq_right hyR, mul_zero]
    · rw [ite_eq_right hxR, zero_mul]

theorem coef_prime_pow {R p : ℕ} (hp : p.Prime) (i : ℕ) :
    coef a c R (p ^ i) = if p ^ i ∣ R then localCoeff a c p i else 0 := by
  unfold coef
  split_ifs with h
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [localCoeff]
    · rw [Nat.primeFactors_prime_pow hi hp, Finset.prod_singleton, hp.factorization_pow,
        Finsupp.single_eq_same]
  · rfl

/-- `a` as an arithmetic function. -/
noncomputable def coeffFn : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else a n, rfl⟩

/-- `coef a c R` as an arithmetic function. -/
noncomputable def truncCoeffFn (R : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else coef a c R n, rfl⟩

/-- `[gcd(n, D) = 1] a(n)` as an arithmetic function. -/
noncomputable def coprimeCoeffFn (D : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else if Nat.Coprime n D then a n else 0, rfl⟩

theorem coeffFn_apply {n : ℕ} (hn : n ≠ 0) : coeffFn a n = a n := ite_eq_right hn

theorem truncCoeffFn_apply {R n : ℕ} (hn : n ≠ 0) : truncCoeffFn a c R n = coef a c R n :=
    ite_eq_right hn

theorem coprimeCoeffFn_apply {D n : ℕ} (hn : n ≠ 0) :
    coprimeCoeffFn a D n = if Nat.Coprime n D then a n else 0 := ite_eq_right hn

variable {a c}

theorem isMultiplicative_coeffFn (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) : (coeffFn a).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by rw [coeffFn_apply a one_ne_zero, ha1], ?_⟩
  intro m n hm hn hmn
  rw [coeffFn_apply a (mul_ne_zero hm hn), coeffFn_apply a hm, coeffFn_apply a hn, hmul m n hmn]

theorem isMultiplicative_truncCoeffFn (R : ℕ) : (truncCoeffFn a c R).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by rw [truncCoeffFn_apply a c one_ne_zero, coef_one], ?_⟩
  intro m n hm hn hmn
  rw [truncCoeffFn_apply a c (mul_ne_zero hm hn), truncCoeffFn_apply a c hm, truncCoeffFn_apply a c
      hn, coef_mul a c hmn]

theorem isMultiplicative_coprimeCoeffFn (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) (D : ℕ) :
    (coprimeCoeffFn a D).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [coprimeCoeffFn_apply a one_ne_zero, ha1], ?_⟩
  intro m n hm hn hmn
  rw [coprimeCoeffFn_apply a (mul_ne_zero hm hn), coprimeCoeffFn_apply a hm, coprimeCoeffFn_apply a
      hn]
  by_cases hmD : Nat.Coprime m D
  · by_cases hnD : Nat.Coprime n D
    · rw [ite_eq_left (Nat.Coprime.mul_left hmD hnD), ite_eq_left hmD, ite_eq_left hnD,
        hmul m n hmn]
    · rw [ite_eq_right (fun h => hnD (Nat.Coprime.coprime_mul_left h)), ite_eq_right hnD, mul_zero]
  · rw [ite_eq_right (fun h => hmD (Nat.Coprime.coprime_mul_right h)), ite_eq_right hmD, zero_mul]

theorem truncCoeffFn_mul_coeffFn_prime_pow {R p : ℕ} (hp : p.Prime) (i : ℕ) :
    (truncCoeffFn a c R * coeffFn a) (p ^ i) = ∑ j ∈ Finset.range (i + 1),
      (if p ^ j ∣ R then localCoeff a c p j else 0) * a (p ^ (i - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun x y => truncCoeffFn a c R x * coeffFn a y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Function.Embedding.coeFn_mk]
  rw [truncCoeffFn_apply a c (pow_ne_zero _ hp.ne_zero), coef_prime_pow a c hp, Nat.pow_div hji
      hp.pos,
    coeffFn_apply a (pow_ne_zero _ hp.ne_zero)]

/-- **The depletion identity**: `∑_{d ∣ R} e(d) [d ∣ m] a(m/d) = [gcd(m, D) = 1] a(m)` for
`m ≠ 0`, when `a` is multiplicative with the recurrence `hrec`, the primes of `R` divide `D`, and
at each `p ∣ D`: `v_p(R) ≤ 2`, `v_p(R) = 0 → a(p) = c(p) = 0`, `v_p(R) = 1 → c(p) = 0`. -/
theorem sum_coef_mul_eq (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∀ j : ℕ, a (p ^ (j + 2)) = a p * a (p ^ (j + 1)) - c p * a (p ^ j))
    {R D : ℕ} (hR0 : R ≠ 0) (hRD : ∀ p : ℕ, p.Prime → p ∣ R → p ∣ D)
    (hloc : ∀ p : ℕ, p.Prime → p ∣ D → R.factorization p ≤ 2 ∧
      (R.factorization p = 0 → a p = 0 ∧ c p = 0) ∧ (R.factorization p = 1 → c p = 0))
    {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ R.divisors, coef a c R d * (if d ∣ m then a (m / d) else 0) =
      if Nat.Coprime m D then a m else 0 := by
  have key : truncCoeffFn a c R * coeffFn a = coprimeCoeffFn a D := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((isMultiplicative_truncCoeffFn R).mul (isMultiplicative_coeffFn ha1 hmul)) _
      (isMultiplicative_coprimeCoeffFn ha1 hmul D)).mpr fun p i hp => ?_
    rw [truncCoeffFn_mul_coeffFn_prime_pow hp, coprimeCoeffFn_apply a (pow_ne_zero _ hp.ne_zero)]
    have hdvdR (j : ℕ) : p ^ j ∣ R ↔ j ≤ R.factorization p :=
      hp.pow_dvd_iff_le_factorization hR0
    have hd1 : p ∣ R ↔ 1 ≤ R.factorization p := by rw [← hdvdR 1, pow_one]
    by_cases hpD : p ∣ D
    · obtain ⟨hv2, hv0, hv1⟩ := hloc p hp hpD
      have hcop (i : ℕ) (hi : i ≠ 0) : ¬ Nat.Coprime (p ^ i) D := by
        rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi)]
        exact fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h dvd_rfl hpD)
      rcases i with _ | _ | n
      · simp [localCoeff, ha1]
      · rw [ite_eq_right (hcop 1 one_ne_zero), Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, one_dvd, ite_true, localCoeff, Nat.sub_zero, pow_one, Nat.sub_self,
            ha1, hd1]
        by_cases hv : R.factorization p = 0
        · simp [hv, (hv0 hv).1]
        · simp [show 1 ≤ R.factorization p by omega]
      · rw [ite_eq_right (hcop (n + 2) (by omega)), Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_range_succ']
        have hz : ∀ j ∈ Finset.range n, (if p ^ (j + 1 + 1 + 1) ∣ R then
            localCoeff a c p (j + 1 + 1 + 1) else 0) * a (p ^ (n + 2 - (j + 1 + 1 + 1))) = 0 := by
          intro j _
          simp [localCoeff]
        rw [Finset.sum_eq_zero hz, zero_add]
        simp only [pow_zero, one_dvd, ite_true, localCoeff, Nat.sub_zero, zero_add, one_ne_zero,
          ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show n + 2 - (1 + 1) = n by omega,
          show n + 2 - 1 = n + 1 by omega, show (1 + 1 : ℕ) = 2 by rfl, pow_one]
        rw [hrec p hp n]
        simp only [hd1, hdvdR 2]
        rcases (show R.factorization p = 0 ∨ R.factorization p = 1 ∨ R.factorization p = 2 by
          omega) with hv | hv | hv
        · simp only [hv, (hv0 hv).1, (hv0 hv).2]; norm_num
        · simp only [hv, hv1 hv]; norm_num
        · simp only [hv]; norm_num; ring
    · have hpR : ¬ p ∣ R := fun h => hpD (hRD p hp h)
      rw [ite_eq_left (Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpD)),
        Finset.sum_eq_single 0]
      · simp [localCoeff]
      · intro j _ hj
        rw [ite_eq_right (fun h => hpR ((dvd_pow_self p hj).trans h)), zero_mul]
      · intro h; simp at h
  have hm' := congrArg (fun f : ArithmeticFunction ℂ => f m) key
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun x y => truncCoeffFn a c R x * coeffFn a y),
    coprimeCoeffFn_apply a hm] at hm'
  rw [← hm']
  rw [← Finset.sum_filter_add_sum_filter_not R.divisors (· ∣ m),
    ← Finset.sum_filter_add_sum_filter_not m.divisors (· ∣ R)]
  have h1 : ∑ d ∈ R.divisors with ¬ d ∣ m, coef a c R d * (if d ∣ m then a (m / d) else 0) = 0 :=
    Finset.sum_eq_zero fun d hd => by rw [ite_eq_right (Finset.mem_filter.mp hd).2, mul_zero]
  have h2 : ∑ d ∈ m.divisors with ¬ d ∣ R, truncCoeffFn a c R d * coeffFn a (m / d) = 0 :=
    Finset.sum_eq_zero fun d hd => by
      have hd' := Finset.mem_filter.mp hd
      rw [truncCoeffFn_apply a c (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd'.1)), coef, ite_eq_right
          hd'.2,
        zero_mul]
  rw [h1, h2, add_zero, add_zero]
  have hset : R.divisors.filter (· ∣ m) = m.divisors.filter (· ∣ R) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    tauto
  rw [hset]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_filter.mp hd
  have hdm := Nat.dvd_of_mem_divisors hd'.1
  rw [ite_eq_left hdm, truncCoeffFn_apply a c (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd'.1)),
    coeffFn_apply a (by
      intro h0
      exact hm (Nat.eq_zero_of_dvd_of_div_eq_zero hdm h0))]


end AnalyticRankExpDecay.RootNumber

end
