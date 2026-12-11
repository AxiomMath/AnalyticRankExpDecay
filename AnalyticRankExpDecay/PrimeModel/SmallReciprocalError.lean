module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.TypeStar

/-!
# The small reciprocal relative error

Let `S = S_f` be the bad primes of `f`, `y ≥ 5`, `σ ≥ 1/2` and `ξ` an allowed state. The small
reciprocal polynomial `M_y` is the truncation to `Ω(d) ≤ n_y` of the finite Euler product
`Q_{≤y} = ∏_{p ≤ y, p ∉ S} Q_{f,p}(ξ_p p^{-σ})`. Writing `c(n) = μ_f^{(S)}(n) n^{-σ} ξ(n)`, a
multiplicative function, `Q_{≤y} = ∑_{d ∣ N} c(d)` with `N = ∏_{p ≤ y, p ∉ S} p²`, and the omitted
terms are controlled by Rankin's trick with the weight `2^{Ω(n)} |c(n)|`, giving an error that
decays exponentially in `n_y` once `n_y ≥ 128 √y`.

## Main results

* `fixedReciprocal_eq_inv_fixedEulerFactor`: the fixed reciprocal `E_S(σ)` is `L_S(σ)⁻¹`.
* `small_reciprocal_relative_error`: `|M_y / Q_{≤y} - 1| ≤ ½ e^{-(log 2 - 9/64) n_y}`.

## References

* R. A. Rankin, *The difference between consecutive prime numbers*, J. London Math. Soc. 13
  (1938), 242–247.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- For a finite set `S` of primes, prescribed states `η_p ∈ {-1, 0, 1}` for `p ∈ S`, and real
`σ > 0`, `(E_S(σ) : ℂ) = L_S(σ)⁻¹`. -/
theorem fixedReciprocal_eq_inv_fixedEulerFactor (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (σ : ℝ) (hσ : 0 < σ) :
    ((fixedReciprocal f S eta σ : ℝ) : ℂ) = (fixedEulerFactor f S eta (σ : ℂ))⁻¹ := by
  unfold fixedReciprocal
  -- At every `p ∈ S` the local factor is a positive real (`reciprocalLocalPolynomial_eval_pos`).
  have hreal (p : ℕ) (hpS : p ∈ S) : ∃ r : ℝ, 0 < r ∧
      (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-(σ : ℂ))) = (r : ℂ) :=
    reciprocalLocalPolynomial_eval_pos hRP f (hS p hpS) hσ (heta p hpS)
  let r : ℕ → ℝ := fun p => if hpS : p ∈ S then Classical.choose (hreal p hpS) else 1
  have hr (p : ℕ) (hpS : p ∈ S) : 0 < r p ∧
      (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-(σ : ℂ))) = (r p : ℂ) := by
    simpa only [r, dite_eq_left hpS] using Classical.choose_spec (hreal p hpS)
  -- `L_S(σ)⁻¹ = ∏_p Q_{f,p}(η_p p^{-σ})`, a product of positive reals, hence a real number.
  have hzinv : ∃ w : ℝ, (fixedEulerFactor f S eta (σ : ℂ))⁻¹ = (w : ℂ) := by
    refine ⟨∏ p ∈ S, r p, ?_⟩
    unfold fixedEulerFactor
    calc
      (∏ p ∈ S, ((reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-(σ : ℂ))))⁻¹)⁻¹
          = ∏ p ∈ S, (reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-(σ : ℂ))) := by
            rw [Finset.prod_inv_distrib]
            simp
      _ = ∏ p ∈ S, (r p : ℂ) := by
            apply Finset.prod_congr rfl
            intro p hpS
            exact (hr p hpS).2
      _ = ((∏ p ∈ S, r p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_prod S (fun p => r p)]
  rcases hzinv with ⟨w, hw⟩
  rw [hw]
  simp

/-! ### The multiplicative function `c` and the divisor-sum form of `Q_{≤y}` -/

section SmallReciprocal

open ArithmeticFunction

variable (f : HolomorphicNewform)

private theorem reciprocalCoeff_badPrimes_mul {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0)
    (hn : n ≠ 0) : reciprocalCoeff f (badPrimes f) (m * n) =
      reciprocalCoeff f (badPrimes f) m * reciprocalCoeff f (badPrimes f) n := by
  classical
  unfold reciprocalCoeff
  by_cases hS : ∃ p ∈ badPrimes f, p ∣ m * n
  · obtain ⟨p, hpS, hpd⟩ := hS
    have hp := f.prime_of_mem_badPrimes hpS
    rw [ite_eq_left (Or.inr ⟨p, hpS, hpd⟩)]
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
    · have h' : m = 0 ∨ ∃ q ∈ badPrimes f, q ∣ m := Or.inr ⟨p, hpS, h⟩
      rw [ite_eq_left h', zero_mul]
    · have h' : n = 0 ∨ ∃ q ∈ badPrimes f, q ∣ n := Or.inr ⟨p, hpS, h⟩
      rw [ite_eq_left h', mul_zero]
  · have hmS : ¬ (m = 0 ∨ ∃ p ∈ badPrimes f, p ∣ m) := by
      rintro (h | ⟨p, hp, hd⟩)
      · exact hm h
      · exact hS ⟨p, hp, dvd_mul_of_dvd_left hd n⟩
    have hnS : ¬ (n = 0 ∨ ∃ p ∈ badPrimes f, p ∣ n) := by
      rintro (h | ⟨p, hp, hd⟩)
      · exact hn h
      · exact hS ⟨p, hp, dvd_mul_of_dvd_right hd m⟩
    have hmnS : ¬ (m * n = 0 ∨ ∃ p ∈ badPrimes f, p ∣ m * n) := by
      rintro (h | h)
      · exact mul_ne_zero hm hn h
      · exact hS h
    rw [ite_eq_right hmnS, ite_eq_right hmS, ite_eq_right hnS, Nat.Coprime.primeFactors_mul hmn,
      Finset.prod_union hmn.disjoint_primeFactors]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have hz : n.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpn
        have hpm := Nat.dvd_of_mem_primeFactors hp
        have h1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpm hmn) hpn
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' h1
      rw [Nat.factorization_mul_apply_of_coprime hmn, hz, add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      have hz : m.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpm
        have hpn := Nat.dvd_of_mem_primeFactors hp
        have h1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpm hmn) hpn
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' h1
      rw [Nat.factorization_mul_apply_of_coprime hmn, hz, zero_add]

private theorem reciprocalCoeff_badPrimes_one : reciprocalCoeff f (badPrimes f) 1 = 1 := by
  classical
  unfold reciprocalCoeff
  have h : ¬ ((1 : ℕ) = 0 ∨ ∃ p ∈ badPrimes f, p ∣ 1) := by
    rintro (h | ⟨p, hp, hd⟩)
    · exact one_ne_zero h
    · exact (f.prime_of_mem_badPrimes hp).one_lt.ne' (Nat.dvd_one.mp hd)
  rw [ite_eq_right h]
  simp

private theorem reciprocalCoeff_badPrimes_prime_pow {p : ℕ} (hp : p.Prime) (hpS : p ∉ badPrimes f)
    (k : ℕ) : reciprocalCoeff f (badPrimes f) (p ^ k) = reciprocalLocalCoeff f p k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, reciprocalCoeff_badPrimes_one]
    rfl
  unfold reciprocalCoeff
  have h : ¬ (p ^ k = 0 ∨ ∃ q ∈ badPrimes f, q ∣ p ^ k) := by
    rintro (h | ⟨q, hq, hd⟩)
    · exact pow_ne_zero k hp.ne_zero h
    · have hq' := f.prime_of_mem_badPrimes hq
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow hd)
      exact hpS (this ▸ hq)
  rw [ite_eq_right h, Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

open scoped Classical in
/-- `c(n) = μ_f^{(S)}(n) n^{-σ} ξ(n)`, as an arithmetic function. -/
private noncomputable def reciprocalTerm (σ : ℝ) (ξ : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => reciprocalCoeff f (badPrimes f) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      multiplicativeState ξ n, by simp [reciprocalCoeff]⟩

private theorem reciprocalTerm_apply (σ : ℝ) (ξ : ℕ → ℂ) (n : ℕ) :
    reciprocalTerm f σ ξ n = reciprocalCoeff f (badPrimes f) n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      multiplicativeState ξ n := rfl

private theorem reciprocalTerm_isMultiplicative (σ : ℝ)
    (ξ : ℕ → ℂ) : (reciprocalTerm f σ ξ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [reciprocalTerm_apply, reciprocalCoeff_badPrimes_one, multiplicativeState_one]
    simp
  · intro m n hm hn hmn
    rw [reciprocalTerm_apply, reciprocalTerm_apply, reciprocalTerm_apply,
      reciprocalCoeff_badPrimes_mul f hmn hm hn, multiplicativeState_mul ξ hm hn,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast
    ring

private theorem reciprocalTerm_prime_pow (σ : ℝ) (ξ : ℕ → ℂ) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes f) (k : ℕ) :
    reciprocalTerm f σ ξ (p ^ k) = reciprocalLocalCoeff f p k * ((((p : ℝ) ^ (-σ) : ℝ) : ℂ)) ^ k *
      ξ p ^ k := by
  rw [reciprocalTerm_apply, reciprocalCoeff_badPrimes_prime_pow f hp hpS,
    multiplicativeState_prime_pow ξ hp, Nat.cast_pow,
    ← Real.rpow_pow_comm (Nat.cast_nonneg _)]
  push_cast
  ring

/-- The weight `w(n) = 2^{Ω(n)} ‖c(n)‖`. -/
private noncomputable def reciprocalWeight (σ : ℝ) (ξ : ℕ → ℂ) : ArithmeticFunction ℝ :=
  ⟨fun n => (2 : ℝ) ^ totalPrimeDegree n * ‖reciprocalTerm f σ ξ n‖, by simp⟩

private theorem reciprocalWeight_apply (σ : ℝ) (ξ : ℕ → ℂ) (n : ℕ) :
    reciprocalWeight f σ ξ n = (2 : ℝ) ^ totalPrimeDegree n * ‖reciprocalTerm f σ ξ n‖ := rfl

private theorem reciprocalWeight_isMultiplicative (σ : ℝ)
    (ξ : ℕ → ℂ) : (reciprocalWeight f σ ξ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [reciprocalWeight_apply, (reciprocalTerm_isMultiplicative f σ ξ).map_one]
    simp [totalPrimeDegree]
  · intro m n hm hn hmn
    rw [reciprocalWeight_apply, reciprocalWeight_apply, reciprocalWeight_apply,
      (reciprocalTerm_isMultiplicative f σ ξ).map_mul_of_coprime hmn,
      totalPrimeDegree_mul hm hn, norm_mul, pow_add]
    ring

/-- For a multiplicative `F`, `∑_{d ∣ ∏_{p ∈ P} p²} F(d) = ∏_{p ∈ P} (F 1 + F p + F p²)`. -/
private theorem sum_divisors_prod_sq {R : Type*} [CommSemiring R]
    {F : ArithmeticFunction R} (hF : F.IsMultiplicative) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ (∏ p ∈ P, p ^ 2).divisors, F d) =
      ∏ p ∈ P, ∑ k ∈ Finset.range 3, F (p ^ k) := by
  have hmul : (F * (ArithmeticFunction.zeta : ArithmeticFunction R)).IsMultiplicative :=
    hF.mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply, hmul.map_prod (fun p => p ^ 2) P]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (hP p hp)]
  · intro p hp q hq hpq
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)

private theorem le_pow_totalPrimeDegree {n B : ℕ} (hn : n ≠ 0) (hB : ∀ p ∈ n.primeFactors, p ≤ B) :
    n ≤ B ^ totalPrimeDegree n := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold totalPrimeDegree
  rw [Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro p hp
  exact Nat.pow_le_pow_left (hB p (by simpa using hp)) _

private theorem reciprocalLocalCoeff_eq_zero (p k : ℕ)
    (hk : 3 ≤ k) : reciprocalLocalCoeff f p k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rfl

private theorem prod_sq_ne_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p ^ 2) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero 2 (hP p hp).ne_zero

/-- `M_y = ∑_{d ∣ N, Ω(d) ≤ n_y} c(d)`. -/
private theorem smallReciprocal_eval_eq_sum (σ y : ℝ) (ny : ℕ) (ξ : ℕ → ℂ) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y) :
    finitePolynomialEval (smallReciprocal f (badPrimes f) σ y ny) (multiplicativeState ξ) =
      ∑ d ∈ (∏ p ∈ P, p ^ 2).divisors.filter (fun d => totalPrimeDegree d ≤ ny),
        reciprocalTerm f σ ξ d := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).mp hp).1
  have hN := prod_sq_ne_zero P hPp
  unfold smallReciprocal
  rw [finitePolynomialEval_sum_single]
  refine (Finset.sum_congr rfl (fun n _ => (reciprocalTerm_apply f σ ξ n).symm)).trans ?_
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdN, -⟩, hdeg⟩ := hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hN (Nat.eq_zero_of_zero_dvd hdN)
    have hprime : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ P := by
      intro p hp hpd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp (hpd.trans hdN)
      have hq' := hPp q hq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow hpq)
      exact this ▸ hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, hdeg⟩
    · apply Nat.lt_succ_of_le
      calc d ≤ (max 1 ⌊y⌋₊) ^ totalPrimeDegree d := by
            apply le_pow_totalPrimeDegree hd0
            intro p hp
            have hpP := hprime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
            have hpy := ((hP p).mp hpP).2.2
            exact le_trans (Nat.le_floor hpy) (le_max_right _ _)
        _ ≤ (max 1 ⌊y⌋₊) ^ ny :=
            Nat.pow_le_pow_right (lt_of_lt_of_le one_pos (le_max_left _ _)) hdeg
    · intro p hp hpd
      have := (hP p).mp (hprime p hp hpd)
      exact ⟨this.2.1, this.2.2⟩
  · intro n hnF hnD
    by_contra hc
    rw [Finset.mem_filter, Finset.mem_range] at hnF
    obtain ⟨-, hnp, hdeg⟩ := hnF
    have hrc : reciprocalCoeff f (badPrimes f) n ≠ 0 := by
      intro h
      apply hc
      rw [reciprocalTerm_apply, h]
      ring
    unfold reciprocalCoeff at hrc
    split_ifs at hrc with hcond
    · exact hrc rfl
    have hn0 : n ≠ 0 := fun h => hcond (Or.inl h)
    have hexp : ∀ p ∈ n.primeFactors, n.factorization p ≤ 2 := by
      intro p hp
      by_contra hk
      exact Finset.prod_ne_zero_iff.mp hrc p hp (reciprocalLocalCoeff_eq_zero f p _ (by omega))
    apply hnD
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hN⟩, hdeg⟩
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          rfl
      _ ∣ ∏ p ∈ n.primeFactors, p ^ 2 :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hexp p hp)
      _ ∣ ∏ p ∈ P, p ^ 2 := by
          apply Finset.prod_dvd_prod_of_subset
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          obtain ⟨h1, h2⟩ := hnp p hpp (Nat.dvd_of_mem_primeFactors hp)
          exact (hP p).mpr ⟨hpp, h1, h2⟩

/-- The local factor at a prime `p ∉ S` is `c(1) + c(p) + c(p²)`. -/
private theorem reciprocalLocalPolynomial_eval_eq_sum (σ : ℝ) (ξ : ℕ → ℂ) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ badPrimes f) :
    (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-(σ : ℂ))) =
      ∑ k ∈ Finset.range 3, reciprocalTerm f σ ξ (p ^ k) := by
  have hcp : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  rw [reciprocalLocalPolynomial_eval_expand,
    ite_eq_right (f.not_dvd_level_of_not_mem_badPrimes hp hpS), hcp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    reciprocalTerm_prime_pow f σ ξ hp hpS]
  simp only [reciprocalLocalCoeff]
  ring

/-- `Q_{≤y}` as a product over any finset `P` of the primes `p ∉ S`, `p ≤ y`. -/
private theorem smallReciprocalProduct_eq_prod (σ y : ℝ) (ξ : ℕ → ℂ) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y) :
    smallReciprocalProduct f (badPrimes f) ξ (σ : ℂ) y =
      ∏ p ∈ P, (reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-(σ : ℂ))) := by
  unfold smallReciprocalProduct
  have hset : (Finset.range (⌊y⌋₊ + 1)).filter
      (fun p => p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y) = P := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, hP p]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩
  rw [hset]

/-- `Q_{≤y} = ∑_{d ∣ N} c(d)`. -/
private theorem smallReciprocalProduct_eq_sum (σ y : ℝ) (ξ : ℕ → ℂ) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y) :
    smallReciprocalProduct f (badPrimes f) ξ (σ : ℂ) y =
      ∑ d ∈ (∏ p ∈ P, p ^ 2).divisors, reciprocalTerm f σ ξ d := by
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).mp hp).1
  rw [sum_divisors_prod_sq (reciprocalTerm_isMultiplicative f σ ξ) P hPp,
    smallReciprocalProduct_eq_prod f σ y ξ P hP]
  apply Finset.prod_congr rfl
  intro p hp
  exact reciprocalLocalPolynomial_eval_eq_sum f σ ξ (hPp p hp) ((hP p).mp hp).2.1

/-- `∑_{1 ≤ n ≤ m} n^{-1/2} ≤ 2 √m`. -/
private theorem sum_rpow_neg_half_le (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, ((n : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    set t := Real.sqrt ((m + 1 : ℕ) : ℝ) with ht
    set u := Real.sqrt (m : ℝ) with hu
    have ht0 : 0 < t := Real.sqrt_pos.mpr hm1
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have htt : t ^ 2 = (m : ℝ) + 1 := by
      rw [ht, Real.sq_sqrt hm1.le]; push_cast; ring
    have huu : u ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hterm : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / t := by
      rw [Real.rpow_neg hm1.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hterm]
    have key : 1 / t ≤ 2 * t - 2 * u := by
      rw [div_le_iff₀ ht0]
      nlinarith [sq_nonneg (t - u)]
    linarith

private theorem exp_neg_five_mul_le_one_sub_sq {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 3 / 5) :
    Real.exp (-(5 * v)) ≤ (1 - v) ^ 2 := by
  have h1 : (1 + v) ^ 5 ≤ Real.exp (5 * v) := by
    have := Real.add_one_le_exp v
    calc (1 + v) ^ 5 ≤ Real.exp v ^ 5 := by
          apply pow_le_pow_left₀ (by linarith); linarith
      _ = Real.exp (5 * v) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : 1 ≤ (1 - v) ^ 2 * (1 + v) ^ 5 := by
    nlinarith [mul_nonneg hv0 (by linarith : (0 : ℝ) ≤ 3 / 5 - v), sq_nonneg v,
      pow_nonneg hv0 3, pow_nonneg hv0 4, pow_nonneg hv0 5, pow_nonneg hv0 6, pow_nonneg hv0 7]
  rw [Real.exp_neg]
  have hpos : 0 < (1 + v) ^ 5 := by positivity
  calc (Real.exp (5 * v))⁻¹ ≤ ((1 + v) ^ 5)⁻¹ := inv_anti₀ hpos h1
    _ ≤ (1 - v) ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        linarith


end SmallReciprocal

/-- If `y ≥ 5`, `σ ≥ 1/2`, and `n_y ≥ 128 √y`, then in every allowed state `ξ`
(`ξ_p ∈ {-1, 0, 1}` at the primes outside `S = S_f`),
`|M_y / Q_{≤y} - 1| ≤ ½ e^{-(log 2 - 9/64) n_y}`, where `M_y` is the small reciprocal polynomial
evaluated at the multiplicative state of `ξ` and `Q_{≤y}` the small reciprocal Euler product at `σ`.
-/
theorem small_reciprocal_relative_error (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, p.Prime → p ∉ badPrimes f → ξ p ∈ ({-1, 0, 1} : Set ℂ))
    (y σ : ℝ) (ny : ℕ) (hy : 5 ≤ y) (hσ : 1 / 2 ≤ σ) (hny : 128 * Real.sqrt y ≤ (ny : ℝ)) :
    ‖finitePolynomialEval (smallReciprocal f (badPrimes f) σ y ny) (multiplicativeState ξ) /
        smallReciprocalProduct f (badPrimes f) ξ (σ : ℂ) y - 1‖ ≤
      1 / 2 * Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) := by
  classical
  set P : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter
    (fun p => p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y) with hPdef
  have hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∉ badPrimes f ∧ (p : ℝ) ≤ y := by
    intro p
    rw [hPdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩⟩
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).mp hp).1
  set N : ℕ := ∏ p ∈ P, p ^ 2 with hN
  set c := reciprocalTerm f σ ξ with hc
  set M := finitePolynomialEval (smallReciprocal f (badPrimes f) σ y ny)
    (multiplicativeState ξ) with hMdef
  set Q := smallReciprocalProduct f (badPrimes f) ξ (σ : ℂ) y with hQdef
  have hM : M = ∑ d ∈ N.divisors.filter (fun d => totalPrimeDegree d ≤ ny), c d :=
    smallReciprocal_eval_eq_sum f σ y ny ξ P hP
  have hQ : Q = ∑ d ∈ N.divisors, c d := smallReciprocalProduct_eq_sum f σ y ξ P hP
  -- Per-prime data.
  set v : ℕ → ℝ := fun p => (p : ℝ) ^ (-(1 / 2 : ℝ)) with hvdef
  set A : ℝ := ∑ p ∈ P, v p with hAdef
  have hp3 : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    obtain ⟨hpp, hpS, -⟩ := (hP p).mp hp
    have h2 := hpp.two_le
    have hne : p ≠ 2 := fun h => hpS (h ▸ f.two_mem_badPrimes)
    omega
  have hv0 : ∀ p, 0 ≤ v p := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hv35 : ∀ p ∈ P, v p ≤ 3 / 5 := by
    intro p hp
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3 p hp
    have hsq : v p ^ 2 = (p : ℝ)⁻¹ := by
      rw [hvdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num [Real.rpow_neg_one]
    have hle : (p : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp3'
    nlinarith [hv0 p]
  have hu : ∀ p ∈ P, (p : ℝ) ^ (-σ) ≤ v p := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).one_lt.le
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hu0 : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-σ) := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hξ1 : ∀ p ∈ P, ‖ξ p‖ ≤ 1 := by
    intro p hp
    obtain ⟨hpp, hpS, -⟩ := (hP p).mp hp
    have hmem := hξ p hpp hpS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> simp [h]
  have hlam : ∀ p ∈ P, ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ ≤ 2 := by
    intro p hp
    rw [← satakeAlpha_add_satakeBeta_eq]
    have := hRP.norm_satake_le_one f p (hPp p hp)
    calc ‖satakeAlpha f p + satakeBeta f p‖ ≤ ‖satakeAlpha f p‖ + ‖satakeBeta f p‖ :=
          norm_add_le _ _
      _ ≤ 2 := by linarith [this.1, this.2]
  -- The weighted sum `∑_{d ∣ N} 2^{Ω(d)} |c(d)| ≤ e^{4A}`.
  have hW : (∑ d ∈ N.divisors, reciprocalWeight f σ ξ d) ≤ Real.exp (4 * A) := by
    rw [sum_divisors_prod_sq (reciprocalWeight_isMultiplicative f σ ξ) P hPp, hAdef, Finset.mul_sum,
      Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      exact Finset.sum_nonneg fun k _ => by rw [reciprocalWeight_apply]; positivity
    · intro p hp
      obtain ⟨hpp, hpS, -⟩ := (hP p).mp hp
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        reciprocalWeight_apply, totalPrimeDegree_prime_pow hpp,
          reciprocalTerm_prime_pow f σ ξ hpp hpS]
      simp only [reciprocalLocalCoeff, norm_mul, norm_pow, norm_neg, pow_zero, pow_one,
        norm_one, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hu0 p)]
      have h1 := hlam p hp
      have h2 := hξ1 p hp
      have h3 := hu p hp
      have h4 := hu0 p
      have h5 := hv0 p
      have hb1 : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ * (p : ℝ) ^ (-σ) * ‖ξ p‖ ≤ 2 * v p := by
        calc ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ * (p : ℝ) ^ (-σ) * ‖ξ p‖
            ≤ 2 * v p * 1 := by
              apply mul_le_mul (mul_le_mul h1 h3 h4 (by norm_num)) h2 (norm_nonneg _)
                (by positivity)
          _ = 2 * v p := by ring
      have hb2 : ((p : ℝ) ^ (-σ)) ^ 2 * ‖ξ p‖ ^ 2 ≤ v p ^ 2 := by
        have : ((p : ℝ) ^ (-σ)) ^ 2 ≤ v p ^ 2 := pow_le_pow_left₀ h4 h3 2
        have h6 : ‖ξ p‖ ^ 2 ≤ 1 := by
          have := norm_nonneg (ξ p)
          nlinarith
        nlinarith [sq_nonneg ((p : ℝ) ^ (-σ)), sq_nonneg ‖ξ p‖]
      have hexp : (1 + 2 * v p) ^ 2 ≤ Real.exp (4 * v p) := by
        have := Real.add_one_le_exp (2 * v p)
        calc (1 + 2 * v p) ^ 2 ≤ Real.exp (2 * v p) ^ 2 := by
              apply pow_le_pow_left₀ (by linarith); linarith
          _ = Real.exp (4 * v p) := by rw [← Real.exp_nat_mul]; ring_nf
      have hnorm : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ =
          |normalizedHeckeCoeff f p| := Complex.norm_real _
      rw [hnorm] at hb1
      nlinarith [hb1, hb2, hexp]
  -- The tail `‖Q - M‖ ≤ e^{4A} / 2^{n_y+1}`.
  have hdiff : Q - M = ∑ d ∈ N.divisors.filter (fun d => ¬ totalPrimeDegree d ≤ ny), c d := by
    rw [hQ, hM, ← Finset.sum_filter_add_sum_filter_not N.divisors
      (fun d => totalPrimeDegree d ≤ ny)]
    ring
  have htail : ‖Q - M‖ ≤ Real.exp (4 * A) / 2 ^ (ny + 1) := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hpos : (0 : ℝ) < 2 ^ (ny + 1) := by positivity
    calc (∑ d ∈ N.divisors.filter (fun d => ¬ totalPrimeDegree d ≤ ny), ‖c d‖)
        ≤ ∑ d ∈ N.divisors.filter (fun d => ¬ totalPrimeDegree d ≤ ny),
            reciprocalWeight f σ ξ d / 2 ^ (ny + 1) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_filter] at hd
          rw [le_div_iff₀ hpos, reciprocalWeight_apply, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ∑ d ∈ N.divisors, reciprocalWeight f σ ξ d / 2 ^ (ny + 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro d _ _
          rw [reciprocalWeight_apply]
          positivity
      _ = (∑ d ∈ N.divisors, reciprocalWeight f σ ξ d) / 2 ^ (ny + 1) := by rw [Finset.sum_div]
      _ ≤ Real.exp (4 * A) / 2 ^ (ny + 1) := div_le_div_of_nonneg_right hW hpos.le
  -- The lower bound `‖Q‖ ≥ e^{-5A}`.
  have hQlow : Real.exp (-(5 * A)) ≤ ‖Q‖ := by
    rw [hQdef, smallReciprocalProduct_eq_prod f σ y ξ P hP, norm_prod, hAdef, Finset.mul_sum,
      ← Finset.sum_neg_distrib,
      Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _; positivity
    · intro p hp
      have hpp := hPp p hp
      set x : ℂ := ξ p * (p : ℂ) ^ (-(σ : ℂ)) with hx
      have hxn : ‖x‖ ≤ v p := by
        rw [hx, norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos]
        simp only [Complex.neg_re, Complex.ofReal_re]
        calc ‖ξ p‖ * (p : ℝ) ^ (-σ) ≤ 1 * v p :=
              mul_le_mul (hξ1 p hp) (hu p hp) (hu0 p) zero_le_one
          _ = v p := one_mul _
      have hfac : ∀ γ : ℂ, ‖γ‖ ≤ 1 → 1 - v p ≤ ‖1 - γ * x‖ := by
        intro γ hγ
        have h1 : ‖γ * x‖ ≤ v p := by
          rw [norm_mul]
          nlinarith [norm_nonneg γ, norm_nonneg x]
        have := norm_sub_norm_le (1 : ℂ) (γ * x)
        rw [norm_one] at this
        linarith
      have hα := hfac _ (hRP.norm_satake_le_one f p hpp).1
      have hβ := hfac _ (hRP.norm_satake_le_one f p hpp).2
      rw [reciprocalLocalPolynomial_eval_eq_satake, norm_mul]
      have hv1 : 0 ≤ 1 - v p := by linarith [hv35 p hp]
      calc Real.exp (-(5 * v p)) ≤ (1 - v p) ^ 2 :=
            exp_neg_five_mul_le_one_sub_sq (hv0 p) (hv35 p hp)
        _ = (1 - v p) * (1 - v p) := by ring
        _ ≤ ‖1 - satakeAlpha f p * x‖ * ‖1 - satakeBeta f p * x‖ :=
            mul_le_mul hα hβ hv1 (norm_nonneg _)
  have hQpos : 0 < ‖Q‖ := lt_of_lt_of_le (Real.exp_pos _) hQlow
  have hQ0 : Q ≠ 0 := norm_pos_iff.mp hQpos
  -- `A ≤ 2 √y`.
  have hA : A ≤ 2 * Real.sqrt y := by
    calc A ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [hAdef]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_Icc]
            exact ⟨(hPp p hp).one_lt.le, Nat.le_floor ((hP p).mp hp).2.2⟩
          · intro n _ _
            exact hv0 n
      _ ≤ 2 * Real.sqrt (⌊y⌋₊ : ℝ) := sum_rpow_neg_half_le _
      _ ≤ 2 * Real.sqrt y := by
          have := Real.sqrt_le_sqrt (Nat.floor_le (show 0 ≤ y by linarith))
          linarith
  have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  -- Assemble.
  have h2 : (2 : ℝ) ^ ny = Real.exp (ny * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun p _ => hv0 p
  calc ‖M / Q - 1‖ = ‖Q - M‖ / ‖Q‖ := by
        rw [div_sub_one hQ0, norm_div, norm_sub_rev]
    _ ≤ (Real.exp (4 * A) / 2 ^ (ny + 1)) / Real.exp (-(5 * A)) :=
        div_le_div₀ (by positivity) htail (Real.exp_pos _) hQlow
    _ = 1 / 2 * Real.exp (9 * A - ny * Real.log 2) := by
        rw [Real.exp_sub, ← h2, Real.exp_neg, pow_succ]
        have : Real.exp (9 * A) = Real.exp (4 * A) * Real.exp (5 * A) := by
          rw [← Real.exp_add]; ring_nf
        rw [this]
        field_simp
    _ ≤ 1 / 2 * Real.exp (-(Real.log 2 - 9 / 64) * (ny : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        nlinarith


end AnalyticRankExpDecay
