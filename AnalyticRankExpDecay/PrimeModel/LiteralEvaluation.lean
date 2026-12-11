module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import Mathlib.Tactic.TypeStar

/-!
# Evaluation of literal polynomials at multiplicative states

A literal polynomial is a finitely supported sequence `A : ℕ →₀ ℂ`, evaluated at `ξ : ℕ → ℂ` as
`A(ξ) = ∑_n A(n) ξ(n)` (`finitePolynomialEval`). This file collects the elementary rules used
throughout the prime model: evaluation is additive and homogeneous, the multiplicative state
`ξ(n) = ∏_p ξ_p^{v_p(n)}` is `1` at `0` and `ξ_p` at a prime `p`, real coefficients at real
states give real values, and at a multiplicative state the literal power, Taylor polynomial and
ordered convolution product evaluate to the corresponding power, Taylor sum and product.

## Main results

* `finitePolynomialEval_add`, `finitePolynomialEval_smul`, `finitePolynomialEval_finsetSum`,
  `finitePolynomialEval_single`: linearity of evaluation.
* `multiplicativeState_apply_zero`, `multiplicativeState_apply_prime`: `ξ(0) = 1` and `ξ(p) = ξ_p`.
* `finitePolynomialEval_im_eq_zero`: real coefficients at a real state give a real value.
* `totalPrimeDegree_mul`: `Ω(mn) = Ω(m) + Ω(n)`.
* `finitePolynomialEval_literalTaylor`, `finitePolynomialEval_dirichletConvolutionProd`: the literal
  Taylor polynomial and convolution product evaluate to the Taylor sum and the product.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Linearity of evaluation -/

theorem finitePolynomialEval_eq_sum (A : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval A ξ = A.sum fun n c => c * ξ n := rfl

theorem finitePolynomialEval_single (n : ℕ) (c : ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (Finsupp.single n c) ξ = c * ξ n := by
  simp only [finitePolynomialEval_eq_sum]
  exact Finsupp.sum_single_index (zero_mul _)

theorem finitePolynomialEval_add (A B : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (A + B) ξ = finitePolynomialEval A ξ + finitePolynomialEval B ξ := by
  simp only [finitePolynomialEval_eq_sum]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem finitePolynomialEval_smul (c : ℂ) (A : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (c • A) ξ = c * finitePolynomialEval A ξ := by
  simp only [finitePolynomialEval_eq_sum]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

theorem finitePolynomialEval_neg (A : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (-A) ξ = -finitePolynomialEval A ξ := by
  rw [← neg_one_smul ℂ A, finitePolynomialEval_smul]
  ring

theorem finitePolynomialEval_finsetSum {ι : Type*} (s : Finset ι) (F : ι → ℕ →₀ ℂ)
    (ξ : ℕ → ℂ) :
    finitePolynomialEval (∑ i ∈ s, F i) ξ = ∑ i ∈ s, finitePolynomialEval (F i) ξ := by
  classical
  simp only [finitePolynomialEval_eq_sum]
  exact (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem finitePolynomialEval_sum_single (F : Finset ℕ) (b ξ : ℕ → ℂ) :
    finitePolynomialEval (∑ n ∈ F, Finsupp.single n (b n)) ξ = ∑ n ∈ F, b n * ξ n := by
  rw [finitePolynomialEval_finsetSum]
  exact Finset.sum_congr rfl fun n _ => finitePolynomialEval_single n (b n) ξ

/-! ### Multiplicative states and the total prime degree -/

theorem multiplicativeState_apply_zero (ξ : ℕ → ℂ) : multiplicativeState ξ 0 = 1 := by
  simp [multiplicativeState]

theorem multiplicativeState_apply_prime (ξ : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    multiplicativeState ξ p = ξ p := by
  simpa using multiplicativeState_prime_pow ξ hp 1

/-- A real state has real multiplicative values. -/
theorem multiplicativeState_im_eq_zero {ξ : ℕ → ℂ} (hξ : ∀ p, (ξ p).im = 0) (n : ℕ) :
    (multiplicativeState ξ n).im = 0 := by
  unfold multiplicativeState Finsupp.prod
  refine Finset.prod_induction _ (fun z : ℂ => z.im = 0) (fun a b ha hb => by
    simp [Complex.mul_im, ha, hb]) (by simp) fun p _ => ?_
  beta_reduce
  rw [show ξ p = ((ξ p).re : ℂ) from Complex.ext (by simp) (by simp [hξ p]), ← Complex.ofReal_pow,
    Complex.ofReal_im]

/-- A literal polynomial with real coefficients takes real values at a real point. -/
theorem finitePolynomialEval_im_eq_zero {A : ℕ →₀ ℂ} (hA : ∀ n, (A n).im = 0) {ξ : ℕ → ℂ}
    (hξ : ∀ n, (ξ n).im = 0) : (finitePolynomialEval A ξ).im = 0 := by
  rw [finitePolynomialEval, Complex.im_sum]
  exact Finset.sum_eq_zero fun n _ => by simp [Complex.mul_im, hA n, hξ n]

/-- The block polynomials have real coefficients. -/
theorem blockPolynomial_im_eq_zero (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y lower upper : ℝ) (n : ℕ) : (blockPolynomial f S σ y lower upper n).im = 0 := by
  rw [blockPolynomial, Finsupp.finsetSum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp [Complex.mul_im]

/-- `Ω(mn) = Ω(m) + Ω(n)` for `m, n ≠ 0`. -/
theorem totalPrimeDegree_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    totalPrimeDegree (m * n) = totalPrimeDegree m + totalPrimeDegree n := by
  unfold totalPrimeDegree
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index']
  · intro a; rfl
  · intro a b c; rfl

theorem totalPrimeDegree_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totalPrimeDegree (p ^ k) = k := by
  unfold totalPrimeDegree
  rw [hp.factorization_pow, Finsupp.sum_single_index]
  rfl

/-! ### Decoded states -/

/-- Decoded states take values in `{-1, 0, 1}`. -/
theorem decodePrimeState_mem_states (ω : ℕ → Fin 3) (p : ℕ) :
    decodePrimeState ω p ∈ ({-1, 0, 1} : Set ℂ) := by
  unfold decodePrimeState
  generalize ω p = k
  fin_cases k <;> norm_num

theorem norm_le_one_of_mem_states {z : ℂ} (hz : z ∈ ({-1, 0, 1} : Set ℂ)) : ‖z‖ ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with h | h | h <;> simp [h]

theorem norm_decodePrimeState_le_one (ω : ℕ → Fin 3) (p : ℕ) : ‖decodePrimeState ω p‖ ≤ 1 :=
  norm_le_one_of_mem_states (decodePrimeState_mem_states ω p)

theorem measurable_decodePrimeState_apply (p : ℕ) :
    Measurable fun ω : ℕ → Fin 3 => decodePrimeState ω p :=
  (measurable_of_countable (fun i : Fin 3 => ((i : ℕ) : ℂ) - 1)).comp (measurable_pi_apply p)

theorem measurable_multiplicativeState_decodePrimeState (n : ℕ) :
    Measurable fun ω : ℕ → Fin 3 => multiplicativeState (decodePrimeState ω) n := by
  unfold multiplicativeState Finsupp.prod
  exact Finset.measurable_prod _ fun p _ => (measurable_decodePrimeState_apply p).pow_const _

theorem measurable_finitePolynomialEval_decodePrimeState (A : ℕ →₀ ℂ) :
    Measurable fun ω : ℕ → Fin 3 =>
      finitePolynomialEval A (multiplicativeState (decodePrimeState ω)) := by
  unfold finitePolynomialEval
  exact Finset.measurable_sum _ fun n _ =>
    (measurable_multiplicativeState_decodePrimeState n).const_mul _

theorem norm_multiplicativeState_le_one {ξ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) :
    ‖multiplicativeState ξ n‖ ≤ 1 := by
  unfold multiplicativeState Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hξ p)

/-- At a state bounded by `1`, `‖A(ξ)‖ ≤ ∑_n ‖A(n)‖`. -/
theorem norm_finitePolynomialEval_le_sum (A : ℕ →₀ ℂ) {ξ : ℕ → ℂ} (hξ : ∀ p, ‖ξ p‖ ≤ 1) :
    ‖finitePolynomialEval A (multiplicativeState ξ)‖ ≤ ∑ n ∈ A.support, ‖A n‖ := by
  unfold finitePolynomialEval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_multiplicativeState_le_one hξ n)

/-! ### Literal powers, Taylor polynomials and convolution products -/

theorem dirichletConvolutionProd_zero (F : ℕ → ℕ →₀ ℂ) :
    dirichletConvolutionProd 0 F = Finsupp.single 1 1 := rfl

theorem dirichletConvolutionProd_succ (R : ℕ) (F : ℕ → ℕ →₀ ℂ) :
    dirichletConvolutionProd (R + 1) F =
      dirichletConvolution (dirichletConvolutionProd R F) (F R) := by
  simp [dirichletConvolutionProd, List.range_succ, List.foldl_append]

theorem literalPower_apply_zero (A : ℕ →₀ ℂ) : ∀ a, literalPower A a 0 = 0
  | 0 => by simp [literalPower]
  | _ + 1 => dirichletConvolution_zero _ _

theorem literalTaylor_apply_zero (k : ℕ) (A : ℕ →₀ ℂ) : literalTaylor k A 0 = 0 := by
  simp [literalTaylor, Finsupp.finsetSum_apply, literalPower_apply_zero]

theorem dirichletConvolutionProd_apply_zero (R : ℕ) (F : ℕ → ℕ →₀ ℂ) :
    dirichletConvolutionProd R F 0 = 0 := by
  cases R with
  | zero => simp [dirichletConvolutionProd_zero]
  | succ R => rw [dirichletConvolutionProd_succ, dirichletConvolution_zero]

theorem constantAtUnit_apply_zero (A : ℕ →₀ ℂ) : constantAtUnit A 0 = 0 := by
  simp [constantAtUnit]

theorem smallReciprocal_apply_zero (f : HolomorphicNewform) (S : Finset ℕ) (σ y : ℝ) (ny : ℕ) :
    smallReciprocal f S σ y ny 0 = 0 := by
  simp [smallReciprocal, Finsupp.finsetSum_apply, Finsupp.single_apply, reciprocalCoeff]

theorem blockPolynomial_apply_zero (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y lower upper : ℝ) : blockPolynomial f S σ y lower upper 0 = 0 := by
  simp only [blockPolynomial, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [ite_eq_right (Finset.mem_filter.mp hp).2.1.ne_zero]

section Multiplicative

variable {χ : ℕ → ℂ} (hχ1 : χ 1 = 1) (hχ : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n)

include hχ1 hχ

/-- At a multiplicative point, the literal power evaluates to the power. -/
theorem finitePolynomialEval_literalPower (A : ℕ →₀ ℂ) (hA : A 0 = 0) (a : ℕ) :
    finitePolynomialEval (literalPower A a) χ = finitePolynomialEval A χ ^ a := by
  induction a with
  | zero => simp [literalPower, finitePolynomialEval_single, hχ1]
  | succ a ih =>
    rw [literalPower, finitePolynomialEval_dirichletConvolution _ _ (literalPower_apply_zero A a) hA
      χ hχ, ih, pow_succ]

/-- At a multiplicative point, the literal Taylor polynomial evaluates to the Taylor sum. -/
theorem finitePolynomialEval_literalTaylor (k : ℕ) (A : ℕ →₀ ℂ) (hA : A 0 = 0) :
    finitePolynomialEval (literalTaylor k A) χ =
      ∑ a ∈ Finset.range (k + 1), ((Nat.factorial a : ℂ))⁻¹ * finitePolynomialEval A χ ^ a := by
  rw [literalTaylor, finitePolynomialEval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finitePolynomialEval_smul, finitePolynomialEval_literalPower hχ1 hχ A hA]

/-- At a multiplicative point, the ordered literal convolution product evaluates to the
product. -/
theorem finitePolynomialEval_dirichletConvolutionProd (R : ℕ) (F : ℕ → ℕ →₀ ℂ)
    (hF : ∀ s, F s 0 = 0) :
    finitePolynomialEval (dirichletConvolutionProd R F) χ =
      ∏ s ∈ Finset.range R, finitePolynomialEval (F s) χ := by
  induction R with
  | zero => simp [dirichletConvolutionProd_zero, finitePolynomialEval_single, hχ1]
  | succ R ih =>
    rw [dirichletConvolutionProd_succ, finitePolynomialEval_dirichletConvolution _ _
      (dirichletConvolutionProd_apply_zero R F) (hF R) χ hχ, ih, Finset.prod_range_succ]

end Multiplicative

/-- Moving the coefficient at `0` to `1` does not change the value at a multiplicative state. -/
theorem finitePolynomialEval_constantAtUnit (A : ℕ →₀ ℂ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (constantAtUnit A) (multiplicativeState ξ) =
      finitePolynomialEval A (multiplicativeState ξ) := by
  conv_rhs => rw [← Finsupp.single_add_erase 0 A]
  rw [constantAtUnit, finitePolynomialEval_add, finitePolynomialEval_add,
    finitePolynomialEval_single, finitePolynomialEval_single, multiplicativeState_apply_zero,
    multiplicativeState_one]

/-- The decoded prime state takes values in `{-1, 0, 1}`. -/
theorem decodePrimeState_mem (ω : ℕ → Fin 3) (p : ℕ) :
    decodePrimeState ω p ∈ ({-1, 0, 1} : Set ℂ) := by
  unfold decodePrimeState
  generalize ω p = k
  fin_cases k <;> norm_num

/-- `‖ξ(n)‖ ≤ 1` for the multiplicative state of a decoded prime state. -/
theorem norm_multiplicativeState_decodePrimeState_le (ω : ℕ → Fin 3) (n : ℕ) :
    ‖multiplicativeState (decodePrimeState ω) n‖ ≤ 1 := by
  rw [multiplicativeState_eq_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_decodePrimeState_le_one ω p)


/-- The prescribed class state takes only the values `-1, 0, 1` on the bad primes. -/
theorem fixedClassState_mem (f : HolomorphicNewform) (s a : ℤ) :
    ∀ p ∈ badPrimes f, fixedClassState f s a p ∈ ({-1, 0, 1} : Set ℂ) := by
  intro p hp
  unfold fixedClassState
  rw [ite_eq_left hp]
  have hpPrime : p.Prime := by
    rw [badPrimes] at hp
    exact (Nat.mem_primeFactors.mp hp).1
  rw [quadraticCharacter_prime_eq (s * a) hpPrime]
  exact kroneckerLocal_mem_neg_one_zero_one (s * a) p

theorem norm_finitePolynomialEval_decodePrimeState_le (a : ℕ →₀ ℂ) (ω : ℕ → Fin 3) :
    ‖finitePolynomialEval a (multiplicativeState (decodePrimeState ω))‖ ≤
      ∑ n ∈ a.support, ‖a n‖ := by
  unfold finitePolynomialEval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_multiplicativeState_decodePrimeState_le ω n)

end AnalyticRankExpDecay
