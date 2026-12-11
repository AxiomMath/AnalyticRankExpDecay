module

public import Mathlib.Algebra.Order.Antidiag.Nat

public import AnalyticRankExpDecay.SecondMoment.Defs

/-!
# Dirichlet convolution of the divisor functions

For `AnalyticRankExpDecay.divisorFunction` (the number of ordered `h`-tuples of positive integers with
product `n`), `d_h = ζ^h` as arithmetic functions: splitting off the first coordinate of a tuple
gives `d_{h+1} = ζ * d_h`. Hence `d_a * d_b = d_{a+b}`, and since `n ↦ n^t` is completely
multiplicative, also `∑_{u₁u₂ = n} d_a(u₁) u₁^t · d_b(u₂) u₂^t = d_{a+b}(n) n^t`, the form used for
coefficient envelopes.

## Main results

* `divisorFunction_eq_card_finMulAntidiag`: `d_h(n) = #(Nat.finMulAntidiag h n)`.
* `divisorFunction_eq_zeta_pow`: `d_h = ζ^h`.
* `divisorFunction_convolution`, `divisorFunction_convolution_real`: `d_a * d_b = d_{a+b}`.
* `divisorFunction_convolution_rpow`: the weighted convolution identity.
-/

@[expose] public section

open scoped BigOperators

namespace AnalyticRankExpDecay

/-- `d_h(n)` is the cardinality of Mathlib's `Nat.finMulAntidiag h n`. -/
theorem divisorFunction_eq_card_finMulAntidiag (h n : ℕ) :
    divisorFunction h n = (Nat.finMulAntidiag h n).card := by
  classical
  unfold divisorFunction
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn]
  congr 1
  ext f
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Nat.mem_finMulAntidiag]
  constructor
  · rintro ⟨-, hf⟩
    exact ⟨hf, hn⟩
  · rintro ⟨hf, -⟩
    refine ⟨fun i => ?_, hf⟩
    have hdvd : f i ∣ n := hf ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    exact ⟨Nat.pos_of_ne_zero (fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩

/-- Splitting off the first coordinate of a tuple with product `n`. -/
private theorem card_finMulAntidiag_succ (h n : ℕ) :
    (Nat.finMulAntidiag (h + 1) n).card =
      ∑ d ∈ n.divisors, (Nat.finMulAntidiag h (n / d)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (h + 1) → ℕ => f 0)
    (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    symm
    refine Finset.card_nbij' (fun g => Fin.cons d g) (fun f => Fin.tail f) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_finMulAntidiag] at hg ⊢
      refine ⟨⟨?_, hn⟩, by simp⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hg.1, Nat.mul_div_cancel' hdn]
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_finMulAntidiag] at hf ⊢
      obtain ⟨⟨hprod, -⟩, h0⟩ := hf
      rw [Fin.prod_univ_succ, h0] at hprod
      refine ⟨?_, ?_⟩
      · rw [← hprod, Nat.mul_div_cancel_left _ hd0]
        rfl
      · intro h'
        rw [Nat.div_eq_zero_iff] at h'
        rcases h' with h' | h'
        · omega
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (by omega)
    · intro g _
      exact Fin.tail_cons _ _
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter] at hf
      rw [← hf.2]
      exact Fin.cons_self_tail f
  · intro f hf
    simp only [Finset.mem_coe, Nat.mem_finMulAntidiag, Nat.mem_divisors] at hf ⊢
    exact ⟨hf.1 ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ 0), hf.2⟩

/-- `d_h = ζ^h` pointwise. -/
theorem divisorFunction_eq_zeta_pow (h n : ℕ) :
    divisorFunction h n = (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ) n := by
  classical
  rw [divisorFunction_eq_card_finMulAntidiag]
  induction h generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply]
    by_cases hn : n = 1
    · subst hn; rw [Nat.finMulAntidiag_one]; simp
    · rw [Nat.finMulAntidiag_zero_left hn, ite_eq_right hn]; rfl
  | succ h ih =>
    rw [card_finMulAntidiag_succ, pow_succ', ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.zeta d *
        (ArithmeticFunction.zeta ^ h : ArithmeticFunction ℕ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [ArithmeticFunction.zeta_apply,
      ite_eq_right (Nat.pos_of_mem_divisors hd).ne', one_mul, ih]

/-- **Dirichlet convolution of divisor functions**: `d_a * d_b = d_{a+b}`, i.e.
`∑_{u₁u₂ = n} d_a(u₁) d_b(u₂) = d_{a+b}(n)` (both sides vanish at `n = 0`). -/
theorem divisorFunction_convolution (a b n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, divisorFunction a x.1 * divisorFunction b x.2 =
      divisorFunction (a + b) n := by
  simp_rw [divisorFunction_eq_zeta_pow]
  rw [pow_add, ArithmeticFunction.mul_apply]

/-- The convolution identity cast to `ℝ`. -/
theorem divisorFunction_convolution_real (a b n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal,
        (divisorFunction a x.1 : ℝ) * (divisorFunction b x.2 : ℝ) =
      (divisorFunction (a + b) n : ℝ) := by
  rw [← divisorFunction_convolution a b n]
  push_cast
  rfl

/-- **Weighted convolution**: for every real `t`,
`∑_{u₁u₂ = n} d_a(u₁) u₁^t · d_b(u₂) u₂^t = d_{a+b}(n) n^t`. -/
theorem divisorFunction_convolution_rpow (a b n : ℕ) (t : ℝ) :
    ∑ x ∈ n.divisorsAntidiagonal,
        ((divisorFunction a x.1 : ℝ) * (x.1 : ℝ) ^ t) *
          ((divisorFunction b x.2 : ℝ) * (x.2 : ℝ) ^ t) =
      (divisorFunction (a + b) n : ℝ) * (n : ℝ) ^ t := by
  rw [← divisorFunction_convolution_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have he : (n : ℝ) ^ t = (x.1 : ℝ) ^ t * (x.2 : ℝ) ^ t := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hx']
  rw [he]
  ring


end AnalyticRankExpDecay

end
