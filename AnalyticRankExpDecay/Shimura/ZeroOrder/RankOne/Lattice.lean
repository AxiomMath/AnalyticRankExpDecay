module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Weighted divisor sums of a log-modular function are log-modular

A function `f : ℕ → ℂ` is *log-modular* on the divisors of `q` (`LogModular q f`) when
`f a * f b = f (gcd a b) * f (lcm a b)` for all `a, b ∣ q`. For a completely multiplicative
`φ : ℕ → ℂ`, the weighted sum `S(M) = ∑_{c ∣ q} φ(M / (M, c)) f(c)` (`weightedSum`) is again
log-modular, provided `f q ≠ 0` (`logModular_weightedSum`).

Proof: induction over the coprime factorization of `q`. For a prime power the divisors form a
chain and the statement is trivial. For `q = a b` with `(a, b) = 1`, log-modularity gives
`f(q) f(c₁ c₂) = f(c₁ b) f(a c₂)` for `c₁ ∣ a`, `c₂ ∣ b`, and the weight splits as
`φ(M_a / (M_a, c₁)) φ(M_b / (M_b, c₂))` with `M_a = (M, a)`, `M_b = (M, b)`. Hence
`f(q) S(M) = S_a(M_a) S_b(M_b)` for the analogous sums on `a` and `b`, which are log-modular by
induction.

## Main definitions

* `LogModular`: `f a f b = f (a, b) f [a, b]` on the divisors of `q`.
* `weightedSum`: `S(M) = ∑_{c ∣ q} φ(M / (M, c)) f(c)`.

## Main results

* `logModular_weightedSum`: `S` is log-modular when `f` is and `f q ≠ 0`.
-/

@[expose] public noncomputable section

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.RankOne

/-- `f` is log-modular on the divisor lattice of `q`. -/
def LogModular (q : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ a b : ℕ, a ∣ q → b ∣ q → f a * f b = f (Nat.gcd a b) * f (Nat.lcm a b)

/-- The weighted divisor sum `S(M) = ∑_{c ∣ q} φ(M / (M, c)) f(c)`. -/
def weightedSum (φ : ℕ → ℂ) (q : ℕ) (f : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ c ∈ q.divisors, φ (M / Nat.gcd M c) * f c

private theorem sum_divisors_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) (F : ℕ → ℂ) :
    ∑ c ∈ (a * b).divisors, F c = ∑ c₁ ∈ a.divisors, ∑ c₂ ∈ b.divisors, F (c₁ * c₂) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun x hx y hy hxy =>
    h.mul_injOn_divisors hx hy hxy), Finset.sum_product]

private theorem gcd_mul_mul_of_coprime {a b c₁ c₂ : ℕ} (h : Nat.Coprime a b) (h₁ : c₁ ∣ a)
    (h₂ : c₂ ∣ b) : Nat.gcd (c₁ * b) (a * c₂) = c₁ * c₂ := by
  have hac₂ : Nat.Coprime a c₂ := h.coprime_dvd_right h₂
  have hc₁c₂ : Nat.Coprime c₁ c₂ := (h.coprime_dvd_left h₁).coprime_dvd_right h₂
  rw [Nat.Coprime.gcd_mul _ hac₂, Nat.Coprime.gcd_mul_right_cancel c₁ h.symm,
    Nat.gcd_eq_left h₁, Nat.Coprime.gcd_mul_left_cancel b hc₁c₂, Nat.gcd_eq_right h₂]

private theorem lcm_mul_mul_of_coprime {a b c₁ c₂ : ℕ} (h : Nat.Coprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) (h₁ : c₁ ∣ a) (h₂ : c₂ ∣ b) : Nat.lcm (c₁ * b) (a * c₂) = a * b := by
  have hc₁ : c₁ ≠ 0 := fun h0 => ha (Nat.eq_zero_of_zero_dvd (h0 ▸ h₁))
  have hc₂ : c₂ ≠ 0 := fun h0 => hb (Nat.eq_zero_of_zero_dvd (h0 ▸ h₂))
  have key := Nat.gcd_mul_lcm (c₁ * b) (a * c₂)
  rw [gcd_mul_mul_of_coprime h h₁ h₂] at key
  have hpos : 0 < c₁ * c₂ := Nat.pos_of_ne_zero (Nat.mul_ne_zero hc₁ hc₂)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [key]; ring

private theorem div_gcd_mul_of_coprime {a b c₁ c₂ M : ℕ} (h : Nat.Coprime a b) (h₁ : c₁ ∣ a)
    (h₂ : c₂ ∣ b) (hM : M ∣ a * b) :
    M / Nat.gcd M (c₁ * c₂) =
      (Nat.gcd M a / Nat.gcd (Nat.gcd M a) c₁) * (Nat.gcd M b / Nat.gcd (Nat.gcd M b) c₂) := by
  have hc₁c₂ : Nat.Coprime c₁ c₂ := (h.coprime_dvd_left h₁).coprime_dvd_right h₂
  have hMab : M = Nat.gcd M a * Nat.gcd M b := by
    rw [← Nat.Coprime.gcd_mul M h, Nat.gcd_eq_left hM]
  have hb₁ : Nat.Coprime (Nat.gcd M b) c₁ :=
    (h.symm.coprime_dvd_left (Nat.gcd_dvd_right M b)).coprime_dvd_right h₁
  have ha₂ : Nat.Coprime (Nat.gcd M a) c₂ :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right M a)).coprime_dvd_right h₂
  have hg₁ : Nat.gcd M c₁ = Nat.gcd (Nat.gcd M a) c₁ := by
    conv_lhs => rw [hMab]
    exact Nat.Coprime.gcd_mul_right_cancel _ hb₁
  have hg₂ : Nat.gcd M c₂ = Nat.gcd (Nat.gcd M b) c₂ := by
    conv_lhs => rw [hMab]
    exact Nat.Coprime.gcd_mul_left_cancel _ ha₂
  rw [Nat.Coprime.gcd_mul M hc₁c₂, hg₁, hg₂, Nat.div_mul_div_comm (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_left _ _), ← hMab]

private theorem gcd_lcm_distrib {M M' a : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) (ha : a ≠ 0) :
    Nat.gcd (Nat.lcm M M') a = Nat.lcm (Nat.gcd M a) (Nat.gcd M' a) := by
  have h1 : Nat.lcm M M' ≠ 0 := Nat.lcm_ne_zero hM hM'
  have h2 : Nat.gcd M a ≠ 0 := Nat.gcd_ne_zero_left hM
  have h3 : Nat.gcd M' a ≠ 0 := Nat.gcd_ne_zero_left hM'
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right ha) (Nat.lcm_ne_zero h2 h3)
    fun p => ?_
  rw [Nat.factorization_gcd h1 ha, Nat.factorization_lcm h2 h3, Nat.factorization_lcm hM hM',
    Nat.factorization_gcd hM ha, Nat.factorization_gcd hM' ha]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private theorem gcd_gcd_distrib (M M' a : ℕ) :
    Nat.gcd (Nat.gcd M M') a = Nat.gcd (Nat.gcd M a) (Nat.gcd M' a) := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_))
    (Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact Nat.gcd_dvd_right _ _
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)

/-- The factorization step: `f(ab) S(M) = S_a((M, a)) S_b((M, b))`. -/
private theorem mul_weightedSum_of_coprime (φ : ℕ → ℂ) (hφ : ∀ x y, φ (x * y) = φ x * φ y)
    {a b : ℕ} (h : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) (f : ℕ → ℂ)
    (hf : LogModular (a * b) f) {M : ℕ} (hM : M ∣ a * b) :
    f (a * b) * weightedSum φ (a * b) f M =
      weightedSum φ a (fun c => f (c * b)) (Nat.gcd M a) *
        weightedSum φ b (fun c => f (a * c)) (Nat.gcd M b) := by
  unfold weightedSum
  rw [sum_divisors_mul_of_coprime h, Finset.mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
  have h₁ : c₁ ∣ a := Nat.dvd_of_mem_divisors hc₁
  have h₂ : c₂ ∣ b := Nat.dvd_of_mem_divisors hc₂
  have hlm := hf (c₁ * b) (a * c₂) (Nat.mul_dvd_mul_right h₁ b) (Nat.mul_dvd_mul_left a h₂)
  rw [gcd_mul_mul_of_coprime h h₁ h₂, lcm_mul_mul_of_coprime h ha hb h₁ h₂] at hlm
  rw [div_gcd_mul_of_coprime h h₁ h₂ hM, hφ]
  beta_reduce
  linear_combination (-1 : ℂ) * (φ (Nat.gcd M a / Nat.gcd (Nat.gcd M a) c₁) *
    φ (Nat.gcd M b / Nat.gcd (Nat.gcd M b) c₂)) * hlm

/-- **Weighted divisor sums of a log-modular function are log-modular.** -/
theorem logModular_weightedSum (φ : ℕ → ℂ) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (q : ℕ)
    (hq : q ≠ 0) (f : ℕ → ℂ) (hf : LogModular q f) (hfq : f q ≠ 0) :
    LogModular q (weightedSum φ q f) := by
  induction q using Nat.recOnPosPrimePosCoprime generalizing f with
  | zero => exact absurd rfl hq
  | one =>
    intro M M' hM hM'
    rw [Nat.dvd_one.mp hM, Nat.dvd_one.mp hM']
    simp
  | prime_pow p n hp _ =>
    intro M M' hM hM'
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hM
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hM'
    rcases le_total i j with hij | hij
    · have hd : p ^ i ∣ p ^ j := pow_dvd_pow p hij
      rw [Nat.gcd_eq_left hd, Nat.lcm_eq_right hd]
    · have hd : p ^ j ∣ p ^ i := pow_dvd_pow p hij
      rw [Nat.gcd_eq_right hd, Nat.lcm_eq_left hd, mul_comm]
  | coprime a b ha1 hb1 hab iha ihb =>
    have ha : a ≠ 0 := by omega
    have hb : b ≠ 0 := by omega
    have hfa : LogModular a (fun c => f (c * b)) := by
      intro x y hx hy
      have := hf (x * b) (y * b) (Nat.mul_dvd_mul_right hx b) (Nat.mul_dvd_mul_right hy b)
      simpa only [Nat.gcd_mul_right, Nat.lcm_mul_right] using this
    have hfb : LogModular b (fun c => f (a * c)) := by
      intro x y hx hy
      have := hf (a * x) (a * y) (Nat.mul_dvd_mul_left a hx) (Nat.mul_dvd_mul_left a hy)
      simpa only [Nat.gcd_mul_left, Nat.lcm_mul_left] using this
    have IHa := iha ha _ hfa hfq
    have IHb := ihb hb _ hfb (by simpa using hfq)
    intro M M' hM hM'
    have hM0 : M ≠ 0 := fun h0 => hq (Nat.eq_zero_of_zero_dvd (h0 ▸ hM))
    have hM'0 : M' ≠ 0 := fun h0 => hq (Nat.eq_zero_of_zero_dvd (h0 ▸ hM'))
    have hG : Nat.gcd M M' ∣ a * b := (Nat.gcd_dvd_left M M').trans hM
    have hL : Nat.lcm M M' ∣ a * b := Nat.lcm_dvd hM hM'
    have e1 := mul_weightedSum_of_coprime φ hφ hab ha hb f hf hM
    have e2 := mul_weightedSum_of_coprime φ hφ hab ha hb f hf hM'
    have e3 := mul_weightedSum_of_coprime φ hφ hab ha hb f hf hG
    have e4 := mul_weightedSum_of_coprime φ hφ hab ha hb f hf hL
    rw [gcd_gcd_distrib, gcd_gcd_distrib M M' b] at e3
    rw [gcd_lcm_distrib hM0 hM'0 ha, gcd_lcm_distrib hM0 hM'0 hb] at e4
    have ia := IHa (Nat.gcd M a) (Nat.gcd M' a) (Nat.gcd_dvd_right M a) (Nat.gcd_dvd_right M' a)
    have ib := IHb (Nat.gcd M b) (Nat.gcd M' b) (Nat.gcd_dvd_right M b) (Nat.gcd_dvd_right M' b)
    have key : (f (a * b)) ^ 2 * (weightedSum φ (a * b) f M * weightedSum φ (a * b) f M') =
        (f (a * b)) ^ 2 *
          (weightedSum φ (a * b) f (Nat.gcd M M') * weightedSum φ (a * b) f (Nat.lcm M M')) := by
      calc (f (a * b)) ^ 2 * (weightedSum φ (a * b) f M * weightedSum φ (a * b) f M')
          = (f (a * b) * weightedSum φ (a * b) f M) *
              (f (a * b) * weightedSum φ (a * b) f M') := by ring
        _ = _ := by rw [e1, e2]
        _ = (weightedSum φ a (fun c => f (c * b)) (Nat.gcd M a) *
              weightedSum φ a (fun c => f (c * b)) (Nat.gcd M' a)) *
            (weightedSum φ b (fun c => f (a * c)) (Nat.gcd M b) *
              weightedSum φ b (fun c => f (a * c)) (Nat.gcd M' b)) := by ring
        _ = _ := by rw [ia, ib]
        _ = (f (a * b) * weightedSum φ (a * b) f (Nat.gcd M M')) *
              (f (a * b) * weightedSum φ (a * b) f (Nat.lcm M M')) := by rw [e3, e4]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hfq) key

end AnalyticRankExpDecay.Shimura.ZeroOrder.RankOne
