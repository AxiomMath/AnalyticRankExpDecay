module

public import AnalyticRankExpDecay.Twists.Defs

import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Fundamental discriminants and the weight of primitive twists

Elementary arithmetic of fundamental discriminants: the two-primary factorization
`Δ = υ e` with `υ ∈ {1, -4, 8, -8}` and `e ≡ 1 (mod 4)`, prime discriminants `p^*`, and the
factorization `e = ∏_{p ∣ e} p^*` of an odd fundamental discriminant. We also record that the
primitive twist `(g ⊗ χ_Δ)^new` has the weight of `g`.

## Main results

* `IsFundamental.exists_two_part`, `two_part_unique`: the two-primary factorization of a
  fundamental discriminant.
* `primeDiscriminant_isFundamental`, `eq_prod_primeDiscriminant`: `p^*` is fundamental, and an
  odd fundamental discriminant is the product of the `p^*` over its prime divisors.
* `k_primitiveTwist`, `weight_primitiveTwist`: the primitive twist has the weight of `g`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Arithmetic of fundamental discriminants -/

/-- `Fund(Δ)` implies `Δ ≠ 0`. -/
theorem IsFundamental.ne_zero {Delta : Int} (h : IsFundamental Delta) : Delta ≠ 0 := by
  rcases h with h | ⟨m, hm, _, _, rfl⟩
  · exact h.1
  · exact mul_ne_zero (by norm_num) hm

/-- An odd fundamental discriminant is `1` modulo `4`. -/
theorem IsFundamental.mod_four_of_odd {Delta : Int} (h : IsFundamental Delta)
    (ho : Odd Delta) : Delta % 4 = 1 := by
  rcases h with h | ⟨m, _, _, _, he⟩
  · exact h.2.2
  · obtain ⟨k, hk⟩ := ho
    omega

/-- A nonzero squarefree integer which is `1` modulo `4` is a fundamental discriminant. -/
theorem fundamental_of_squarefree_mod_four {e : Int}
    (he : Squarefree e) (h4 : e % 4 = 1) : IsFundamental e :=
  Or.inl ⟨by omega, he, h4⟩

/-- An integer which is `1` modulo `4` is odd. -/
theorem odd_of_mod_four_one {e : Int} (he : e % 4 = 1) : Odd e := by
  rw [Int.odd_iff]
  omega

/-- Existence part of the two-primary factorization of a fundamental discriminant. -/
theorem IsFundamental.exists_two_part {Delta : Int} (h : IsFundamental Delta) :
    ∃ ups e : Int, ups ∈ ({1, -4, 8, -8} : Finset Int) ∧
      IsFundamental e ∧ Odd e ∧ Delta = ups * e := by
  rcases h with ⟨h0, hsq, h4⟩ | ⟨m, hm, hsq, hmod, rfl⟩
  · exact ⟨1, Delta, by simp, Or.inl ⟨h0, hsq, h4⟩,
      odd_of_mod_four_one h4, (one_mul Delta).symm⟩
  · rcases hmod with h2 | h3
    · have hm2 : m = 2 * (m / 2) := by omega
      have hn : Squarefree (m / 2) := by
        intro x hx
        exact hsq x (dvd_trans hx ⟨2, by omega⟩)
      have hnodd : (m / 2) % 2 = 1 := by omega
      have hn4 : (m / 2) % 4 = 1 ∨ (m / 2) % 4 = 3 := by omega
      rcases hn4 with h1 | h3
      · exact ⟨8, m / 2, by simp,
          fundamental_of_squarefree_mod_four hn h1, odd_of_mod_four_one h1, by omega⟩
      · have hnneg : -(m / 2) % 4 = 1 := by omega
        refine ⟨-8, -(m / 2), by simp,
          fundamental_of_squarefree_mod_four ?_ hnneg, odd_of_mod_four_one hnneg, by omega⟩
        intro x hx
        exact hn x (dvd_neg.mp hx)
    · have hnneg : -m % 4 = 1 := by omega
      refine ⟨-4, -m, by simp,
        fundamental_of_squarefree_mod_four ?_ hnneg, odd_of_mod_four_one hnneg, by ring⟩
      intro x hx
      exact hsq x (dvd_neg.mp hx)

/-- Uniqueness of the two-primary factorization: if `υ e = υ' e'` with
`υ, υ' ∈ {1, -4, 8, -8}` and `e, e' ≡ 1 (mod 4)`, then `(υ, e) = (υ', e')`. -/
theorem two_part_unique {ups e ups' e' : Int}
    (hups : ups ∈ ({1, -4, 8, -8} : Finset Int))
    (hups' : ups' ∈ ({1, -4, 8, -8} : Finset Int))
    (he : e % 4 = 1) (he' : e' % 4 = 1)
    (h : ups * e = ups' * e') : (ups, e) = (ups', e') := by
  have hupsd : ups = 1 ∨ ups = -4 ∨ ups = 8 ∨ ups = -8 := by simpa using hups
  have hups'd : ups' = 1 ∨ ups' = -4 ∨ ups' = 8 ∨ ups' = -8 := by simpa using hups'
  rcases hupsd with rfl | rfl | rfl | rfl <;>
    rcases hups'd with rfl | rfl | rfl | rfl <;>
    apply Prod.ext <;> dsimp <;> omega

/-- The signed prime discriminant `p^*` has absolute value `p`. -/
@[simp] theorem primeDiscriminant_natAbs (p : Nat) :
    (primeDiscriminant p).natAbs = p := by
  simp [primeDiscriminant, Int.natAbs_mul, Int.natAbs_pow]

/-- For an odd prime `p`, `p^* ≡ 1 (mod 4)`. -/
theorem primeDiscriminant_mod_four {p : Nat} (hp : Odd p) :
    primeDiscriminant p % 4 = 1 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  rcases Nat.even_or_odd ((p - 1) / 2) with he | ho
  · rw [primeDiscriminant, he.neg_one_pow, one_mul]
    have : ((p - 1) / 2) % 2 = 0 := Nat.even_iff.mp he
    omega
  · rw [primeDiscriminant, ho.neg_one_pow, neg_one_mul]
    have : ((p - 1) / 2) % 2 = 1 := Nat.odd_iff.mp ho
    omega

/-- For an odd prime `p`, `p^*` is a fundamental discriminant. -/
theorem primeDiscriminant_isFundamental {p : Nat} (hp : p.Prime) (ho : Odd p) :
    IsFundamental (primeDiscriminant p) := by
  apply fundamental_of_squarefree_mod_four
  · rw [← Int.squarefree_natAbs, primeDiscriminant_natAbs]
    exact hp.squarefree
  · exact primeDiscriminant_mod_four ho

/-- An odd fundamental discriminant is squarefree. -/
theorem IsFundamental.squarefree_of_odd {e : Int} (he : IsFundamental e)
    (ho : Odd e) : Squarefree e := by
  rcases he with h | ⟨m, _, _, _, hm⟩
  · exact h.2.1
  · obtain ⟨k, hk⟩ := ho
    omega

/-- The absolute value of a product of prime discriminants is the product of the primes. -/
theorem prod_primeDiscriminant_natAbs (s : Finset Nat) :
    (∏ p ∈ s, primeDiscriminant p).natAbs = ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih => simp [Finset.prod_insert hp, Int.natAbs_mul, ih]

/-- A product of odd prime discriminants is `1` modulo `4`. -/
theorem prod_primeDiscriminant_mod_four (s : Finset Nat)
    (ho : ∀ p ∈ s, Odd p) : (∏ p ∈ s, primeDiscriminant p) % 4 = 1 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Int.mul_emod,
      primeDiscriminant_mod_four (ho p (Finset.mem_insert_self _ _)),
      ih (fun q hq => ho q (Finset.mem_insert_of_mem hq))]
    norm_num

/-! ### The weight of a primitive twist -/

/-- The primitive quadratic twist of `g` has the weight `k` of `g`. -/
theorem k_primitiveTwist (g : HolomorphicNewform) (Δ : ℤ) : (primitiveTwist g Δ).k = g.k := by
  unfold primitiveTwist
  split_ifs with hex
  · exact hex.choose_spec.1
  · rfl

/-- The primitive quadratic twist of `g` has the weight of `g`:
`weight (g ⊗ χ_Δ)^new = weight g`. -/
theorem weight_primitiveTwist (g : HolomorphicNewform) (Δ : ℤ) :
    weight (primitiveTwist g Δ) = weight g :=
  k_primitiveTwist g Δ

/-- For odd fundamental `e`, `e = ∏_{p ∣ |e|} p^*`. -/
theorem eq_prod_primeDiscriminant {e : ℤ} (he : IsFundamental e) (hodd : Odd e) :
    e = ∏ p ∈ e.natAbs.primeFactors, primeDiscriminant p := by
  have hsq : Squarefree e.natAbs := Int.squarefree_natAbs.mpr (he.squarefree_of_odd hodd)
  have hoddAbs : Odd e.natAbs := by simpa using hodd.natAbs
  have hpodd : ∀ p ∈ e.natAbs.primeFactors, Odd p := by
    intro p hp
    obtain ⟨k, hk⟩ := (Nat.mem_primeFactors.mp hp).2.1
    have hn2 := Nat.odd_iff.mp hoddAbs
    rw [hk, Nat.mul_mod] at hn2
    rw [Nat.odd_iff]
    have hp2 := Nat.mod_lt p (by decide : 0 < 2)
    interval_cases h : p % 2 <;> simp_all
  have h4 := prod_primeDiscriminant_mod_four e.natAbs.primeFactors hpodd
  have he4 := he.mod_four_of_odd hodd
  have habs : (∏ p ∈ e.natAbs.primeFactors, primeDiscriminant p).natAbs = e.natAbs := by
    rw [prod_primeDiscriminant_natAbs, Nat.prod_primeFactors_of_squarefree hsq]
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h.symm
  · omega

end AnalyticRankExpDecay

end
