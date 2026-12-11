module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import AnalyticRankExpDecay.Analysis.Complex.NatCpow

/-!
# An Euler-product identity for the prime-to-`N` part

Let `h` be multiplicative with absolutely convergent `L(h, w)`, whose local factors are `a_p` at
the primes `p ∣ N` and `(1 - p^{-2w}) (1 - χ(p) p^{-s'})⁻¹ a_p` at the primes `p ∤ N`, with
`a_p = 1` outside a finite set `T` of primes. Comparing the Euler products of `L(h, w)`,
`ζ(2w)` and `L(χ, s')` gives

`L(h, w) = ζ^{(N)}(2w)⁻¹ L(χ, s') ∏_{p ∣ N} (1 - χ(p) p^{-s'}) ∏_{p ∈ T} a_p`.

## Main results

* `hasProd_primes_of_finset`: a function on primes equal to `1` off a finite set `T` has product
  `∏_{p ∈ T}`.
* `LSeries_eq_of_local`: the identity above.
-/

@[expose] public section

open Complex Finset

open scoped LSeries.notation

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- A function on primes equal to `1` off a finset `T` of primes has product `∏_{p ∈ T}`. -/
theorem hasProd_primes_of_finset (f : ℕ → ℂ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hf : ∀ p : ℕ, p.Prime → p ∉ T → f p = 1) :
    HasProd (fun p : Nat.Primes => f p) (∏ p ∈ T, f p) := by
  have h : HasProd (fun p : Nat.Primes => f p)
      (∏ b ∈ (T.subtype Nat.Prime : Finset Nat.Primes), f b) :=
    hasProd_prod_of_ne_finset_one (fun b hb => by
      apply hf b b.2
      intro hbT
      exact hb (Finset.mem_subtype.mpr hbT))
  convert h using 1
  rw [Finset.prod_subtype_eq_prod_filter (fun p : ℕ => f p)]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h, hT p h⟩, fun h => h.1⟩

theorem LSeries_eq_of_local {N : ℕ} (hN : N ≠ 0) {h : ℕ → ℂ} (h1 : h 1 = 1)
    (hmul : ∀ {a b : ℕ}, Nat.Coprime a b → h (a * b) = h a * h b)
    {w : ℂ} (hsum : Summable (fun n => ‖LSeries.term h w n‖))
    {M : ℕ} (χ : DirichletCharacter ℂ M) {s' : ℂ} (hs' : 1 < s'.re) (hw2 : 1 < (2 * w).re)
    (a : ℕ → ℂ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (ha : ∀ p, p ∉ T → a p = 1)
    (hlocN : ∀ p : Nat.Primes, (p : ℕ) ∣ N → ∑' e, LSeries.term h w ((p : ℕ) ^ e) = a p)
    (hloc : ∀ p : Nat.Primes, ¬ (p : ℕ) ∣ N → ∑' e, LSeries.term h w ((p : ℕ) ^ e) =
      (1 - (p : ℂ) ^ (-(2 * w))) * (1 - χ p * (p : ℂ) ^ (-s'))⁻¹ * a p) :
    LSeries h w = (zetaDelSq N w)⁻¹ * LSeries (fun n => χ n) s' *
      (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s'))) * ∏ p ∈ T, a p := by
  -- the Euler product of `h`
  have hE := EulerProduct.eulerProduct_hasProd (f := LSeries.term h w)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, h1]; simp)
    (fun {m n} hmn => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'),
        LSeries.term_of_ne_zero hm.ne', LSeries.term_of_ne_zero hn.ne', hmul hmn,
        Nat.cast_mul, natCast_mul_natCast_cpow, mul_div_mul_comm])
    hsum (LSeries.term_zero _ _)
  -- the three factors
  have hne1 : ∀ p : Nat.Primes, 1 - χ p * (p : ℂ) ^ (-s') ≠ 0 := by
    intro p h0
    have h1' : χ p * (p : ℂ) ^ (-s') = 1 := by linear_combination -h0
    have := norm_natCast_cpow_neg_lt_one p.2 (by linarith : 0 < s'.re)
    have hχ : ‖χ p‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have : ‖χ p * (p : ℂ) ^ (-s')‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg (χ p), norm_nonneg ((p : ℂ) ^ (-s'))]
    rw [h1', norm_one] at this
    exact lt_irrefl _ this
  have hne2 : ∀ p : Nat.Primes, 1 - (p : ℂ) ^ (-(2 * w)) ≠ 0 := by
    intro p h0
    have := norm_natCast_cpow_neg_lt_one p.2 (by linarith : 0 < (2 * w).re)
    rw [show (p : ℂ) ^ (-(2 * w)) = 1 by linear_combination -h0, norm_one] at this
    exact lt_irrefl _ this
  have hA : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ N then (1 : ℂ) else
      (1 - χ p * (p : ℂ) ^ (-s'))⁻¹)
      (LSeries (fun n => χ n) s' * ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s'))) := by
    have h1' := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs'
    have h2' := hasProd_primes_of_finset (fun p => if p ∣ N then 1 - χ p * (p : ℂ) ^ (-s') else 1)
      N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp hpN => by
        rw [ite_eq_right]; intro h; exact hpN (Nat.mem_primeFactors.mpr ⟨hp, h, hN⟩))
    have := h1'.mul h2'
    convert this using 1
    · funext p
      split_ifs with hpN
      · rw [inv_mul_cancel₀ (hne1 p)]
      · rw [mul_one]
    · congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
  have hB : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ N then (1 : ℂ) else
      1 - (p : ℂ) ^ (-(2 * w))) (zetaDelSq N w)⁻¹ := by
    have h1' := (riemannZeta_eulerProduct_hasProd hw2).inv₀
      (riemannZeta_ne_zero_of_one_lt_re hw2)
    have h2' := hasProd_primes_of_finset
      (fun p => if p ∣ N then (1 - (p : ℂ) ^ (-(2 * w)))⁻¹ else 1)
      N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp hpN => by
        rw [ite_eq_right]; intro h; exact hpN (Nat.mem_primeFactors.mpr ⟨hp, h, hN⟩))
    have := h1'.mul h2'
    convert this using 1
    · funext p
      simp only [inv_inv]
      split_ifs with hpN
      · rw [mul_inv_cancel₀ (hne2 p)]
      · rw [mul_one]
    · rw [zetaDelSq, mul_inv]
      congr 1
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)]
  have hC := hasProd_primes_of_finset a T hT (fun p _ hpT => ha p hpT)
  have hABC := (hA.mul hB).mul hC
  have hEq : (fun p : Nat.Primes => ∑' e, LSeries.term h w ((p : ℕ) ^ e)) =
      fun p : Nat.Primes => (if (p : ℕ) ∣ N then (1 : ℂ) else (1 - χ p * (p : ℂ) ^ (-s'))⁻¹) *
        (if (p : ℕ) ∣ N then (1 : ℂ) else 1 - (p : ℂ) ^ (-(2 * w))) * a p := by
    funext p
    by_cases hpN : (p : ℕ) ∣ N
    · rw [hlocN p hpN, ite_eq_left hpN, ite_eq_left hpN]; ring
    · rw [hloc p hpN, ite_eq_right hpN, ite_eq_right hpN]; ring
  rw [hEq] at hE
  rw [LSeries, hE.unique hABC]
  ring


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
