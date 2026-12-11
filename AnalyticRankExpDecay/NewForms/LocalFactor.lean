module

public import AnalyticRankExpDecay.NewForms.Gamma1

import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification

/-!
# The coefficient of a newform at a prime dividing its level

For a normalized newform `g` of trivial nebentypus and a prime `p ∣ q_g`,
`|λ_g(p)| = p^{-1/2}` when `p ∥ q_g`, and `λ_g(p) = 0` when `p² ∣ q_g`: the bad-prime local
factor formulas. Both come from Li's classification of the bad-prime eigenvalues as
formalized in TauCeti (`Newforms/BadPrime/AtkinLehner`, `Newforms/BadPrime/Classification`),
applied to the TauCeti newform `toNewform g`, which has the `q`-expansion of `g`. At `p ∥ q`
TauCeti gives `a_p = -ε_p (√p)^{k-2}` with an Atkin–Lehner sign `ε_p = ±1`; at `p² ∣ q` the trivial
nebentypus has conductor `1`, so `a_p = 0`.

## Main results

* `normalizedHeckeCoeff_eq_zero_of_sq_dvd_level`: `λ_g(p) = 0` when `p² ∣ q_g`.
* `abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd`: `|λ_g(p)| = p^{-1/2}` when `p ∥ q_g`.

## References

* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315, Theorem 3.
-/

@[expose] public section

open UpperHalfPlane

namespace AnalyticRankExpDecay

/-- The nebentypus of `toNewform g`, as a Dirichlet character, is trivial. -/
theorem dirichletLift_toNewform (g : HolomorphicNewform) : (toNewform g).dirichletLift = 1 := by
  rw [HeckeRing.GL2.Newform.dirichletLift_def, toNewform_χ]
  ext x
  simp

/-- **`λ_g(p) = 0` when `p² ∣ q_g`** (Atkin–Lehner; Li, Theorem 3). -/
theorem normalizedHeckeCoeff_eq_zero_of_sq_dvd_level (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpsq : p ^ 2 ∣ level g) : normalizedHeckeCoeff g p = 0 := by
  have hN : 2 ≤ g.q.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne g.q)).mp hpsq
  have hc : (toNewform g).dirichletLift.conductor.factorization p < g.q.factorization p := by
    rw [dirichletLift_toNewform, DirichletCharacter.conductor_one]
    simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h0 := (toNewform g).qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hN hc
  rw [qExpansion_toNewform] at h0
  simp [normalizedHeckeCoeff, hp.ne_zero, h0]

/-- `(√p)^(n) · p^{-(n+1)/2} = p^{-1/2}` for an integer `n`. -/
private theorem sqrt_zpow_mul_rpow {p : ℝ} (hp : 0 < p) (n : ℤ) :
    Real.sqrt p ^ n * p ^ (-(((n : ℝ) + 1) / 2)) = p ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  congr 1
  ring

/-- **`|λ_g(p)| = p^{-1/2}` when `p ∥ q_g`** (Atkin–Lehner; Li, Theorem 3). -/
theorem abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpN : p ∣ level g) (hpsq : ¬ p ^ 2 ∣ level g) :
    |normalizedHeckeCoeff g p| = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have ha := (toNewform g).qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul (toNewform_χ g) hp
    hpN hpsq
  rw [qExpansion_toNewform] at ha
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  -- the coefficient is `∓ (√p)^(k-2)`, a real number
  have hre : |((qExpansion 1 ⇑g.f).coeff p).re| = Real.sqrt p ^ ((g.k : ℤ) - 2) := by
    rw [ha, ← Complex.ofReal_zpow]
    rcases (toNewform g).atkinLehnerSign_eq_one_or_neg_one (toNewform_χ g)
        (.of_not_sq_dvd hp hpN hpsq) with h | h <;>
      · rw [h]
        simp only [one_mul, neg_mul, neg_neg, Complex.neg_re, Complex.ofReal_re, abs_neg]
        exact abs_of_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _)
  have hk : ((weight g : ℝ) - 1) = (((g.k : ℤ) - 2 : ℤ) : ℝ) + 1 := by
    simp [weight]; ring
  simp only [normalizedHeckeCoeff, hp.ne_zero, ite_false]
  rw [abs_mul, hre, abs_of_pos (Real.rpow_pos_of_pos hp0 _), hk]
  exact sqrt_zpow_mul_rpow hp0 _


end AnalyticRankExpDecay

end
