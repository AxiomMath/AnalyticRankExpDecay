module

public import AnalyticRankExpDecay.Basic

import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification

import AnalyticRankExpDecay.NewForms.LocalFactor

/-!
# The coefficients of a newform at a prime

The local facts about the coefficients `a(n)` of a `HolomorphicNewform` `h` at a prime `p` that
the Atkin–Li argument uses, and the level raise `seqV e A : n ↦ 𝟙_{e ∣ n} A(n/e)` of a coefficient
sequence. (For `p ∣ q_h`, `a(p n) = a(p) a(n)` is `qExpansion_coeff_prime_mul_of_dvd` in
`Twists/Primitive/Local.lean`.)

## Main results

* `coeff_pow_mul_of_not_dvd`: `a(p^i n) = a(p^i) a(n)` for `p ∤ n`.
* `coeff_prime_mul_of_not_dvd_level`: for `p ∤ q_h`,
  `a(p n) = a(p) a(n) - 𝟙_{p ∣ n} p^{k-1} a(n/p)`.
* `coeff_prime_sq_of_factorization_eq_one`: for `p ∥ q_h`, `a(p)² = p^{k-2}`.
* `coeff_prime_eq_zero_of_two_le_factorization`: for `p² ∣ q_h`, `a(p) = 0`.
-/

@[expose] public section

open UpperHalfPlane

namespace AnalyticRankExpDecay

/-- The level raise `V_e` of a coefficient sequence: `n ↦ A (n / e)` if `e ∣ n`, else `0`. -/
noncomputable def seqV (e : ℕ) (A : ℕ → ℂ) (n : ℕ) : ℂ := if e ∣ n then A (n / e) else 0

/-- At coprime arguments the Hecke coefficient formula is `a(m n)`. -/
theorem heckeCoeff_eq_of_coprime_atkinLi {q k n m : ℕ} (a : ℕ → ℂ) (hmn : Nat.Coprime m n) :
    heckeCoeff q k n a m = a (m * n) := by
  unfold heckeCoeff
  rw [Nat.Coprime.gcd_eq_one hmn, Nat.divisors_one, Finset.filter_singleton,
    ite_eq_left (Nat.coprime_one_left q), Finset.sum_singleton]
  simp

/-- `a(p^i n) = a(p^i) a(n)` for `p ∤ n`. -/
theorem coeff_pow_mul_of_not_dvd (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (i : ℕ)
    {n : ℕ} (hn : ¬ p ∣ n) :
    (qExpansion 1 ⇑h.f).coeff (p ^ i * n) =
      (qExpansion 1 ⇑h.f).coeff (p ^ i) * (qExpansion 1 ⇑h.f).coeff n := by
  have hn0 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => hn (h0 ▸ dvd_zero p)
  have hcop : Nat.Coprime n (p ^ i) :=
    Nat.Coprime.pow_right i (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn))
  have := heckeCoeff_eq_mul_of_isHeckeEigenform h.isEigen h.normalized
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i hp.ne_zero)) hn0
  rw [heckeCoeff_eq_of_coprime_atkinLi _ hcop] at this
  rw [mul_comm (p ^ i) n, this]

/-- The Hecke relation at a good prime: `a(p n) = a(p) a(n) - p^{k-1} a(n/p) [p ∣ n]`. -/
theorem coeff_prime_mul_of_not_dvd_level (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpq : ¬ p ∣ h.q) (n : ℕ) :
    (qExpansion 1 ⇑h.f).coeff (p * n) =
      (qExpansion 1 ⇑h.f).coeff p * (qExpansion 1 ⇑h.f).coeff n -
        (p : ℂ) ^ (h.k - 1) * seqV p (fun m => (qExpansion 1 ⇑h.f).coeff m) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seqV, qExpansion_coeff_zero_cuspSpace]
  have heig := heckeCoeff_eq_mul_of_isHeckeEigenform h.isEigen h.normalized hp.one_lt.le hn
  have hpR : Nat.Coprime p h.q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpq
  unfold heckeCoeff at heig
  by_cases hpn : p ∣ n
  · have hg : Nat.gcd n p = p := Nat.gcd_eq_right hpn
    have hset : (Nat.gcd n p).divisors.filter (fun d => Nat.Coprime d h.q) = {1, p} := by
      rw [hg, hp.divisors]
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Nat.coprime_one_left _⟩
        · exact ⟨Or.inr rfl, hpR⟩
    rw [hset, Finset.sum_insert (by simpa using hp.one_lt.ne), Finset.sum_singleton] at heig
    obtain ⟨n', rfl⟩ := hpn
    have e1 : p * n' * p / 1 ^ 2 = p * (p * n') := by rw [one_pow, Nat.div_one]; ring
    have e2 : p * n' * p / p ^ 2 = n' := by
      rw [show p * n' * p = n' * p ^ 2 by ring, Nat.mul_div_cancel _ (pow_pos hp.pos 2)]
    rw [e1, e2, Nat.cast_one, one_pow, one_mul] at heig
    simp only [seqV, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n' hp.pos]
    rw [← heig]
    push_cast
    ring
  · have hg : Nat.gcd n p = 1 :=
      Nat.Coprime.gcd_eq_one (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn))
    rw [hg, Nat.divisors_one, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left _),
      Finset.sum_singleton] at heig
    simp only [Nat.cast_one, one_pow, Nat.div_one, one_mul] at heig
    simp only [seqV, hpn, ite_false, mul_zero, sub_zero]
    rw [mul_comm p n, heig]

/-- At a prime with `p ∥ q_h`: `a(p)² = p^{k-2}`. -/
theorem coeff_prime_sq_of_factorization_eq_one (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hb : h.q.factorization p = 1) :
    (qExpansion 1 ⇑h.f).coeff p ^ 2 = (p : ℂ) ^ (h.k - 2) := by
  have hpN : p ∣ h.q := Nat.dvd_of_factorization_pos (by omega)
  have hpsq : ¬ p ^ 2 ∣ h.q := fun h2 => by
    have := (hp.pow_dvd_iff_le_factorization (NeZero.ne h.q)).mp h2
    omega
  have ha := (toNewform h).qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul (toNewform_χ h) hp
    hpN hpsq
  rw [qExpansion_toNewform] at ha
  rw [ha]
  have hk : 2 ≤ h.k := h.two_le_k
  have hε := (toNewform h).atkinLehnerSign_eq_one_or_neg_one (toNewform_χ h)
    (.of_not_sq_dvd hp hpN hpsq)
  have hsq : (((Real.sqrt p : ℝ) : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hz : ((Real.sqrt p : ℝ) : ℂ) ^ ((h.k : ℤ) - 2) = ((Real.sqrt p : ℝ) : ℂ) ^ (h.k - 2) := by
    rw [show (h.k : ℤ) - 2 = ((h.k - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hz, neg_sq, mul_pow, ← pow_mul, mul_comm (h.k - 2) 2, pow_mul, hsq]
  rcases hε with e | e <;> rw [e] <;> norm_num

/-- At a prime with `p² ∣ q_h`: `a(p) = 0`. -/
theorem coeff_prime_eq_zero_of_two_le_factorization (h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hb : 2 ≤ h.q.factorization p) : (qExpansion 1 ⇑h.f).coeff p = 0 := by
  have hc : (toNewform h).dirichletLift.conductor.factorization p < h.q.factorization p := by
    rw [dirichletLift_toNewform, DirichletCharacter.conductor_one]
    simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h0 := (toNewform h).qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp hb hc
  rwa [qExpansion_toNewform] at h0

end AnalyticRankExpDecay

end
