module

public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Algebra.Order.Ring.Star

/-!
# The quadratic character attached to `m ≠ 0`

Write `|m| = b² a` with `a` squarefree (`squarefreePart`, `squarePartRoot`) and `m₀ = sign(m) a`
(`sqfreePart`), so that `m = b² m₀`, and let `χ₀ = (4m₀ / ·)` (`chiM`, TauCeti's `kroneckerChar`), a
Dirichlet character of modulus `|4m₀| ≤ 4|m|`. At an odd prime `p` with `v = v_p(m)`,
`χ₀(p) = (m₀/p)`, which is `0` if `v` is odd and `(m/p^v / p)` if `v` is even. This is the character
of the `L`-function in the Fourier coefficients of the Eisenstein series.

## Main results

* `eq_sq_mul_sqfreePart`: `m = b² m₀`.
* `natAbs_four_mul_sqfreePart_le`: the modulus of `χ₀` is at most `4|m|`.
* `chiM_prime`, `chiM_prime_odd`, `chiM_prime_even`: the values of `χ₀` at odd primes.
* `padicValInt_decomp`: `v_p(m) = 2 v_p(b) + v_p(m₀)` with `v_p(m₀) ≤ 1`.
-/

@[expose] public section

open Complex

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- `a` in `|m| = b² a`, `a` squarefree. -/
def squarefreePart (m : ℤ) : ℕ := (exists_sq_mul_squarefree m.natAbs).choose_spec.choose

/-- `b` in `|m| = b² a`. -/
def squarePartRoot (m : ℤ) : ℕ := (exists_sq_mul_squarefree m.natAbs).choose

theorem squarePartRoot_sq_mul (m : ℤ) : squarePartRoot m ^ 2 * squarefreePart m = m.natAbs :=
  (exists_sq_mul_squarefree m.natAbs).choose_spec.choose_spec.1

theorem squarefreePart_squarefree (m : ℤ) : Squarefree (squarefreePart m) :=
  (exists_sq_mul_squarefree m.natAbs).choose_spec.choose_spec.2

/-- The squarefree part `m₀ = sign(m) a`. -/
def sqfreePart (m : ℤ) : ℤ := m.sign * (squarefreePart m : ℤ)

theorem eq_sq_mul_sqfreePart (m : ℤ) : m = ((squarePartRoot m : ℕ) : ℤ) ^ 2 * sqfreePart m := by
  rw [sqfreePart]
  have h := congrArg (fun n : ℕ => (n : ℤ)) (squarePartRoot_sq_mul m)
  push_cast at h
  calc m = m.sign * |m| := (Int.sign_mul_abs m).symm
    _ = _ := by rw [← h]; ring

theorem sqfreePart_ne_zero {m : ℤ} (hm : m ≠ 0) : sqfreePart m ≠ 0 := by
  intro h
  apply hm
  rw [eq_sq_mul_sqfreePart m, h, mul_zero]

theorem squarePartRoot_ne_zero {m : ℤ} (hm : m ≠ 0) : squarePartRoot m ≠ 0 := by
  intro h
  apply hm
  rw [eq_sq_mul_sqfreePart m, h]; simp

theorem four_mul_modEq (m : ℤ) : 4 * sqfreePart m ≡ 0 [ZMOD 4] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)

/-- `χ₀ = (4m₀/·)`, a Dirichlet character modulo `|4m₀|`. -/
def chiM (m : ℤ) (hm : m ≠ 0) : DirichletCharacter ℂ (4 * sqfreePart m).natAbs :=
  TauCeti.kroneckerChar ℂ (4 * sqfreePart m) (Or.inl (four_mul_modEq m))
    (mul_ne_zero four_ne_zero (sqfreePart_ne_zero hm))

theorem natAbs_four_mul_sqfreePart_le (m : ℤ) : (4 * sqfreePart m).natAbs ≤ 4 * m.natAbs := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [sqfreePart]
  rw [Int.natAbs_mul, sqfreePart, Int.natAbs_mul]
  have h := squarePartRoot_sq_mul m
  have hs : (m.sign).natAbs ≤ 1 := by
    rcases Int.sign_trichotomy m with h | h | h <;> simp [h]
  have ha : squarefreePart m ≤ m.natAbs := by
    rw [← h]; exact Nat.le_mul_of_pos_left _ (by have := squarePartRoot_ne_zero hm; positivity)
  simp only [Int.natAbs_natCast]
  calc Int.natAbs 4 * ((m.sign).natAbs * squarefreePart m) ≤ 4 * (1 * m.natAbs) := by
        gcongr
        · norm_num
    _ = 4 * m.natAbs := by ring

theorem chiM_prime {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    chiM m hm p = legendreSym p (sqfreePart m) := by
  rw [chiM, TauCeti.kroneckerChar_natCast, TauCeti.kroneckerSym_eq_legendreSym _ p hp2,
    legendreSym.mul]
  have h4 : legendreSym p 4 = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    apply legendreSym.sq_one'
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have : (p : ℤ) ∣ 2 := h
    have h' : p ∣ 2 := by exact_mod_cast this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  rw [h4, one_mul]

/-- `v_p(m) = 2 v_p(b) + v_p(m₀)` with `v_p(m₀) ≤ 1`. -/
theorem padicValInt_decomp {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] :
    padicValInt p m = 2 * multiplicity p (squarePartRoot m) + padicValInt p (sqfreePart m) ∧
      padicValInt p (sqfreePart m) ≤ 1 := by
  have hb : ((squarePartRoot m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast squarePartRoot_ne_zero hm
  constructor
  · conv_lhs => rw [eq_sq_mul_sqfreePart m]
    rw [padicValInt.mul (pow_ne_zero 2 hb) (sqfreePart_ne_zero hm)]
    congr 1
    simp [padicValInt, Int.natAbs_pow]
  · rw [padicValInt, sqfreePart, Int.natAbs_mul, Int.natAbs_natCast]
    have hs : (m.sign).natAbs = 1 := by
      rcases Int.sign_trichotomy m with h | h | h
      · simp [h]
      · exact absurd (Int.sign_eq_zero_iff_zero.mp h) hm
      · simp [h]
    rw [hs, one_mul]
    have ha := squarefreePart_squarefree m
    have ha0 : squarefreePart m ≠ 0 := Squarefree.ne_zero ha
    rw [Nat.multiplicity_eq_factorization hp.out]
    exact Squarefree.natFactorization_le_one p ha

theorem chiM_prime_odd {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hodd : Odd (padicValInt p m)) : chiM m hm p = 0 := by
  rw [chiM_prime hm hp2]
  obtain ⟨h1, h2⟩ := padicValInt_decomp hm (p := p)
  have hv : padicValInt p (sqfreePart m) = 1 := by
    rcases Nat.lt_or_ge (padicValInt p (sqfreePart m)) 1 with h | h
    · exfalso
      have h0 : padicValInt p (sqfreePart m) = 0 := by omega
      rw [h0, add_zero] at h1
      rw [h1] at hodd
      exact Nat.not_even_iff_odd.mpr hodd (even_two_mul _)
    · omega
  have hdvd : (p : ℤ) ∣ sqfreePart m := by
    have := padicValInt_dvd (p := p) (sqfreePart m)
    rwa [hv, pow_one] at this
  have : ((sqfreePart m : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [(legendreSym.eq_zero_iff p _).mpr this]
  simp

theorem chiM_prime_even {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hev : Even (padicValInt p m)) :
    chiM m hm p = legendreSym p (m / ((p ^ padicValInt p m : ℕ) : ℤ)) := by
  rw [chiM_prime hm hp2]
  obtain ⟨h1, h2⟩ := padicValInt_decomp hm (p := p)
  have hv0 : padicValInt p (sqfreePart m) = 0 := by
    rcases Nat.lt_or_ge (padicValInt p (sqfreePart m)) 1 with h | h
    · omega
    · exfalso
      have h1' : padicValInt p (sqfreePart m) = 1 := by omega
      rw [h1'] at h1
      rw [h1] at hev
      exact Nat.not_even_iff_odd.mpr ⟨_, rfl⟩ hev
  rw [hv0, add_zero] at h1
  -- `b = p^t b'` with `p ∤ b'`
  set t := multiplicity p (squarePartRoot m)
  have hb0 := squarePartRoot_ne_zero hm
  obtain ⟨b', hb'⟩ : p ^ t ∣ squarePartRoot m := pow_multiplicity_dvd p (squarePartRoot m)
  have hb'p : ¬ p ∣ b' := by
    intro h
    have : p ^ (t + 1) ∣ squarePartRoot m := by
      rw [hb', pow_succ]; exact Nat.mul_dvd_mul_left _ h
    exact pow_succ_multiplicity_not_dvd hb0 this
  have hm' : m = ((p ^ padicValInt p m : ℕ) : ℤ) * ((b' : ℤ) ^ 2 * sqfreePart m) := by
    conv_lhs => rw [eq_sq_mul_sqfreePart m]
    rw [h1, hb']
    push_cast
    ring
  have hpv : ((p ^ padicValInt p m : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_pos hp.out.pos _).ne'
  have hq : m / ((p ^ padicValInt p m : ℕ) : ℤ) = (b' : ℤ) ^ 2 * sqfreePart m :=
    Int.ediv_eq_of_eq_mul_right hpv hm'
  rw [hq, legendreSym.mul, legendreSym.sq_one', one_mul]
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact hb'p (by exact_mod_cast h)


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
