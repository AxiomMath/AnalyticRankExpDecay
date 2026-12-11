module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalFactor
public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Split

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalValues

/-!
# The prime-to-`N` part `L(betaCoprimePart, w)`: local factors

The local factors of the multiplicative function `betaCoprimePart N m` of
`CuspDirichlet/Split.lean`: at a prime `p ∣ N` the local series is `1`; at an odd prime `p ∤ N` and
for `m ≠ 0` it is the polynomial `L_p(p^{-w})` of `CuspDirichlet/LocalFactor.lean`; for `m = 0` it
comes from `∑_e β_0(p^e) X^e = (1 - X²)/(1 - pX²)`. These are the local factors that
`LSeries_eq_of_local` takes.

## Main results

* `term_prime_pow`: `LSeries.term` at a prime power.
* `tsum_term_betaCoprimePart_of_dvd`: the local factor `1` at `p ∣ N`.
* `tsum_term_betaCoprimePart_of_ne_zero`: the local factor `L_p(p^{-w})` at an odd prime `p ∤ N`,
  `m ≠ 0`.
* `hasSum_beta_zero_prime_pow`: `∑_e β_0(p^e) X^e = (1 - X²)/(1 - pX²)`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped LSeries.notation

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

theorem betaCoprimePart_one (N : ℕ) (m : ℤ) : betaCoprimePart N m 1 = 1 := by
  simp [betaCoprimePart, beta_one]

theorem betaCoprimePart_mul (N : ℕ) (m : ℤ) {a b : ℕ} (hab : Nat.Coprime a b) :
    betaCoprimePart N m (a * b) = betaCoprimePart N m a * betaCoprimePart N m b := by
  unfold betaCoprimePart
  by_cases ha : Nat.Coprime a N <;> by_cases hb : Nat.Coprime b N
  · rw [ite_eq_left (Nat.Coprime.mul_left ha hb), ite_eq_left ha, ite_eq_left hb,
      (beta_isMultiplicative m).map_mul_of_coprime hab]; push_cast; ring
  · rw [ite_eq_right (fun h => hb (Nat.Coprime.coprime_mul_left h)), ite_eq_right hb, mul_zero]
  · rw [ite_eq_right (fun h => ha (Nat.Coprime.coprime_mul_right h)), ite_eq_right ha, zero_mul]
  · rw [ite_eq_right (fun h => ha (Nat.Coprime.coprime_mul_right h)), ite_eq_right ha, zero_mul]

theorem term_prime_pow (f : ℕ → ℂ) (w : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    LSeries.term f w (p ^ e) = f (p ^ e) * ((p : ℂ) ^ (-w)) ^ e := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), natCast_pow_cpow, Complex.cpow_neg,
    inv_pow, div_eq_mul_inv]

/-! ### Local factors -/

theorem tsum_term_betaCoprimePart_of_dvd {N : ℕ} (m : ℤ) (w : ℂ) {p : ℕ} (hp : p.Prime)
    (hpN : p ∣ N) : ∑' e, LSeries.term (betaCoprimePart N m) w (p ^ e) = 1 := by
  rw [tsum_eq_single 0]
  · simp [betaCoprimePart_one]
  · intro e he
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), betaCoprimePart, ite_eq_right, zero_div]
    intro h
    have : p ∣ Nat.gcd (p ^ e) N := Nat.dvd_gcd (dvd_pow_self p he) hpN
    rw [h] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem term_betaCoprimePart_of_not_dvd {N : ℕ} (m : ℤ) (w : ℂ) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N)
    (e : ℕ) : LSeries.term (betaCoprimePart N m) w (p ^ e) = (beta m (p ^ e) : ℂ) *
        ((p : ℂ) ^ (-w)) ^ e := by
  rw [term_prime_pow _ _ hp, betaCoprimePart, ite_eq_left]
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)

theorem tsum_term_betaCoprimePart_of_ne_zero {N : ℕ} {m : ℤ} (hm : m ≠ 0) (w : ℂ) {p : ℕ}
    (hp : p.Prime)
    (hp2 : p ≠ 2) (hpN : ¬ p ∣ N) :
    ∑' e, LSeries.term (betaCoprimePart N m) w (p ^ e) = locL m p ((p : ℂ) ^ (-w)) := by
  rw [locL, ← Finset.sum_congr rfl (fun e _ => (term_betaCoprimePart_of_not_dvd m w hp hpN e))]
  apply tsum_eq_sum
  intro e he
  rw [term_betaCoprimePart_of_not_dvd m w hp hpN e]
  have he' : padicValInt p m + 2 ≤ e := by simpa using he
  have hz : beta m (p ^ e) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    apply beta_prime_pow_eq_zero hp hp2 (by omega)
    intro h
    have h1 : (p : ℤ) ^ (e - 1) ∣ m := by exact_mod_cast h
    rw [padicValInt_dvd_iff] at h1
    rcases h1 with h1 | h1
    · exact hm h1
    · omega
  rw [hz]; simp

theorem beta_zero_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (beta 0 (p ^ (e + 1)) : ℂ) = (p : ℂ) ^ ((e + 1) / 2) - (p : ℂ) ^ (e / 2) := by
  rw [beta_prime_pow 0 hp (by omega), rootCountFn_prime_pow_of_dvd hp (dvd_zero _),
    rootCountFn_prime_pow_of_dvd hp (dvd_zero _), Nat.add_sub_cancel]
  push_cast
  ring

/-- `∑_e β_0(p^e) X^e = (1 - X²)/(1 - pX²)`. -/
theorem hasSum_beta_zero_prime_pow {p : ℕ} (hp : p.Prime) {X : ℂ} (hX : ‖(p : ℂ) * X ^ 2‖ < 1) :
    HasSum (fun e : ℕ => (beta 0 (p ^ e) : ℂ) * X ^ e) ((1 - X ^ 2) * (1 - p * X ^ 2)⁻¹) := by
  have hgeo := hasSum_geometric_of_norm_lt_one hX
  have he : HasSum (fun k : ℕ => (p : ℂ) ^ ((2 * k) / 2) * X ^ (2 * k)) ((1 - p * X ^ 2)⁻¹) := by
    have : (fun k : ℕ => (p : ℂ) ^ ((2 * k) / 2) * X ^ (2 * k)) =
        fun k : ℕ => ((p : ℂ) * X ^ 2) ^ k := by
      funext k; rw [show 2 * k / 2 = k by omega, mul_pow, pow_mul]
    rw [this]; exact hgeo
  have ho : HasSum (fun k : ℕ => (p : ℂ) ^ ((2 * k + 1) / 2) * X ^ (2 * k + 1))
      (X * (1 - p * X ^ 2)⁻¹) := by
    have : (fun k : ℕ => (p : ℂ) ^ ((2 * k + 1) / 2) * X ^ (2 * k + 1)) =
        fun k : ℕ => X * ((p : ℂ) * X ^ 2) ^ k := by
      funext k; rw [show (2 * k + 1) / 2 = k by omega, mul_pow, pow_succ, pow_mul]; ring
    rw [this]; exact hgeo.mul_left X
  have hS : HasSum (fun e : ℕ => (p : ℂ) ^ (e / 2) * X ^ e)
      ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹) :=
    HasSum.even_add_odd (f := fun e : ℕ => (p : ℂ) ^ (e / 2) * X ^ e) he ho
  have hS1 : HasSum (fun e : ℕ => X * ((p : ℂ) ^ (e / 2) * X ^ e))
      (X * ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹)) := hS.mul_left X
  -- the series of `β`
  have hβ : HasSum (fun e : ℕ => (beta 0 (p ^ (e + 1)) : ℂ) * X ^ (e + 1))
      ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹ - 1 -
        X * ((1 - p * X ^ 2)⁻¹ + X * (1 - p * X ^ 2)⁻¹)) := by
    have h2 := ((hasSum_nat_add_iff' 1).mpr hS).sub hS1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_div, pow_zero, mul_one] at h2
    convert h2 using 1
    funext e
    rw [beta_zero_prime_pow_succ hp e, pow_succ]
    ring
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  convert hβ using 1
  rw [show ((beta 0 1 : ℤ) : ℂ) = 1 by rw [beta_one]; simp]
  have hne : (1 : ℂ) - p * X ^ 2 ≠ 0 := by
    intro h
    have : (p : ℂ) * X ^ 2 = 1 := by linear_combination -h
    rw [this, norm_one] at hX
    exact lt_irrefl _ hX
  field_simp
  ring


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
