module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount

import AnalyticRankExpDecay.Shimura.CuspDirichlet.KFormula

/-!
# Local values of `ρ_m` and `β_m`

The values of the root count `ρ_m(d) = #{y mod d : y² ≡ m}` and of `β_m = μ * ρ_m` at prime
powers, by counting the solutions of `y² ≡ m (mod p^a)` directly.

## Main results

* `beta_prime_pow`: `β_m(p^a) = ρ_m(p^a) - ρ_m(p^{a-1})` for `a ≥ 1`.
* `rootCountFn_prime_pow_of_dvd`: `ρ_m(p^a) = p^{⌊a/2⌋}` when `p^a ∣ m`.
* `rootCountFn_prime_pow_succ`: for `p^v ∥ m`, `ρ_m(p^{v+1}) = 0` (`v` odd) and
  `p^{v/2} ρ_{m/p^v}(p)` (`v` even).
* `rootCountFn_prime_of_not_dvd`: `ρ_m(p) = 1 + (m/p)` for an odd prime `p ∤ m`.
* `rootCountFn_two`, `rootCountFn_four`, `beta_four_ne_zero`: the values at `2` and `4`.
* `beta_prime_pow_eq_zero`: `β_m(p^a) = 0` for an odd prime `p` with `p^{a-1} ∤ m`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped ArithmeticFunction.Moebius

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

theorem beta_one (m : ℤ) : beta m 1 = 1 := (beta_isMultiplicative m).map_one

theorem beta_prime_pow (m : ℤ) {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    beta m (p ^ a) = (rootCountFn m (p ^ a) : ℤ) - rootCountFn m (p ^ (a - 1)) := by
  rw [beta_apply_eq_sum, Nat.divisors_prime_pow hp, Finset.sum_map]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∀ i ∈ range b, (μ ((Function.Embedding.mk (fun i => p ^ i)
      (Nat.pow_right_injective hp.two_le)) (i + 1 + 1)) : ℤ) *
      (rootCountFn m (p ^ (b + 1) / (Function.Embedding.mk (fun i => p ^ i)
        (Nat.pow_right_injective hp.two_le)) (i + 1 + 1)) : ℤ) = 0 := by
    intro i _
    simp only [Function.Embedding.coeFn_mk]
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero hzero]
  simp only [Function.Embedding.coeFn_mk, pow_zero, zero_add, pow_one, moebius_apply_one,
    Nat.div_one, moebius_apply_prime hp, Nat.add_sub_cancel]
  rw [show p ^ (b + 1) / p = p ^ b by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]]
  ring

/-- `#{y < M : d ∣ y} = M/d` for `d ∣ M`. -/
theorem card_filter_dvd_range {d M : ℕ} (hd : 0 < d) (hdM : d ∣ M) :
    ((range M).filter (fun y => d ∣ y)).card = M / d := by
  obtain ⟨k, rfl⟩ := hdM
  rw [Nat.mul_div_cancel_left _ hd, Finset.card_filter, mul_comm, sum_range_mul]
  have : ∀ q : ℕ, (∑ r ∈ range d, if d ∣ q * d + r then 1 else 0) = 1 := by
    intro q
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r hr hr0
      have : ¬ d ∣ q * d + r := by
        intro h
        have h2 : d ∣ r := (Nat.dvd_add_right (dvd_mul_left d q)).mp h
        exact hr0 (Nat.eq_zero_of_dvd_of_lt h2 (Finset.mem_range.mp hr))
      simp [this]
    · intro h; simp at h; omega
  simp [this]

/-- `p^a ∣ y² ↔ p^{⌈a/2⌉} ∣ y`. -/
theorem prime_pow_dvd_sq_iff {p : ℕ} (hp : p.Prime) (a y : ℕ) :
    p ^ a ∣ y ^ 2 ↔ p ^ ((a + 1) / 2) ∣ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  rw [hp.pow_dvd_iff_le_factorization (by positivity), hp.pow_dvd_iff_le_factorization hy.ne',
    Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  omega

theorem rootCountFn_prime_pow_of_dvd {p : ℕ} (hp : p.Prime) {a : ℕ} {m : ℤ}
    (h : ((p ^ a : ℕ) : ℤ) ∣ m) : rootCountFn m (p ^ a) = p ^ (a / 2) := by
  rw [rootCountFn]
  have hiff : ∀ y : ℕ, ((p ^ a : ℕ) : ℤ) ∣ m - (y : ℤ) ^ 2 ↔ p ^ ((a + 1) / 2) ∣ y := by
    intro y
    rw [← prime_pow_dvd_sq_iff hp]
    constructor
    · intro h'
      have := dvd_sub h h'
      simp only [sub_sub_cancel] at this
      exact_mod_cast this
    · intro h'
      exact dvd_sub h (by exact_mod_cast h')
  simp_rw [hiff]
  rw [card_filter_dvd_range (pow_pos hp.pos _) (pow_dvd_pow p (by omega)), Nat.pow_div (by omega)
    hp.pos]
  congr 1
  omega

theorem rootCountFn_prime_of_not_dvd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℤ} : (rootCountFn m p : ℤ) = 1 + legendreSym p m := by
  rw [rootCountFn_eq_card, legendreSym]
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have := quadraticChar_card_sqrts hc (m : ZMod p)
  rw [Set.toFinset_ofPred] at this
  rw [this]; ring

theorem rootCountFn_two (m : ℤ) : rootCountFn m 2 = 1 := by
  have h : ∀ y : ℕ, ((2 : ℕ) : ℤ) ∣ m - (y : ℤ) ^ 2 ↔ ((2 : ℕ) : ℤ) ∣ (m % 2) - (y : ℤ) ^ 2 := by
    intro y
    have : m = m % 2 + 2 * (m / 2) := by omega
    constructor
    · intro h'; rw [this] at h'; have := dvd_sub h' (dvd_mul_right (2 : ℤ) (m / 2))
      convert this using 1; ring
    · intro h'; rw [this]; have := dvd_add h' (dvd_mul_right (2 : ℤ) (m / 2))
      convert this using 1; ring
  rw [rootCountFn]
  simp_rw [h]
  rcases Int.emod_two_eq_zero_or_one m with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem rootCountFn_four (m : ℤ) : rootCountFn m 4 = 0 ∨ rootCountFn m 4 = 2 := by
  have h : ∀ y : ℕ, ((4 : ℕ) : ℤ) ∣ m - (y : ℤ) ^ 2 ↔ ((4 : ℕ) : ℤ) ∣ (m % 4) - (y : ℤ) ^ 2 := by
    intro y
    have : m = m % 4 + 4 * (m / 4) := by omega
    constructor
    · intro h'; rw [this] at h'; have := dvd_sub h' (dvd_mul_right (4 : ℤ) (m / 4))
      convert this using 1; ring
    · intro h'; rw [this]; have := dvd_add h' (dvd_mul_right (4 : ℤ) (m / 4))
      convert this using 1; ring
  rw [rootCountFn]
  simp_rw [h]
  have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases this with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

theorem beta_four_ne_zero (m : ℤ) : beta m 4 ≠ 0 := by
  have h := beta_prime_pow m Nat.prime_two (a := 2) (by norm_num)
  norm_num at h
  rw [h, rootCountFn_two]
  rcases rootCountFn_four m with h4 | h4 <;> rw [h4] <;> norm_num

/-- `β_m(p^a) = 0` for an odd prime `p` with `p^{a-1} ∤ m`. -/
theorem beta_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℕ} (ha : 1 ≤ a)
    {m : ℤ} (hm : ¬ ((p ^ (a - 1) : ℕ) : ℤ) ∣ m) : beta m (p ^ a) = 0 := by
  have h := beta_four_mul_prime_pow_eq_zero hp ha hm
  have hcop : Nat.Coprime 4 (p ^ a) := by
    apply Nat.Coprime.pow_right
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  rw [(beta_isMultiplicative m).map_mul_of_coprime hcop] at h
  rcases mul_eq_zero.mp h with h4 | h4
  · exact absurd h4 (beta_four_ne_zero m)
  · exact h4

/-- For `p^v ∥ m`: `ρ_m(p^{v+1}) = 0` for odd `v`, and `= p^{v/2} ρ_{m/p^v}(p)` for even `v`. -/
theorem rootCountFn_prime_pow_succ {p : ℕ} (hp : p.Prime) {v : ℕ} {m : ℤ}
    (hv : ((p ^ v : ℕ) : ℤ) ∣ m) (hv' : ¬ ((p ^ (v + 1) : ℕ) : ℤ) ∣ m) :
    rootCountFn m (p ^ (v + 1)) =
      if Even v then p ^ (v / 2) * rootCountFn (m / ((p ^ v : ℕ) : ℤ)) p else 0 := by
  have hp0 : 0 < p := hp.pos
  -- every root has `v_p(y²) = v`
  have hroot : ∀ y : ℕ, ((p ^ (v + 1) : ℕ) : ℤ) ∣ m - (y : ℤ) ^ 2 →
      p ^ v ∣ y ^ 2 ∧ ¬ p ^ (v + 1) ∣ y ^ 2 := by
    intro y hy
    have h1 : ((p ^ v : ℕ) : ℤ) ∣ m - (y : ℤ) ^ 2 :=
      (by exact_mod_cast pow_dvd_pow p (Nat.le_succ v) : ((p ^ v : ℕ) : ℤ) ∣ _).trans hy
    constructor
    · have := dvd_sub hv h1
      simp only [sub_sub_cancel] at this
      exact_mod_cast this
    · intro h2
      apply hv'
      have : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 := by exact_mod_cast h2
      have := dvd_add hy this
      simpa using this
  split_ifs with hev
  · obtain ⟨j, hj⟩ := hev
    have hvj : v = 2 * j := by omega
    subst hvj
    have hj2 : 2 * j / 2 = j := by omega
    rw [hj2]
    obtain ⟨m', hm'⟩ := hv
    have hpj : (((p ^ (2 * j) : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast (pow_pos hp0 _).ne'
    rw [hm', Int.mul_ediv_cancel_left _ hpj]
    -- the roots are `p^j t` with `t < p^{j+1}`, `p ∣ m' - t²`
    have hcount := card_filter_dvd_sub_sq m' (c := p ^ (j + 1)) (d := p)
      (dvd_pow_self p (by omega))
    rw [pow_succ, Nat.mul_div_cancel _ hp0] at hcount
    rw [rootCountFn, ← hcount, ← pow_succ]
    symm
    refine Finset.card_bij' (fun t _ => p ^ j * t) (fun y _ => y / p ^ j) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨?_, ?_⟩
      · calc p ^ j * t < p ^ j * p ^ (j + 1) := Nat.mul_lt_mul_of_pos_left ht.1 (pow_pos hp0 _)
          _ = p ^ (2 * j + 1) := by rw [← pow_add]; congr 1; omega
      · obtain ⟨u, hu⟩ := ht.2
        refine ⟨u, ?_⟩
        push_cast at hu ⊢
        linear_combination ((p : ℤ) ^ (2 * j)) * hu
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
      obtain ⟨h1, -⟩ := hroot y (by rw [hm']; exact hy.2)
      have hdiv : p ^ j ∣ y := by
        have := (prime_pow_dvd_sq_iff hp (2 * j) y).mp h1
        rwa [show (2 * j + 1) / 2 = j by omega] at this
      obtain ⟨t, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ (pow_pos hp0 _)]
      refine ⟨?_, ?_⟩
      · have := hy.1
        rw [show 2 * j + 1 = j + (j + 1) by omega, pow_add] at this
        exact Nat.lt_of_mul_lt_mul_left this
      · obtain ⟨u, hu⟩ := hy.2
        refine ⟨u, ?_⟩
        push_cast at hu ⊢
        have hpj' : (p : ℤ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp0.ne')
        apply mul_left_cancel₀ hpj'
        linear_combination hu
    · intro t _
      exact Nat.mul_div_cancel_left _ (pow_pos hp0 _)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨h1, -⟩ := hroot y (by rw [hm']; exact hy.2)
      have hdiv : p ^ j ∣ y := by
        have := (prime_pow_dvd_sq_iff hp (2 * j) y).mp h1
        rwa [show (2 * j + 1) / 2 = j by omega] at this
      exact Nat.mul_div_cancel' hdiv
  · rw [rootCountFn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    obtain ⟨h1, h2⟩ := hroot y hy
    rw [prime_pow_dvd_sq_iff hp] at h1 h2
    apply h2
    rwa [show (v + 1 + 1) / 2 = (v + 1) / 2 by
      rcases Nat.even_or_odd v with h | ⟨i, hi⟩
      · exact absurd h hev
      · omega]


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
