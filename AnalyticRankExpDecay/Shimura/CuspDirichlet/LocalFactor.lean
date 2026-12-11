module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.RootCount

import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalValues

/-!
# The local Euler factor of `∑ β_m(c) c^{-w}` at an odd prime

For an odd prime `p`, `m ≠ 0` and `v = v_p(m)`, the local factor is the polynomial
`L_p(X) = ∑_{e ≤ v+1} β_m(p^e) X^e` (`locL`; `β_m(p^e) = 0` for `e ≥ v + 2`), and

`L_p(X) (1 - c X) = (1 - X²) R_p(X)`,

with `c = 0` for odd `v`, `c = (m/p^v / p)` for even `v`, and the explicit polynomial (`locR`)
`R_p = ∑_{i ≤ (v-1)/2} p^i X^{2i}` for odd `v`,
`R_p = (∑_{i < v/2} p^i X^{2i})(1 - cX) + p^{v/2} X^v` for even `v` (so `R_p = 1` for `v = 0`).
The proof telescopes `β_m(p^e) = ρ_m(p^e) - ρ_m(p^{e-1})` against the values of `ρ_m` of
`CuspDirichlet/LocalValues.lean`. This is the local content of Zagier's
`L_Δ(s) = L(s, χ_{Δ₀}) ∑_{d ∣ f} μ(d) χ_{Δ₀}(d) d^{-s} σ_{1-2s}(f/d)`.

## Main results

* `locL_eq`: `L_p` as a telescoped sum of root counts.
* `locL_mul`: `L_p(X) (1 - cX) = (1 - X²) R_p(X)`.

## References

* D. Zagier, *Modular forms whose Fourier coefficients involve zeta-functions of quadratic fields*,
  in *Modular Functions of One Variable VI*, Lecture Notes in Math. 627, Springer, Berlin, 1977,
  105–169.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- `L_p(X) = ∑_{e < v + 2} β_m(p^e) X^e`, `v = v_p(m)`. -/
def locL (m : ℤ) (p : ℕ) (X : ℂ) : ℂ :=
  ∑ e ∈ range (padicValInt p m + 2), (beta m (p ^ e) : ℂ) * X ^ e

/-- The polynomial `R_p`. -/
def locR (m : ℤ) (p : ℕ) (c X : ℂ) : ℂ :=
  if Odd (padicValInt p m) then
    ∑ i ∈ range (padicValInt p m / 2 + 1), (p : ℂ) ^ i * X ^ (2 * i)
  else
    (∑ i ∈ range (padicValInt p m / 2), (p : ℂ) ^ i * X ^ (2 * i)) * (1 - c * X) +
      (p : ℂ) ^ (padicValInt p m / 2) * X ^ (padicValInt p m)

/-- `∑_{e ≤ 2j+1} p^{⌊e/2⌋} X^e = (1 + X) ∑_{i ≤ j} p^i X^{2i}`. -/
theorem sum_floor_odd (p : ℕ) (X : ℂ) (j : ℕ) :
    ∑ e ∈ range (2 * j + 2), (p : ℂ) ^ (e / 2) * X ^ e =
      (1 + X) * ∑ i ∈ range (j + 1), (p : ℂ) ^ i * X ^ (2 * i) := by
  induction j with
  | zero => simp [Finset.sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := j + 1)]
    rw [show (2 * j + 2) / 2 = j + 1 by omega, show (2 * j + 2 + 1) / 2 = j + 1 by omega]
    ring

/-- `∑_{e ≤ 2j} p^{⌊e/2⌋} X^e = (1 + X) ∑_{i < j} p^i X^{2i} + p^j X^{2j}`. -/
theorem sum_floor_even (p : ℕ) (X : ℂ) (j : ℕ) :
    ∑ e ∈ range (2 * j + 1), (p : ℂ) ^ (e / 2) * X ^ e =
      (1 + X) * (∑ i ∈ range j, (p : ℂ) ^ i * X ^ (2 * i)) + (p : ℂ) ^ j * X ^ (2 * j) := by
  rcases j with _ | j
  · simp
  · rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, Finset.sum_range_succ, sum_floor_odd]
    rw [show (2 * j + 2) / 2 = j + 1 by omega]
    ring_nf

theorem rootCountFn_one (m : ℤ) : rootCountFn m 1 = 1 := by
  simp [rootCountFn]

/-- Telescoping: `∑_{e ≤ n} (r_e - r_{e-1}) X^e = (1 - X) ∑_{e < n} r_e X^e + r_n X^n`. -/
theorem sum_telescope (r : ℕ → ℂ) (X : ℂ) (n : ℕ) :
    r 0 + ∑ e ∈ range n, (r (e + 1) - r e) * X ^ (e + 1) =
      (1 - X) * (∑ e ∈ range n, r e * X ^ e) + r n * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
    ring

theorem locL_eq (m : ℤ) {p : ℕ} (hp : p.Prime) (X : ℂ) :
    locL m p X = (1 - X) * (∑ e ∈ range (padicValInt p m + 1),
      (rootCountFn m (p ^ e) : ℂ) * X ^ e) +
        (rootCountFn m (p ^ (padicValInt p m + 1)) : ℂ) * X ^ (padicValInt p m + 1) := by
  rw [locL, Finset.sum_range_succ', ← sum_telescope]
  simp only [pow_zero, beta_one, Int.cast_one, one_mul, rootCountFn_one, Nat.cast_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [beta_prime_pow m hp (by omega), Nat.add_sub_cancel]
  push_cast
  ring

/-- **The local identity** `L_p(X)(1 - cX) = (1 - X²) R_p(X)`. -/
theorem locL_mul {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ℂ}
    (hc : (Odd (padicValInt p m) → c = 0) ∧
      (Even (padicValInt p m) → c = legendreSym p (m / ((p ^ padicValInt p m : ℕ) : ℤ))))
    (X : ℂ) :
    locL m p X * (1 - c * X) = (1 - X ^ 2) * locR m p c X := by
  set v := padicValInt p m with hv
  have hdv : ((p ^ v : ℕ) : ℤ) ∣ m := by push_cast; exact padicValInt_dvd m
  have hndv : ¬ ((p ^ (v + 1) : ℕ) : ℤ) ∣ m := by
    push_cast
    rw [padicValInt_dvd_iff]
    push Not
    exact ⟨hm, by omega⟩
  have hρ : ∀ e ∈ range (v + 1), (rootCountFn m (p ^ e) : ℂ) * X ^ e =
      (p : ℂ) ^ (e / 2) * X ^ e := by
    intro e he
    have : e ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [rootCountFn_prime_pow_of_dvd hp.out
      ((by exact_mod_cast pow_dvd_pow p this : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ v : ℕ) : ℤ)).trans hdv)]
    push_cast; ring
  rw [locL_eq m hp.out, ← hv, Finset.sum_congr rfl hρ,
    rootCountFn_prime_pow_succ hp.out hdv hndv, locR, ← hv]
  rcases Nat.even_or_odd v with hev | hodd
  · obtain ⟨j, hj⟩ := hev
    have hvj : v = 2 * j := by omega
    have hnodd : ¬ Odd v := Nat.not_odd_iff_even.mpr ⟨j, hj⟩
    rw [ite_eq_left ⟨j, hj⟩, ite_eq_right hnodd]
    have hc' : c = legendreSym p (m / ((p ^ v : ℕ) : ℤ)) := hc.2 ⟨j, hj⟩
    have hndvq : ¬ (p : ℤ) ∣ m / ((p ^ v : ℕ) : ℤ) := by
      intro h
      apply hndv
      obtain ⟨u, hu⟩ := hdv
      have hpv : ((p ^ v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos _).ne'
      rw [hu, Int.mul_ediv_cancel_left _ hpv] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by rw [hu, ht]; push_cast; ring⟩
    have hrc := rootCountFn_prime_of_not_dvd hp2 (m := m / ((p ^ v : ℕ) : ℤ))
    have hc2 : c ^ 2 = 1 := by
      rw [hc']
      have := legendreSym.sq_one p (a := m / ((p ^ v : ℕ) : ℤ)) (by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hndvq)
      exact_mod_cast this
    have hρst : ((p ^ (v / 2) * rootCountFn (m / ((p ^ v : ℕ) : ℤ)) p : ℕ) : ℂ) =
        (p : ℂ) ^ j * (1 + c) := by
      have : ((rootCountFn (m / ((p ^ (2 * j) : ℕ) : ℤ)) p : ℕ) : ℂ) =
          ((1 + legendreSym p (m / ((p ^ (2 * j) : ℕ) : ℤ)) : ℤ) : ℂ) := by
        rw [← hvj]; exact_mod_cast hrc
      rw [hc', hvj, show 2 * j / 2 = j by omega, Nat.cast_mul, this]
      push_cast; ring
    rw [hρst, hvj, sum_floor_even, show 2 * j / 2 = j by omega]
    linear_combination (-((p : ℂ) ^ j * X ^ (2 * j)) * X ^ 2) * hc2
  · obtain ⟨j, hj⟩ := hodd
    have hnev : ¬ Even v := Nat.not_even_iff_odd.mpr ⟨j, hj⟩
    rw [ite_eq_right hnev, ite_eq_left ⟨j, hj⟩, hc.1 ⟨j, hj⟩, hj, sum_floor_odd,
      show (2 * j + 1) / 2 = j by omega]
    push_cast
    ring


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
