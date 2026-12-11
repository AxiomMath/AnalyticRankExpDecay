module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Character
public import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalFactor
public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Split
public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.NumberTheory.DirichletCharacter.Bounds

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.CuspDirichlet.EulerH
import AnalyticRankExpDecay.Shimura.CuspDirichlet.HLocal
import AnalyticRankExpDecay.Shimura.CuspDirichlet.KFormula
import AnalyticRankExpDecay.Shimura.CuspDirichlet.LocalValues
import AnalyticRankExpDecay.Shimura.CuspDirichlet.Zero

/-!
# The non-constant terms, `m ≠ 0`

The two factors of `L(fN_m, w) = L(betaSmoothPart, w) L(betaCoprimePart, w)`
(`CuspDirichlet/Split.lean`) for `m ≠ 0`. The `N`-part `betaSmoothPart N m` vanishes off the
divisors of `8N|m|` (by the vanishing of `β_m` at high prime powers, `CuspDirichlet/KFormula.lean`),
so its `L`-series is a finite Dirichlet polynomial. The prime-to-`N` part (`2 ∣ N`) is, by
`LSeries_eq_of_local` and the local factors of `CuspDirichlet/HLocal.lean`,

`L(betaCoprimePart, w) = ζ^{(N)}(2w)⁻¹ L(w, χ₀) ∏_{p ∣ N} (1 - χ₀(p) p^{-w}) ∏_{p ∈ T} R_p(p^{-w})`,

with `χ₀ = chiM m` and `T` the primes of `m` prime to `N` (`badT`).

## Main results

* `betaSmoothPart_eq_zero_of_not_dvd`, `LSeries_betaSmoothPart_eq_sum`: the `N`-part is a finite sum
  over the divisors of `8N|m|`.
* `LSeries_betaCoprimePart_of_ne_zero`: the formula for `L(betaCoprimePart, w)` above.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped LSeries.notation

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-! ### The `N`-part is a finite sum -/

theorem padicValInt_eq_factorization {p : ℕ} (hp : p.Prime) (m : ℤ) :
    padicValInt p m = m.natAbs.factorization p := by
  rw [padicValInt, Nat.multiplicity_eq_factorization hp]

theorem not_dvd_of_factorization_lt {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) {e : ℕ}
    (he : m.natAbs.factorization p < e) : ¬ ((p ^ e : ℕ) : ℤ) ∣ m := by
  intro h
  have h' : p ^ e ∣ m.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hm)] at h'
  omega

/-- `β_m(p^e) = 0` for `p ∣ N` beyond the exponent of `p` in `8 N |m|`. -/
theorem beta_prime_pow_eq_zero_of_lt {N : ℕ} (hN0 : N ≠ 0) {m : ℤ} (hm : m ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) {e : ℕ}
    (he : (8 * N * m.natAbs).factorization p < e) : beta m (p ^ e) = 0 := by
  have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hfac : (8 * N * m.natAbs).factorization p =
      (8 : ℕ).factorization p + N.factorization p + m.natAbs.factorization p := by
    rw [Nat.factorization_mul (by positivity) hm0, Nat.factorization_mul (by norm_num) hN0]
    simp
  rw [hfac] at he
  have hNp : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization hN0).mp hpN
  by_cases hp2 : p = 2
  · subst hp2
    have h8 : (8 : ℕ).factorization 2 = 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
    apply beta_two_pow_eq_zero (by omega)
    exact not_dvd_of_factorization_lt Nat.prime_two hm (by omega)
  · apply beta_prime_pow_eq_zero hp hp2 (by omega)
    exact not_dvd_of_factorization_lt hp hm (by omega)

theorem betaSmoothPart_eq_zero_of_not_dvd {N : ℕ} (hN0 : N ≠ 0) {m : ℤ} (hm : m ≠ 0) {a : ℕ}
    (ha : ¬ a ∣ 8 * N * m.natAbs) : betaSmoothPart N m a = 0 := by
  unfold betaSmoothPart
  split_ifs with h
  swap; · rfl
  have hM : 8 * N * m.natAbs ≠ 0 := by
    have := Int.natAbs_ne_zero.mpr hm; positivity
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rw [← Nat.factorization_le_iff_dvd ha0 hM] at ha
  simp only [Finsupp.le_def, not_forall, not_le] at ha
  obtain ⟨p, hp⟩ := ha
  have hpa : p ∈ a.factorization.support := by
    rw [Finsupp.mem_support_iff]; omega
  rw [Nat.support_factorization] at hpa
  have hpp := Nat.prime_of_mem_primeFactors hpa
  have hpN : p ∣ N := h.1 p hpp (Nat.dvd_of_mem_primeFactors hpa)
  rw [← Nat.ordProj_mul_ordCompl_eq_self a p,
    (beta_isMultiplicative m).map_mul_of_coprime
      (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hpp ha0)),
    beta_prime_pow_eq_zero_of_lt hN0 hm hpp hpN hp, zero_mul]
  simp

theorem LSeries_betaSmoothPart_eq_sum {N : ℕ} (hN0 : N ≠ 0) {m : ℤ} (hm : m ≠ 0) (w : ℂ) :
    LSeries (betaSmoothPart N m) w = ∑ a ∈ (8 * N * m.natAbs).divisors, betaSmoothPart N m a *
        (a : ℂ) ^ (-w) := by
  rw [LSeries, tsum_eq_sum (s := (8 * N * m.natAbs).divisors)]
  · refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [LSeries.term_of_ne_zero (Nat.ne_of_gt (Nat.pos_of_mem_divisors ha)), cpow_neg,
      div_eq_mul_inv]
  · intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · exact LSeries.term_zero _ _
    rw [LSeries.term_of_ne_zero ha0, betaSmoothPart_eq_zero_of_not_dvd hN0 hm, zero_div]
    intro hd
    exact ha (Nat.mem_divisors.mpr ⟨hd, by have := Int.natAbs_ne_zero.mpr hm; positivity⟩)

/-! ### The prime-to-`N` part -/

/-- The primes of `m` prime to `N`. -/
def badT (N : ℕ) (m : ℤ) : Finset ℕ := m.natAbs.primeFactors.filter (fun p => ¬ p ∣ N)

open Classical in
/-- The correction factors `R_p(p^{-w})`, `p ∈ T`. -/
def corrA (N : ℕ) (m : ℤ) (hm : m ≠ 0) (w : ℂ) (p : ℕ) : ℂ :=
  if p ∈ badT N m then locR m p (chiM m hm p) ((p : ℂ) ^ (-w)) else 1

theorem chiM_apply_prime {m : ℤ} (hm : m ≠ 0) {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (Odd (padicValInt p m) → chiM m hm p = 0) ∧
      (Even (padicValInt p m) →
        chiM m hm p = legendreSym p (m / ((p ^ padicValInt p m : ℕ) : ℤ))) :=
  ⟨chiM_prime_odd hm hp2, chiM_prime_even hm hp2⟩

theorem locR_of_padicValInt_eq_zero {m : ℤ} {p : ℕ} (h : padicValInt p m = 0) (c X : ℂ) :
    locR m p c X = 1 := by
  simp [locR, h]

theorem LSeries_betaCoprimePart_of_ne_zero {N : ℕ} (hN2 : 2 ∣ N) (hN0 : N ≠ 0) {m : ℤ} (hm : m ≠ 0)
    {w : ℂ}
    (hw : 3 < w.re) :
    LSeries (betaCoprimePart N m) w = (zetaDelSq N w)⁻¹ * LSeries (fun n => chiM m hm n) w *
      (∏ p ∈ N.primeFactors, (1 - chiM m hm p * (p : ℂ) ^ (-w))) *
        ∏ p ∈ badT N m, corrA N m hm w p := by
  have h := LSeries_eq_of_local hN0 (betaCoprimePart_one N m) (betaCoprimePart_mul N m)
    (summable_norm_term_of_le_beta m (norm_betaCoprimePart_le N m) hw) (chiM m hm) (s' := w)
        (by linarith)
    (by simp; linarith) (corrA N m hm w) (badT N m)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p hp => by simp [corrA, hp])
    (fun p hp => by
      rw [tsum_term_betaCoprimePart_of_dvd m w p.2 hp, corrA, ite_eq_right]
      intro h; exact (Finset.mem_filter.mp h).2 hp)
    (fun p hp => ?_)
  · exact h
  · have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have hp2 : (p : ℕ) ≠ 2 := by
      rintro h2; exact hp (h2 ▸ hN2)
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    set X := (p : ℂ) ^ (-w)
    set c := chiM m hm p
    have hX2 : X ^ 2 = (p : ℂ) ^ (-(2 * w)) := by
      simp only [X]; rw [← cpow_nat_mul]; push_cast; ring_nf
    have hc1 : 1 - c * X ≠ 0 := by
      intro h0
      have hXn := norm_natCast_cpow_neg_lt_one p.2 (s := w) (by linarith)
      have hcn : ‖c‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have : ‖c * X‖ < 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg c, norm_nonneg X]
      rw [show c * X = 1 by linear_combination -h0, norm_one] at this
      exact lt_irrefl _ this
    have hL := locL_mul hm hp2 (chiM_apply_prime hm hp2) X
    rw [tsum_term_betaCoprimePart_of_ne_zero hm w p.2 hp2 hp]
    rw [show locL m p X = (1 - X ^ 2) * locR m p c X * (1 - c * X)⁻¹ by
      rw [← hL, mul_assoc, mul_inv_cancel₀ hc1, mul_one]]
    rw [hX2]
    unfold corrA
    split_ifs with hT
    · ring
    · have hv : padicValInt p m = 0 := by
        rw [padicValInt_eq_factorization p.2]
        by_contra hv
        apply hT
        refine Finset.mem_filter.mpr ⟨?_, hp⟩
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hv
      rw [locR_of_padicValInt_eq_zero hv]
      ring


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
