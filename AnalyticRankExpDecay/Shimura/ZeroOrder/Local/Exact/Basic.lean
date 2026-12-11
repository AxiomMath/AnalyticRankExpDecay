module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Separate

import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Count
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Exact.Fiber

/-!
# Separation at a prime `p ∥ q`

For `p ∥ q`, `q = p M`, the `p`-component of a cusp of `Γ(q)` has type `∞` (`v_p(c) = 1`) or `0`
(`v_p(c) = 0`), and the Atkin–Lehner involution `W_p`, which fixes `g` up to a constant, exchanges
the two types. Hence `β(c', n) = κ_p β(p c', p n)` for `c' ∣ M`. At the cusps of type `∞` the
`p`-part of the coefficients is governed by `U_p`, so `β(p^b c', p^e n') = ρ_p(b, e) Ψ(c', n')`.
The proof writes `β` as a sum over `SL₂(ℤ/q)` (`Exact/Count.lean`) and fibers it over
`SL₂(ℤ/q) → SL₂(ℤ/M)` (`Exact/Fiber.lean`).

## Main results

* `primeSeparates_of_exact`: every prime `p ∥ q` separates the cusp data of `g`.

## References

* A. O. L. Atkin, J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
-/

@[expose] public noncomputable section

open scoped MatrixGroups

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local

open Hecke Exact

/-- The local formula `β(p^b c', p^e n') = F(b, e) G(c', n')`. -/
private theorem exists_beta_formula (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ level g) (hpq2 : ¬ p ^ 2 ∣ level g) :
    ∃ (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ), ∀ c : ℕ, c ∣ level g → ∀ n : ℕ, n ≠ 0 →
      beta g c n = ((F (c.factorization p) (n.factorization p) *
        G (c / p ^ c.factorization p) (n / p ^ n.factorization p) : ℝ) : ℂ) := by
  unfold level at hpq hpq2
  set M := g.q / p with hM
  have hqM : g.q = p * M := (Nat.mul_div_cancel' hpq).symm
  have hpM : ¬ p ∣ M := by
    rintro ⟨t, ht⟩
    exact hpq2 ⟨t, by rw [hqM, ht]; ring⟩
  have : NeZero M := ⟨by
    intro h0; have := NeZero.ne g.q; rw [hqM, h0, mul_zero] at this; exact this rfl⟩
  obtain ⟨κ, hκ⟩ := exists_sum_slashCoeffMod_zero hp hqM hpM
  set K : ℝ := (cardH g : ℝ)
  have hK : K ≠ 0 := Nat.cast_ne_zero.mpr (cardH_pos g).ne'
  have key : ∀ b c' e n' : ℕ, b ≤ 1 → c' ∣ M → ¬ p ∣ n' →
      ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) =>
        Nat.gcd (x 1 0).val g.q = p ^ b * c'), ‖slashCoeffMod g x (p ^ e * n')‖ ^ 2 =
      K * ((if b = 0 then cardN hqM 0 * κ * (‖aCoef g p‖ ^ 2) ^ e / K else
        (if e = 0 then 0 else cardN hqM 1 * (‖aCoef g p‖ ^ 2) ^ (e - 1) / K)) *
          sumS (g := g) hp hpM c' (p * n')) := by
    intro b c' e n' hb hc' hn'
    interval_cases b
    · rw [hκ c' _ hc', show p * (p ^ e * n') = p ^ (e + 1) * n' by ring, sumS_pow hp hqM hpM,
        ite_eq_left rfl]
      field_simp
    · rw [sum_slashCoeffMod_one hp hqM hpM c' _ hc']
      simp only [one_ne_zero, ite_false]
      rcases e with _ | e'
      · rw [pow_zero, one_mul, sumS_eq_zero hp hqM hpM c' n' hn']
        simp
      · rw [sumS_pow hp hqM hpM, ite_eq_right (Nat.succ_ne_zero e'), Nat.add_sub_cancel]
        field_simp
  refine ⟨fun b e => if b = 0 then cardN hqM 0 * κ * (‖aCoef g p‖ ^ 2) ^ e / K else
      (if e = 0 then 0 else cardN hqM 1 * (‖aCoef g p‖ ^ 2) ^ (e - 1) / K),
    fun c' n' => sumS (g := g) hp hpM c' (p * n'), fun c hc n hn => ?_⟩
  have hc0 : c ≠ 0 := fun h => NeZero.ne g.q (Nat.eq_zero_of_zero_dvd (h ▸ hc))
  have hcb := (Nat.ordProj_mul_ordCompl_eq_self c p).symm
  have hne := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hqp : g.q.factorization p = 1 := by
    rw [hqM, Nat.factorization_mul hp.ne_zero (NeZero.ne M), Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpM]
  have hb : c.factorization p ≤ 1 := by
    have := ((Nat.factorization_le_iff_dvd hc0 (NeZero.ne g.q)).mpr hc) p
    rw [hqp] at this; exact this
  have hc' : c / p ^ c.factorization p ∣ M := by
    have h1 : c / p ^ c.factorization p ∣ p * M := by
      rw [← hqM]; exact (Nat.ordCompl_dvd c p).trans hc
    exact (Nat.coprime_ordCompl hp hc0).symm.dvd_of_dvd_mul_left h1
  have hn' : ¬ p ∣ n / p ^ n.factorization p := Nat.not_dvd_ordCompl hp hn
  -- `β = K⁻¹ ∑_x ‖A x n‖²`
  have hbeta : beta g c n = ((K⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : SL(2, ZMod g.q) =>
      Nat.gcd (x 1 0).val g.q = c), ‖slashCoeffMod g x n‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_slashCoeffMod_eq g c n, ← mul_assoc, inv_mul_cancel₀ hK, one_mul, beta]
    push_cast
    rfl
  rw [hbeta]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ hK]
  have h := key (c.factorization p) (c / p ^ c.factorization p) (n.factorization p)
    (n / p ^ n.factorization p) hb hc' hn'
  rw [← hcb, ← hne] at h
  exact h

/-- **Separation at a prime `p ∥ q`.** -/
theorem primeSeparates_of_exact (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ level g) (hpq2 : ¬ p ^ 2 ∣ level g) : PrimeSeparates g p :=
  primeSeparates_of_beta_formula g hp (exists_beta_formula g hp hpq hpq2)

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local
