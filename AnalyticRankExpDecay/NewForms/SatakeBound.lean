module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.ModularForms.SpecialLinearGroup
import AnalyticRankExpDecay.NewForms.LocalFactor
import Mathlib.Tactic.Lemma

/-!
# The Satake bound from the Ramanujan–Petersson conjecture

We prove `‖α_g(p)‖ ≤ 1` and `‖β_g(p)‖ ≤ 1` for every newform `g` and every prime `p`, from the
Ramanujan–Petersson statement `RamanujanPetersson` (Deligne's theorem, proved in
`AxiomMath/RamanujanPetersson`) at the primes `p ∤ q_g`, and from the values of `λ_g(p)` at the
primes `p ∣ q_g` (`NewForms/LocalFactor.lean`).

Write `L = λ_g(p)` (real), `e = 𝟙_{p ∤ q_g}` and `S = (L² - 4e)^{1/2}`, so that `α = (L + S)/2`
and `β = (L - S)/2`. At `p ∤ q_g`, the Hecke eigen-equation at `p` is the hypothesis
`IsHeckeEigenformAt` of the Ramanujan–Petersson statement, which gives `|L| ≤ 2`; then `S = i y`
with `y² = 4 - L²`, and `|α| = |β| = 1`. At `p ∣ q_g`, `|L| ≤ 1` and `S² = L²`, so
`α, β ∈ {0, L}`.

## Main results

* `RamanujanPetersson.norm_satake_le_one`: `‖α_g(p)‖ ≤ 1` and `‖β_g(p)‖ ≤ 1` for every newform `g`
  and prime `p`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open Complex

open AnalyticRankExpDecay.RamanujanPetersson

/-- The roots `(L ± S)/2` of `X² - L X + 1` have modulus `1` when `L` is real with `|L| ≤ 2`. -/
private lemma norm_roots_le_one_of_good {L : ℝ} {S : ℂ} (hS : S ^ 2 = (L : ℂ) ^ 2 - 4)
    (hL : |L| ≤ 2) : ‖((L : ℂ) + S) / 2‖ ≤ 1 ∧ ‖((L : ℂ) - S) / 2‖ ≤ 1 := by
  have hre := congrArg Complex.re hS
  have him := congrArg Complex.im hS
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at hre him
  norm_num at hre him
  have hL2 : L ^ 2 ≤ 4 := by nlinarith [abs_nonneg L, sq_abs L]
  have him' : S.re * S.im = 0 := by linarith
  have hx : S.re = 0 := by
    rcases mul_eq_zero.mp him' with h | h
    · exact h
    · rw [h] at hre
      nlinarith [sq_nonneg S.re]
  rw [hx] at hre
  have key : ∀ z : ℂ, z.re = L / 2 → z.im ^ 2 = S.im ^ 2 / 4 → ‖z‖ ≤ 1 := by
    intro z hzr hzi
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hzr, hzi]
      nlinarith
    nlinarith [norm_nonneg z]
  refine ⟨key _ ?_ ?_, key _ ?_ ?_⟩ <;> simp [hx] <;> ring

/-- The roots `(L ± S)/2` with `S² = L²` have modulus at most `|L|`, hence at most `1`. -/
private lemma norm_roots_le_one_of_bad {L : ℝ} {S : ℂ} (hS : S ^ 2 = (L : ℂ) ^ 2)
    (hL : |L| ≤ 1) : ‖((L : ℂ) + S) / 2‖ ≤ 1 ∧ ‖((L : ℂ) - S) / 2‖ ≤ 1 := by
  have hfac : (S - L) * (S + L) = 0 := by linear_combination hS
  have hn : ‖(L : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rcases mul_eq_zero.mp hfac with h | h
  · have : S = L := sub_eq_zero.mp h
    subst this
    refine ⟨?_, ?_⟩
    · rw [show ((L : ℂ) + L) / 2 = L by ring]; exact hn
    · simp
  · have : S = -L := eq_neg_of_add_eq_zero_left h
    subst this
    refine ⟨?_, ?_⟩
    · simp
    · rw [show ((L : ℂ) - -L) / 2 = L by ring]; exact hn

/-- At a prime `p ∤ q`, a newform satisfies the eigen-equation `IsHeckeEigenformAt` of the
Ramanujan–Petersson statement. -/
private lemma isHeckeEigenformAt_of_isHeckeEigenform (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpq : ¬ p ∣ g.q) :
    ∃ c : ℂ, IsHeckeEigenformAt (N := g.q) (k := (g.k : ℤ)) g.f p c := by
  obtain ⟨lam, hlam⟩ := g.isEigen p hp.one_le
  refine ⟨lam, fun n => ?_⟩
  have h0 : coeff (N := g.q) (k := (g.k : ℤ)) g.f 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero g.f one_pos (one_mem_strictPeriods_Gamma0 g.q)
  have hpow : (p : ℂ) ^ ((g.k : ℤ) - 1) = (p : ℂ) ^ (g.k - 1) := by
    rw [← zpow_natCast, Nat.cast_sub (by have := g.two_le_k; omega)]
    simp
  rw [hpow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  have h : heckeCoeff g.q g.k p (fun j => coeff (N := g.q) (k := (g.k : ℤ)) g.f j) n =
      lam * coeff (N := g.q) (k := (g.k : ℤ)) g.f n := hlam n hn
  have hcop : Nat.Coprime p g.q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpq
  unfold heckeCoeff at h
  rw [← h]
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    have hg : Nat.gcd (p * m) p = p := Nat.gcd_eq_right (dvd_mul_right p m)
    have hfilt : (p.divisors.filter (fun d => Nat.Coprime d g.q)) = {1, p} := by
      rw [Nat.Prime.divisors hp, Finset.filter_true_of_mem]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.coprime_one_left _
      · rw [Finset.mem_singleton.mp hd]; exact hcop
    rw [hg, hfilt, Finset.sum_pair hp.one_lt.ne, ite_eq_left (dvd_mul_right p m)]
    have hpos : 0 < p := hp.pos
    have e1 : p * m * p / 1 ^ 2 = p * (p * m) := by rw [one_pow, Nat.div_one]; ring
    have e2 : p * m * p / p ^ 2 = p * m / p := by
      rw [Nat.mul_div_cancel_left m hpos, sq, show p * m * p = m * (p * p) by ring,
        Nat.mul_div_cancel _ (Nat.mul_pos hpos hpos)]
    simp only [e2, Nat.cast_one, one_pow, one_mul]
    rw [Nat.div_one, show p * m * p = p * (p * m) by ring]
  · have hg : Nat.gcd n p = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
    rw [hg, Nat.divisors_one, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left _),
      Finset.sum_singleton, ite_eq_right hpn]
    simp only [Nat.cast_one, one_pow, one_mul, add_zero, Nat.div_one]
    rw [mul_comm n p]

/-- `S = (L² - 4e)^{1/2}` satisfies `S² = L² - 4e`. -/
private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow _ (by norm_num)

/-- At a good prime, Ramanujan–Petersson gives `|λ_g(p)| ≤ 2`. -/
private lemma abs_normalizedHeckeCoeff_le_two (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ g.q) :
    |normalizedHeckeCoeff g p| ≤ 2 := by
  have : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
  have hk : (2 : ℤ) ≤ (g.k : ℤ) := by exact_mod_cast g.two_le_k
  have hRPg := hRP g.q (g.k : ℤ) hk g.f g.normalized
    (fun p hp hpq => isHeckeEigenformAt_of_isHeckeEigenform g hp hpq) p hp hpq
  set a : ℂ := coeff (N := g.q) (k := (g.k : ℤ)) g.f p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set E : ℝ := ((g.k : ℝ) - 1) / 2
  have hE : ((((g.k : ℤ) : ℝ)) - 1) / 2 = E := by simp [E]
  rw [hE] at hRPg
  have hdef : normalizedHeckeCoeff g p = a.re * (p : ℝ) ^ (-E) := by
    simp [normalizedHeckeCoeff, hp.ne_zero, weight, a, coeff, E]
  have hpos : 0 < (p : ℝ) ^ (-E) := Real.rpow_pos_of_pos hpR _
  rw [hdef, abs_mul, abs_of_pos hpos]
  calc |a.re| * (p : ℝ) ^ (-E) ≤ (2 * (p : ℝ) ^ E) * (p : ℝ) ^ (-E) :=
        mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm a).trans hRPg) hpos.le
    _ = 2 := by rw [mul_assoc, ← Real.rpow_add hpR, add_neg_cancel, Real.rpow_zero, mul_one]

/-- At a bad prime, `|λ_g(p)| ≤ 1` (`λ_g(p) = 0` or `|λ_g(p)| = p^{-1/2}`). -/
private lemma abs_normalizedHeckeCoeff_le_one
    (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (hpq : p ∣ level g) :
    |normalizedHeckeCoeff g p| ≤ 1 := by
  by_cases hsq : p ^ 2 ∣ level g
  · rw [normalizedHeckeCoeff_eq_zero_of_sq_dvd_level g hp hsq]; simp
  · rw [abs_normalizedHeckeCoeff_of_dvd_of_not_sq_dvd g hp hpq hsq]
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)

end AnalyticRankExpDecay

namespace AnalyticRankExpDecay.RamanujanPetersson

/-- **Deligne's bound for the Satake parameters** (Deligne, Théorème (8.2), and Atkin–Li):
`‖α_g(p)‖ ≤ 1` and `‖β_g(p)‖ ≤ 1` for every prime `p`, from the Ramanujan–Petersson statement at
the good primes and the values of `λ_g(p)` at the primes dividing the level. -/
theorem norm_satake_le_one (hRP : RamanujanPetersson) (g : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) : ‖satakeAlpha g p‖ ≤ 1 ∧ ‖satakeBeta g p‖ ≤ 1 := by
  set L : ℝ := normalizedHeckeCoeff g p
  have hα : satakeAlpha g p =
      ((L : ℂ) + ((L : ℂ) ^ 2 - 4 * (if p ∣ level g then 0 else 1)) ^ (1 / 2 : ℂ)) / 2 := rfl
  have hβ : satakeBeta g p =
      ((L : ℂ) - ((L : ℂ) ^ 2 - 4 * (if p ∣ level g then 0 else 1)) ^ (1 / 2 : ℂ)) / 2 := rfl
  rw [hα, hβ]
  by_cases hpq : p ∣ level g
  · simp only [ite_eq_left hpq, mul_zero, sub_zero]
    exact norm_roots_le_one_of_bad (cpow_half_sq _)
      (abs_normalizedHeckeCoeff_le_one g hp hpq)
  · simp only [ite_eq_right hpq, mul_one]
    exact norm_roots_le_one_of_good (cpow_half_sq _)
      (abs_normalizedHeckeCoeff_le_two hRP g hp hpq)

end AnalyticRankExpDecay.RamanujanPetersson
