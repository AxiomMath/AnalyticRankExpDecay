module

public import AnalyticRankExpDecay.Twists.Defs

import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Gamma1
import AnalyticRankExpDecay.NewForms.SatakeBound
import Mathlib.Tactic.Lemma

/-!
# The Hecke relations of a newform

The coefficients of a normalized newform `g` of trivial nebentypus are real, satisfy the Hecke
relations, and obey `|λ_g(p^a)| ≤ a + 1`.

*Real coefficients.* By `AnalyticRankExpDecay.NewForms.Gamma1`, `g` is TauCeti's
newform `toNewform g` of trivial nebentypus, which is self-dual
(`HeckeRing.GL2.Newform.isSelfDual_of_χ_eq_one`), and a self-dual newform has real coefficients
(`HeckeRing.GL2.Newform.isSelfDual_iff_forall_im_coeff_eq_zero`).

*Hecke relations.* `IsHeckeEigenform` is an eigencondition for every `T_n`, given by its action
`heckeCoeff` on `q`-expansions (the `U_p` at `p ∣ q` included), so the eigenvalue of `T_n` is
`a(n)` (`heckeCoeff_eq_mul_of_isHeckeEigenform`). At coprime `m, n` only `d = 1` contributes, which
gives `a(mn) = a(m) a(n)`; at a prime `p` the recurrence is
`a(pn) + 𝟙_{p ∤ q} 𝟙_{p ∣ n} p^{k-1} a(n/p) = a(p) a(n)`. These pass to the real parts, and the
normalization `n^{-(k-1)/2}` absorbs `p^{k-1}`.

*Prime powers.* `λ_g(p^a) = ∑_{j ≤ a} α^j β^{a-j}` with `|α|, |β| ≤ 1`
(`RamanujanPetersson.norm_satake_le_one`).

## Main results

* `im_qExpansion_coeff_eq_zero`: the Fourier coefficients of a newform are real.
* `normalizedHeckeCoeff_mul_of_coprime`, `normalizedHeckeCoeff_prime_mul`: multiplicativity and
  the Hecke recurrence for `λ_g` (and their `ℂ`-valued forms `ofReal_normalizedHeckeCoeff_*`).
* `normalizedHeckeCoeff_prime_pow`: `λ_g(p^a) = ∑_{j=0}^{a} α_g(p)^j β_g(p)^{a-j}`.
* `normalizedHeckeCoeff_eq_prod_primeFactors`: `λ_g(n) = ∏_{p ∣ n} λ_g(p^{v_p(n)})`.
* `abs_normalizedHeckeCoeff_prime_pow_le`: `|λ_g(p^a)| ≤ a + 1`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

/-- Every Fourier coefficient of a `HolomorphicNewform` is real (at every index, `0` included). -/
theorem im_qExpansion_coeff_eq_zero (g : HolomorphicNewform) (n : ℕ) :
    ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff n).im = 0 := by
  rw [← qExpansion_toNewform]
  exact ((toNewform g).isSelfDual_iff_forall_im_coeff_eq_zero.mp
    ((toNewform g).isSelfDual_of_χ_eq_one (toNewform_χ g))) n

variable {q k : ℕ}

/-- At coprime `m`, `n` only `d = 1` contributes to `heckeCoeff`. -/
theorem heckeCoeff_of_coprime (a : ℕ → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    heckeCoeff q k n a m = a (m * n) := by
  simp [heckeCoeff, Nat.Coprime.gcd_eq_one hmn, Finset.filter_singleton]

/-- `heckeCoeff` at a prime `p`: the term `d = p` appears exactly when `p ∤ q` and `p ∣ n`. -/
theorem heckeCoeff_prime (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    heckeCoeff q k p a n = a (n * p) +
      (if p ∣ q then 0 else 1) * (if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0) := by
  by_cases hpn : p ∣ n
  · have hpq' : Nat.Coprime p q ↔ ¬ p ∣ q := hp.coprime_iff_not_dvd
    have hdiv : n * p / p ^ 2 = n / p := by
      rw [pow_two, Nat.mul_div_mul_right _ _ hp.pos]
    by_cases hpq : p ∣ q
    · simp [heckeCoeff, Nat.gcd_eq_right hpn, hp.divisors, Finset.filter_insert,
        Finset.filter_singleton, hpq', hpq, hpn]
    · simp [heckeCoeff, Nat.gcd_eq_right hpn, hp.divisors, Finset.filter_insert,
        Finset.filter_singleton, hpq', hpq, hpn, Finset.sum_pair hp.one_lt.ne, hdiv]
  · have h1 : Nat.gcd n p = 1 :=
      Nat.Coprime.gcd_eq_one ((hp.coprime_iff_not_dvd.mpr hpn).symm)
    simp [heckeCoeff, h1, Finset.filter_singleton, hpn]

section Newform

variable (g : HolomorphicNewform)

/-- Coprime multiplicativity of the (real) Fourier coefficients. -/
theorem re_coeff_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : Nat.Coprime m n) :
    ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff (m * n)).re =
      ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff m).re *
        ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff n).re := by
  have h := heckeCoeff_eq_mul_of_isHeckeEigenform g.isEigen g.normalized hn hm
  rw [heckeCoeff_of_coprime _ hmn] at h
  have := congrArg Complex.re h
  simp only [Complex.mul_re, im_qExpansion_coeff_eq_zero, mul_zero, sub_zero] at this
  rw [this, mul_comm]

/-- The Hecke recurrence at a prime for the (real) Fourier coefficients. -/
theorem re_coeff_prime_mul {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff (p * n)).re =
      ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff p).re *
        ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff n).re -
      (if p ∣ g.q then 0 else 1) * (if p ∣ n then (p : ℝ) ^ (g.k - 1) *
        ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff (n / p)).re else 0) := by
  have h := heckeCoeff_eq_mul_of_isHeckeEigenform g.isEigen g.normalized hp.one_le hn
  rw [heckeCoeff_prime _ hp] at h
  have := congrArg Complex.re h
  rw [mul_comm n p] at this
  have hre : ((p : ℂ) ^ (g.k - 1)).re = (p : ℝ) ^ (g.k - 1) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  by_cases hpq : p ∣ g.q <;> by_cases hpn : p ∣ n <;>
    simp [hpq, hpn, Complex.mul_re, im_qExpansion_coeff_eq_zero, hre] at this ⊢ <;>
    linarith

/-- `λ_g(n) = Re a_g(n) · n^{-(k-1)/2}` for `n ≠ 0`. -/
theorem normalizedHeckeCoeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    normalizedHeckeCoeff g n =
      ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff n).re *
        (n : ℝ) ^ (-(((g.k : ℝ) - 1) / 2)) := by
  simp [normalizedHeckeCoeff, hn, weight]

/-- Coprime multiplicativity of `λ_g`, in `ℝ`. -/
theorem normalizedHeckeCoeff_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) :
    normalizedHeckeCoeff g (m * n) = normalizedHeckeCoeff g m * normalizedHeckeCoeff g n := by
  rw [normalizedHeckeCoeff_of_ne_zero g (by positivity), normalizedHeckeCoeff_of_ne_zero g
    (by omega), normalizedHeckeCoeff_of_ne_zero g (by omega), re_coeff_mul_of_coprime g hm hn hmn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- The Hecke recurrence for `λ_g` at a prime, in `ℝ`. -/
theorem normalizedHeckeCoeff_prime_mul {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    normalizedHeckeCoeff g (p * n) = normalizedHeckeCoeff g p * normalizedHeckeCoeff g n -
      (if p ∣ g.q then 0 else 1) * (if p ∣ n then normalizedHeckeCoeff g (n / p) else 0) := by
  set w : ℝ := ((g.k : ℝ) - 1) / 2 with hw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hrec := re_coeff_prime_mul g hp hn
  set A : ℕ → ℝ := fun j => ((UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff j).re
    with hA
  set e : ℝ := if p ∣ g.q then 0 else 1 with he
  rw [normalizedHeckeCoeff_of_ne_zero g (Nat.mul_ne_zero hp.ne_zero (by omega)),
    normalizedHeckeCoeff_of_ne_zero g hp.ne_zero, normalizedHeckeCoeff_of_ne_zero g (by omega),
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  set x : ℝ := (p : ℝ) ^ (-w) with hx
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hpm : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
    simp only [dvd_mul_right p m, ↓reduceIte, hpm] at hrec ⊢
    rw [normalizedHeckeCoeff_of_ne_zero g hm, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← hx]
    have hxx : x * x * (p : ℝ) ^ (g.k - 1) = 1 := by
      have hk : ((g.k - 1 : ℕ) : ℝ) = (g.k : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := g.two_le_k; omega)]; simp
      rw [hx, ← Real.rpow_add hp0, ← Real.rpow_natCast, ← Real.rpow_add hp0, hk, hw]
      ring_nf
      exact Real.rpow_zero _
    linear_combination (x * (x * (m : ℝ) ^ (-w))) * hrec -
      e * A m * (m : ℝ) ^ (-w) * hxx
  · simp only [hpn, ↓reduceIte] at hrec ⊢
    linear_combination (x * (n : ℝ) ^ (-w)) * hrec

end Newform

/-- The Hecke recurrence at a prime, for the coefficients embedded in `ℂ`:
`λ_g(pn) = λ_g(p) λ_g(n) - 𝟙_{p ∤ q_g} 𝟙_{p ∣ n} λ_g(n/p)`. -/
theorem ofReal_normalizedHeckeCoeff_prime_mul (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    {n : ℕ} (hn : 1 ≤ n) :
    ((normalizedHeckeCoeff g (p * n) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g p : ℝ) : ℂ) * ((normalizedHeckeCoeff g n : ℝ) : ℂ) -
        (if p ∣ level g then 0 else 1) *
          (if p ∣ n then ((normalizedHeckeCoeff g (n / p) : ℝ) : ℂ) else 0) := by
  rw [normalizedHeckeCoeff_prime_mul g hp hn, level]
  push_cast
  split_ifs <;> simp

/-- Coprime multiplicativity, for the coefficients embedded in `ℂ`:
`λ_g(mn) = λ_g(m) λ_g(n)` for `(m, n) = 1`. -/
theorem ofReal_normalizedHeckeCoeff_mul_of_coprime (g : HolomorphicNewform) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : Nat.Coprime m n) :
    ((normalizedHeckeCoeff g (m * n) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g m : ℝ) : ℂ) * ((normalizedHeckeCoeff g n : ℝ) : ℂ) := by
  rw [normalizedHeckeCoeff_mul_of_coprime g hm hn hmn]
  push_cast
  rfl

/-! ### Satake parameters and prime powers -/

/-- `α_g(p) β_g(p) = 𝟙_{p ∤ q_g}`, from the defining square roots. -/
private lemma satakeAlpha_mul_satakeBeta (g : HolomorphicNewform) (p : ℕ) :
    satakeAlpha g p * satakeBeta g p = (if p ∣ level g then 0 else 1) := by
  let L : ℂ := (normalizedHeckeCoeff g p : ℝ)
  let e : ℂ := if p ∣ level g then 0 else 1
  have hα : satakeAlpha g p = (L + (L ^ 2 - 4 * e) ^ (1 / 2 : ℂ)) / 2 := by
    dsimp [satakeAlpha, L, e]
  have hβ : satakeBeta g p = (L - (L ^ 2 - 4 * e) ^ (1 / 2 : ℂ)) / 2 := by
    dsimp [satakeBeta, L, e]
  let S : ℂ := (L ^ 2 - 4 * e) ^ (1 / 2 : ℂ)
  have hS : S ^ 2 = L ^ 2 - 4 * e := by
    dsimp [S]
    have h12 : (1 / 2 : ℂ) = ((2 : ℂ)⁻¹) := by ring
    rw [h12]
    exact Complex.cpow_nat_inv_pow (L ^ 2 - 4 * e) (n := 2) (by norm_num)
  rw [hα, hβ]
  calc
    ((L + S) / 2) * ((L - S) / 2) = (L ^ 2 - S ^ 2) / 4 := by ring
    _ = (L ^ 2 - (L ^ 2 - 4 * e)) / 4 := by rw [hS]
    _ = e := by ring

/-- The degree-`a` partial sum of the geometric sequence `α^j β^(a-j)`. -/
private def satakeSum (α β : ℂ) (a : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (a + 1), α ^ j * β ^ (a - j)

/-- `S(a+1) = α S(a) + β^(a+1)` for the partial sums of the geometric sequence. -/
private lemma satakeSum_succ (α β : ℂ) (a : ℕ) :
    satakeSum α β (a + 1) = α * satakeSum α β a + β ^ (a + 1) := by
  unfold satakeSum
  rw [Finset.sum_range_succ']
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hβ : a + 1 - (j + 1) = a - j := by omega
    rw [pow_succ', hβ]
    ring
  · simp

/-- The recurrence `S(a+1) = (α+β) S(a) - αβ S(a-1)` for `a ≥ 1`, matching the Hecke
recurrence satisfied by the prime-power coefficients. -/
private lemma satakeSum_recurrence (α β : ℂ) (a : ℕ) (ha : 1 ≤ a) :
    satakeSum α β (a + 1) = (α + β) * satakeSum α β a - (α * β) * satakeSum α β (a - 1) := by
  have h₁ : satakeSum α β a = α * satakeSum α β (a - 1) + β ^ a := by
    simpa [Nat.sub_add_cancel ha] using (satakeSum_succ α β (a - 1))
  have hpow : β ^ (a + 1) = β * β ^ a := by
    rw [← Nat.succ_eq_add_one, pow_succ, mul_comm]
  calc
    satakeSum α β (a + 1) = α * satakeSum α β a + β ^ (a + 1) := satakeSum_succ α β a
    _ = α * (α * satakeSum α β (a - 1) + β ^ a) + β ^ (a + 1) := by rw [h₁]
    _ = (α + β) * satakeSum α β a - (α * β) * satakeSum α β (a - 1) := by
      rw [h₁, hpow]
      ring

/-- The prime-power specialization of the all-prime Hecke recurrence. -/
private lemma normalizedHeckeCoeff_prime_pow_recurrence (g : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) :
    ((normalizedHeckeCoeff g (p ^ (a + 1)) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g p : ℝ) : ℂ) * ((normalizedHeckeCoeff g (p ^ a) : ℝ) : ℂ) -
        (if p ∣ level g then 0 else 1) * ((normalizedHeckeCoeff g (p ^ (a - 1)) : ℝ) : ℂ) := by
  have h := ofReal_normalizedHeckeCoeff_prime_mul g hp (Nat.one_le_pow a p hp.pos)
  have hp1 : p * p ^ a = p ^ (a + 1) := by
    rw [pow_succ']
  have hpdvd : p ∣ p ^ a := by
    simpa using (Nat.pow_dvd_pow p (show 1 ≤ a from ha))
  have hpow : p ^ a = p * p ^ (a - 1) := by
    have hsub : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
    nth_rewrite 1 [hsub]
    rw [pow_succ']
  have hdiv : p ^ a / p = p ^ (a - 1) := by
    rw [hpow]
    exact Nat.mul_div_right (p ^ (a - 1)) hp.pos
  rw [hp1] at h
  convert h using 1
  · simp [hpdvd, hdiv]

/-- Coprime multiplicativity of the normalized coefficients, embedded in `ℂ`. -/
private lemma coeff_mul_of_coprime (g : HolomorphicNewform)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ((normalizedHeckeCoeff g (m * n) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g m : ℝ) : ℂ) * ((normalizedHeckeCoeff g n : ℝ) : ℂ) :=
  ofReal_normalizedHeckeCoeff_mul_of_coprime g hm hn hcop

/-- If `x` is coprime to every element of a finite family, it is coprime to their product. -/
private lemma coprime_prod_right {s : Finset ℕ} {a : ℕ → ℕ} {x : ℕ}
    (h : ∀ q ∈ s, Nat.Coprime x (a q)) : Nat.Coprime x (∏ q ∈ s, a q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    exact (h q (Finset.mem_insert_self q s)).mul_right
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- A product of positive naturals is at least one. -/
private lemma one_le_prod {s : Finset ℕ} {a : ℕ → ℕ} (ha : ∀ q ∈ s, 1 ≤ a q) :
    1 ≤ ∏ q ∈ s, a q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    exact Nat.mul_le_mul (ha q (Finset.mem_insert_self q s))
      (ih (fun r hr => ha r (Finset.mem_insert_of_mem hr)))

/-- A function that is multiplicative on coprime pairs and satisfies `α 1 = 1` is
multiplicative over any finite family of pairwise coprime arguments. -/
private lemma coeff_mul_prod_of_pairwise_coprime {α : ℕ → ℂ} (h1 : α 1 = 1)
    (hmul : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → α (m * n) = α m * α n)
    (s : Finset ℕ) (a : ℕ → ℕ) (ha : ∀ p ∈ s, 1 ≤ a p)
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (a p) (a q)) :
    α (∏ p ∈ s, a p) = ∏ p ∈ s, α (a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert p s hps ih =>
    have ha' : ∀ q ∈ s, 1 ≤ a q := fun q hq => ha q (Finset.mem_insert_of_mem hq)
    have hcop' : ∀ q ∈ s, ∀ r ∈ s, q ≠ r → Nat.Coprime (a q) (a r) := by
      intro q hq r hr hqr
      exact hcop q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr) hqr
    have hih : α (∏ q ∈ s, a q) = ∏ q ∈ s, α (a q) := ih ha' hcop'
    have hcop_p : Nat.Coprime (a p) (∏ q ∈ s, a q) := by
      refine coprime_prod_right ?_
      intro q hq
      exact hcop p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq) (by
        intro hpq
        exact hps (hpq ▸ hq))
    have h1p : 1 ≤ a p := ha p (Finset.mem_insert_self p s)
    have h1prod : 1 ≤ ∏ q ∈ s, a q := one_le_prod ha'
    calc
      α (∏ q ∈ insert p s, a q) = α (a p * (∏ q ∈ s, a q)) := by
        rw [Finset.prod_insert hps, mul_comm]
      _ = α (a p) * α (∏ q ∈ s, a q) := hmul h1p h1prod hcop_p
      _ = α (a p) * (∏ q ∈ s, α (a q)) := by rw [hih]
      _ = ∏ q ∈ insert p s, α (a q) := by
        rw [Finset.prod_insert hps, mul_comm]

/-- For every prime `p` and `a ≥ 0`,
`λ_g(p^a) = ∑_{j=0}^{a} α_g(p)^j β_g(p)^(a-j)`, the real coefficient being embedded in `ℂ`.
Follows from the all-prime Hecke recurrence by induction:
the sum `S(a) = ∑ α^j β^(a-j)` satisfies the same recurrence `S(a+1) = (α+β)S(a) - αβ S(a-1)`,
and the root definitions give `α+β = λ_g(p)`, `αβ = 𝟙_{p ∤ q_g}`. -/
theorem normalizedHeckeCoeff_prime_pow (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((normalizedHeckeCoeff g (p ^ a) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (a + 1), satakeAlpha g p ^ j * satakeBeta g p ^ (a - j) := by
  let α : ℂ := satakeAlpha g p
  let β : ℂ := satakeBeta g p
  have hαβ : α + β = ((normalizedHeckeCoeff g p : ℝ) : ℂ) := by
    dsimp [α, β]
    exact satakeAlpha_add_satakeBeta g p
  have hαβprod : α * β = (if p ∣ level g then 0 else 1) := by
    dsimp [α, β]
    exact satakeAlpha_mul_satakeBeta g p
  let C : ℕ → Prop := fun n => ((normalizedHeckeCoeff g (p ^ n) : ℝ) : ℂ) = satakeSum α β n
  have hC0 : C 0 := by
    dsimp [C, satakeSum]
    simp [ofReal_normalizedHeckeCoeff_one]
  have hC1 : C 1 := by
    dsimp [C, satakeSum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [pow_one, pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
    rw [← hαβ]
    ring
  have hCstep : ∀ n : ℕ, 1 ≤ n → C n → C (n - 1) → C (n + 1) := by
    intro n hn hCn hCn1
    dsimp [C] at hCn hCn1 ⊢
    rw [normalizedHeckeCoeff_prime_pow_recurrence g hp n hn]
    rw [hCn, hCn1]
    rw [← hαβ, ← hαβprod]
    exact (satakeSum_recurrence α β n hn).symm
  have hmain : ∀ n : ℕ, C n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih
    by_cases hm0 : m = 0
    · subst m
      exact hC0
    · by_cases hm1 : m = 1
      · subst m
        exact hC1
      · have hmge : 2 ≤ m := by omega
        have hm1le : 1 ≤ m - 1 := by omega
        have hprev1 : C (m - 1) := ih (m - 1) (by omega)
        have hprev2 : C (m - 2) := ih (m - 2) (by omega)
        have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        simpa [hsub] using hCstep (m - 1) hm1le hprev1 hprev2
  exact hmain a

/-- For every integer `n ≥ 1`, `λ_g(n) = ∏_{p ∣ n} λ_g(p^{v_p(n)})`; no prime divisor of the level
is excluded. Follows from coprime Hecke multiplicativity and
the prime factorization `n = ∏_{p ∣ n} p^{v_p(n)}`. -/
theorem normalizedHeckeCoeff_eq_prod_primeFactors (g : HolomorphicNewform) {n : ℕ} (hn : 1 ≤ n) :
    normalizedHeckeCoeff g n =
      ∏ p ∈ n.primeFactors, normalizedHeckeCoeff g (p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    have hprim : ∀ p ∈ (n.factorization).support, Nat.Prime p := by
      intro p hp
      exact (Nat.mem_primeFactors.mp (by simpa [Nat.support_factorization] using hp)).1
    have h := (Nat.eq_factorization_iff hn0 hprim).mp rfl
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have ha : ∀ p ∈ n.primeFactors, 1 ≤ p ^ n.factorization p := by
    intro p hp
    exact Nat.one_le_pow (n.factorization p) p (Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1)
  have hcop : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact Nat.Coprime.pow (n.factorization p) (n.factorization q)
      ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).2 hpq)
  have hℂ : ((normalizedHeckeCoeff g n : ℝ) : ℂ) =
      ∏ p ∈ n.primeFactors, ((normalizedHeckeCoeff g (p ^ n.factorization p) : ℝ) : ℂ) := by
    calc
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) =
          ((normalizedHeckeCoeff g (∏ p ∈ n.primeFactors, p ^ n.factorization p) : ℝ) : ℂ) := by
        rw [hfac]
      _ = ∏ p ∈ n.primeFactors, ((normalizedHeckeCoeff g (p ^ n.factorization p) : ℝ) : ℂ) := by
        exact coeff_mul_prod_of_pairwise_coprime
          (α := fun m => ((normalizedHeckeCoeff g m : ℝ) : ℂ))
          (ofReal_normalizedHeckeCoeff_one g)
          (fun {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime m n) =>
            coeff_mul_of_coprime g hm hn hc)
          n.primeFactors (fun p => p ^ n.factorization p) ha hcop
  exact Complex.ofReal_inj.mp (by exact_mod_cast hℂ)

/-- `|λ_g(p^a)| ≤ a + 1` for every prime `p` (Hecke recurrence and Deligne's bound). -/
theorem abs_normalizedHeckeCoeff_prime_pow_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (p : ℕ)
    (hp : p.Prime) (a : ℕ) :
    |normalizedHeckeCoeff g (p ^ a)| ≤ (a : ℝ) + 1 := by
  have hℂ : ((normalizedHeckeCoeff g (p ^ a) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (a + 1), satakeAlpha g p ^ j * satakeBeta g p ^ (a - j) :=
    normalizedHeckeCoeff_prime_pow g hp a
  have hb := hRP.norm_satake_le_one g p hp
  have hnorm : ‖((normalizedHeckeCoeff g (p ^ a) : ℝ) : ℂ)‖ ≤ (a : ℝ) + 1 := by
    rw [hℂ]
    calc
      ‖∑ j ∈ Finset.range (a + 1), satakeAlpha g p ^ j * satakeBeta g p ^ (a - j)‖ ≤
          ∑ j ∈ Finset.range (a + 1),
            ‖satakeAlpha g p ^ j * satakeBeta g p ^ (a - j)‖ := by
        exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (a + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hα0 : 0 ≤ ‖satakeAlpha g p‖ := norm_nonneg _
        have hβ0 : 0 ≤ ‖satakeBeta g p‖ := norm_nonneg _
        have hα : ‖satakeAlpha g p‖ ^ j ≤ 1 := by
          exact pow_le_one₀ hα0 hb.1 (n := j)
        have hβ : ‖satakeBeta g p‖ ^ (a - j) ≤ 1 := by
          exact pow_le_one₀ hβ0 hb.2 (n := a - j)
        calc
          ‖satakeAlpha g p ^ j * satakeBeta g p ^ (a - j)‖ ≤
              ‖satakeAlpha g p ^ j‖ * ‖satakeBeta g p ^ (a - j)‖ := by
            exact norm_mul_le _ _
          _ ≤ ‖satakeAlpha g p‖ ^ j * ‖satakeBeta g p‖ ^ (a - j) := by
            exact mul_le_mul (norm_pow_le (satakeAlpha g p) j)
              (norm_pow_le (satakeBeta g p) (a - j))
              (norm_nonneg (satakeBeta g p ^ (a - j)))
              (pow_nonneg (norm_nonneg (satakeAlpha g p)) j)
          _ ≤ 1 * 1 := by exact mul_le_mul hα hβ (pow_nonneg hβ0 (a - j)) (by norm_num)
          _ = 1 := by ring
      _ = (a : ℝ) + 1 := by simp
  calc
    |normalizedHeckeCoeff g (p ^ a)| = ‖(normalizedHeckeCoeff g (p ^ a) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (a : ℝ) + 1 := hnorm

/-- The Hecke recurrence along the powers of a prime:
`λ(p^{i+2}) = λ(p) λ(p^{i+1}) - 𝟙_{p ∤ q} λ(p^i)`. -/
lemma normalizedHeckeCoeff_prime_pow_rec (h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (i : ℕ) :
    ((normalizedHeckeCoeff h (p ^ (i + 2)) : ℝ) : ℂ) =
      ((normalizedHeckeCoeff h p : ℝ) : ℂ) * ((normalizedHeckeCoeff h (p ^ (i + 1)) : ℝ) : ℂ) -
        (if p ∣ level h then (0 : ℂ) else 1) * ((normalizedHeckeCoeff h (p ^ i) : ℝ) : ℂ) := by
  have := ofReal_normalizedHeckeCoeff_prime_mul h hp (Nat.one_le_pow _ _ hp.pos) (n := p ^ (i + 1))
  rw [show p * p ^ (i + 1) = p ^ (i + 2) by ring, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero i)),
    show p ^ (i + 1) / p = p ^ i by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]] at this
  exact this

end AnalyticRankExpDecay
