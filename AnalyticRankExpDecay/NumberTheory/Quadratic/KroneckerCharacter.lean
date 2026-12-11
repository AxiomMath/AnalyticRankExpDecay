module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import AnalyticRankExpDecay.Basic

import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import Mathlib.Tactic.Lemma

/-!
# The Kronecker character of a fundamental discriminant as a Dirichlet character

For a fundamental discriminant `Δ`, the Kronecker symbol `n ↦ χ_Δ(n) = quadraticCharacter Δ n`
is periodic modulo `|Δ|` on the natural numbers. This file proves it (by quadratic reciprocity
when `Δ` is odd, and by the periodicity of the Jacobi symbol in its denominator when `4 ∣ Δ`) and
packages `χ_Δ` as a Dirichlet character `kroneckerCharAbs Δ` modulo `|Δ|`, with
`kroneckerCharAbs Δ n = quadraticCharacter Δ n` for every `n : ℕ` (`kroneckerCharAbs_natCast`).
Its values on units are `±1` (`kroneckerCharAbs_sq_of_isUnit`). The file starts with elementary
properties of `quadraticCharacter`: complete multiplicativity in a positive denominator, its values
`0, ±1`, and its vanishing at denominators sharing a prime with `Δ`.

## Main results

* `quadraticCharacter_natCast_mul`: `χ_Δ(mn) = χ_Δ(m) χ_Δ(n)` for `m, n ≠ 0`.
* `quadraticCharacter_mem`: `χ_Δ(n) ∈ {0, 1, -1}`.
* `quadraticCharacter_eq_jacobiSym_natAbs`: `χ_Δ(n) = J(n | |Δ|)` for `Δ ≡ 1 (mod 4)`.
* `quadraticCharacter_mod_natAbs`: `χ_Δ(n) = χ_Δ(n mod |Δ|)` for fundamental `Δ`.
* `kroneckerCharAbs`, `kroneckerCharAbs_natCast`: `χ_Δ` as a Dirichlet character modulo `|Δ|`.
* `kroneckerCharAbs_sq`: `(kroneckerCharAbs Δ)² = 1`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Elementary properties of `quadraticCharacter` -/

theorem quadraticCharacter_natCast_of_ne_zero (Δ : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadraticCharacter Δ (n : ℤ) = n.factorization.prod (fun p a => kroneckerLocal Δ p ^ a) := by
  have hnp : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hneg : ¬ ((n : ℤ) < 0 ∧ Δ < 0) := fun h => by omega
  simp only [quadraticCharacter, hnp, hneg, ite_false, one_mul, Int.natAbs_natCast]

theorem quadraticCharacter_natCast_mul (Δ : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    quadraticCharacter Δ ((m * n : ℕ) : ℤ) =
      quadraticCharacter Δ (m : ℤ) * quadraticCharacter Δ (n : ℤ) := by
  rw [quadraticCharacter_natCast_of_ne_zero Δ (mul_ne_zero hm hn),
    quadraticCharacter_natCast_of_ne_zero Δ hm, quadraticCharacter_natCast_of_ne_zero Δ hn,
    Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun p => pow_zero (kroneckerLocal Δ p))
    (fun p a b => pow_add (kroneckerLocal Δ p) a b)

theorem quadraticCharacter_one_right (Δ : ℤ) : quadraticCharacter Δ ((1 : ℕ) : ℤ) = 1 := by
  rw [quadraticCharacter_natCast_of_ne_zero Δ one_ne_zero]
  simp

theorem quadraticCharacter_prime_eq (Δ : ℤ) {p : ℕ} (hp : p.Prime) :
    quadraticCharacter Δ (p : ℤ) = kroneckerLocal Δ p := by
  rw [quadraticCharacter_natCast_of_ne_zero Δ hp.ne_zero, hp.factorization,
    Finsupp.prod_single_index]
  · simp
  · simp

theorem abs_eq_one_iff_natAbs (Δ : ℤ) : |Δ| = 1 ↔ Δ.natAbs = 1 := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

theorem quadraticCharacter_zero_right {Δ : ℤ} (h : Δ.natAbs ≠ 1) :
    quadraticCharacter Δ 0 = 0 := by
  have : |Δ| ≠ 1 := fun h' => h ((abs_eq_one_iff_natAbs Δ).mp h')
  simp [quadraticCharacter, this]

theorem kroneckerLocal_eq_zero_of_dvd {Δ : ℤ} {p : ℕ} (hp : p.Prime) (hpΔ : (p : ℤ) ∣ Δ) :
    kroneckerLocal Δ p = 0 := by
  unfold kroneckerLocal
  by_cases hp2 : p = 2
  · subst hp2
    have : Δ % 2 = 0 := by omega
    simp [this]
  · simp [hp2, hpΔ]

/-- `χ_Δ(n) = 0` when `n ≠ 0` shares a prime factor with `Δ`. -/
theorem quadraticCharacter_eq_zero_of_dvd {Δ : ℤ} {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ∣ n) (hpΔ : (p : ℤ) ∣ Δ) : quadraticCharacter Δ (n : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ := hpn
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [quadraticCharacter_natCast_mul Δ hp.ne_zero hm, quadraticCharacter_prime_eq Δ hp,
    kroneckerLocal_eq_zero_of_dvd hp hpΔ, zero_mul]

theorem quadraticCharacter_eq_zero_of_not_coprime {Δ : ℤ} {n : ℕ} (hn : n ≠ 0)
    (h : ¬ Nat.Coprime n Δ.natAbs) : quadraticCharacter Δ (n : ℤ) = 0 := by
  obtain ⟨p, hp, hpn, hpΔ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact quadraticCharacter_eq_zero_of_dvd hn hp hpn (Int.natCast_dvd.mpr hpΔ)

theorem kroneckerLocal_mem (Δ : ℤ) (p : ℕ) :
    kroneckerLocal Δ p = 0 ∨ kroneckerLocal Δ p = 1 ∨ kroneckerLocal Δ p = -1 := by
  unfold kroneckerLocal
  split_ifs <;> simp

/-- The local Kronecker value `(Δ/p)` is one of `-1, 0, 1`. -/
theorem kroneckerLocal_mem_neg_one_zero_one (Δ : ℤ) (p : ℕ) :
    kroneckerLocal Δ p ∈ ({-1, 0, 1} : Set ℂ) := by
  rcases kroneckerLocal_mem Δ p with h | h | h <;> simp [h]

/-- The values of `χ_Δ` are `0`, `1` or `-1`. -/
theorem quadraticCharacter_mem (Δ n : ℤ) :
    quadraticCharacter Δ n = 0 ∨ quadraticCharacter Δ n = 1 ∨ quadraticCharacter Δ n = -1 := by
  have key : ∀ s : Finset ℕ, ∀ e : ℕ → ℕ,
      (∏ p ∈ s, kroneckerLocal Δ p ^ e p) = 0 ∨ (∏ p ∈ s, kroneckerLocal Δ p ^ e p) = 1 ∨
        (∏ p ∈ s, kroneckerLocal Δ p ^ e p) = -1 := by
    intro s e
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hpow : kroneckerLocal Δ p ^ e p = 0 ∨ kroneckerLocal Δ p ^ e p = 1 ∨
          kroneckerLocal Δ p ^ e p = -1 := by
        rcases kroneckerLocal_mem Δ p with h | h | h <;> rw [h]
        · rcases Nat.eq_zero_or_pos (e p) with h0 | h0
          · simp [h0]
          · simp [zero_pow h0.ne']
        · simp
        · rcases neg_one_pow_eq_or ℂ (e p) with h1 | h1 <;> simp [h1]
      rcases hpow with h1 | h1 | h1 <;> rcases ih with h2 | h2 | h2 <;> simp [h1, h2]
  have hP : n.natAbs.factorization.prod (fun p a => kroneckerLocal Δ p ^ a) = 0 ∨
      n.natAbs.factorization.prod (fun p a => kroneckerLocal Δ p ^ a) = 1 ∨
      n.natAbs.factorization.prod (fun p a => kroneckerLocal Δ p ^ a) = -1 := by
    unfold Finsupp.prod
    exact key _ _
  unfold quadraticCharacter
  split_ifs
  · simp
  · simp
  all_goals rcases hP with h | h | h <;> rw [h] <;> norm_num

/-- `‖χ_{Δ,p}‖ ≤ 1`. -/
theorem norm_kroneckerLocal_le_one (Δ : ℤ) (p : ℕ) : ‖kroneckerLocal Δ p‖ ≤ 1 := by
  rcases kroneckerLocal_mem Δ p with h | h | h <;> simp [h]

/-- `‖χ_Δ(n)‖ ≤ 1`. -/
theorem norm_quadraticCharacter_le_one (Δ n : ℤ) : ‖quadraticCharacter Δ n‖ ≤ 1 := by
  rcases quadraticCharacter_mem Δ n with h | h | h <;> simp [h]

/-! ### Periodicity modulo `|Δ|` -/

theorem natAbs_mod_eight_iff {Δ : ℤ} :
    (Δ % 8 = 1 ∨ Δ % 8 = 7) ↔ (Δ.natAbs % 8 = 1 ∨ Δ.natAbs % 8 = 7) := by
  rcases le_or_gt 0 Δ with h | h
  · have := Int.natAbs_of_nonneg h
    omega
  · have := Int.ofNat_natAbs_of_nonpos h.le
    omega

/-- For odd `Δ`, `χ_Δ(2) = χ₈(|Δ|) = J(2 | |Δ|)`. -/
theorem kroneckerLocal_two_eq_jacobiSym {Δ : ℤ} (hΔ : Δ % 2 = 1) :
    kroneckerLocal Δ 2 = (jacobiSym ((2 : ℕ) : ℤ) Δ.natAbs : ℂ) := by
  have hMo : Odd Δ.natAbs := by
    rw [Nat.odd_iff]
    rcases le_or_gt 0 Δ with h | h
    · have := Int.natAbs_of_nonneg h
      omega
    · have := Int.ofNat_natAbs_of_nonpos h.le
      omega
  have h2' : ¬ Δ.natAbs % 2 = 0 := by
    have := Nat.odd_iff.mp hMo
    omega
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, jacobiSym.at_two hMo, ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right h2']
  unfold kroneckerLocal
  rw [ite_eq_left rfl, ite_eq_right (by omega)]
  by_cases h : Δ % 8 = 1 ∨ Δ % 8 = 7
  · rw [ite_eq_left h, ite_eq_left (natAbs_mod_eight_iff.mp h)]
    simp
  · rw [ite_eq_right h, ite_eq_right (mt natAbs_mod_eight_iff.mpr h)]
    simp

/-- For `Δ ≡ 1 (mod 4)` and an odd prime `p`, `χ_Δ(p) = J(p | |Δ|)` (quadratic reciprocity). -/
theorem kroneckerLocal_odd_eq_jacobiSym {Δ : ℤ} (hΔ4 : Δ % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : kroneckerLocal Δ p = (jacobiSym (p : ℤ) Δ.natAbs : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hMo : Odd Δ.natAbs := by
    rw [Nat.odd_iff]
    rcases le_or_gt 0 Δ with h | h
    · have := Int.natAbs_of_nonneg h
      omega
    · have := Int.ofNat_natAbs_of_nonpos h.le
      omega
  rw [kroneckerLocal_eq_legendreSym Δ hp2, jacobiSym.legendreSym.to_jacobiSym]
  congr 1
  obtain ⟨M, rfl | rfl⟩ := Int.eq_nat_or_neg Δ
  · rw [Int.natAbs_natCast] at hMo ⊢
    have h4 : M % 4 = 1 := by omega
    exact jacobiSym.quadratic_reciprocity_one_mod_four h4 hpo
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hMo ⊢
    have h3 : M % 4 = 3 := by omega
    rw [show -(M : ℤ) = -1 * (M : ℤ) by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hpo]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hpo) with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul,
        ← jacobiSym.quadratic_reciprocity_one_mod_four h4 hMo]
    · rw [ZMod.χ₄_nat_three_mod_four h4,
        jacobiSym.quadratic_reciprocity_three_mod_four h4 h3]
      ring

/-- For `Δ ≡ 1 (mod 4)`, `χ_Δ(n) = J(n | |Δ|)` for every `n : ℕ`. -/
theorem quadraticCharacter_eq_jacobiSym_natAbs {Δ : ℤ} (hΔ4 : Δ % 4 = 1) (n : ℕ) :
    quadraticCharacter Δ (n : ℤ) = (jacobiSym (n : ℤ) Δ.natAbs : ℂ) := by
  have hM0 : Δ.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | h1
    · have hn0 : n = 0 := by omega
      subst hn0
      by_cases hM1 : Δ.natAbs = 1
      · have : |Δ| = 1 := (abs_eq_one_iff_natAbs Δ).mpr hM1
        simp [quadraticCharacter, this, hM1]
      · rw [Nat.cast_zero, quadraticCharacter_zero_right hM1,
          jacobiSym.zero_left (by omega : 1 < Δ.natAbs)]
        simp
    · rw [quadraticCharacter_one_right]
      simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
      have hq0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos).ne'
      have hn_eq : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
      have hprime : quadraticCharacter Δ (p : ℤ) = (jacobiSym (p : ℤ) Δ.natAbs : ℂ) := by
        rw [quadraticCharacter_prime_eq Δ hp]
        by_cases hpΔ : (p : ℤ) ∣ Δ
        · rw [kroneckerLocal_eq_zero_of_dvd hp hpΔ]
          have : NeZero Δ.natAbs := ⟨hM0⟩
          have hpM : p ∣ Δ.natAbs := Int.natCast_dvd.mp hpΔ
          have : jacobiSym (p : ℤ) Δ.natAbs = 0 := by
            rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast, Nat.gcd_eq_left hpM]
            exact hp.one_lt.ne'
          rw [this]; simp
        · by_cases hp2 : p = 2
          · subst hp2
            exact kroneckerLocal_two_eq_jacobiSym (by omega)
          · exact kroneckerLocal_odd_eq_jacobiSym hΔ4 hp hp2
      conv_lhs => rw [hn_eq, quadraticCharacter_natCast_mul Δ hp.ne_zero hq0]
      rw [hprime, ih (n / p) hlt]
      conv_rhs => rw [hn_eq, Nat.cast_mul, jacobiSym.mul_left]
      simp

/-- For `Δ = 4m` and odd `n`, `χ_Δ(n) = J(m | n)`. -/
theorem quadraticCharacter_four_mul_odd (m : ℤ) {n : ℕ} (hn : Odd n) :
    quadraticCharacter (4 * m) (n : ℤ) = (jacobiSym m n : ℂ) := by
  rw [quadraticCharacter_natCast_eq_jacobiSym _ hn, jacobiSym.mul_left,
    show (4 : ℤ) = ((2 : ℕ) : ℤ) ^ 2 by norm_num, jacobiSym.sq_one' ?_, one_mul]
  rw [Int.gcd_natCast_natCast]
  exact Nat.coprime_two_left.mpr hn

/-- **Periodicity**: for fundamental `Δ`, `χ_Δ(n) = χ_Δ(n mod |Δ|)` for every `n : ℕ`. -/
theorem quadraticCharacter_mod_natAbs {Δ : ℤ} (hΔ : IsFundamental Δ) (n : ℕ) :
    quadraticCharacter Δ ((n % Δ.natAbs : ℕ) : ℤ) = quadraticCharacter Δ (n : ℤ) := by
  rcases hΔ with ⟨-, -, hΔ4⟩ | ⟨m, hm0, -, -, rfl⟩
  · rw [quadraticCharacter_eq_jacobiSym_natAbs hΔ4, quadraticCharacter_eq_jacobiSym_natAbs hΔ4,
      Int.natCast_mod, ← jacobiSym.mod_left]
  · have hM : (4 * m).natAbs = 4 * m.natAbs := by rw [Int.natAbs_mul]; rfl
    rcases Nat.even_or_odd n with he | ho
    · -- both sides vanish (or `n = 0`)
      have he' : Even (n % (4 * m).natAbs) := by
        rw [hM, Nat.even_iff, Nat.mod_mod_of_dvd _ ⟨2 * m.natAbs, by ring⟩]
        exact Nat.even_iff.mp he
      have h2 : ((2 : ℕ) : ℤ) ∣ 4 * m := ⟨2 * m, by ring⟩
      by_cases hn0 : n = 0
      · subst hn0; simp
      have hz : quadraticCharacter (4 * m) (n : ℤ) = 0 :=
        quadraticCharacter_eq_zero_of_dvd hn0 Nat.prime_two (even_iff_two_dvd.mp he) h2
      rw [hz]
      by_cases hr0 : n % (4 * m).natAbs = 0
      · rw [hr0, Nat.cast_zero]
        exact quadraticCharacter_zero_right (by rw [hM]; omega)
      · exact quadraticCharacter_eq_zero_of_dvd hr0 Nat.prime_two (even_iff_two_dvd.mp he') h2
    · have ho' : Odd (n % (4 * m).natAbs) := by
        rw [hM, Nat.odd_iff, Nat.mod_mod_of_dvd _ ⟨2 * m.natAbs, by ring⟩]
        exact Nat.odd_iff.mp ho
      rw [quadraticCharacter_four_mul_odd m ho', quadraticCharacter_four_mul_odd m ho,
        jacobiSym.mod_right m ho, jacobiSym.mod_right m ho', hM, Nat.mod_mod]

/-! ### The Dirichlet character -/

theorem natAbs_ne_zero_of_isFundamental {Δ : ℤ} (hΔ : IsFundamental Δ) : Δ.natAbs ≠ 0 := by
  rcases hΔ with h | ⟨m, hm, -, -, rfl⟩
  · exact Int.natAbs_ne_zero.mpr h.1
  · exact Int.natAbs_ne_zero.mpr (mul_ne_zero (by norm_num) hm)

/-- The Kronecker character `χ_Δ` of a fundamental discriminant `Δ`, as a Dirichlet character
modulo `|Δ|`: `kroneckerCharAbs Δ hΔ x = quadraticCharacter Δ x.val`. -/
noncomputable def kroneckerCharAbs (Δ : ℤ) (hΔ : IsFundamental Δ) :
    DirichletCharacter ℂ Δ.natAbs where
  toFun x := quadraticCharacter Δ (x.val : ℤ)
  map_one' := by
    by_cases h1 : Δ.natAbs = 1
    · have : NeZero Δ.natAbs := ⟨by omega⟩
      have hx : ∀ x : ZMod Δ.natAbs, x.val = 0 := by
        intro x
        have := ZMod.val_lt x
        omega
      have : |Δ| = 1 := (abs_eq_one_iff_natAbs Δ).mpr h1
      simp [hx, quadraticCharacter, this]
    · have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
      rw [ZMod.val_one'' h1, quadraticCharacter_one_right]
  map_mul' x y := by
    change quadraticCharacter Δ ((x * y).val : ℤ) =
      quadraticCharacter Δ (x.val : ℤ) * quadraticCharacter Δ (y.val : ℤ)
    by_cases h1 : Δ.natAbs = 1
    · have : NeZero Δ.natAbs := ⟨by omega⟩
      have hx : ∀ x : ZMod Δ.natAbs, x.val = 0 := by
        intro x
        have := ZMod.val_lt x
        omega
      have : |Δ| = 1 := (abs_eq_one_iff_natAbs Δ).mpr h1
      simp [hx, quadraticCharacter, this]
    have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
    rw [ZMod.val_mul, quadraticCharacter_mod_natAbs hΔ]
    by_cases hx0 : x.val = 0
    · rw [hx0, zero_mul, Nat.cast_zero, quadraticCharacter_zero_right h1, zero_mul]
    by_cases hy0 : y.val = 0
    · rw [hy0, mul_zero, Nat.cast_zero, quadraticCharacter_zero_right h1, mul_zero]
    exact quadraticCharacter_natCast_mul Δ hx0 hy0
  map_nonunit' x hx := by
    change quadraticCharacter Δ (x.val : ℤ) = 0
    by_cases h1 : Δ.natAbs = 1
    · exfalso
      apply hx
      have : Subsingleton (ZMod Δ.natAbs) := by rw [h1]; infer_instance
      exact isUnit_of_subsingleton x
    have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
    by_cases hx0 : x.val = 0
    · rw [hx0, Nat.cast_zero, quadraticCharacter_zero_right h1]
    apply quadraticCharacter_eq_zero_of_not_coprime hx0
    intro hc
    apply hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem kroneckerCharAbs_apply {Δ : ℤ} (hΔ : IsFundamental Δ) (x : ZMod Δ.natAbs) :
    kroneckerCharAbs Δ hΔ x = quadraticCharacter Δ (x.val : ℤ) := rfl

/-- `kroneckerCharAbs Δ n = χ_Δ(n)` for every natural number `n`. -/
theorem kroneckerCharAbs_natCast {Δ : ℤ} (hΔ : IsFundamental Δ) (n : ℕ) :
    kroneckerCharAbs Δ hΔ (n : ZMod Δ.natAbs) = quadraticCharacter Δ (n : ℤ) := by
  rw [kroneckerCharAbs_apply, ZMod.val_natCast, quadraticCharacter_mod_natAbs hΔ]

/-- The values of `kroneckerCharAbs Δ` are `0`, `1`, `-1`. -/
theorem kroneckerCharAbs_mem {Δ : ℤ} (hΔ : IsFundamental Δ) (x : ZMod Δ.natAbs) :
    kroneckerCharAbs Δ hΔ x = 0 ∨ kroneckerCharAbs Δ hΔ x = 1 ∨ kroneckerCharAbs Δ hΔ x = -1 :=
  quadraticCharacter_mem Δ _

/-- On units, `kroneckerCharAbs Δ` squares to `1`. -/
theorem kroneckerCharAbs_sq_of_isUnit {Δ : ℤ} (hΔ : IsFundamental Δ) {x : ZMod Δ.natAbs}
    (hx : IsUnit x) : kroneckerCharAbs Δ hΔ x ^ 2 = 1 := by
  have h0 : kroneckerCharAbs Δ hΔ x ≠ 0 := MulChar.apply_ne_zero_iff.mpr hx
  rcases kroneckerCharAbs_mem hΔ x with h | h | h
  · exact absurd h h0
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- The square of `kroneckerCharAbs Δ` is the trivial character. -/
theorem kroneckerCharAbs_sq {Δ : ℤ} (hΔ : IsFundamental Δ) : kroneckerCharAbs Δ hΔ ^ 2 = 1 := by
  ext u
  rw [MulChar.pow_apply' _ two_ne_zero, MulChar.one_apply_coe]
  exact kroneckerCharAbs_sq_of_isUnit hΔ u.isUnit


section

/-- The Kronecker local values are multiplicative in the numerator at every prime. -/
lemma kroneckerLocal_mul (a b : ℤ) {p : ℕ} (hp : p.Prime) :
    kroneckerLocal (a * b) p = kroneckerLocal a p * kroneckerLocal b p := by
  by_cases hp2 : p = 2
  · subst p
    unfold kroneckerLocal
    by_cases ha : a % 2 = 0
    · have hab0 : (a * b) % 2 = 0 := by
        rw [Int.mul_emod]
        simp [ha]
      simp [ha, hab0]
    · have ha_ge : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
      have ha_lt : a % 2 < 2 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
      have ha1 : a % 2 = 1 := by omega
      by_cases hb : b % 2 = 0
      · have hab0 : (a * b) % 2 = 0 := by
          rw [Int.mul_emod, ha1, hb]
          norm_num
        simp [ha, hb, hab0]
      · have hb_ge : 0 ≤ b % 2 := Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0)
        have hb_lt : b % 2 < 2 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 2)
        have hb1 : b % 2 = 1 := by omega
        have hab1 : (a * b) % 2 = 1 := by
          rw [Int.mul_emod, ha1, hb1]
          norm_num
        have hab_not : (a * b) % 2 ≠ 0 := by rw [hab1]; norm_num
        have hb_not : b % 2 ≠ 0 := by rw [hb1]; norm_num
        -- now `a`, `b` and `a * b` are all odd; only the residue-condition
        -- `(· % 8 ∈ {1, 7})` remains, and it is multiplicative modulo `8`.
        have ha8_ge : 0 ≤ a % 8 := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
        have ha8_lt : a % 8 < 8 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
        have hb8_ge : 0 ≤ b % 8 := Int.emod_nonneg b (by norm_num : (8 : ℤ) ≠ 0)
        have hb8_lt : b % 8 < 8 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 8)
        interval_cases hra : a % 8 <;> interval_cases hrb : b % 8 <;>
          first
          | exfalso; omega
          | have hdiv : ¬ (2 : ℤ) ∣ a * b := by
              intro h
              exact hab_not (Int.dvd_iff_emod_eq_zero.mp h)
            simp [ha, hb_not, hdiv]
            rw [Int.mul_emod, hra, hrb]
            norm_num
  · have : Fact p.Prime := ⟨hp⟩
    unfold kroneckerLocal
    simp only [hp2, ↓reduceIte]
    by_cases hpa : (p : ℤ) ∣ a
    · have hpdab : (p : ℤ) ∣ a * b := dvd_mul_of_dvd_left hpa b
      simp [hpa, hpdab]
    · by_cases hpb : (p : ℤ) ∣ b
      · have hpdab : (p : ℤ) ∣ a * b := dvd_mul_of_dvd_right hpb a
        simp [hpa, hpb, hpdab]
      · have hpdab : ¬ (p : ℤ) ∣ a * b := by
          intro h
          have h' : p ∣ (a * b).natAbs := by
            simpa using Int.natAbs_dvd_natAbs.mpr h
          rw [Int.natAbs_mul] at h'
          rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h2
          · exact hpa (by simpa using Int.natAbs_dvd_natAbs.mp h1)
          · exact hpb (by simpa using Int.natAbs_dvd_natAbs.mp h2)
        simp only [hpa, hpb, hpdab, ite_false]
        have hval (c : ℤ) (hc : (c : ZMod p) ≠ 0) :
            (@ite ℂ (IsSquare (c : ZMod p)) (Classical.propDecidable (IsSquare (c : ZMod p)))
              (1 : ℂ) (-1)) = (legendreSym p c : ℂ) := by
          by_cases hsq : IsSquare (c : ZMod p)
          · simp [hsq, (legendreSym.eq_one_iff p hc).mpr hsq]
          · simp [hsq, (legendreSym.eq_neg_one_iff p).mpr hsq]
        have h_ne_ab : ((a * b : ℤ) : ZMod p) ≠ 0 := by
          intro h
          exact hpdab ((ZMod.intCast_zmod_eq_zero_iff_dvd (a * b) p).mp h)
        have h_ne_a : (a : ZMod p) ≠ 0 := by
          intro h
          exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
        have h_ne_b : (b : ZMod p) ≠ 0 := by
          intro h
          exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
        rw [hval (a * b) h_ne_ab, hval a h_ne_a, hval b h_ne_b]
        rw [legendreSym.mul p a b]
        simp

end

section

lemma kroneckerLocal_mul_sq {b u : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : ¬ (p : ℤ) ∣ u) : kroneckerLocal (b * u ^ 2) p = kroneckerLocal b p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpu : ((u : ZMod p)) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ b * u ^ 2 ↔ (p : ℤ) ∣ b := by
    constructor
    · intro h
      rcases hpr.dvd_or_dvd h with h | h
      · exact h
      · exact absurd (hpr.dvd_of_dvd_pow h) hu
    · intro h
      exact dvd_mul_of_dvd_left h _
  have hsq : IsSquare (((b * u ^ 2 : ℤ)) : ZMod p) ↔ IsSquare ((b : ℤ) : ZMod p) := by
    push_cast
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r * (u : ZMod p)⁻¹, ?_⟩
      have : (b : ZMod p) = ((b : ZMod p) * (u : ZMod p) ^ 2) * ((u : ZMod p)⁻¹) ^ 2 := by
        field_simp
      rw [this, hr]
      ring
    · rintro ⟨r, hr⟩
      exact ⟨r * u, by rw [hr]; ring⟩
  unfold kroneckerLocal
  simp only [hp2, ite_false]
  by_cases h1 : (p : ℤ) ∣ b
  · rw [ite_eq_left h1, ite_eq_left (hdvd.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hdvd.mp h))]
    by_cases h2 : IsSquare ((b : ℤ) : ZMod p)
    · rw [ite_eq_left h2, ite_eq_left (hsq.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hsq.mp h))]

end

section

/-- `χ_Δ(n)` has zero imaginary part. -/
theorem im_quadraticCharacter_natCast (Δ : ℤ) (n : ℕ) :
    (quadraticCharacter Δ (n : ℤ)).im = 0 := by
  rcases quadraticCharacter_mem Δ n with h | h | h <;> simp [h]

end

section

/-- For a prime `p`, `χ_Δ(p)` is the local Kronecker value. -/
lemma quadraticCharacter_prime {Delta : ℤ} {p : ℕ} (hp : p.Prime) :
    quadraticCharacter Delta (p : ℤ) = kroneckerLocal Delta p := by
  unfold quadraticCharacter
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_not_neg : ¬ (p : ℤ) < 0 := by exact_mod_cast (Nat.not_lt_zero p)
  rw [ite_eq_right hp0]
  rw [ite_eq_right (by intro h; exact hp_not_neg h.1)]
  rw [one_mul, Int.natAbs_natCast]
  rw [Nat.Prime.factorization hp]
  rw [Finsupp.prod_single_index]
  · simp
  · simp

end

end AnalyticRankExpDecay

end
