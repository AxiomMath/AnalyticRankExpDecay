module

public import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter

/-!
# Primitivity of the Kronecker character of a prime-power discriminant

For a fundamental discriminant `D` with `|D| = p^a`, `a ≥ 1` (that is `D = p^*` for odd `p`, and
`D ∈ {-4, 8, -8}` for `p = 2`), the character `ψ_D = kroneckerCharAbs D` modulo `|D|` is
primitive. The criterion: a character modulo `p^a` that is not `1` at some unit
`u ≡ 1 (mod p^{a-1})` does not factor through `p^{a-1}`, hence through no proper divisor.

## Main results

* `isPrimitive_of_witness`: the primitivity criterion modulo `p^a`.
* `eq_of_isFundamental_natAbs_eq_two_pow`: a fundamental `D` with `|D| = 2^a` is `-4`, `8` or `-8`.
* `kroneckerCharAbs_isPrimitive`: `ψ_D` is primitive when `|D|` is a prime power.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- A Dirichlet character modulo `p^a` with `χ(u) ≠ 1` at some unit `u ≡ 1 (mod p^{a-1})` is
primitive. -/
theorem isPrimitive_of_witness {n p a : ℕ} (hp : p.Prime) (hn : n = p ^ a) (ha : 1 ≤ a)
    (χ : DirichletCharacter ℂ n) (u : ℕ) (hu : u.Coprime n)
    (hu1 : u ≡ 1 [MOD p ^ (a - 1)]) (hχ : χ (u : ZMod n) ≠ 1) : χ.IsPrimitive := by
  subst hn
  by_contra hc
  have hcd := DirichletCharacter.conductor_dvd_level χ
  obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp).mp hcd
  have hia : i ≠ a := fun h => hc (by rw [DirichletCharacter.IsPrimitive, hci, h])
  have hcp : χ.conductor ∣ p ^ (a - 1) := by
    rw [hci]
    exact pow_dvd_pow p (by omega)
  have hf := DirichletCharacter.factorsThrough_conductor χ
  have heq := hf.eq_changeLevel
  let U : (ZMod (p ^ a))ˣ := ZMod.unitOfCoprime u hu
  have hU : ((U : ZMod (p ^ a))) = (u : ZMod (p ^ a)) := rfl
  apply hχ
  rw [← hU, heq, DirichletCharacter.changeLevel_eq_cast_of_dvd, hU,
    ZMod.cast_natCast (DirichletCharacter.conductor_dvd_level χ)]
  have : ((u : ℕ) : ZMod χ.conductor) = ((1 : ℕ) : ZMod χ.conductor) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu1.of_dvd hcp)
  rw [this, Nat.cast_one, map_one]

/-- A fundamental discriminant with `|D| = 2^a` is `-4`, `8` or `-8`. -/
theorem eq_of_isFundamental_natAbs_eq_two_pow {D : ℤ} (hD : IsFundamental D) {a : ℕ}
    (hDa : D.natAbs = 2 ^ a) (ha : 1 ≤ a) : D = -4 ∨ D = 8 ∨ D = -8 := by
  have h2 : (2 : ℤ) ∣ D := by
    have : (2 : ℕ) ∣ D.natAbs := by rw [hDa]; exact dvd_pow_self 2 (by omega)
    exact Int.natCast_dvd.mpr this
  rcases hD with ⟨-, -, h4⟩ | ⟨m, hm, hsq, hm4, rfl⟩
  · omega
  · have hmd : m.natAbs ∣ 2 ^ a := by
      rw [← hDa, Int.natAbs_mul]
      exact Dvd.intro_left _ rfl
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hmd
    have hi1 : i ≤ 1 := by
      by_contra hlt
      have h4 : (2 : ℤ) * 2 ∣ m := by
        have : (4 : ℕ) ∣ m.natAbs := by
          rw [hi]
          exact (pow_dvd_pow 2 (show 2 ≤ i by omega))
        have h4' : ((4 : ℕ) : ℤ) ∣ m := Int.natCast_dvd.mpr this
        have e : (2 : ℤ) * 2 = ((4 : ℕ) : ℤ) := by norm_num
        rw [e]
        exact h4'
      have := hsq 2 h4
      rw [Int.isUnit_iff] at this
      omega
    have hm' : m.natAbs = 1 ∨ m.natAbs = 2 := by
      interval_cases i <;> simp_all
    rcases hm' with h | h <;> rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;>
      omega

/-- The Kronecker character of a fundamental discriminant `D` with `|D| = p^a`, `a ≥ 1`, is
primitive. -/
theorem kroneckerCharAbs_isPrimitive {D : ℤ} (hD : IsFundamental D) {p a : ℕ} (hp : p.Prime)
    (hDa : D.natAbs = p ^ a) (ha : 1 ≤ a) : (kroneckerCharAbs D hD).IsPrimitive := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases eq_of_isFundamental_natAbs_eq_two_pow hD hDa ha with rfl | rfl | rfl
    · -- `D = -4`, `a = 2`, witness `u = 3`
      have ha2 : a = 2 := by
        have : (2 : ℕ) ^ a = 2 ^ 2 := by rw [← hDa]; rfl
        exact Nat.pow_right_injective le_rfl this
      subst ha2
      refine isPrimitive_of_witness Nat.prime_two hDa ha _ 3 (by decide) (by decide) ?_
      rw [kroneckerCharAbs_natCast, quadraticCharacter_prime_eq _ Nat.prime_three]
      have hns : ¬ IsSquare (((-4 : ℤ) : ZMod 3)) := by unfold IsSquare; decide
      simp only [kroneckerLocal]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right hns]
      norm_num
    · have ha3 : a = 3 := by
        have : (2 : ℕ) ^ a = 2 ^ 3 := by rw [← hDa]; rfl
        exact Nat.pow_right_injective le_rfl this
      subst ha3
      refine isPrimitive_of_witness Nat.prime_two hDa ha _ 5 (by decide) (by decide) ?_
      rw [kroneckerCharAbs_natCast, quadraticCharacter_prime_eq _ Nat.prime_five]
      have hns : ¬ IsSquare (((8 : ℤ) : ZMod 5)) := by unfold IsSquare; decide
      simp only [kroneckerLocal]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right hns]
      norm_num
    · have ha3 : a = 3 := by
        have : (2 : ℕ) ^ a = 2 ^ 3 := by rw [← hDa]; rfl
        exact Nat.pow_right_injective le_rfl this
      subst ha3
      refine isPrimitive_of_witness Nat.prime_two hDa ha _ 5 (by decide) (by decide) ?_
      rw [kroneckerCharAbs_natCast, quadraticCharacter_prime_eq _ Nat.prime_five]
      have hns : ¬ IsSquare (((-8 : ℤ) : ZMod 5)) := by unfold IsSquare; decide
      simp only [kroneckerLocal]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right hns]
      norm_num
  · -- odd `p`: `D` is odd, so `D ≡ 1 (mod 4)` and `a = 1`
    have : Fact p.Prime := ⟨hp⟩
    have hodd : ¬ (2 : ℤ) ∣ D := by
      intro h
      have h2 : (2 : ℕ) ∣ p ^ a := by rw [← hDa]; exact Int.natCast_dvd.mp h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    have hD4 : D % 4 = 1 := by
      rcases hD with ⟨-, -, h4⟩ | ⟨m, -, -, -, rfl⟩
      · exact h4
      · exact absurd ⟨2 * m, by ring⟩ hodd
    have ha1 : a = 1 := by
      have hsq : Squarefree D := by
        rcases hD with ⟨-, h, -⟩ | ⟨m, -, -, -, rfl⟩
        · exact h
        · exact absurd ⟨2 * m, by ring⟩ hodd
      by_contra hne
      have hpp : (p : ℤ) * p ∣ D := by
        have : p * p ∣ D.natAbs := by
          rw [hDa, ← sq]
          exact pow_dvd_pow p (by omega)
        exact Int.natCast_dvd.mpr (by simpa using this)
      have := hsq p hpp
      rw [Int.isUnit_iff] at this
      have := hp.two_le
      omega
    subst ha1
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ ⟨0, by simp⟩)
    have hcop : x.val.Coprime D.natAbs := by
      rw [hDa, pow_one, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr hx0)) h
      have := ZMod.val_lt x
      omega
    refine isPrimitive_of_witness hp hDa le_rfl _ x.val hcop (by simp [Nat.modEq_one]) ?_
    rw [kroneckerCharAbs_natCast, quadraticCharacter_eq_jacobiSym_natAbs hD4, hDa, pow_one,
      ← jacobiSym.legendreSym.to_jacobiSym,
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hx)]
    norm_num

end AnalyticRankExpDecay

end
