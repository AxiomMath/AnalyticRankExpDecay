module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import AnalyticRankExpDecay.Basic

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.Twists.Primitive.Existence

/-!
# The Jacobi character `n ↦ (n / D)` and the Kronecker symbol `χ_Δ`

For an odd squarefree `D`, `jacobiChar D : DirichletCharacter ℂ D` is `a ↦ J(a | D)`, a primitive
real character. For a fundamental discriminant `Δ` with `|Δ| = D` odd (so `Δ ≡ 1 mod 4`),
quadratic reciprocity identifies it with the Kronecker symbol at the primes not dividing `D` and
at the negative integers prime to `D`.

## Main results

* `jacobiChar_inv`, `jacobiChar_isPrimitive`: `jacobiChar D` is real and primitive.
* `kroneckerLocal_eq_jacobiSym`: quadratic reciprocity for `χ_Δ` at a prime `p ∤ D`.
* `quadraticCharacter_prime_eq_jacobiChar`: `χ_Δ(p) = ψ(p)` for primes `p ∤ D`.
* `quadraticCharacter_neg_eq_jacobiChar`: `χ_Δ(-n) = ψ(-n)` for `n ≥ 1` prime to `D`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The Jacobi symbol `a ↦ J(a | D)` as a Dirichlet character modulo `D`. -/
noncomputable def jacobiChar (D : ℕ) [NeZero D] : DirichletCharacter ℂ D where
  toFun a := ((jacobiSym (a.val : ℤ) D : ℤ) : ℂ)
  map_one' := by
    rcases eq_or_ne D 1 with rfl | hD
    · simp [jacobiSym.one_right]
    · rw [ZMod.val_one'' hD]; simp [jacobiSym.one_left]
  map_mul' a b := by
    rw [ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left,
      Int.cast_mul]
  map_nonunit' a ha := by
    rw [Int.cast_eq_zero, jacobiSym.eq_zero_iff_not_coprime]
    intro h
    apply ha
    have hc : Nat.Coprime a.val D := by
      rwa [Int.gcd_natCast_natCast] at h
    have := (ZMod.isUnit_iff_coprime a.val D).mpr hc
    rwa [ZMod.natCast_zmod_val] at this

variable {D : ℕ} [NeZero D]

theorem jacobiChar_apply (a : ZMod D) : jacobiChar D a = ((jacobiSym (a.val : ℤ) D : ℤ) : ℂ) :=
  rfl

theorem jacobiChar_intCast (n : ℤ) : jacobiChar D (n : ZMod D) = ((jacobiSym n D : ℤ) : ℂ) := by
  rw [jacobiChar_apply, ZMod.val_intCast, ← jacobiSym.mod_left]

theorem jacobiChar_natCast (n : ℕ) : jacobiChar D (n : ZMod D) = ((jacobiSym n D : ℤ) : ℂ) := by
  rw [← jacobiChar_intCast]; simp

/-- The Jacobi character is real. -/
theorem jacobiChar_inv : (jacobiChar D)⁻¹ = jacobiChar D := by
  ext a
  rw [MulChar.inv_apply_eq_inv', jacobiChar_apply]
  rcases jacobiSym.trichotomy (((a : ZMod D)).val : ℤ) D with h | h | h <;> rw [h] <;> norm_num

/-- For odd squarefree `D` the Jacobi character modulo `D` is primitive. -/
theorem jacobiChar_isPrimitive (hodd : Odd D) (hsq : Squarefree D) :
    (jacobiChar D).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set c := (jacobiChar D).conductor with hcdef
  obtain ⟨hcD, χ₀, hχ₀⟩ := (jacobiChar D).factorsThrough_conductor
  by_contra hne
  obtain ⟨m, hm⟩ := hcD
  have hm1 : m ≠ 1 := by rintro rfl; exact hne (by rw [hm, mul_one])
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hpD : p ∣ D := hm ▸ Dvd.dvd.mul_left hpm c
  have hpc : ¬ p ∣ c := by
    intro hpc
    have := hsq p (hm ▸ Nat.mul_dvd_mul hpc hpm)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
  obtain ⟨m', hm'⟩ := hpD
  have hcm' : c ∣ m' := by
    have : c ∣ p * m' := hm' ▸ (Dvd.intro m hm.symm)
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpc))) this)
  have hpm' : Nat.Coprime p m' := by
    refine (hp.coprime_iff_not_dvd).mpr fun h => ?_
    have := hsq p (hm' ▸ Nat.mul_dvd_mul_left p h)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (hm' ▸ dvd_mul_right 2 m'))
  have hm'0 : m' ≠ 0 := by rintro rfl; rw [mul_zero] at hm'; exact NeZero.ne D hm'
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m' := ⟨hm'0⟩
  -- a quadratic nonresidue modulo `p`
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hr' : legendreSym p (r.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa using hr
  -- Chinese remaindering: `x ≡ r (mod p)`, `x ≡ 1 (mod m')`
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hpm'
  set x : ℤ := (r.val : ℤ) * t * m' + s * p
  have hx1 : x ≡ 1 [ZMOD (m' : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨t - r.val * t, ?_⟩
    simp only [x]
    linear_combination -hst
  have hxp : x ≡ (r.val : ℤ) [ZMOD (p : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨s * ((r.val : ℤ) - 1), ?_⟩
    simp only [x]
    linear_combination -(r.val : ℤ) * hst
  have hJ : jacobiSym x D = -1 := by
    rw [hm', jacobiSym.mul_right, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.mod,
      hxp, ← legendreSym.mod, hr', jacobiSym.mod_left' hx1, jacobiSym.one_left]
    norm_num
  have hxu : IsUnit (x : ZMod D) := by
    by_contra hnu
    have := (jacobiChar D).map_nonunit hnu
    rw [jacobiChar_intCast, hJ] at this
    norm_num at this
  have hval := congrArg (fun χ : DirichletCharacter ℂ D => χ (hxu.unit : ZMod D)) hχ₀
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, IsUnit.unit_spec, jacobiChar_intCast, hJ,
    ZMod.cast_intCast (Dvd.intro m hm.symm)] at hval
  have h1 : ((x : ℤ) : ZMod c) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' x 1 c).mpr ?_
    · simpa using this
    · exact Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hcm') ▸
        (Int.emod_emod_of_dvd 1 (Int.natCast_dvd_natCast.mpr hcm')) ▸ congrArg (· % (c : ℤ)) hx1
  rw [h1, map_one] at hval
  norm_num at hval

/-! ### The Kronecker symbol of an odd fundamental discriminant -/

omit [NeZero D] in
/-- **Quadratic reciprocity for `χ_Δ`**: for `Δ ≡ 1 (mod 4)` with `|Δ| = D` and a prime
`p ∤ D`, the local Kronecker value `(Δ / p)` is the Jacobi symbol `(p / D)`. -/
theorem kroneckerLocal_eq_jacobiSym {Δ : ℤ} (hD : Δ.natAbs = D) (hΔ4 : Δ % 4 = 1) {p : ℕ}
    (hp : p.Prime) (hpD : ¬ p ∣ D) : kroneckerLocal Δ p = ((jacobiSym p D : ℤ) : ℂ) := by
  have hDodd : Odd D := by
    rw [Nat.odd_iff]; rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h <;> omega
  have hpΔ : ¬ (p : ℤ) ∣ Δ := fun h => hpD (hD ▸ Int.natCast_dvd.mp h)
  by_cases hp2 : p = 2
  · subst hp2
    unfold kroneckerLocal
    have hΔ2 : ¬ Δ % 2 = 0 := by omega
    have hD2 : ¬ D % 2 = 0 := by rw [Nat.odd_iff] at hDodd; omega
    rw [ite_eq_left rfl, ite_eq_right hΔ2, Nat.cast_ofNat, jacobiSym.at_two hDodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right hD2]
    rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h
    · by_cases h8 : Δ % 8 = 1 ∨ Δ % 8 = 7
      · rw [ite_eq_left h8, ite_eq_left (show D % 8 = 1 ∨ D % 8 = 7 by omega)]; norm_num
      · rw [ite_eq_right h8, ite_eq_right (show ¬ (D % 8 = 1 ∨ D % 8 = 7) by omega)]; norm_num
    · by_cases h8 : Δ % 8 = 1 ∨ Δ % 8 = 7
      · rw [ite_eq_left h8, ite_eq_left (show D % 8 = 1 ∨ D % 8 = 7 by omega)]; norm_num
      · rw [ite_eq_right h8, ite_eq_right (show ¬ (D % 8 = 1 ∨ D % 8 = 7) by omega)]; norm_num
  · have hpodd : Odd p := hp.odd_of_ne_two hp2
    rw [← quadraticCharacter_prime hp,
      quadraticCharacter_prime_eq_jacobiSym hp hp2 hpΔ]
    congr 1
    rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h <;> rw [h]
    · exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hpodd
    · have hD3 : D % 4 = 3 := by omega
      rw [show -(D : ℤ) = -1 * D by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd,
        ZMod.χ₄_nat_eq_if_mod_four,
        ite_eq_right (show ¬ p % 2 = 0 by rw [Nat.odd_iff] at hpodd; omega)]
      by_cases hp4 : p % 4 = 1
      · rw [ite_eq_left hp4, one_mul]
        exact (jacobiSym.quadratic_reciprocity_one_mod_four hp4 hDodd).symm
      · rw [ite_eq_right hp4, jacobiSym.quadratic_reciprocity_three_mod_four hD3
          (by rw [Nat.odd_iff] at hpodd; omega)]
        ring

/-- At a prime `p ∤ D`, `χ_Δ(p) = ψ(p)` for the Jacobi character `ψ` modulo `D`. -/
theorem quadraticCharacter_prime_eq_jacobiChar {Δ : ℤ} (hD : Δ.natAbs = D) (hΔ4 : Δ % 4 = 1)
    {p : ℕ} (hp : p.Prime) (hpD : ¬ p ∣ D) :
    quadraticCharacter Δ (p : ℤ) = jacobiChar D (p : ZMod D) := by
  rw [quadraticCharacter_prime hp, kroneckerLocal_eq_jacobiSym hD hΔ4 hp hpD,
    jacobiChar_natCast]

/-- The Jacobi symbol `n ↦ J(n | D)` as a monoid homomorphism `ℕ →* ℂ`. -/
noncomputable def jacobiSymHom (D : ℕ) : ℕ →* ℂ where
  toFun n := ((jacobiSym n D : ℤ) : ℂ)
  map_one' := by simp [jacobiSym.one_left]
  map_mul' m n := by push_cast; rw [jacobiSym.mul_left]; push_cast; ring

/-- `χ_Δ(-n) = ψ(-n)` for `n ≥ 1` prime to `D`. -/
theorem quadraticCharacter_neg_eq_jacobiChar {Δ : ℤ} (hD : Δ.natAbs = D) (hΔ4 : Δ % 4 = 1)
    {n : ℕ} (hn : n ≠ 0) (hnD : Nat.Coprime n D) :
    quadraticCharacter Δ (-(n : ℤ)) = jacobiChar D (-(n : ZMod D)) := by
  have hDodd : Odd D := by
    rw [Nat.odd_iff]; rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h <;> omega
  have hprod : n.factorization.prod (fun p a => kroneckerLocal Δ p ^ a) =
      ((jacobiSym n D : ℤ) : ℂ) := by
    have h1 : ((jacobiSym n D : ℤ) : ℂ) = jacobiSymHom D n := rfl
    rw [h1]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [map_finsuppProd]
    refine Finsupp.prod_congr fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    have hpD : ¬ p ∣ D := fun h => hpp.one_lt.ne' (Nat.dvd_one.mp (hnD ▸ Nat.dvd_gcd hpn h))
    rw [map_pow, kroneckerLocal_eq_jacobiSym hD hΔ4 hpp hpD]; rfl
  unfold quadraticCharacter
  have hn0' : (-(n : ℤ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  rw [ite_eq_right hn0', Int.natAbs_neg,
    Int.natAbs_natCast, hprod, show (-(n : ZMod D)) = (((-(n : ℤ)) : ℤ) : ZMod D) by push_cast; rfl,
    jacobiChar_intCast, show -(n : ℤ) = -1 * n by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one hDodd, ZMod.χ₄_nat_eq_if_mod_four,
    ite_eq_right (show ¬ D % 2 = 0 by rw [Nat.odd_iff] at hDodd; omega)]
  have hn0 : (-1 : ℤ) * n < 0 := by have : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
                                    linarith
  rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
  · rw [ite_eq_left ⟨by linarith, by omega⟩, ite_eq_right (by omega)]; push_cast; ring


end AnalyticRankExpDecay

end
