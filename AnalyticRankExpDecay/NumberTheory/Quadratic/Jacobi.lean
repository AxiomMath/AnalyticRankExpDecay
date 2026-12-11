module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import AnalyticRankExpDecay.Basic

/-!
# The quadratic character at odd moduli is the Jacobi symbol

For odd `m ≥ 1`, `AnalyticRankExpDecay.quadraticCharacter a m` (the Kronecker symbol `(a / m)`, defined
from the prime factorization of `m`) is the Jacobi symbol `jacobiSym a m`: both are completely
multiplicative in `m`, and at an odd prime the local Kronecker value is the Legendre symbol. We
also record the reindexing of a complete residue sum `∑_{b < m} φ(b)` of an `m`-periodic `φ` by
an affine unit substitution `b ↦ u b + s`.

## Main results

* `kroneckerLocal_eq_legendreSym`: `(Δ / p) = legendreSym p Δ` at an odd prime `p`.
* `quadraticCharacter_natCast_eq_jacobiSym`: `χ_a(m) = J(a | m)` for odd `m`.
* `quadraticCharacter_natCast_modEq`, `quadraticCharacter_natCast_mul_left`: for odd `m`, `χ_a(m)`
  depends only on `a` mod `m` and is multiplicative in `a`.
* `oddJacobiCharacter`, `oddJacobiCharacter_ne_one_of_not_square`: `n ↦ J(n | m)` as a Dirichlet
  character modulo an odd `m`, nontrivial when `m` is not a square.
* `sum_range_periodic_affine`: invariance of `∑_{b < m} φ(b)` under `b ↦ u b + s`.
-/

@[expose] public section

open scoped BigOperators

namespace AnalyticRankExpDecay

/-- At an odd prime `p`, the local Kronecker value `(Δ / p)` is the Legendre symbol. -/
theorem kroneckerLocal_eq_legendreSym (Δ : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    kroneckerLocal Δ p = (legendreSym p Δ : ℂ) := by
  unfold kroneckerLocal
  rw [ite_eq_right hp2]
  by_cases h : (p : ℤ) ∣ Δ
  · rw [ite_eq_left h,
      (legendreSym.eq_zero_iff p Δ).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mpr h)]
    simp
  · rw [ite_eq_right h]
    have hz : (Δ : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h
    split_ifs with hs
    · rw [(legendreSym.eq_one_iff p hz).mpr hs]
      simp
    · rw [(legendreSym.eq_neg_one_iff p).mpr hs]
      simp

/-- For odd `m`, the quadratic character `χ_a(m)` is the Jacobi symbol `(a / m)`. -/
theorem quadraticCharacter_natCast_eq_jacobiSym (a : ℤ) {m : ℕ} (hm : Odd m) :
    quadraticCharacter a (m : ℤ) = ((jacobiSym a m : ℤ) : ℂ) := by
  classical
  have hm0 : m ≠ 0 := hm.pos.ne'
  unfold quadraticCharacter
  rw [ite_eq_right (by exact_mod_cast hm0), ite_eq_right (by omega), one_mul, Int.natAbs_natCast]
  have hmult : ∀ x y : ℕ, Nat.Coprime x y →
      ((jacobiSym a (x * y) : ℤ) : ℂ) = ((jacobiSym a x : ℤ) : ℂ) * ((jacobiSym a y : ℤ) : ℂ) := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx
      have hy : y = 1 := by simpa using hxy
      subst hy
      simp
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy
      have hx1 : x = 1 := by simpa using hxy
      subst hx1
      simp
    rw [jacobiSym.mul_right' a hx.ne' hy.ne', Int.cast_mul]
  rw [Nat.multiplicative_factorization (fun n => ((jacobiSym a n : ℤ) : ℂ)) hmult
    (by simp) hm0]
  refine Finsupp.prod_congr fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := hm.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have : Fact p.Prime := ⟨hpp⟩
  rw [jacobiSym.pow_right, Int.cast_pow, kroneckerLocal_eq_legendreSym a hp2,
    jacobiSym.legendreSym.to_jacobiSym]

/-- For odd `m`, `χ_a(m)` depends only on `a` modulo `m`. -/
theorem quadraticCharacter_natCast_modEq {a b : ℤ} {m : ℕ} (hm : Odd m)
    (hab : a ≡ b [ZMOD m]) :
    quadraticCharacter a (m : ℤ) = quadraticCharacter b (m : ℤ) := by
  rw [quadraticCharacter_natCast_eq_jacobiSym a hm, quadraticCharacter_natCast_eq_jacobiSym b hm,
    jacobiSym.mod_left' hab]

/-- For odd `m`, `χ_{ab}(m) = χ_a(m) χ_b(m)`. -/
theorem quadraticCharacter_natCast_mul_left (a b : ℤ) {m : ℕ} (hm : Odd m) :
    quadraticCharacter (a * b) (m : ℤ) =
      quadraticCharacter a (m : ℤ) * quadraticCharacter b (m : ℤ) := by
  rw [quadraticCharacter_natCast_eq_jacobiSym _ hm, quadraticCharacter_natCast_eq_jacobiSym a hm,
    quadraticCharacter_natCast_eq_jacobiSym b hm, jacobiSym.mul_left, Int.cast_mul]

/-! ### The Jacobi character -/

/-- The Jacobi character on the residue ring. -/
noncomputable def oddJacobiCharacter (n : ℕ) (hn : Odd n) : DirichletCharacter ℂ n := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  exact
    { toFun := fun x => (jacobiSym (x.val : ℤ) n : ℂ)
      map_one' := by
        by_cases h : n = 1
        · subst n; simp
        · rw [ZMod.val_one'' h, Nat.cast_one, jacobiSym.one_left, Int.cast_one]
      map_mul' := by
        intro x y
        rw [ZMod.val_mul, Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left,
          jacobiSym.mul_left, Int.cast_mul]
      map_nonunit' := by
        intro x hx
        apply Int.cast_eq_zero.mpr
        rw [jacobiSym.eq_zero_iff_not_coprime]
        intro hc
        apply hx
        have hv : x.val.Coprime n := by
          change Nat.gcd x.val n = 1 at hc
          exact hc
        have hu : IsUnit (x.val : ZMod n) := (ZMod.isUnit_iff_coprime x.val n).mpr hv
        simpa using hu }

/-- A nonsquare positive integer has an odd prime valuation. -/
theorem exists_odd_factorization_of_not_isSquare {n : ℕ} (hn : n ≠ 0)
    (hs : ¬ IsSquare n) : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
  classical
  by_contra h
  push Not at h
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := h p hp
  apply hs
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨j, hj⟩ := he p hp
  rw [hj]
  simp [← two_mul, pow_mul, sq, mul_pow]

/-- Every odd nonsquare modulus has a numerator with Jacobi symbol minus one. -/
theorem exists_jacobiSym_eq_neg_one {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) :
    ∃ a : ℕ, jacobiSym (a : ℤ) m = -1 := by
  obtain ⟨p, hp, he⟩ := exists_odd_factorization_of_not_isSquare hm.pos.ne' hs
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := hm.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  let : Fact p.Prime := ⟨hpp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let d : ℕ := m / p ^ m.factorization p
  have hd : d ≠ 0 := (Nat.ordCompl_pos p hm.pos.ne').ne'
  have hcop : p.Coprime d := Nat.coprime_ordCompl hpp hm.pos.ne'
  let a := Nat.chineseRemainder hcop u.val 1
  have hap : Int.ModEq p (a.val : ℤ) (u.val : ℤ) :=
    Int.natCast_modEq_iff.mpr a.property.1
  have had : Int.ModEq d (a.val : ℤ) 1 := by
    exact_mod_cast (Int.natCast_modEq_iff.mpr a.property.2)
  have hleg : jacobiSym (a.val : ℤ) p = -1 := by
    rw [jacobiSym.mod_left' hap, ← jacobiSym.legendreSym.to_jacobiSym]
    simpa [legendreSym] using hu
  have hother : jacobiSym (a.val : ℤ) d = 1 := by
    rw [jacobiSym.mod_left' had, jacobiSym.one_left]
  refine ⟨a.val, ?_⟩
  have hm_eq : m = p ^ m.factorization p * d :=
    (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  rw [hm_eq, jacobiSym.mul_right' _ (pow_ne_zero _ hpp.ne_zero) hd,
    jacobiSym.pow_right, hleg, hother, mul_one, he.neg_one_pow]

/-- The Jacobi character is nonprincipal at an odd nonsquare modulus. -/
theorem oddJacobiCharacter_ne_one_of_not_square {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) :
    oddJacobiCharacter m hm ≠ 1 := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  obtain ⟨a, ha⟩ := exists_jacobiSym_eq_neg_one hm hs
  intro h
  have hval : oddJacobiCharacter m hm (a : ZMod m) = -1 := by
    change (jacobiSym ((a : ZMod m).val : ℤ) m : ℂ) = -1
    rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left, ha]
    simp
  rw [h] at hval
  by_cases hu : IsUnit (a : ZMod m)
  · rw [MulChar.one_apply hu] at hval
    norm_num at hval
  · rw [MulChar.map_nonunit _ hu] at hval
    norm_num at hval

/-- A sum over the residues `0, …, m-1` of an `m`-periodic function is unchanged by an affine
substitution `b ↦ u b + s` with `u` a unit modulo `m`. -/
theorem sum_range_periodic_affine {m : ℕ} [NeZero m] (φ : ℤ → ℂ)
    (hφ : Function.Periodic φ (m : ℤ)) (u s : ℤ) (hu : IsUnit (u : ZMod m)) :
    ∑ b ∈ Finset.range m, φ (u * b + s) = ∑ b ∈ Finset.range m, φ b := by
  classical
  -- `φ` factors through `ZMod m`
  let Φ : ZMod m → ℂ := fun x => φ (x.val : ℤ)
  have hΦ : ∀ n : ℤ, φ n = Φ (n : ZMod m) := by
    intro n
    simp only [Φ, ZMod.val_intCast]
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    conv_lhs => rw [← Int.emod_add_mul_ediv n m]
    rw [show n % (m : ℤ) + (m : ℤ) * (n / m) = n % m + (n / m) * (m : ℤ) by ring]
    exact (hφ.int_mul (n / m)) (n % m)
  have hrange : ∀ Ψ : ZMod m → ℂ,
      ∑ b ∈ Finset.range m, Ψ ((b : ℤ) : ZMod m) = ∑ x : ZMod m, Ψ x := by
    intro Ψ
    refine Finset.sum_nbij' (fun b => ((b : ℤ) : ZMod m)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_univ _
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro b hb
      simp only [Int.cast_natCast, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
    · intro x _
      simp
    · intro b _
      rfl
  have h1 : ∑ b ∈ Finset.range m, φ (u * b + s) =
      ∑ x : ZMod m, Φ ((u : ZMod m) * x + (s : ZMod m)) := by
    rw [← hrange (fun x => Φ ((u : ZMod m) * x + (s : ZMod m)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hΦ]
    push_cast
    rfl
  have h2 : ∑ b ∈ Finset.range m, φ b = ∑ x : ZMod m, Φ x := by
    rw [← hrange Φ]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact hΦ b
  rw [h1, h2]
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun x => (u : ZMod m) * x + (s : ZMod m)
      invFun := fun y => (hu.unit⁻¹ : (ZMod m)ˣ) * (y - (s : ZMod m))
      left_inv := fun x => by
        simp only [add_sub_cancel_right, ← mul_assoc]
        rw [show ((hu.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) = 1 from hu.val_inv_mul,
          one_mul]
      right_inv := fun y => by
        simp only [← mul_assoc]
        rw [show (u : ZMod m) * ((hu.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 from hu.mul_val_inv,
          one_mul, sub_add_cancel] }
  exact Fintype.sum_equiv e _ _ fun x => rfl


end AnalyticRankExpDecay

end
