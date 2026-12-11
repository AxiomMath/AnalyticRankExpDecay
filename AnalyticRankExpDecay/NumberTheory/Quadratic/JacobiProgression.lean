module

public import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi

import Mathlib.Order.Interval.Finset.Box

import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.NumberTheory.Squarefree.WeightedProgressionCount
import Mathlib.Tactic.TypeStar

/-!
# Jacobi-symbol cancellation in progressions and in squarefree progression sums

For an odd squarefree `m ≠ 1` the Jacobi character `n ↦ J(n | m)` is primitive modulo `m`, so the
Pólya–Vinogradov inequality (`polya_vinogradov`, carried as the hypothesis
`PolyaVinogradovBound C`) bounds its interval sums by `C √m log(2m)`. Removing a square factor
of a nonsquare modulus and translating a coprime progression into an interval give the same
bound, `polyaVinogradovBound C n = C √n log(2n)`, for sums of `J(a + Qj | n)` over a coprime residue
class. Sieving the squarefree condition by `d² ∣ n` and balancing the sieve length gives
`‖∑_{n ≤ N squarefree, n ≡ a (Q)} J(sn | m)‖ ≤ 3 √N √(polyaVinogradovBound C m)`, also with a
Lipschitz weight.

## Main definitions

* `PolyaVinogradovBound`: the Pólya–Vinogradov inequality with constant `C`.
* `jacobiSymC`: `J(a | n)` as a complex number.
* `polyaVinogradovBound`: the bound `C √m log(2m)`.

## Main results

* `exists_polyaVinogradovBound`: some `C > 0` satisfies `PolyaVinogradovBound C`.
* `oddJacobiCharacter_isPrimitive`: `J(· | m)` is primitive for odd squarefree `m`.
* `norm_sum_range_jacobiSymC_progression_le`, `norm_sum_Icc_jacobiSymC_residue_le`: cancellation
  along a coprime progression, for odd nonsquare moduli.
* `squarefree_progression_sieve`: the squarefree sieve on a coprime residue class.
* `norm_sum_squarefree_jacobiSymC_residue_le`, `norm_sum_squarefree_jacobiSymC_residue_mul_le`: the
  squarefree sums, unweighted and with a Lipschitz weight.
-/

@[expose] public section

namespace AnalyticRankExpDecay.JacobiProgression

open AnalyticRankExpDecay.Squarefree

/-- The Pólya–Vinogradov inequality with constant `C`: interval sums of a nonprincipal primitive
character modulo `m` are at most `C √m log(2m)`. -/
def PolyaVinogradovBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    χ.IsPrimitive → χ ≠ 1 → ∀ A B : ℝ, A < B →
      ‖∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, χ (n : ZMod m)‖ ≤ C * Real.sqrt m * Real.log (2 * m)

theorem exists_polyaVinogradovBound : ∃ C : ℝ, 0 < C ∧ PolyaVinogradovBound C := by
  obtain ⟨C, hC, h⟩ := AnalyticRankExpDecay.polya_vinogradov
  exact ⟨C, hC, fun m _ χ h1 h2 A B hAB => h m χ h1 h2 A B hAB⟩

/-! ### The Jacobi symbol in `ℂ` -/

/-- `J(a | n)` as a complex number. -/
noncomputable def jacobiSymC (a : ℤ) (n : ℕ) : ℂ := ((jacobiSym a n : ℤ) : ℂ)

theorem jacobiSymC_mul_left (a b : ℤ) (n : ℕ) : jacobiSymC (a * b) n = jacobiSymC a n * jacobiSymC b
    n := by
  simp [jacobiSymC, jacobiSym.mul_left]

theorem norm_jacobiSymC_le_one (a : ℤ) (n : ℕ) : ‖jacobiSymC a n‖ ≤ 1 := by
  unfold jacobiSymC
  rcases jacobiSym.trichotomy a n with h | h | h <;> simp [h]

theorem jacobiSymC_mul_right (a : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    jacobiSymC a (m * n) = jacobiSymC a m * jacobiSymC a n := by
  simp [jacobiSymC, jacobiSym.mul_right' a hm hn]

theorem jacobiSymC_sq_right (a : ℤ) {r : ℕ} (hr : r ≠ 0) :
    jacobiSymC a (r ^ 2) = if r.Coprime a.natAbs then 1 else 0 := by
  unfold jacobiSymC
  rw [jacobiSym.pow_right]
  split_ifs with h
  · rw [jacobiSym.sq_one (by rw [Int.gcd_comm]; simpa [Int.gcd] using h)]
    simp
  · have : jacobiSym a r = 0 := by
      rw [jacobiSym.eq_zero_iff]
      exact ⟨hr, by rw [Int.gcd_comm]; simpa [Int.gcd] using h⟩
    simp [this]

theorem oddJacobiCharacter_apply_int (n : ℕ) (hn : Odd n) (a : ℤ) :
    oddJacobiCharacter n hn (a : ZMod n) = jacobiSymC a n := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  change (jacobiSym (((a : ZMod n).val : ℕ) : ℤ) n : ℂ) = _
  unfold jacobiSymC
  congr 1
  apply jacobiSym.mod_left'
  rw [ZMod.val_intCast, Int.emod_emod]

/-! ### Primitivity -/

/-- A local nonsquare can be chosen to equal one at every other prime factor. -/
theorem exists_jacobi_neg_one_mod_complement (p r : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hr : Odd r) (hc : p.Coprime r) :
    ∃ a : ℕ, a ≡ 1 [MOD r] ∧ jacobiSym (a : ℤ) (p * r) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  let a := Nat.chineseRemainder hc u.val 1
  have hap : Int.ModEq p (a.val : ℤ) (u.val : ℤ) :=
    Int.natCast_modEq_iff.mpr a.property.1
  have har : Int.ModEq r (a.val : ℤ) 1 := by
    exact_mod_cast (Int.natCast_modEq_iff.mpr a.property.2)
  have hleg : jacobiSym (a.val : ℤ) p = -1 := by
    rw [jacobiSym.mod_left' hap, ← jacobiSym.legendreSym.to_jacobiSym]
    simpa [legendreSym] using hu
  refine ⟨a.val, a.property.2, ?_⟩
  rw [jacobiSym.mul_right' _ hp.ne_zero hr.pos.ne', hleg,
    jacobiSym.mod_left' har, jacobiSym.one_left, mul_one]

/-- The Jacobi character cannot factor through a level omitting a squarefree prime. -/
theorem oddJacobiCharacter_not_factorsThrough_complement (p r : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : Odd r) (hc : p.Coprime r) :
    ¬ (oddJacobiCharacter (p * r) ((hp.odd_of_ne_two hp2).mul hr)).FactorsThrough r := by
  let hm := (hp.odd_of_ne_two hp2).mul hr
  let χ := oddJacobiCharacter (p * r) hm
  obtain ⟨a, har, ha⟩ := exists_jacobi_neg_one_mod_complement p r hp hp2 hr hc
  have hv : χ ((a : ℤ) : ZMod (p * r)) = -1 := by
    rw [oddJacobiCharacter_apply_int, jacobiSymC, ha]
    norm_num
  have haunit : IsCoprime (a : ℤ) (p * r : ℕ) :=
    (DirichletCharacter.apply_ne_zero_iff χ a).mp (by rw [hv]; norm_num)
  intro hf
  change χ.FactorsThrough r at hf
  have he := congrArg (fun ψ : DirichletCharacter ℂ (p * r) => ψ ((a : ℤ) : ZMod (p * r)))
    hf.eq_changeLevel
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ haunit] at he
  have har' : ((a : ℤ) : ZMod r) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff (a : ℤ) (1 : ℤ) r).mpr
      (Int.natCast_modEq_iff.mpr har)
  rw [har', map_one, hv] at he
  norm_num at he

/-- The odd squarefree Jacobi character has its full modulus as conductor. -/
theorem oddJacobiCharacter_isPrimitive (m : ℕ) (hm : Odd m) (hs : Squarefree m) :
    (oddJacobiCharacter m hm).IsPrimitive := by
  let : NeZero m := ⟨hm.pos.ne'⟩
  let χ := oddJacobiCharacter m hm
  change χ.conductor = m
  apply (Nat.Squarefree.ext_iff
    (hs.squarefree_of_dvd χ.conductor_dvd_level) hs).mpr
  intro p hp
  refine ⟨fun h => h.trans χ.conductor_dvd_level, ?_⟩
  intro hpm
  by_contra hpd
  have he : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
  have hc : p.Coprime (m / p) := Nat.coprime_of_squarefree_mul (he ▸ hs)
  have hr : Odd (m / p) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hpm)
  have hp2 : p ≠ 2 := hm.ne_two_of_dvd_nat hpm
  have hd : χ.conductor ∣ m / p :=
    (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left
      (he ▸ χ.conductor_dvd_level)
  have hf := χ.factorsThrough_conductor.mono χ hd (Nat.div_dvd_of_dvd hpm)
  generalize hrval : m / p = r at he hr hc hd hf
  subst m
  exact oddJacobiCharacter_not_factorsThrough_complement p r hp hp2 hr hc hf

/-! ### Interval cancellation -/

/-- The bound `C √m log(2m)`. -/
noncomputable def polyaVinogradovBound (C : ℝ) (m : ℕ) : ℝ := C * Real.sqrt m * Real.log (2 * m)

theorem polyaVinogradovBound_nonneg {C : ℝ} (hC : 0 ≤ C) (m : ℕ) : 0 ≤ polyaVinogradovBound C
    m := by
  unfold polyaVinogradovBound
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (1 : ℝ) ≤ 2 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := Real.log_nonneg this
    positivity

/-- Integer half-open intervals are natural-length translated sums. -/
theorem sum_int_Ioc_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (a b : ℤ) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc a b, f n) =
      ∑ j ∈ Finset.range (b - a).toNat, f (a + 1 + j) := by
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => a + 1 + (j : ℤ))
  · intro j hj
    have hj' : (j : ℤ) < b - a := by
      have := Finset.mem_range.mp hj
      omega
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro j hj k hk he
    omega
  · intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    refine ⟨(n - a - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro j hj
    rfl

/-- A squarefree odd number other than one is not a square. -/
theorem not_isSquare_of_squarefree {m : ℕ} (hs : Squarefree m) (hne : m ≠ 1) :
    ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  have := hs r ⟨1, by ring⟩
  rw [Nat.isUnit_iff] at this
  subst this
  exact hne (by ring)

/-- Pólya–Vinogradov for the squarefree odd Jacobi character, with real endpoints. -/
theorem norm_sum_jacobiSymC_le_of_squarefree {C : ℝ} (hC : 0 ≤ C) (hPV : PolyaVinogradovBound C)
    (m : ℕ) (hm : Odd m) (hs : Squarefree m) (hne : m ≠ 1) (A B : ℝ) (hAB : A ≤ B) :
    ‖∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, jacobiSymC n m‖ ≤ polyaVinogradovBound C m := by
  let : NeZero m := ⟨hm.pos.ne'⟩
  rcases hAB.lt_or_eq with hlt | heq
  · have h := hPV m (oddJacobiCharacter m hm) (oddJacobiCharacter_isPrimitive m hm hs)
      (oddJacobiCharacter_ne_one_of_not_square hm (not_isSquare_of_squarefree hs hne)) A B hlt
    simp only [oddJacobiCharacter_apply_int] at h
    exact h
  · subst heq
    simpa using polyaVinogradovBound_nonneg hC m

/-- The Möbius divisor sum is the coprimality indicator, in `ℂ`. -/
theorem moebius_coprime_divisor_sum_complex (r : ℕ) (hr : r ≠ 0) (n : ℤ) :
    (∑ d ∈ r.divisors, if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if r.Coprime n.natAbs then (1 : ℂ) else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (moebius_coprime_divisor_sum r n.natAbs hr)
  push_cast at h
  simpa only [Int.natCast_dvd, Int.natAbs_natCast] using h

/-- Separating a square denominator by finite inclusion–exclusion. -/
theorem sum_jacobiSymC_square_factor (S : Finset ℤ) (m r : ℕ) (hm : m ≠ 0) (hr : r ≠ 0) :
    (∑ n ∈ S, jacobiSymC n (m * r ^ 2)) =
      ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ n ∈ S, if (d : ℤ) ∣ n then jacobiSymC n m else 0 := by
  have he (n : ℤ) : jacobiSymC n (m * r ^ 2) =
      jacobiSymC n m * ∑ d ∈ r.divisors,
        if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    rw [jacobiSymC_mul_right n hm (pow_ne_zero _ hr), jacobiSymC_sq_right n hr,
      moebius_coprime_divisor_sum_complex r hr n]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> ring

/-- Crude bound for the absolute Möbius mass on divisors. -/
theorem sum_norm_moebius_divisors_le (r : ℕ) :
    (∑ d ∈ r.divisors, ‖(ArithmeticFunction.moebius d : ℂ)‖) ≤ (r : ℝ) := by
  calc
    _ ≤ ∑ d ∈ r.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = (r.divisors.card : ℝ) := by simp
    _ ≤ r := by
      have ht := Finset.card_le_card (show r.divisors ⊆ Finset.Icc 1 r from
        fun d hd => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
            (Nat.mem_divisors.mp hd).1⟩)
      have ht' : r.divisors.card ≤ r := by simpa using ht
      exact_mod_cast ht'

/-- Removing a square factor costs at most its square root in the interval bound. -/
theorem norm_sum_jacobiSymC_mul_sq_le {C : ℝ} (hC : 0 ≤ C) (hPV : PolyaVinogradovBound C)
    (m r : ℕ) (hm : Odd m) (hs : Squarefree m) (hne : m ≠ 1) (hr : r ≠ 0) (A B : ℝ)
    (hAB : A ≤ B) :
    ‖∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, jacobiSymC n (m * r ^ 2)‖ ≤ (r : ℝ) * polyaVinogradovBound C m := by
  have hb : 0 ≤ polyaVinogradovBound C m := polyaVinogradovBound_nonneg hC m
  rw [sum_jacobiSymC_square_factor _ m r hm.pos.ne' hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ r.divisors, ‖(ArithmeticFunction.moebius d : ℂ)‖ * polyaVinogradovBound C m := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [sum_floor_Ioc_multiples _ d (Nat.pos_of_mem_divisors hd) A B]
      simp_rw [jacobiSymC_mul_left]
      rw [← Finset.mul_sum, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (norm_jacobiSymC_le_one (d : ℤ) m)).trans
      exact norm_sum_jacobiSymC_le_of_squarefree hC hPV m hm hs hne _ _
        (div_le_div_of_nonneg_right hAB (Nat.cast_nonneg d))
    _ = (∑ d ∈ r.divisors, ‖(ArithmeticFunction.moebius d : ℂ)‖) * polyaVinogradovBound C m := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_norm_moebius_divisors_le r) hb

/-- The square-factor bound scales to the original modulus. -/
theorem square_factor_polyaVinogradovBound_le {C : ℝ} (hC : 0 ≤ C) (m r : ℕ) (hm : 0 < m)
    (hr : 0 < r) :
    (r : ℝ) * polyaVinogradovBound C m ≤ polyaVinogradovBound C (m * r ^ 2) := by
  have hmle : m ≤ m * r ^ 2 := by nlinarith [sq_nonneg (r - 1 : ℤ)]
  have hm1 : (1 : ℝ) ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlog : Real.log (2 * m) ≤ Real.log (2 * (m * r ^ 2 : ℕ)) :=
    Real.log_le_log (by positivity) (by
      have : (m : ℝ) ≤ (m * r ^ 2 : ℕ) := by exact_mod_cast hmle
      linarith)
  have he : Real.sqrt (m * r ^ 2 : ℕ) = (r : ℝ) * Real.sqrt m := by
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (Nat.cast_nonneg r)]
    ring
  unfold polyaVinogradovBound
  rw [he]
  have hl0 := Real.log_nonneg hm1
  have : (r : ℝ) * (C * Real.sqrt m * Real.log (2 * m)) =
      C * ((r : ℝ) * Real.sqrt m) * Real.log (2 * m) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Every odd nonsquare Jacobi modulus has the interval bound `C √n log(2n)`. -/
theorem norm_sum_jacobiSymC_le_of_not_isSquare {C : ℝ} (hC : 0 ≤ C) (hPV : PolyaVinogradovBound C)
    (n : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) (A B : ℝ) (hAB : A ≤ B) :
    ‖∑ a ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, jacobiSymC a n‖ ≤ polyaVinogradovBound C n := by
  obtain ⟨r, m, he, hm⟩ := exists_sq_mul_squarefree n
  have he' : n = m * r ^ 2 := by rw [← he]; ring
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at he'; have := hn.pos; omega
    · exact h
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at he'; have := hn.pos; omega
    · exact h
  have hmo : Odd m := hn.of_dvd_nat ⟨r ^ 2, he'⟩
  have hm1 : m ≠ 1 := by
    intro h
    apply hs
    refine ⟨r, ?_⟩
    rw [he', h]; ring
  rw [he']
  exact (norm_sum_jacobiSymC_mul_sq_le hC hPV m r hmo hm hm1 hr.ne' A B hAB).trans
    (square_factor_polyaVinogradovBound_le hC m r hm0 hr)

/-- Natural-length form of the nonsquare Jacobi interval bound. -/
theorem norm_sum_range_jacobiSymC_le {C : ℝ} (hC : 0 ≤ C) (hPV : PolyaVinogradovBound C)
    (n : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) (A : ℤ) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, jacobiSymC (A + j) n‖ ≤ polyaVinogradovBound C n := by
  have h := norm_sum_jacobiSymC_le_of_not_isSquare hC hPV n hn hs
    ((A - 1 : ℤ) : ℝ) ((A + L - 1 : ℤ) : ℝ)
    (by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  simp only [Int.floor_intCast] at h
  rw [sum_int_Ioc_eq_range _ _ _ (by omega)] at h
  have he : (A + L - 1 - (A - 1) : ℤ) = L := by ring
  simpa only [he, Int.toNat_natCast, sub_add_cancel] using h

/-- An invertible affine progression is a translate after multiplication by its step. -/
theorem exists_progression_character_translate (N Q : ℕ) (hN : 0 < N)
    (hc : Q.Coprime N) (a : ℤ) (χ : DirichletCharacter ℂ N) :
    ∃ b : ℤ, ∀ j : ℤ, χ ((a + Q * j : ℤ) : ZMod N) =
      χ (Q : ZMod N) * χ ((b + j : ℤ) : ZMod N) := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime Q N).mpr hc
  let b : ℤ := (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (a : ZMod N)).val
  refine ⟨b, fun j => ?_⟩
  have hb : (b : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (a : ZMod N) := by
    simp [b]
  rw [← map_mul]
  congr 1
  push_cast
  rw [hb, ← hu, mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Uniform cancellation for odd nonsquare Jacobi characters along a coprime progression. -/
theorem norm_sum_range_jacobiSymC_progression_le {C : ℝ} (hC : 0 ≤ C) (hPV : PolyaVinogradovBound C)
    (n Q : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) (hc : Q.Coprime n) (a A : ℤ) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, jacobiSymC (a + Q * (A + j)) n‖ ≤ polyaVinogradovBound C n := by
  obtain ⟨b, hb⟩ := exists_progression_character_translate n Q hn.pos hc a
    (oddJacobiCharacter n hn)
  have he (j : ℤ) : jacobiSymC (a + Q * j) n = jacobiSymC (Q : ℤ) n * jacobiSymC (b + j) n := by
    have hQ : oddJacobiCharacter n hn (Q : ZMod n) = jacobiSymC (Q : ℤ) n := by
      simpa only [Int.cast_natCast] using oddJacobiCharacter_apply_int n hn (Q : ℤ)
    have := hb j
    rw [oddJacobiCharacter_apply_int, oddJacobiCharacter_apply_int, hQ] at this
    exact this
  simp_rw [he, ← add_assoc]
  rw [← Finset.mul_sum, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_jacobiSymC_le_one Q n)).trans
    (norm_sum_range_jacobiSymC_le hC hPV n hn hs (b + A) L)

/-- The coprime-progression estimate with real interval endpoints. -/
theorem norm_sum_jacobiSymC_progression_le {C : ℝ} (hC : 0 ≤ C)
    (hPV : PolyaVinogradovBound C) (n Q : ℕ) (hn : Odd n) (hs : ¬ IsSquare n)
    (hc : Q.Coprime n) (a : ℤ) (A B : ℝ) (hAB : A ≤ B) :
    ‖∑ j ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, jacobiSymC (a + Q * j) n‖ ≤ polyaVinogradovBound C n := by
  rw [sum_int_Ioc_eq_range _ _ _ (Int.floor_le_floor hAB)]
  exact norm_sum_range_jacobiSymC_progression_le hC hPV n Q hn hs hc a (⌊A⌋ + 1) _

/-- Nonsquare Jacobi cancellation in a single coprime residue class. -/
theorem norm_sum_jacobiSymC_residue_le {C : ℝ} (hC : 0 ≤ C)
    (hPV : PolyaVinogradovBound C) (n Q : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) (hQ : 0 < Q)
    (hc : Q.Coprime n) (a s : ℤ) (A B : ℝ) (hAB : A ≤ B) :
    ‖∑ j ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, if Int.ModEq Q j a then jacobiSymC (s * j) n else 0‖ ≤
        polyaVinogradovBound C n := by
  rw [sum_floor_Ioc_progression _ Q hQ a A B]
  simp_rw [jacobiSymC_mul_left]
  rw [← Finset.mul_sum, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_jacobiSymC_le_one s n)).trans
  exact norm_sum_jacobiSymC_progression_le hC hPV n Q hn hs hc a _ _
    (div_le_div_of_nonneg_right (sub_le_sub_right hAB _) (Nat.cast_nonneg Q))

/-- Positive natural interval version of the coprime-residue estimate. -/
theorem norm_sum_Icc_jacobiSymC_residue_le {C : ℝ} (hC : 0 ≤ C)
    (hPV : PolyaVinogradovBound C) (n Q N : ℕ) (hn : Odd n) (hs : ¬ IsSquare n) (hQ : 0 < Q)
    (hc : Q.Coprime n) (a s : ℤ) :
    ‖∑ j ∈ Finset.Icc 1 N, if Int.ModEq Q (j : ℤ) a then jacobiSymC (s * j) n else 0‖ ≤
      polyaVinogradovBound C n := by
  rw [sum_nat_Icc_eq_int_Ioc (fun j => if Int.ModEq Q j a then jacobiSymC (s * j) n else 0) N]
  simpa only [Int.floor_zero, Int.floor_natCast] using
    norm_sum_jacobiSymC_residue_le hC hPV n Q hn hs hQ hc a s 0 N (Nat.cast_nonneg N)

/-! ### The squarefree sieve -/

/-- A square in the numerator only imposes a coprimality restriction. -/
theorem jacobiSymC_square_mul (s v : ℤ) (h : ℕ) {m : ℕ} (hm : m ≠ 0) :
    jacobiSymC (s * ((h : ℤ) ^ 2 * v)) m = if m.Coprime h then jacobiSymC (s * v) m else 0 := by
  have he : s * ((h : ℤ) ^ 2 * v) = (h * h) * (s * v) := by ring
  rw [he, jacobiSymC_mul_left, jacobiSymC_mul_left]
  split_ifs with hc
  · have : jacobiSym (h : ℤ) m ^ 2 = 1 :=
      jacobiSym.sq_one (by simpa [Int.gcd, Nat.coprime_comm] using hc)
    have h2 : jacobiSymC (h : ℤ) m * jacobiSymC (h : ℤ) m = 1 := by
      unfold jacobiSymC
      rw [← Int.cast_mul, ← sq, this, Int.cast_one]
    rw [h2, one_mul]
  · have : jacobiSym (h : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff]
      exact ⟨hm, by simpa [Int.gcd, Nat.coprime_comm] using hc⟩
    simp [jacobiSymC, this]

/-- The squarefree sieve on a coprime residue class. -/
theorem squarefree_progression_sieve (F : ℕ → ℂ) (N Q m : ℕ) (hm0 : m ≠ 0) (a s : ℤ)
    (ha : a.natAbs.Coprime Q) :
    (∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if Int.ModEq Q (n : ℤ) a then jacobiSymC (s * n) m * F n else 0) =
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => h.Coprime (Q * m)),
        (ArithmeticFunction.moebius h : ℂ) *
          ∑ v ∈ Finset.Icc 1 (N / h ^ 2),
            if Int.ModEq Q ((h : ℤ) ^ 2 * v) a then
              jacobiSymC (s * v) m * F (h ^ 2 * v) else 0 := by
  rw [sum_squarefree_Icc]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  simp only [Nat.cast_mul, Nat.cast_pow, zsmul_eq_mul]
  by_cases hcop : h.Coprime (Q * m)
  · rw [ite_eq_left hcop]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [jacobiSymC_square_mul _ _ _ hm0, ite_eq_left ((Nat.coprime_mul_iff_right.mp hcop).2.symm)]
  · rw [ite_eq_right hcop]
    suffices hs : (∑ v ∈ Finset.Icc 1 (N / h ^ 2),
        if Int.ModEq Q ((h : ℤ) ^ 2 * v) a then
          jacobiSymC (s * ((h : ℤ) ^ 2 * v)) m * F (h ^ 2 * v) else 0) = 0 by
      rw [hs, mul_zero]
    apply Finset.sum_eq_zero
    intro v hv
    split_ifs with hmod
    · have hQ := square_factor_coprime_of_modEq Q h v a ha hmod
      have hm : ¬ m.Coprime h := by
        intro hm
        exact hcop (hQ.mul_right hm.symm)
      rw [jacobiSymC_square_mul _ _ _ hm0, ite_eq_right hm, zero_mul]
    · rfl

/-- The finite sieve with the inverse-square progression written explicitly. -/
theorem squarefree_progression_sieve_inverse (F : ℕ → ℂ) (N Q m : ℕ) (hm0 : m ≠ 0) (a s : ℤ)
    (ha : a.natAbs.Coprime Q) (b : ℕ → ℤ)
    (hb : ∀ h : ℕ, h.Coprime (Q * m) → Int.ModEq Q ((h : ℤ) ^ 2 * b h) 1) :
    (∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if Int.ModEq Q (n : ℤ) a then jacobiSymC (s * n) m * F n else 0) =
      ∑ h ∈ (Finset.Icc 1 N).filter (fun h => h.Coprime (Q * m)),
        (ArithmeticFunction.moebius h : ℂ) *
          ∑ v ∈ Finset.Icc 1 (N / h ^ 2),
            if Int.ModEq Q (v : ℤ) (a * b h) then
              jacobiSymC (s * v) m * F (h ^ 2 * v) else 0 := by
  rw [squarefree_progression_sieve F N Q m hm0 a s ha]
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  simp only [square_factor_modEq_iff Q h a (b h) v (hb h (Finset.mem_filter.mp hh).2)]

/-! ### Balancing a cancellation bound against the inverse-square sieve -/

theorem sum_min_inverse_square_split (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (M H : ℕ) (hH : 0 < H) :
    (∑ h ∈ Finset.range M, min K (D * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2)) ≤
      (H : ℝ) * K + D * (H : ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun h => min K (D * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2)
  have hext : (∑ h ∈ Finset.range M, f h) ≤ ∑ h ∈ Finset.range (H + M), f h := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro h hh hnot
    exact le_min hK (by positivity)
  have hlo : (∑ h ∈ Finset.range H, f h) ≤ (H : ℝ) * K := by
    calc
      _ ≤ ∑ h ∈ Finset.range H, K := Finset.sum_le_sum (fun h hh => min_le_left _ _)
      _ = _ := by simp
  have hhi : (∑ h ∈ Finset.range M, f (H + h)) ≤ D * (H : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ h ∈ Finset.range M, D * ((h + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2 := by
        apply Finset.sum_le_sum
        intro h hh
        simpa only [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          min_le_right K (D * ((H + h + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      _ = D * ∑ h ∈ Finset.range M, ((h + (H + 1) : ℕ) : ℝ)⁻¹ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ D * ((H : ℝ)⁻¹ - ((H + M : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail_le H M hH) hD
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hD
  change (∑ h ∈ Finset.range M, f h) ≤ _
  rw [Finset.sum_range_add] at hext
  exact hext.trans (add_le_add hlo hhi)

theorem sum_reciprocal_square_le_two (M : ℕ) :
    (∑ h ∈ Finset.range M, ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 2 := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    have ht := sum_reciprocal_square_tail_le 1 M (by decide)
    simp only [Nat.cast_one, inv_one] at ht
    simp only [Nat.zero_add, Nat.cast_one, inv_one, one_pow,
      Nat.add_assoc, Nat.reduceAdd]
    have hn : 0 ≤ (((1 + M : ℕ) : ℝ))⁻¹ := by positivity
    linarith

theorem sum_min_inverse_square_trivial (D K : ℝ) (hD : 0 ≤ D) (M : ℕ) :
    (∑ h ∈ Finset.range M, min K (D * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2)) ≤ 2 * D := by
  calc
    _ ≤ ∑ h ∈ Finset.range M, D * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
      Finset.sum_le_sum (fun h hh => min_le_right _ _)
    _ = D * ∑ h ∈ Finset.range M, ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ D * 2 := mul_le_mul_of_nonneg_left (sum_reciprocal_square_le_two M) hD
    _ = _ := by ring

/-- Optimized inverse-square sieve balance, uniformly at every scale. -/
theorem sum_min_inverse_square_le (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K) (M : ℕ) :
    (∑ h ∈ Finset.range M, min K (D * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2)) ≤
      3 * Real.sqrt D * Real.sqrt K := by
  have hx : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hy : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hx2 := Real.sq_sqrt hD
  have hy2 := Real.sq_sqrt hK
  by_cases hk0 : K = 0
  · subst K
    simp only [Real.sqrt_zero, mul_zero]
    apply Finset.sum_nonpos
    intro h hh
    exact min_le_left _ _
  have hypos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (lt_of_le_of_ne hK (Ne.symm hk0))
  by_cases hsmall : D ≤ K
  · have hsqrt := Real.sqrt_le_sqrt hsmall
    apply (sum_min_inverse_square_trivial D K hD M).trans
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hx]
  have hlarge : K < D := lt_of_not_ge hsmall
  let t := Real.sqrt D / Real.sqrt K
  have ht1 : 1 ≤ t := (one_le_div hypos).mpr (Real.sqrt_le_sqrt hlarge.le)
  let H : ℕ := ⌈t⌉₊
  have htH : t ≤ (H : ℝ) := Nat.le_ceil t
  have hHt : (H : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ t)
  have hHreal : (0 : ℝ) < H := by linarith
  have hH : 0 < H := by exact_mod_cast hHreal
  have hHy : (H : ℝ) * Real.sqrt K ≤ 2 * Real.sqrt D := by
    have ht : (H : ℝ) ≤ 2 * t := by linarith
    have ht' : (H : ℝ) ≤ (2 * Real.sqrt D) / Real.sqrt K := by
      simpa only [t, mul_div_assoc] using ht
    exact (le_div_iff₀ hypos).mp ht'
  have hyH : Real.sqrt D ≤ (H : ℝ) * Real.sqrt K := (div_le_iff₀ hypos).mp htH
  have hlo : (H : ℝ) * K ≤ 2 * Real.sqrt D * Real.sqrt K := by
    calc
      _ = ((H : ℝ) * Real.sqrt K) * Real.sqrt K := by rw [mul_assoc, ← sq, hy2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hHy hy
  have hhi : D * (H : ℝ)⁻¹ ≤ Real.sqrt D * Real.sqrt K := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hHreal).mpr
    calc
      D = Real.sqrt D * Real.sqrt D := by nlinarith
      _ ≤ Real.sqrt D * ((H : ℝ) * Real.sqrt K) := mul_le_mul_of_nonneg_left hyH hx
      _ = _ := by ring
  apply (sum_min_inverse_square_split D K hD hK M H hH).trans
  linarith

/-! ### Squarefree cancellation -/

/-- The trivial length bound for a congruence-restricted Jacobi sum. -/
theorem norm_jacobiSymC_residue_Icc_le (m Q N : ℕ) (a s : ℤ) :
    ‖∑ j ∈ Finset.Icc 1 N, if Int.ModEq Q (j : ℤ) a then jacobiSymC (s * j) m else 0‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs
      · exact norm_jacobiSymC_le_one _ _
      · simp
    _ = _ := by simp

/-- Squarefree cancellation for an odd nonsquare modulus coprime to `Q` and a unit class. -/
theorem norm_sum_squarefree_jacobiSymC_residue_le {C : ℝ} (hC : 0 ≤ C)
    (hPV : PolyaVinogradovBound C) (m Q N : ℕ) (hm : Odd m) (hs : ¬ IsSquare m) (hQ : 0 < Q)
    (hc : Q.Coprime m) (a s : ℤ) (ha : a.natAbs.Coprime Q) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if Int.ModEq Q (n : ℤ) a then jacobiSymC (s * n) m else 0‖ ≤
      3 * Real.sqrt N * Real.sqrt (polyaVinogradovBound C m) := by
  classical
  set K := polyaVinogradovBound C m with hKdef
  have hK : 0 ≤ K := polyaVinogradovBound_nonneg hC m
  let b : ℕ → ℤ := fun h => Nat.gcdA (h ^ 2) Q
  have hb (h : ℕ) (hh : h.Coprime (Q * m)) : Int.ModEq Q ((h : ℤ) ^ 2 * b h) 1 := by
    simpa only [Nat.cast_pow] using gcdA_modEq_one (h ^ 2) Q
      ((Nat.coprime_mul_iff_right.mp hh).1.pow_left 2)
  have he := squarefree_progression_sieve_inverse (fun _ => (1 : ℂ)) N Q m hm.pos.ne' a s ha b hb
  simp only [mul_one] at he
  rw [he]
  apply (norm_sum_le _ _).trans
  have hpoint (h : ℕ) (hh : h ∈ (Finset.Icc 1 N).filter (fun h => h.Coprime (Q * m))) :
      ‖(ArithmeticFunction.moebius h : ℂ) *
        ∑ v ∈ Finset.Icc 1 (N / h ^ 2), if Int.ModEq Q (v : ℤ) (a * b h) then
          jacobiSymC (s * v) m else 0‖ ≤ min K ((N : ℝ) * (h : ℝ)⁻¹ ^ 2) := by
    have hμ : ‖(ArithmeticFunction.moebius h : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := h))
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
    apply le_min
    · exact norm_sum_Icc_jacobiSymC_residue_le hC hPV m Q (N / h ^ 2) hm hs hQ hc (a * b h) s
    · apply (norm_jacobiSymC_residue_Icc_le m Q (N / h ^ 2) (a * b h) s).trans
      have hd : ((N / h ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (h ^ 2 : ℕ) := Nat.cast_div_le
      simpa only [Nat.cast_pow, div_eq_mul_inv, inv_pow] using hd
  calc
    _ ≤ ∑ h ∈ (Finset.Icc 1 N).filter (fun h => h.Coprime (Q * m)),
        min K ((N : ℝ) * (h : ℝ)⁻¹ ^ 2) := Finset.sum_le_sum hpoint
    _ ≤ ∑ h ∈ Finset.Icc 1 N, min K ((N : ℝ) * (h : ℝ)⁻¹ ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro h hh hnot
      exact le_min hK (by positivity)
    _ = ∑ h ∈ Finset.range N, min K ((N : ℝ) * ((h + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
      sum_nat_Icc_eq_range _ N
    _ ≤ _ := sum_min_inverse_square_le N K (Nat.cast_nonneg N) hK N

/-- A finite squarefree residue sum with a sampled Lipschitz weight. -/
theorem norm_sum_squarefree_jacobiSymC_residue_mul_le {C : ℝ} (hC : 0 ≤ C)
    (hPV : PolyaVinogradovBound C) (m Q N : ℕ) (hm : Odd m) (hs : ¬ IsSquare m) (hQ : 0 < Q)
    (hc : Q.Coprime m) (a s : ℤ) (ha : a.natAbs.Coprime Q) (D U : ℝ) (hD : 0 < D)
    (F : ℝ → ℂ) (L : NNReal) (hF : LipschitzWith L F) (hU : ∀ x, ‖F x‖ ≤ U) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter Squarefree,
      if Int.ModEq Q (n : ℤ) a then jacobiSymC (s * n) m * F ((n : ℝ) / D) else 0‖ ≤
      (U + (N : ℝ) * (L : ℝ) / D) * (3 * Real.sqrt N * Real.sqrt (polyaVinogradovBound C m)) := by
  classical
  let c : ℕ → ℂ := fun j => if Squarefree (j + 1) ∧ Int.ModEq Q ((j + 1 : ℕ) : ℤ) a
    then jacobiSymC (s * (j + 1)) m else 0
  have he (J : ℕ) : (∑ j ∈ Finset.range J, c j) =
      ∑ n ∈ (Finset.Icc 1 J).filter Squarefree,
        if Int.ModEq Q (n : ℤ) a then jacobiSymC (s * n) m else 0 := by
    rw [Finset.sum_filter, sum_nat_Icc_eq_range]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [c, ite_and, Nat.cast_add, Nat.cast_one]
  have hpartial (J : ℕ) (hJ : J ≤ N) : ‖∑ j ∈ Finset.range J, c j‖ ≤
      3 * Real.sqrt N * Real.sqrt (polyaVinogradovBound C m) := by
    rw [he]
    apply (norm_sum_squarefree_jacobiSymC_residue_le hC hPV m Q J hm hs hQ hc a s ha).trans
    gcongr
  have h := norm_sum_sampled_weight_le c N
    (3 * Real.sqrt N * Real.sqrt (polyaVinogradovBound C m)) U D
    (by positivity) hD F L hF hU hpartial
  convert h using 2
  rw [Finset.sum_filter, sum_nat_Icc_eq_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [c, ite_and, Nat.cast_add, Nat.cast_one]
  split_ifs <;> ring


end AnalyticRankExpDecay.JacobiProgression

end
