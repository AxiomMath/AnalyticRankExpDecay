module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

public import AnalyticRankExpDecay.NewForms.Gamma1

import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.Twists.Discriminants

/-!
# Existence and uniqueness of the primitive quadratic twist

We prove that for a newform `g` and a fundamental discriminant `Δ` there is exactly one newform `h`
with `IsQuadraticTwist g h Δ`.

* **Existence.** The Kronecker symbol `n ↦ J(Δ | n)` is a Dirichlet character `kroneckerChar Δ`
  modulo `4 |Δ|` (Mathlib's `jacobiSym.mod_right`), with values `±1` on units, and it agrees with
  our `quadraticCharacter Δ` at the odd primes `p ∤ Δ`. TauCeti's primitive twist
  `HeckeRing.GL2.Newform.primitiveTwist` of `toNewform g` by it has nebentypus `1 · ψ² = 1`, so it
  is a `HolomorphicNewform` (`ofNewform`), and its coefficients at the good primes are
  `ψ(p) a_g(p)`.
* **Uniqueness.** Two twists `h, h'` have the same weight and, at all but finitely many primes,
  the same `λ(p)`, hence (real coefficients: TauCeti's `isSelfDual_of_χ_eq_one`) the same `a_p`;
  strong multiplicity one across levels
  (`Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq`) gives `h = h'`.

## Main results

* `kroneckerChar`: the Kronecker symbol as a Dirichlet character modulo `4 |Δ|`.
* `holomorphicNewform_eq_of_prime_coeff_eq`: strong multiplicity one for `HolomorphicNewform`.
* `isQuadraticTwist_kroneckerTwistForm`, `isQuadraticTwist_unique`: existence and uniqueness of
  the quadratic twist.
* `primitiveTwist_eq_kroneckerTwistForm`, `existsUnique_isQuadraticTwist`.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open UpperHalfPlane

/-! ### The Kronecker character modulo `4 |Δ|` -/

/-- A unit of `ZMod M`, `M` even, has odd representative. -/
theorem odd_val_of_isUnit {M : ℕ} (hM : 2 ∣ M) {a : ZMod M} (ha : IsUnit a) :
    Odd a.val := by
  have h := ZMod.val_coe_unit_coprime ha.unit
  rw [IsUnit.unit_spec] at h
  rcases Nat.even_or_odd a.val with he | ho
  · exfalso
    have h2 := Nat.Coprime.coprime_dvd_right hM h
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at h2
    exact h2 (even_iff_two_dvd.mp he)
  · exact ho

open Classical in
/-- The Kronecker symbol `n ↦ J(Δ | n)` as a Dirichlet character modulo `4 |Δ|`. -/
noncomputable def kroneckerChar (Δ : ℤ) : DirichletCharacter ℂ (4 * Δ.natAbs) where
  toFun a := if IsUnit a then ((jacobiSym Δ a.val : ℤ) : ℂ) else 0
  map_one' := by
    rw [ite_eq_left isUnit_one, ZMod.val_one'' (by omega), jacobiSym.one_right, Int.cast_one]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · have h2 : 2 ∣ 4 * Δ.natAbs := Dvd.dvd.mul_right (by norm_num) _
        have hao := odd_val_of_isUnit h2 ha
        have hbo := odd_val_of_isUnit h2 hb
        have : NeZero a.val := ⟨hao.pos.ne'⟩
        have : NeZero b.val := ⟨hbo.pos.ne'⟩
        rw [ite_eq_left (ha.mul hb), ite_eq_left ha, ite_eq_left hb, ZMod.val_mul,
          ← jacobiSym.mod_right Δ (hao.mul hbo), jacobiSym.mul_right, Int.cast_mul]
      · rw [ite_eq_right hb, ite_eq_right (fun h => hb (isUnit_of_mul_isUnit_right h)), mul_zero]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (isUnit_of_mul_isUnit_left h)), zero_mul]
  map_nonunit' a ha := ite_eq_right ha

theorem kroneckerChar_apply_of_isUnit {Δ : ℤ} {a : ZMod (4 * Δ.natAbs)} (ha : IsUnit a) :
    kroneckerChar Δ a = ((jacobiSym Δ a.val : ℤ) : ℂ) := by
  classical
  exact ite_eq_left ha

/-- The Kronecker character takes the values `±1` on units, so its square is trivial. -/
theorem kroneckerChar_sq_of_isUnit {Δ : ℤ} {a : ZMod (4 * Δ.natAbs)} (ha : IsUnit a) :
    kroneckerChar Δ a ^ 2 = 1 := by
  rw [kroneckerChar_apply_of_isUnit ha, ← Int.cast_pow, jacobiSym.sq_one, Int.cast_one]
  have h := ZMod.val_coe_unit_coprime ha.unit
  rw [IsUnit.unit_spec] at h
  have h' : Nat.Coprime a.val Δ.natAbs := h.coprime_dvd_right (Dvd.intro_left 4 rfl)
  change Nat.gcd Δ.natAbs (a.val : ℤ).natAbs = 1
  rw [Int.natAbs_natCast]
  exact h'.symm

/-- At an odd prime `p ∤ Δ`, `χ_Δ(p) = J(Δ | p) = ±1`. -/
theorem quadraticCharacter_prime_eq_jacobiSym {Δ : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpΔ : ¬ (p : ℤ) ∣ Δ) : quadraticCharacter Δ (p : ℤ) = ((jacobiSym Δ p : ℤ) : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quadraticCharacter_prime hp, ← jacobiSym.legendreSym.to_jacobiSym]
  have h0 : ((Δ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold kroneckerLocal
  rw [ite_eq_right hp2, ite_eq_right hpΔ]
  by_cases hsq : IsSquare ((Δ : ℤ) : ZMod p)
  · rw [ite_eq_left hsq, (legendreSym.eq_one_iff p h0).mpr hsq, Int.cast_one]
  · rw [ite_eq_right hsq, (legendreSym.eq_neg_one_iff p).mpr hsq, Int.cast_neg, Int.cast_one]

/-- At an odd prime `p ∤ Δ`, `χ_Δ(p)` is `1` or `-1`. -/
theorem quadraticCharacter_prime_eq_one_or_neg_one {Δ : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpΔ : ¬ (p : ℤ) ∣ Δ) :
    quadraticCharacter Δ (p : ℤ) = 1 ∨ quadraticCharacter Δ (p : ℤ) = -1 := by
  rw [quadraticCharacter_prime_eq_jacobiSym hp hp2 hpΔ]
  have hg : Δ.gcd p = 1 := by
    change Nat.gcd Δ.natAbs (p : ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr fun h => hpΔ (Int.natCast_dvd.mpr h))
  rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> simp [h]

/-- The Kronecker character agrees with `χ_Δ` at the odd primes `p ∤ Δ`. -/
theorem kroneckerChar_prime {Δ : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpΔ : ¬ (p : ℤ) ∣ Δ) :
    kroneckerChar Δ (p : ZMod (4 * Δ.natAbs)) = quadraticCharacter Δ (p : ℤ) := by
  have hcop : Nat.Coprime p (4 * Δ.natAbs) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_primes hp Nat.prime_two |>.mpr hp2).pow_right 2 |>.symm.symm
        |> fun h => by simpa using h
    · exact (hp.coprime_iff_not_dvd).mpr fun h => hpΔ (Int.natCast_dvd.mpr h)
  rw [kroneckerChar_apply_of_isUnit ((ZMod.isUnit_iff_coprime p _).mpr hcop), ZMod.val_natCast,
    ← jacobiSym.mod_right Δ (hp.odd_of_ne_two hp2),
    quadraticCharacter_prime_eq_jacobiSym hp hp2 hpΔ]

/-- The square of the Kronecker character, on units, is trivial. -/
theorem kroneckerChar_toUnitHom_sq {Δ : ℤ} {L : ℕ} (hML : 4 * Δ.natAbs ∣ L) :
    ((kroneckerChar Δ).toUnitHom.comp (ZMod.unitsMap hML)) ^ 2 = 1 := by
  ext u
  simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, Units.val_pow_eq_pow_val,
    MulChar.coe_toUnitHom, MonoidHom.one_apply, Units.val_one]
  exact kroneckerChar_sq_of_isUnit (Units.isUnit _)

/-! ### Uniqueness from the prime coefficients -/

/-- Two newforms of the same weight whose coefficients agree at all primes outside a finite set
and prime to both levels are equal (strong multiplicity one across levels). -/
theorem holomorphicNewform_eq_of_prime_coeff_eq (h h' : HolomorphicNewform) (hk : h.k = h'.k)
    (S : Finset ℕ)
    (H : ∀ p : ℕ, p.Prime → p ∉ S → ¬ p ∣ h.q → ¬ p ∣ h'.q →
      (qExpansion 1 ⇑h.f).coeff p = (qExpansion 1 ⇑h'.f).coeff p) : h = h' := by
  obtain ⟨q, k, f, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨q', k', f', h1', h2', h3', h4', h5', h6'⟩ := h'
  dsimp only at hk
  subst hk
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  set F := toNewform ⟨q, k, f, h1, h2, h3, h4, h5, h6⟩
  set F' := toNewform ⟨q', k, f', h1', h2', h3', h4', h5', h6'⟩
  have hχ : F.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left q q')) =
      F'.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right q q')) := by
    simp only [F, F', toNewform_χ, MonoidHom.one_comp]
  obtain ⟨hq, hf⟩ := HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq
    F F' hχ (S := S) fun p hp hpN hpM hpS =>
      H p hp hpS ((hp.coprime_iff_not_dvd).mp hpN) ((hp.coprime_iff_not_dvd).mp hpM)
  exact holomorphicNewform_ext hq rfl hf

/-! ### The primitive twist -/

section Twist

theorem neZero_modulus {Δ : ℤ} (hΔ : Δ ≠ 0) : NeZero (4 * Δ.natAbs) :=
  ⟨mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hΔ)⟩

/-- TauCeti's primitive twist of `toNewform g` by the Kronecker character of `Δ`. -/
noncomputable def kroneckerTwist (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    letI := neZero_modulus hΔ
    HeckeRing.GL2.Newform ((toNewform g).primitiveTwistLevel (kroneckerChar Δ)) (g.k : ℤ) :=
  letI := neZero_modulus hΔ
  (toNewform g).primitiveTwist (kroneckerChar Δ)

/-- The primitive twist by a quadratic character has trivial nebentypus. -/
theorem kroneckerTwist_χ (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    (kroneckerTwist g hΔ).χ = 1 := by
  have := neZero_modulus hΔ
  set M := 4 * Δ.natAbs
  set L := g.q * M * M
  have hNL : g.q * M ∣ L := dvd_mul_right _ _
  have hML : M * M ∣ L := Dvd.intro_left g.q (mul_assoc g.q M M).symm
  have : NeZero L := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne g.q) (NeZero.ne M)) (NeZero.ne M)⟩
  have hL := (toNewform g).primitiveTwistLevel_dvd (kroneckerChar Δ) hNL hML
  have h := (toNewform g).primitiveTwist_χ_comp_unitsMap (kroneckerChar Δ) hL
    (dvd_of_mul_right_dvd hNL) (dvd_of_mul_left_dvd hML)
  rw [toNewform_χ, MonoidHom.one_comp, kroneckerChar_toUnitHom_sq, one_mul] at h
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hL)).mp ?_
  rw [MonoidHom.one_comp]
  exact h

/-- The primitive quadratic twist of `g` by `Δ`, as a `HolomorphicNewform`. -/
noncomputable def kroneckerTwistForm (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    HolomorphicNewform :=
  letI := neZero_modulus hΔ
  ofNewform (kroneckerTwist g hΔ) (kroneckerTwist_χ g hΔ) g.two_le_k g.even_k

/-- `kroneckerTwistForm g Δ` is a quadratic twist of `g` by `Δ`. -/
theorem isQuadraticTwist_kroneckerTwistForm (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    IsQuadraticTwist g (kroneckerTwistForm g hΔ) Δ := by
  have := neZero_modulus hΔ
  refine ⟨rfl, fun p hp hpd => ?_⟩
  simp only [hp.dvd_mul, not_or] at hpd
  obtain ⟨⟨⟨hp2, hpg⟩, -⟩, hpΔ⟩ := hpd
  have hp2' : p ≠ 2 := fun h => hp2 (h ▸ dvd_refl p)
  have hpΔ' : ¬ (p : ℤ) ∣ Δ := fun h => hpΔ (Int.natCast_dvd.mp h)
  have hcopM : Nat.Coprime p (4 * Δ.natAbs) := by
    refine (hp.coprime_iff_not_dvd).mpr fun h => ?_
    rcases (Nat.Prime.dvd_mul hp).mp h with h4 | h4
    · exact hp2' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)))
    · exact hpΔ h4
  have hcoef : (qExpansion 1 ⇑(kroneckerTwistForm g hΔ).f).coeff p =
      quadraticCharacter Δ (p : ℤ) * (qExpansion 1 ⇑g.f).coeff p := by
    rw [kroneckerTwistForm, qExpansion_ofNewform, kroneckerTwist,
      HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist _ _ hp
        ((hp.coprime_iff_not_dvd).mpr (show ¬ p ∣ g.q from hpg)) hcopM, qExpansion_toNewform,
      kroneckerChar_prime hp hp2' hpΔ']
  have hw : weight (kroneckerTwistForm g hΔ) = weight g := rfl
  simp only [normalizedHeckeCoeff, hp.ne_zero, ite_false, hw, hcoef]
  rcases quadraticCharacter_prime_eq_one_or_neg_one hp hp2' hpΔ' with h | h <;>
    · rw [h]; push_cast; simp

end Twist

/-- **Uniqueness of the quadratic twist**: two quadratic twists of `g` by `Δ ≠ 0` are equal. -/
theorem isQuadraticTwist_unique {g h h' : HolomorphicNewform} {Δ : ℤ} (hΔ0 : Δ ≠ 0)
    (htw : IsQuadraticTwist g h Δ) (h'tw : IsQuadraticTwist g h' Δ) : h' = h := by
  have hk : h'.k = h.k := h'tw.1.trans htw.1.symm
  refine holomorphicNewform_eq_of_prime_coeff_eq h' h hk (2 * g.q * Δ.natAbs).primeFactors
    fun p hp hpS hp1 hp2 => ?_
  have hn : 2 * g.q * Δ.natAbs ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne g.q)) (Int.natAbs_ne_zero.mpr hΔ0)
  have hpd : ¬ p ∣ 2 * g.q * Δ.natAbs := fun hd => hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  have hbad (q' : ℕ) (hq' : ¬ p ∣ q') : ¬ p ∣ 2 * level g * q' * Δ.natAbs := by
    simp only [hp.dvd_mul, not_or, level] at hpd ⊢
    exact ⟨⟨hpd.1, hq'⟩, hpd.2⟩
  have e1 := h'tw.2 p hp (hbad _ hp1)
  have e2 := htw.2 p hp (hbad _ hp2)
  have e : normalizedHeckeCoeff h' p = normalizedHeckeCoeff h p :=
    Complex.ofReal_injective (e1.trans e2.symm)
  have hw : weight h' = weight h := hk
  simp only [normalizedHeckeCoeff, hp.ne_zero, ite_false, hw] at e
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(((weight h : ℝ) - 1) / 2)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hre := mul_right_cancel₀ hpos.ne' e
  exact Complex.ext hre ((im_qExpansion_coeff_eq_zero h' p).trans
    (im_qExpansion_coeff_eq_zero h p).symm)

/-- The chosen primitive twist `primitiveTwist g Δ` is `kroneckerTwistForm g hΔ`. -/
theorem primitiveTwist_eq_kroneckerTwistForm (g : HolomorphicNewform) {Δ : ℤ} (hΔ0 : Δ ≠ 0) :
    primitiveTwist g Δ = kroneckerTwistForm g hΔ0 := by
  have hex : ∃ h, IsQuadraticTwist g h Δ := ⟨_, isQuadraticTwist_kroneckerTwistForm g hΔ0⟩
  rw [primitiveTwist, dite_eq_left hex]
  exact isQuadraticTwist_unique hΔ0 (isQuadraticTwist_kroneckerTwistForm g hΔ0) hex.choose_spec

/-- **Existence and uniqueness of the primitive twist** (Atkin–Li, primitive twist theory and strong
multiplicity one): for fundamental `Δ` there is
exactly one newform `h` with `Twist(g, h, Δ)`. -/
theorem existsUnique_isQuadraticTwist (g : HolomorphicNewform) (Δ : ℤ) (hΔ : IsFundamental Δ) :
    ∃! h : HolomorphicNewform, IsQuadraticTwist g h Δ :=
  ⟨kroneckerTwistForm g hΔ.ne_zero, isQuadraticTwist_kroneckerTwistForm g hΔ.ne_zero,
    fun _ h'tw => isQuadraticTwist_unique hΔ.ne_zero
      (isQuadraticTwist_kroneckerTwistForm g hΔ.ne_zero) h'tw⟩

end AnalyticRankExpDecay
