module

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

public import AnalyticRankExpDecay.NewForms.Gamma1
public import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter

import AnalyticRankExpDecay.NewForms.Hecke

/-!
# Our primitive twist is TauCeti's

For a fundamental discriminant `Δ` let `ψ_Δ = kroneckerCharAbs Δ` be the Kronecker character modulo
`|Δ|` (`AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter`). TauCeti's primitive twist
`(toNewform g).primitiveTwist ψ_Δ` (`TauCeti/NumberTheory/ModularForms/Newforms/Twist.lean`) has
trivial nebentypus (`ψ_Δ² = 1`), so it is a `HolomorphicNewform` (`ofTwist g hΔ`), and it is a
quadratic twist of `g` in our sense (`isQuadraticTwist_ofTwist`). Conversely, by TauCeti's strong
multiplicity one across levels, every `h` with `IsQuadraticTwist g h Δ` has the level and the
function of TauCeti's twist (`level_eq_and_coe_eq_of_isQuadraticTwist`).

## Main results

* `eq_ofTwist_of_isQuadraticTwist`: every quadratic twist of `g` by `Δ` is `ofTwist g hΔ`.
* `primitiveTwist_eq_ofTwist`, `primitiveTwist_q`, `coe_primitiveTwist_f`: our
  `primitiveTwist g Δ` is TauCeti's primitive twist, with level
  `(toNewform g).primitiveTwistLevel ψ_Δ`.
* `normalizedHeckeCoeff_eq_iff`: `λ_h(p) = λ_g(p) χ_Δ(p)` iff `a_h(p) = χ_Δ(p) a_g(p)`.
-/

@[expose] public section

open UpperHalfPlane

namespace AnalyticRankExpDecay

open AnalyticRankExpDecay HeckeRing.GL2

section

variable (g : HolomorphicNewform) {Δ : ℤ} (hΔ : IsFundamental Δ) [NeZero Δ.natAbs]

/-- The levels `N * M ∣ N * M * M` and `M * M ∣ N * M * M`. -/
theorem dvd_mul_mul_self_left (N M : ℕ) : N * M ∣ N * M * M := dvd_mul_right _ _

/-- `M * M ∣ N * M * M`. -/
theorem dvd_mul_mul_self_right (N M : ℕ) : M * M ∣ N * M * M :=
  Dvd.intro_left N (mul_assoc N M M).symm

omit [NeZero Δ.natAbs] in
/-- The square of the Kronecker character, read at any multiple of `|Δ|`, is trivial. -/
theorem kroneckerCharAbs_toUnitHom_comp_sq {L : ℕ} (hML : Δ.natAbs ∣ L) :
    ((kroneckerCharAbs Δ hΔ).toUnitHom.comp (ZMod.unitsMap hML)) ^ 2 = 1 := by
  ext u
  simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, Units.val_pow_eq_pow_val,
    MulChar.coe_toUnitHom, MonoidHom.one_apply, Units.val_one]
  exact kroneckerCharAbs_sq_of_isUnit hΔ (Units.isUnit _)

/-- TauCeti's primitive twist of `g` by the Kronecker character of `Δ`. -/
noncomputable abbrev tcTwist : Newform ((toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ))
    (g.k : ℤ) :=
  (toNewform g).primitiveTwist (kroneckerCharAbs Δ hΔ)

/-- The level of TauCeti's primitive twist divides `q_g |Δ|²`. -/
theorem primitiveTwistLevel_dvd_mul :
    (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) ∣ g.q * Δ.natAbs * Δ.natAbs :=
  (toNewform g).primitiveTwistLevel_dvd _ (dvd_mul_mul_self_left _ _)
    (dvd_mul_mul_self_right _ _)

/-- TauCeti's primitive twist by `ψ_Δ` has trivial nebentypus. -/
theorem tcTwist_χ : (tcTwist g hΔ).χ = 1 := by
  have hL := primitiveTwistLevel_dvd_mul g hΔ
  have hNL : g.q ∣ g.q * Δ.natAbs * Δ.natAbs :=
    Dvd.intro (Δ.natAbs * Δ.natAbs) (mul_assoc _ _ _).symm
  have hML : Δ.natAbs ∣ g.q * Δ.natAbs * Δ.natAbs := Dvd.intro_left (g.q * Δ.natAbs) rfl
  have : NeZero (g.q * Δ.natAbs * Δ.natAbs) := ⟨by simp [NeZero.ne g.q, NeZero.ne Δ.natAbs]⟩
  have h := (toNewform g).primitiveTwist_χ_comp_unitsMap (kroneckerCharAbs Δ hΔ) hL hNL hML
  rw [toNewform_χ, MonoidHom.one_comp, one_mul, kroneckerCharAbs_toUnitHom_comp_sq hΔ hML] at h
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hL)).mp ?_
  rw [h, MonoidHom.one_comp]

/-- TauCeti's primitive twist of `g` by `χ_Δ`, as a `HolomorphicNewform`. -/
noncomputable def ofTwist : HolomorphicNewform :=
  ofNewform (tcTwist g hΔ) (tcTwist_χ g hΔ) g.two_le_k g.even_k

@[simp] theorem ofTwist_q :
    (ofTwist g hΔ).q = (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) :=
  rfl

@[simp] theorem ofTwist_k : (ofTwist g hΔ).k = g.k := rfl

@[simp] theorem coe_ofTwist_f : ⇑(ofTwist g hΔ).f = ⇑(tcTwist g hΔ).toCuspForm :=
  coe_ofNewform_f _ _ _ _


end

/-- The real number `r ∈ {0, ±1}` with `χ_Δ(n) = r`. -/
theorem quadraticCharacter_eq_ofReal (Δ n : ℤ) :
    ∃ r : ℝ, (r = 0 ∨ r = 1 ∨ r = -1) ∧ quadraticCharacter Δ n = (r : ℂ) := by
  rcases quadraticCharacter_mem Δ n with h | h | h
  · exact ⟨0, Or.inl rfl, by simp [h]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by simp [h]⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by simp [h]⟩

/-- A complex number with zero imaginary part is the cast of its real part. -/
theorem eq_ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

/-- At a prime, the normalized coefficients satisfy `λ_h(p) = λ_g(p) χ_Δ(p)` (with equal weights)
iff the Fourier coefficients satisfy `a_h(p) = χ_Δ(p) a_g(p)`. -/
theorem normalizedHeckeCoeff_eq_iff (g h : HolomorphicNewform) (hk : h.k = g.k) (Δ : ℤ) {p : ℕ}
    (hp : p.Prime) :
    ((normalizedHeckeCoeff h p : ℝ) : ℂ) =
        ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter Δ (p : ℤ) ↔
      (qExpansion 1 ⇑h.f).coeff p = quadraticCharacter Δ (p : ℤ) * (qExpansion 1 ⇑g.f).coeff p := by
  obtain ⟨r, -, hr⟩ := quadraticCharacter_eq_ofReal Δ p
  have hp0 : p ≠ 0 := hp.ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ (-(((weight g : ℝ) - 1) / 2)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hwt : (weight h : ℝ) = weight g := by simp [weight, hk]
  unfold normalizedHeckeCoeff
  rw [ite_eq_right hp0, ite_eq_right hp0, hwt, hr]
  rw [eq_ofReal_re_of_im_eq_zero (im_qExpansion_coeff_eq_zero h p),
    eq_ofReal_re_of_im_eq_zero (im_qExpansion_coeff_eq_zero g p)]
  simp only [Complex.ofReal_re]
  set a := ((qExpansion 1 ⇑h.f).coeff p).re
  set b := ((qExpansion 1 ⇑g.f).coeff p).re
  set c := (p : ℝ) ^ (-(((weight g : ℝ) - 1) / 2))
  constructor
  · intro H
    have H' : a * c = b * c * r := by exact_mod_cast H
    have h2 : a = r * b := mul_right_cancel₀ hc.ne' (H'.trans (by ring))
    rw [h2]
    push_cast
    ring
  · intro H
    have H' : a = r * b := by exact_mod_cast H
    rw [H']
    push_cast
    ring

section

variable (g : HolomorphicNewform) {Δ : ℤ} (hΔ : IsFundamental Δ) [NeZero Δ.natAbs]

/-- TauCeti's primitive twist is a quadratic twist in our sense. -/
theorem isQuadraticTwist_ofTwist : IsQuadraticTwist g (ofTwist g hΔ) Δ := by
  refine ⟨rfl, fun p hp hpd => ?_⟩
  rw [normalizedHeckeCoeff_eq_iff g (ofTwist g hΔ) rfl Δ hp, coe_ofTwist_f,
    ← kroneckerCharAbs_natCast hΔ p]
  have hpN : p.Coprime g.q := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hpd (((h.mul_left 2).mul_right _).mul_right _)
  have hpM : p.Coprime Δ.natAbs := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hpd (h.mul_left _)
  exact (toNewform g).qExpansion_coeff_primitiveTwist (kroneckerCharAbs Δ hΔ) hp hpN hpM

/-- **Uniqueness** (TauCeti's strong multiplicity one across levels): every quadratic twist `h` of
`g` by `Δ` has the level and the function of TauCeti's primitive twist. -/
theorem level_eq_and_coe_eq_of_isQuadraticTwist {h : HolomorphicNewform}
    (hh : IsQuadraticTwist g h Δ) :
    h.q = (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) ∧
      ⇑h.f = ⇑(tcTwist g hΔ).toCuspForm := by
  rcases h with ⟨q', k', f', h1, h2, h3, h4, h5, h6⟩
  obtain ⟨hk, hcoef⟩ := hh
  have hk' : k' = g.k := hk
  subst hk'
  have hq' : NeZero q' := ⟨by omega⟩
  have hL0 : NeZero (q' * g.q * Δ.natAbs) :=
    ⟨by simp [NeZero.ne q', NeZero.ne g.q, NeZero.ne Δ.natAbs]⟩
  have hR : q' ∣ q' * g.q * Δ.natAbs := Dvd.intro _ (mul_assoc _ _ _).symm
  have hNL : g.q ∣ q' * g.q * Δ.natAbs := (Dvd.intro_left q' rfl).mul_right _
  have hML : Δ.natAbs ∣ q' * g.q * Δ.natAbs := Dvd.intro_left _ rfl
  refine (toNewform g).level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist
    (kroneckerCharAbs Δ hΔ) (toNewform ⟨q', g.k, f', h1, h2, h3, h4, h5, h6⟩) hR hNL hML ?_
    (S := {2}) ?_
  · rw [toNewform_χ, toNewform_χ, MonoidHom.one_comp, MonoidHom.one_comp, one_mul,
      kroneckerCharAbs_toUnitHom_comp_sq hΔ hML]
  · intro p hp hpL hp2
    rw [qExpansion_toNewform, qExpansion_toNewform, kroneckerCharAbs_natCast hΔ p]
    refine (normalizedHeckeCoeff_eq_iff g ⟨q', g.k, f', h1, h2, h3, h4, h5, h6⟩ rfl Δ hp).mp
      (hcoef p hp ?_)
    have hp2' : p ≠ 2 := by simpa using hp2
    have hc : p.Coprime (2 * level g * q' * Δ.natAbs) :=
      ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2').mul_right
        (hpL.coprime_dvd_right hNL)).mul_right (hpL.coprime_dvd_right hR)).mul_right
        (hpL.coprime_dvd_right hML)
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hc

/-- Every quadratic twist of `g` by `Δ` is `ofTwist g hΔ`. -/
theorem eq_ofTwist_of_isQuadraticTwist {h : HolomorphicNewform} (hh : IsQuadraticTwist g h Δ) :
    h = ofTwist g hΔ := by
  obtain ⟨hq, hf⟩ := level_eq_and_coe_eq_of_isQuadraticTwist g hΔ hh
  exact holomorphicNewform_ext hq hh.1 (by rw [hf, coe_ofTwist_f])

/-- Our primitive twist of `g` by a fundamental `Δ` is TauCeti's. -/
theorem primitiveTwist_eq_ofTwist : primitiveTwist g Δ = ofTwist g hΔ := by
  have hex : ∃ h : HolomorphicNewform, IsQuadraticTwist g h Δ :=
    ⟨ofTwist g hΔ, isQuadraticTwist_ofTwist g hΔ⟩
  unfold primitiveTwist
  rw [dite_eq_left hex]
  exact eq_ofTwist_of_isQuadraticTwist g hΔ hex.choose_spec

/-- The level of `(g ⊗ χ_Δ)^new` is TauCeti's primitive twist level. -/
theorem primitiveTwist_q :
    (primitiveTwist g Δ).q = (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) := by
  rw [primitiveTwist_eq_ofTwist g hΔ, ofTwist_q]

include hΔ in
/-- `(g ⊗ χ_Δ)^new` is the function of TauCeti's primitive twist. -/
theorem coe_primitiveTwist_f : ⇑(primitiveTwist g Δ).f = ⇑(tcTwist g hΔ).toCuspForm := by
  rw [primitiveTwist_eq_ofTwist g hΔ, coe_ofTwist_f]


end


end AnalyticRankExpDecay

end
