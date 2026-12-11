module

public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Infinity

import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The Hecke relation at `∞` for a newform, as an identity of functions

Let `F` be a newform of level `N`, `p` a prime, `ε = χ_F(p)` (the nebentypus extended by zero, so
`ε = 0` when `p ∣ N`), `α_∞ = diag(p, 1)` and `α_j = [[1, M j], [0, p]]` for some `M` prime to `p`.
Then

`a(p) F = ε · F ∣[k] α_∞ + ∑_{j < p} F ∣[k] α_j`.

The proof compares width-`1` expansions, using `a(p m) = a(p) a(m) - ε p^{k-1} [p ∣ m] a(m/p)`
and `∑_{j < p} e(n M j / p) = p [p ∣ n]`; it is that of `Hecke.hecke_slash`, for a newform of
arbitrary nebentypus and at any prime.

## Main definitions

* `nebentypusValue F p`: the nebentypus of `F` at `p`, extended by zero.

## Main results

* `coeff_prime_mul`: `a(p m) = a(p) a(m) - ε p^{k-1} [p ∣ m] a(m/p)`.
* `hecke_slash`: the Hecke relation above.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Matrix CongruenceSubgroup HeckeRing.GL2 TauCeti
open scoped MatrixGroups ModularForm

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCuspHecke

open Hecke

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The nebentypus of `F`, extended by zero, at `p`. -/
def nebentypusValue (F : Newform N k) (p : ℕ) : ℂ :=
    (MulChar.ofUnitHom F.χ : DirichletCharacter ℂ N) p

/-- `a(p m) = a(p) a(m) - χ(p) p^{k-1} [p ∣ m] a(m / p)`. -/
theorem coeff_prime_mul (F : Newform N k) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (qExpansion 1 F.toCuspForm).coeff (p * m) =
      (qExpansion 1 F.toCuspForm).coeff p * (qExpansion 1 F.toCuspForm).coeff m -
        if p ∣ m then nebentypusValue F p * (p : ℂ) ^ (k - 1) * (qExpansion 1 F.toCuspForm).coeff
            (m / p)
        else 0 :=
  (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp F.mem_charSpace _).mp
    (F.heckeTCuspNat_eq_qExpansion_coeff_smul hp) m

/-- `ε = 0` at a prime dividing the level. -/
theorem nebentypusValue_eq_zero (F : Newform N k) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    nebentypusValue F p = 0 :=
  MulChar.map_nonunit _ (by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.dvd_iff_not_coprime hp).mp hpN)

/-- The width-`1` expansion of a newform. -/
theorem hasSum_coeff (F : Newform N k) (τ : ℍ) :
    HasSum (fun n => (qExpansion 1 F.toCuspForm).coeff n * Function.Periodic.qParam 1 τ ^ n)
      (F.toCuspForm τ) :=
  ModularForm.hasSum_qExpansion (f := F.toCuspForm) one_pos
    (one_mem_strictPeriods_Gamma1_map N) τ

/-- **The Hecke relation at `∞`**: `a(p) F = ε F ∣ diag(p,1) + ∑_{j<p} F ∣ [[1, M j], [0, p]]`. -/
theorem hecke_slash (F : Newform N k) {p M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) :
    (qExpansion 1 F.toCuspForm).coeff p • ⇑F.toCuspForm =
      nebentypusValue F p • (⇑F.toCuspForm ∣[k] αInf p hp.pos) +
        ∑ j ∈ Finset.range p, ⇑F.toCuspForm ∣[k] αFin M p hp.pos j := by
  funext τ
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
  rw [slash_αInf_apply]
  simp only [slash_αFin_apply]
  set Q := Function.Periodic.qParam 1 (τ : ℂ) with hQ
  set a : ℕ → ℂ := fun n => (qExpansion 1 F.toCuspForm).coeff n with ha
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left hp.pos h
  have HInf : HasSum (fun m => (if p ∣ m then a (m / p) else 0) * Q ^ m)
      (F.toCuspForm (αInf p hp.pos • τ)) := by
    have h := hasSum_coeff F (αInf p hp.pos • τ)
    rw [qParam_αInf] at h
    rw [← hinj.hasSum_iff]
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos]
      rw [← pow_mul, mul_comm p m]
    · intro x hx
      have : ¬ p ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
      simp [this]
  have HFin : HasSum (fun m => (p : ℂ) * a (p * m) * Q ^ m)
      (∑ j ∈ Finset.range p, F.toCuspForm (αFin M p hp.pos j • τ)) := by
    have h := hasSum_sum (s := Finset.range p)
      (fun j _ => hasSum_coeff F (αFin M p hp.pos j • τ))
    simp only [← Finset.mul_sum, sum_qParam_αFin M hp hpM τ] at h
    rw [← hinj.hasSum_iff] at h
    · convert h using 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos]
      ring
    · intro x hx
      have : ¬ p ∣ x := fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
      simp [this]
  have H := (HInf.mul_left (nebentypusValue F p * (p : ℂ) ^ (k - 1))).add (HFin.mul_left (p : ℂ)⁻¹)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have H' : HasSum (fun m => a p * (a m * Q ^ m))
      (nebentypusValue F p * ((p : ℂ) ^ (k - 1) * F.toCuspForm (αInf p hp.pos • τ)) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, F.toCuspForm (αFin M p hp.pos j • τ)) := by
    convert H using 1
    · funext m
      have hrel := coeff_prime_mul F hp m
      simp only [a] at hrel ⊢
      field_simp
      split_ifs at hrel ⊢ <;> linear_combination (-1 : ℂ) * Q ^ m * hrel
    · ring
  rw [Finset.mul_sum] at H'
  exact (H'.unique ((hasSum_coeff F τ).mul_left (a p))).symm

end AnalyticRankExpDecay.Shimura.ZeroOrder.Twist.MCuspHecke
