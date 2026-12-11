module

public import AnalyticRankExpDecay.Twists.Primitive.Newform

import AnalyticRankExpDecay.Twists.Primitive.Local

/-!
# Levels and coefficients of primitive twists

The level of `(g ⊗ χ_Δ)^new` divides `q_g Δ²`, so `q_{(g ⊗ χ_Δ)^new} ≤ q_g |Δ|²`. At the exact level
`q_g e²` the twist `g ⊗ ψ_e` is a multiple of `(g ⊗ χ_e)^new`, which identifies the coefficients
of the primitive twist. Both facts are used in `Twists/AtkinLi/RamifiedLevel.lean`.

## Main results

* `level_primitiveTwist_le`: `q_{(g ⊗ χ_Δ)^new} ≤ q_g |Δ|²`.
* `qExpansion_coeff_tcTwist_of_level_eq`: at the exact level, the twist has coefficients
  `ψ(n) a_g(n)`.
* `normalizedHeckeCoeff_eq_of_coeff_eq`: the corresponding identity of normalized coefficients.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243, Proposition 3.1 and Theorem 3.1.
* H. Iwaniec, E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53, American Mathematical Society, Providence, RI, 2004, Ch. 5.
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open UpperHalfPlane TauCeti

open HeckeRing.GL2

/-- `padicValNat` is `Nat.factorization`. -/
theorem padicValNat_eq_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def]
  exact (Nat.factorization_def n hp).symm

/-- `padicValInt` is `Nat.factorization` of the absolute value. -/
theorem padicValInt_eq_factorization (z : ℤ) {p : ℕ} (hp : p.Prime) :
    padicValInt p z = z.natAbs.factorization p := by
  rw [padicValInt.of_ne_one_ne_zero, ← Int.multiplicity_natAbs, ← Nat.padicValNat_def,
    padicValNat_eq_factorization _ hp]

/-- For fundamental `Δ`, `q_{(g ⊗ χ_Δ)^new} ≤ q_g |Δ|²`. -/
theorem level_primitiveTwist_le (g : HolomorphicNewform) {Δ : ℤ} (hΔ : IsFundamental Δ) :
    level (primitiveTwist g Δ) ≤ level g * Δ.natAbs ^ 2 := by
  have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
  rw [level, level, primitiveTwist_q g hΔ, sq, ← mul_assoc]
  exact Nat.le_of_dvd (NeZero.pos _) (primitiveTwistLevel_dvd_mul g hΔ)

/-- At the exact level `q_tw = q_g |Δ|²`, TauCeti's twist has all coefficients `ψ(n) a_g(n)`. -/
theorem qExpansion_coeff_tcTwist_of_level_eq (g : HolomorphicNewform) {Δ : ℤ}
    (hΔ : IsFundamental Δ) [NeZero Δ.natAbs]
    (hR : (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) = g.q * Δ.natAbs * Δ.natAbs)
    (n : ℕ) :
    (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff n =
      kroneckerCharAbs Δ hΔ n * (qExpansion 1 ⇑(toNewform g).toCuspForm).coeff n := by
  have hspan := twist_mem_span_levelRaise g hΔ
  generalize hFdef : CuspForm.twist (kroneckerCharAbs Δ hΔ) (dvd_mul_mul_self_left g.q Δ.natAbs)
    (dvd_mul_mul_self_right g.q Δ.natAbs) (toNewform g).toCuspForm = F at hspan
  set a := fun m => (qExpansion 1 ⇑(tcTwist g hΔ).toCuspForm).coeff m
  have key : ∀ m, coeffLin (g.q * Δ.natAbs * Δ.natAbs) (g.k : ℤ) m F =
      coeffLin (g.q * Δ.natAbs * Δ.natAbs) (g.k : ℤ) 1 F * a m := by
    clear hFdef
    induction hspan using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨d, _, hdR, rfl⟩ := hG
      intro m
      have hd1 : d = 1 := by
        have hpos : 0 < (toNewform g).primitiveTwistLevel (kroneckerCharAbs Δ hΔ) :=
          NeZero.pos _
        rw [← hR] at hdR
        exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hpos (by simpa using hdR))
      subst hd1
      rw [coeffLin_apply, coeffLin_apply,
        CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _),
        CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
      simp [a, (tcTwist g hΔ).isNorm]
    | zero => intro m; simp
    | add x y _ _ hx hy => intro m; rw [map_add, map_add, hx, hy, add_mul]
    | smul c x _ hx => intro m; rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]; ring
  have h := key n
  subst hFdef
  rw [coeffLin_apply, coeffLin_apply, CuspForm.qExpansion_twist_coeff,
    CuspForm.qExpansion_twist_coeff, (toNewform g).isNorm, Nat.cast_one, map_one, mul_one,
    one_mul] at h
  exact h.symm

/-- `λ_h(n) = λ_g(n) χ_Δ(n)` from `a_h(n) = χ_Δ(n) a_g(n)` (equal weights). -/
theorem normalizedHeckeCoeff_eq_of_coeff_eq (g h : HolomorphicNewform) (hk : h.k = g.k) (Δ : ℤ)
    {n : ℕ} (hn : n ≠ 0)
    (hc : (qExpansion 1 ⇑h.f).coeff n =
      quadraticCharacter Δ (n : ℤ) * (qExpansion 1 ⇑g.f).coeff n) :
    ((normalizedHeckeCoeff h n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) := by
  obtain ⟨r, -, hr⟩ := quadraticCharacter_eq_ofReal Δ n
  have hwt : (weight h : ℝ) = weight g := by simp [weight, hk]
  unfold normalizedHeckeCoeff
  rw [ite_eq_right hn, ite_eq_right hn, hwt, hc, hr, Complex.re_ofReal_mul]
  push_cast
  ring


end AnalyticRankExpDecay
