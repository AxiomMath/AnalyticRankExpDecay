module

public import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
public import AnalyticRankExpDecay.Twists.RootNumber.JacobiCharacter

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import AnalyticRankExpDecay.Twists.RootNumber.FrickeSign

/-!
# The root number of a coprime quadratic twist

For a fundamental discriminant `Δ` with `(Δ, 2 q_g) = 1`, `ε_{g,Δ} = ε_{g,1} χ_Δ(-q_g)`. The root
number `ε_{g,Δ}` is the Fricke sign `i^k ε_q(h)` of the primitive twist `h = (g ⊗ χ_Δ)^new`
(`primitiveRootNumber_eq_frickeSignC`). For `D = |Δ|` odd, `Δ ≡ 1 (mod 4)` is squarefree, `χ_Δ`
is the primitive real Jacobi character `(· / D)` at the primes `p ∤ D` and at `-q_g`, and
`level_eq_and_frickeSign_eq` gives `ε_{N D²}(h) = ε_N(g) ψ(-N)`. The case `Δ = 1` of the same
computation gives `ε_{g,1} = i^k ε_N(g)`.

## Main results

* `frickeSignC_of_isQuadraticTwist`: the Fricke sign of a coprime quadratic twist.
* `primitiveRootNumber_of_coprime`: `ε_{g,Δ} = ε_{g,1} χ_Δ(-q_g)` for `(Δ, 2 q_g) = 1`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 7 (twisting automorphic forms).
-/

@[expose] public section

open Filter Topology

namespace AnalyticRankExpDecay

open UpperHalfPlane

/-- **The Fricke sign of a coprime quadratic twist**: for `Δ ≡ 1 (mod 4)` squarefree with
`|Δ| = D` prime to `q_g` and odd, and `h` a quadratic twist of `g` by `Δ`,
`σ(h) = σ(g) ψ(-q_g)` for the Jacobi character `ψ = (· / D)`. -/
theorem frickeSignC_of_isQuadraticTwist (g h : HolomorphicNewform) {Δ : ℤ} {D : ℕ} [NeZero D]
    (hD : Δ.natAbs = D) (hΔ4 : Δ % 4 = 1) (hsq : Squarefree D) (hND : Nat.Coprime g.q D)
    (htw : IsQuadraticTwist g h Δ) :
    frickeSignC h = frickeSignC g * jacobiChar D (-(g.q : ZMod D)) := by
  have hDodd : Odd D := by
    rw [Nat.odd_iff]; rcases Int.natAbs_eq Δ with h | h <;> rw [hD] at h <;> omega
  have hk : h.k = g.k := htw.1
  -- the good-prime relation `a_p(h) = ψ(p) a_p(g)`
  have hrel : ∀ p : ℕ, p.Prime → p ∉ ({2} : Finset ℕ) → Nat.Coprime p (g.q * h.q * D) →
      (qExpansion 1 ⇑h.f).coeff p = jacobiChar D p * (qExpansion 1 ⇑g.f).coeff p := by
    intro p hp hp2 hpc
    have hp2' : p ≠ 2 := by simpa using hp2
    have hpD : ¬ p ∣ D := fun h' => (Nat.Prime.coprime_iff_not_dvd hp).mp
      (hpc.coprime_dvd_right (dvd_mul_left D _)) h'
    have hnd : ¬ p ∣ 2 * level g * level h * Δ.natAbs := by
      rw [hD, level, level]
      intro hdiv
      rcases (Nat.Prime.dvd_mul hp).mp hdiv with h1 | h1
      · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
          · exact hp2' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
          · exact (Nat.Prime.coprime_iff_not_dvd hp).mp
              (hpc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) D)) h3
        · exact (Nat.Prime.coprime_iff_not_dvd hp).mp
            (hpc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) D)) h2
      · exact hpD h1
    have hχ := quadraticCharacter_prime_eq_jacobiChar hD hΔ4 hp hpD
    have h1 := htw.2 p hp hnd
    rw [hχ] at h1
    have hψ : jacobiChar D p = 1 ∨ jacobiChar D p = -1 := by
      rw [jacobiChar_natCast]
      have hg : (p : ℤ).gcd D = 1 := by
        change Nat.gcd (p : ℤ).natAbs (D : ℤ).natAbs = 1
        rw [Int.natAbs_natCast, Int.natAbs_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpD
      rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> simp [h]
    simp only [normalizedHeckeCoeff, hp.ne_zero, ite_false, weight, hk] at h1
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(((g.k : ℝ) - 1) / 2)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    apply Complex.ext
    · rcases hψ with hψ | hψ <;> rw [hψ] at h1 ⊢ <;> simp only [one_mul, neg_one_mul,
        Complex.neg_re] at h1 ⊢
      · have := Complex.ofReal_injective (h1.trans (mul_one _))
        exact mul_right_cancel₀ hpos.ne' this
      · have h1' : ((((qExpansion 1 ⇑h.f).coeff p).re * (p : ℝ) ^ (-(((g.k : ℝ) - 1) / 2)) :
            ℝ) : ℂ) = ((-((qExpansion 1 ⇑g.f).coeff p).re * (p : ℝ) ^ (-(((g.k : ℝ) - 1) / 2)) :
              ℝ) : ℂ) := by rw [h1]; push_cast; ring
        have := Complex.ofReal_injective h1'
        exact mul_right_cancel₀ hpos.ne' this
    · rw [im_qExpansion_coeff_eq_zero h p]
      rcases hψ with hψ | hψ <;> rw [hψ] <;> simp [im_qExpansion_coeff_eq_zero g p]
  -- align the weights and apply the level-and-sign theorem to the TauCeti newforms
  obtain ⟨q, k, f, h1, h2, h3, h4, h5, h6⟩ := g
  obtain ⟨q', k', f', h1', h2', h3', h4', h5', h6'⟩ := h
  dsimp only at hk hND hrel ⊢
  subst hk
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  obtain ⟨-, hsign⟩ := level_eq_and_frickeSign_eq hND hsq (jacobiChar_isPrimitive hDodd hsq)
    jacobiChar_inv (toNewform ⟨q, k', f, h1, h2, h3, h4, h5, h6⟩) (toNewform_χ _)
    (toNewform ⟨q', k', f', h1', h2', h3', h4', h5', h6'⟩) (toNewform_χ _) {2}
    (fun p hp hpS hpc => hrel p hp hpS hpc)
  rw [frickeSignC, frickeSignC, hsign]
  ring

/-- **The root number of a coprime quadratic twist** (Atkin–Li
1978): if `Δ` is fundamental and `(Δ, 2 q_g) = 1`, then `ε_{g,Δ} = ε_{g,1} χ_Δ(-q_g)`. -/
theorem primitiveRootNumber_of_coprime (g : HolomorphicNewform) {Δ : ℤ} (hΔ : IsFundamental Δ)
    (hcop : Nat.Coprime Δ.natAbs (2 * level g)) :
    primitiveRootNumber g Δ = primitiveRootNumber g 1 * quadraticCharacter Δ (-(level g : ℤ)) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne_zero
  set D := Δ.natAbs with hDdef
  have : NeZero D := ⟨Int.natAbs_ne_zero.mpr hΔ0⟩
  have hDodd : Odd D := by
    rw [Nat.odd_iff]
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 (level g)) hcop
    rcases Nat.even_or_odd D with he | ho
    · exfalso
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
      exact this (even_iff_two_dvd.mp he)
    · exact Nat.odd_iff.mp ho
  have hΔodd : Odd Δ := by
    rw [← Int.natAbs_odd]; exact hDodd
  have hΔ4 : Δ % 4 = 1 := hΔ.mod_four_of_odd hΔodd
  have hsq : Squarefree D := Int.squarefree_natAbs.mpr (hΔ.squarefree_of_odd hΔodd)
  have hND : Nat.Coprime g.q D :=
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left (level g) 2) hcop).symm
  have hq0 : g.q ≠ 0 := by have := g.one_le_q; omega
  rw [primitiveRootNumber_eq_frickeSignC, primitiveRootNumber_eq_frickeSignC,
    frickeSignC_of_isQuadraticTwist g (primitiveTwist g Δ) rfl hΔ4 hsq hND
      (isQuadraticTwist_primitiveTwist_of_ne_zero g hΔ0),
    frickeSignC_of_isQuadraticTwist (D := 1) g (primitiveTwist g 1) rfl (by norm_num)
      squarefree_one (Nat.coprime_one_right _)
          (isQuadraticTwist_primitiveTwist_of_ne_zero g one_ne_zero),
    show (level g : ℤ) = (g.q : ℤ) from rfl, quadraticCharacter_neg_eq_jacobiChar rfl hΔ4 hq0 hND]
  have h1 : jacobiChar 1 (-(g.q : ZMod 1)) = 1 := by
    rw [jacobiChar_apply, jacobiSym.one_right, Int.cast_one]
  rw [h1, mul_one]

end AnalyticRankExpDecay
