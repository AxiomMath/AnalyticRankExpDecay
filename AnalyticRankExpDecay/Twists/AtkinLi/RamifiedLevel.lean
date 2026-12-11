module



import AnalyticRankExpDecay.NewForms.LocalFactor
import AnalyticRankExpDecay.Twists.AtkinLi.Core
import AnalyticRankExpDecay.Twists.AtkinLi.Reduction
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Existence
import AnalyticRankExpDecay.Twists.Primitive.Local
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
public import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-!
# Atkin–Li, Theorem 3.1: the level of a ramified twist

For a fundamental `Δ` and a prime `p ∣ Δ` with `p ∤ q_g`, `v_p(q_{(g ⊗ χ_Δ)^new}) ≥ 2 v_p(Δ)`
(`two_mul_padicValInt_le_padicValNat_level_primitiveTwist`). Write `Δ = D Δ'` with `D` the
`p`-primary fundamental discriminant (`p^*` for odd `p`, one of `-4, 8, -8` for `p = 2`) and `Δ'`
fundamental with `p ∤ Δ'`. Twisting in two steps gives the same newform, and the twist by `χ_{Δ'}`
does not change `v_p` of the level (`primitiveTwist_prime_of_not_dvd`), so the statement reduces to
`Δ = D`, `p ∤ q_g`, which is `two_mul_le_padicValNat_level_primitiveTwist`. Consequently, at a prime
`p ∣ Δ`, `p ∤ q_g`, the twist has level exponent `2 v_p(Δ)` and `λ(p) = 0`; for `e` coprime to
`2 q_g` the twist has level `q_g e²` and coefficients `λ_g(n) χ_e(n)`.

## Main results

* `exists_primary_decomposition`: `Δ = D Δ'` with `|D| = p^{v_p(Δ)}` and `p ∤ Δ'`, both fundamental.
* `primitiveTwist_primitiveTwist_eq`: `((g ⊗ χ_{Δ'})^new ⊗ χ_D)^new = (g ⊗ χ_{D Δ'})^new`.
* `two_mul_padicValInt_le_padicValNat_level_primitiveTwist`: Atkin–Li, Theorem 3.1.
* `primitiveTwist_prime_of_dvd`: the primitive twist at a prime `p ∣ Δ`, `p ∤ q_g`.
* `level_primitiveTwist_of_coprime`, `normalizedHeckeCoeff_primitiveTwist_of_coprime`: the level
  and the coefficients of the primitive twist by `χ_e`, `(e, 2 q_g) = 1`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of W-operators*, Invent.
  Math. 48 (1978), 221–243, Theorem 3.1.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- An odd prime square does not divide a fundamental discriminant. -/
theorem not_sq_dvd_of_isFundamental {Δ : ℤ} (hΔ : IsFundamental Δ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ (p : ℤ) * p ∣ Δ := by
  rcases hΔ with ⟨-, hsq, -⟩ | ⟨m, -, hsq, -, rfl⟩
  · intro h
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isUnit (hsq _ h)
  · intro h
    have hcop : IsCoprime ((p : ℤ) * p) 4 := by
      have h1 : IsCoprime (p : ℤ) 2 := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
        simpa [Int.gcd] using this
      have h2 : IsCoprime (p : ℤ) 4 := by
        have := h1.mul_right h1
        norm_num at this
        exact this
      exact h2.mul_left h2
    have := hcop.dvd_of_dvd_mul_left h
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isUnit (hsq _ this)

/-- If `D ≡ 1 (mod 4)` and `D Δ'` is fundamental, then so is `Δ'`. -/
theorem isFundamental_of_mul_left {D Δ' : ℤ} (hD4 : D % 4 = 1) (h : IsFundamental (D * Δ')) :
    IsFundamental Δ' := by
  rcases h with ⟨h0, hsq, h4⟩ | ⟨m, hm0, hsq, hm4, hm⟩
  · refine Or.inl ⟨right_ne_zero_of_mul h0, hsq.of_mul_right, ?_⟩
    rw [Int.mul_emod, hD4, one_mul, Int.emod_emod_of_dvd _ (dvd_refl _)] at h4
    exact h4
  · have hcop : IsCoprime (4 : ℤ) D := by
      obtain ⟨t, ht⟩ : ∃ t, D = 2 * t + 1 := ⟨D / 2, by omega⟩
      exact ⟨-(t * t + t), D, by rw [ht]; ring⟩
    obtain ⟨m', rfl⟩ := hcop.dvd_of_dvd_mul_left (⟨m, hm⟩ : (4 : ℤ) ∣ D * Δ')
    have hm' : m = D * m' := by
      have : (4 : ℤ) * (D * m') = 4 * m := by rw [← hm]; ring
      linarith
    subst hm'
    refine Or.inr ⟨m', right_ne_zero_of_mul hm0, hsq.of_mul_right, ?_, rfl⟩
    rw [Int.mul_emod, hD4, one_mul, Int.emod_emod_of_dvd _ (dvd_refl _)] at hm4
    exact hm4

/-- `-4`, `8` and `-8` are fundamental. -/
theorem isFundamental_of_mem_two_part {u : ℤ} (hu : u = -4 ∨ u = 8 ∨ u = -8) :
    IsFundamental u := by
  rcases hu with rfl | rfl | rfl
  · exact Or.inr ⟨-1, by norm_num, by simp, by norm_num, by norm_num⟩
  · exact Or.inr ⟨2, by norm_num, Int.squarefree_natAbs.mp (by simpa using Nat.squarefree_two),
      by norm_num, by norm_num⟩
  · exact Or.inr ⟨-2, by norm_num, Int.squarefree_natAbs.mp (by simpa using Nat.squarefree_two),
      by norm_num, by norm_num⟩

/-- **The `p`-primary decomposition of a fundamental discriminant**: for a prime `p ∣ Δ`,
`Δ = D Δ'` with `D, Δ'` fundamental, `|D| = p ^ v_p(Δ)`, `v_p(Δ) ≥ 1` and `p ∤ Δ'`. -/
theorem exists_primary_decomposition {Δ : ℤ} (hΔ : IsFundamental Δ) {p : ℕ} (hp : p.Prime)
    (hpΔ : (p : ℤ) ∣ Δ) :
    ∃ D Δ' : ℤ, IsFundamental D ∧ IsFundamental Δ' ∧ Δ = D * Δ' ∧
      D.natAbs = p ^ padicValInt p Δ ∧ 1 ≤ padicValInt p Δ ∧ ¬ (p : ℤ) ∣ Δ' := by
  have : Fact p.Prime := ⟨hp⟩
  have hΔ0 := hΔ.ne_zero
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨u, e, hu, he, ho, rfl⟩ := hΔ.exists_two_part
    have hu' : u = 1 ∨ u = -4 ∨ u = 8 ∨ u = -8 := by simpa using hu
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [one_mul] at hpΔ
      exact (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (by exact_mod_cast hpΔ))
    have hu'' : u = -4 ∨ u = 8 ∨ u = -8 := by tauto
    have he2 : ¬ ((2 : ℕ) : ℤ) ∣ e := fun h =>
      (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (by exact_mod_cast h))
    have hu0 : u ≠ 0 := by rcases hu'' with rfl | rfl | rfl <;> norm_num
    have hv : padicValInt 2 (u * e) = padicValInt 2 u := by
      rw [padicValInt.mul hu0 he.ne_zero, padicValInt.eq_zero_of_not_dvd he2, add_zero]
    have hvu : u.natAbs = 2 ^ padicValInt 2 u ∧ 1 ≤ padicValInt 2 u := by
      rcases hu'' with rfl | rfl | rfl
      · have : padicValInt 2 (-4) = 2 := by
          rw [padicValInt_eq_factorization _ Nat.prime_two,
            show ((-4 : ℤ)).natAbs = 2 ^ 2 by norm_num,
            Nat.prime_two.factorization_pow]
          simp
        rw [this]; norm_num
      · have : padicValInt 2 8 = 3 := by
          rw [padicValInt_eq_factorization _ Nat.prime_two,
            show ((8 : ℤ)).natAbs = 2 ^ 3 by norm_num,
            Nat.prime_two.factorization_pow]
          simp
        rw [this]; norm_num
      · have : padicValInt 2 (-8) = 3 := by
          rw [padicValInt_eq_factorization _ Nat.prime_two,
            show ((-8 : ℤ)).natAbs = 2 ^ 3 by norm_num,
            Nat.prime_two.factorization_pow]
          simp
        rw [this]; norm_num
    exact ⟨u, e, isFundamental_of_mem_two_part hu'', he, rfl, hv ▸ hvu.1, hv ▸ hvu.2, he2⟩
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    set D := primeDiscriminant p
    have hD := primeDiscriminant_isFundamental hp hodd
    have hD4 := primeDiscriminant_mod_four hodd
    have hDΔ : D ∣ Δ := by
      rw [← Int.natAbs_dvd_natAbs, primeDiscriminant_natAbs]
      exact Int.natCast_dvd.mp hpΔ
    obtain ⟨Δ', rfl⟩ := hDΔ
    have hΔ' := isFundamental_of_mul_left hD4 hΔ
    have hpD : (p : ℤ) ∣ D := by
      rw [Int.natCast_dvd, primeDiscriminant_natAbs]
    have hpΔ' : ¬ (p : ℤ) ∣ Δ' := fun h =>
      not_sq_dvd_of_isFundamental hΔ hp hp2 (mul_dvd_mul hpD h)
    have hD0 : D ≠ 0 := hD.ne_zero
    have hv : padicValInt p (D * Δ') = 1 := by
      rw [padicValInt.mul hD0 hΔ'.ne_zero, padicValInt.eq_zero_of_not_dvd hpΔ', add_zero,
        padicValInt_eq_factorization _ hp, primeDiscriminant_natAbs, hp.factorization_self]
    refine ⟨D, Δ', hD, hΔ', rfl, ?_, by rw [hv], hpΔ'⟩
    rw [hv, pow_one, primeDiscriminant_natAbs]

/-- **Twisting in two steps.** For nonzero `D, Δ'`,
`((g ⊗ χ_{Δ'})^new ⊗ χ_D)^new = (g ⊗ χ_{D Δ'})^new`. -/
theorem primitiveTwist_primitiveTwist_eq (g : HolomorphicNewform) {D Δ' : ℤ} (hD0 : D ≠ 0)
    (hΔ'0 : Δ' ≠ 0) :
    primitiveTwist (primitiveTwist g Δ') D = primitiveTwist g (D * Δ') := by
  set g' := primitiveTwist g Δ'
  have tw₀ : IsQuadraticTwist g g' Δ' := isQuadraticTwist_primitiveTwist_of_ne_zero g hΔ'0
  have tw₁ : IsQuadraticTwist g' (primitiveTwist g' D) D :=
    isQuadraticTwist_primitiveTwist_of_ne_zero g' hD0
  have tw : IsQuadraticTwist g (primitiveTwist g' D) (D * Δ') := by
    refine ⟨tw₁.1.trans tw₀.1, fun p hp hpd => ?_⟩
    have hpg : ¬ p ∣ 2 * level g := fun hd => hpd ((hd.mul_right _).mul_right _)
    have hpΔ : ¬ p ∣ (D * Δ').natAbs := fun hd => hpd (hd.mul_left _)
    have hpD : ¬ p ∣ D.natAbs := fun hd => hpΔ (by rw [Int.natAbs_mul]; exact hd.mul_right _)
    have hpΔ' : ¬ p ∣ Δ'.natAbs := fun hd => hpΔ (by rw [Int.natAbs_mul]; exact hd.mul_left _)
    have hpg' : ¬ p ∣ level g' := fun hd => by
      rcases prime_dvd_of_dvd_level_primitiveTwist g hΔ'0 hp hd with h | h
      · exact hpg h
      · exact hpΔ' h
    have hpH : ¬ p ∣ level (primitiveTwist g' D) := fun hd => hpd ((hd.mul_left _).mul_right _)
    have hp2 : p ≠ 2 := fun h2 => hpg (by rw [h2]; exact dvd_mul_right 2 _)
    have hc2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hnd (a b c : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) : ¬ p ∣ 2 * a * b * c :=
      (Nat.Prime.coprime_iff_not_dvd hp).mp
        (((hc2.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha)).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb)).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc))
    rw [tw₁.2 p hp (hnd _ _ _ hpg' hpH hpD),
      tw₀.2 p hp (hnd _ _ _ (fun hd => hpg (hd.mul_left 2)) hpg' hpΔ'),
      quadraticCharacter_mul_left_prime _ _ hp hp2]
    ring
  exact (isQuadraticTwist_unique (mul_ne_zero hD0 hΔ'0)
    (isQuadraticTwist_primitiveTwist_of_ne_zero g (mul_ne_zero hD0 hΔ'0)) tw)

/-- **Atkin–Li, Theorem 3.1.** Twisting by `χ_Δ` at a prime `p ∣ Δ`, `p ∤ q_g`, raises the
`p`-part of the level to at least `p^{2 v_p(Δ)}`. -/
theorem two_mul_padicValInt_le_padicValNat_level_primitiveTwist (g : HolomorphicNewform) {Δ : ℤ}
    (hΔ : IsFundamental Δ) {p : ℕ} (hp : p.Prime) (hpΔ : (p : ℤ) ∣ Δ) (hpg : ¬ p ∣ level g) :
    2 * padicValInt p Δ ≤ padicValNat p (level (primitiveTwist g Δ)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, Δ', hD, hΔ', rfl, hDa, ha, hpΔ'⟩ := exists_primary_decomposition hΔ hp hpΔ
  have hval := (primitiveTwist_prime_of_not_dvd g Δ' hΔ' p hp hpΔ').2
  have hpg' : ¬ p ∣ level (primitiveTwist g Δ') := by
    intro hd
    have hpos : level (primitiveTwist g Δ') ≠ 0 := by
      have := (primitiveTwist g Δ').one_le_q
      simp only [level]
      omega
    rw [padicValNat_eq_factorization _ hp, padicValNat_eq_factorization _ hp,
      Nat.factorization_eq_zero_of_not_dvd hpg] at hval
    have := Nat.Prime.factorization_pos_of_dvd hp hpos hd
    omega
  have := two_mul_le_padicValNat_level_primitiveTwist (primitiveTwist g Δ') D hD p _ hp hDa ha hpg'
  rwa [primitiveTwist_primitiveTwist_eq g hD.ne_zero hΔ'.ne_zero] at this

/-- For fundamental `Δ` and a prime `p ∣ Δ` with `p ∤ q_g`, `λ_{(g ⊗ χ_Δ)^new}(p) = 0` and
`v_p(q_{(g ⊗ χ_Δ)^new}) = 2 v_p(Δ)`. -/
theorem primitiveTwist_prime_of_dvd (g : HolomorphicNewform) (Δ : ℤ)
    (hΔ : IsFundamental Δ) (p : ℕ) (hp : p.Prime) (hpΔ : (p : ℤ) ∣ Δ) (hpg : ¬ p ∣ level g) :
    normalizedHeckeCoeff (primitiveTwist g Δ) p = 0 ∧
      padicValNat p (level (primitiveTwist g Δ)) = 2 * padicValInt p Δ := by
  have : NeZero Δ.natAbs := ⟨natAbs_ne_zero_of_isFundamental hΔ⟩
  have hlow := two_mul_padicValInt_le_padicValNat_level_primitiveTwist g hΔ hp hpΔ hpg
  have hM : Δ.natAbs.factorization p = padicValInt p Δ :=
    (padicValInt_eq_factorization Δ hp).symm
  have hN : g.q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg
  have hup : (level (primitiveTwist g Δ)).factorization p ≤ 2 * padicValInt p Δ := by
    have h1 := (Nat.factorization_le_iff_dvd (NeZero.ne _) (NeZero.ne _)).mpr
      (primitiveTwistLevel_dvd_mul g hΔ) p
    rw [level, primitiveTwist_q g hΔ]
    rw [Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),
      Nat.factorization_mul (NeZero.ne _) (NeZero.ne _)] at h1
    simp only [Finsupp.coe_add, Pi.add_apply, hN, hM] at h1
    omega
  rw [padicValNat_eq_factorization _ hp] at hlow ⊢
  have hv : 1 ≤ padicValInt p Δ := by
    rw [← hM]
    exact Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne _) (Int.natCast_dvd.mp hpΔ)
  have hR0 : level (primitiveTwist g Δ) ≠ 0 := by
    have := (primitiveTwist g Δ).one_le_q
    simp only [level]
    omega
  refine ⟨normalizedHeckeCoeff_eq_zero_of_sq_dvd_level _ hp ?_, by omega⟩
  exact (hp.pow_dvd_iff_le_factorization hR0).mpr (by omega)

/-- If `e` is fundamental and `(e, 2 q_g) = 1`, then `q_{(g ⊗ χ_e)^new} = q_g e²`. -/
theorem level_primitiveTwist_of_coprime (g : HolomorphicNewform) {e : ℤ} (he : IsFundamental e)
    (hcop : Nat.Coprime e.natAbs (2 * level g)) :
    level (primitiveTwist g e) = level g * e.natAbs ^ 2 := by
  have : NeZero e.natAbs := ⟨natAbs_ne_zero_of_isFundamental he⟩
  have hR0 : level (primitiveTwist g e) ≠ 0 := by
    have := (primitiveTwist g e).one_le_q
    simp only [level]
    omega
  have hN0 : level g ≠ 0 := NeZero.ne g.q
  refine Nat.eq_of_factorization_eq hR0 (mul_ne_zero hN0 (pow_ne_zero _ (NeZero.ne _)))
    fun p => ?_
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hN0 (pow_ne_zero _ (NeZero.ne _)), Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hpe : p ∣ e.natAbs
  · have hpg : ¬ p ∣ level g := fun h =>
      (Nat.Prime.coprime_iff_not_dvd hp).mp (hcop.coprime_dvd_left hpe) (h.mul_left 2)
    obtain ⟨-, hv⟩ := primitiveTwist_prime_of_dvd g e he p hp (Int.natCast_dvd.mpr hpe) hpg
    rw [padicValNat_eq_factorization _ hp, padicValInt_eq_factorization e hp] at hv
    rw [hv, Nat.factorization_eq_zero_of_not_dvd hpg]
    ring
  · obtain ⟨-, hv⟩ := primitiveTwist_prime_of_not_dvd g e he p hp
      (fun h => hpe (Int.natCast_dvd.mp h))
    rw [padicValNat_eq_factorization _ hp, padicValNat_eq_factorization _ hp] at hv
    rw [hv, Nat.factorization_eq_zero_of_not_dvd hpe]
    ring

/-- If `e` is fundamental and `(e, 2 q_g) = 1`, then `λ_{(g ⊗ χ_e)^new}(n) = λ_g(n) χ_e(n)` for all
`n ≥ 1`. -/
theorem normalizedHeckeCoeff_primitiveTwist_of_coprime (g : HolomorphicNewform) {e : ℤ}
    (he : IsFundamental e) (hcop : Nat.Coprime e.natAbs (2 * level g)) {n : ℕ} (hn : 1 ≤ n) :
    ((normalizedHeckeCoeff (primitiveTwist g e) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) := by
  have : NeZero e.natAbs := ⟨natAbs_ne_zero_of_isFundamental he⟩
  have hlev := level_primitiveTwist_of_coprime g he hcop
  rw [level, level, primitiveTwist_q g he, sq, ← mul_assoc] at hlev
  refine normalizedHeckeCoeff_eq_of_coeff_eq g _ (k_primitiveTwist g _) e (by omega) ?_
  rw [coe_primitiveTwist_f g he, ← kroneckerCharAbs_natCast he n, ← qExpansion_toNewform]
  exact qExpansion_coeff_tcTwist_of_level_eq g he hlev n

end AnalyticRankExpDecay
