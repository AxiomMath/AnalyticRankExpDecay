module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.Primitive.Existence
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# Associativity of primitive twists

For the fixed-ramification split `Δ = δ e` of a fundamental discriminant (`δ ∈ 𝒜_g`, `e` an odd
fundamental discriminant coprime to `2 q_g`), twisting the seed `g_δ = (g ⊗ χ_δ)^new` by `χ_e`
gives the primitive twist of `g` by `χ_Δ`. Both sides are newforms with the same eigenvalues at
the primes not dividing `2 q_g Δ` (the character identity `χ_Δ = χ_δ χ_e` of
`quadraticCharacter_mul_of_bad_decomposition`), so they agree by the uniqueness of the primitive
twist (`existsUnique_isQuadraticTwist`).

## Main results

* `isFundamental_mem_fixedDiscriminants`: the elements of `𝒜_g` are fundamental discriminants.
* `primitiveTwist_primitiveSeed_eq_primitiveTwist`: `(g_δ ⊗ χ_e)^new = (g ⊗ χ_{δe})^new`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

private lemma primeDiscriminant_ne_zero {p : ℕ} (hp : p.Prime) : primeDiscriminant p ≠ 0 := by
  intro hzero
  have hp0 : p = 0 := by
    simpa [primeDiscriminant_natAbs] using congrArg Int.natAbs hzero
  exact hp.ne_zero hp0

/-- Every element of the set of fixed discriminants is a fundamental discriminant. -/
lemma isFundamental_mem_fixedDiscriminants {g : HolomorphicNewform} {delta : ℤ}
    (hδ : delta ∈ fixedDiscriminants g) : IsFundamental delta := by
  rcases (Finset.mem_image.mp hδ) with ⟨x, hx, hxdef⟩
  rcases (Finset.mem_product.mp hx) with ⟨hups, hJ⟩
  rcases x with ⟨ups, J⟩
  have hJsub : J ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ
  have hups_mem : ups ∈ ({1, -4, 8, -8} : Finset ℤ) := hups
  have hJodd : ∀ p ∈ J, Odd p := by
    intro p hp
    exact (prime_odd_of_mem_erase_badPrimes (g := g) (hJsub hp)).1
  have hJprime : ∀ p ∈ J, p.Prime := by
    intro p hp
    exact (prime_odd_of_mem_erase_badPrimes (g := g) (hJsub hp)).2
  let t : ℤ := ∏ p ∈ J, primeDiscriminant p
  have hdelta_def : delta = ups * t := by simpa [t] using hxdef.symm
  have ht_ne : t ≠ 0 := by
    dsimp [t]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => primeDiscriminant_ne_zero (hJprime p hp))
  have ht_sqfree : Squarefree t := by
    dsimp [t]
    apply Int.squarefree_natAbs.mp
    rw [prod_primeDiscriminant_natAbs]
    have hJcop : (J : Set ℕ).Pairwise (Function.onFun IsRelPrime (fun p : ℕ => p)) := by
      intro p hp q hq hpq
      apply Nat.coprime_iff_isRelPrime.mp
      apply (hJprime p hp).coprime_iff_not_dvd.mpr
      intro hd
      exact hpq (((hJprime q hq).eq_one_or_self_of_dvd p hd).resolve_left (hJprime p hp).ne_one)
    exact Finset.squarefree_prod_of_pairwise_isCoprime hJcop (fun p hp => (hJprime p hp).squarefree)
  have ht_mod : t % 4 = 1 := by
    dsimp [t]
    exact prod_primeDiscriminant_mod_four J hJodd
  have htAbs : Squarefree t.natAbs := Int.squarefree_natAbs.mpr ht_sqfree
  have h2notdvd_t : ¬ (2 : ℤ) ∣ t := by
    intro h
    have hmod0 : t % 2 = 0 := Int.emod_eq_zero_of_dvd h
    have hmod1 : t % 2 = 1 := Int.odd_iff.mp (odd_of_mod_four_one ht_mod)
    omega
  have hcop_2_t : Nat.Coprime 2 t.natAbs := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    have h2int : (2 : ℤ) ∣ (t.natAbs : ℤ) := Int.ofNat_dvd.mpr h2
    have h2t : (2 : ℤ) ∣ t := by
      rw [← Int.sign_mul_natAbs t]
      simpa [mul_comm] using (dvd_mul_of_dvd_right h2int t.sign)
    exact h2notdvd_t h2t
  have hsq_2t : Squarefree (2 * t) := by
    apply Int.squarefree_natAbs.mp
    have hcast : (2 * t).natAbs = 2 * t.natAbs := by simp [Int.natAbs_mul]
    rw [hcast]
    rw [Nat.squarefree_mul hcop_2_t]
    exact ⟨Nat.prime_two.squarefree, htAbs⟩
  have hsq_neg2t : Squarefree (-2 * t) := by
    apply Int.squarefree_natAbs.mp
    have hcast : (-2 * t).natAbs = 2 * t.natAbs := by simp [Int.natAbs_mul]
    rw [hcast]
    rw [Nat.squarefree_mul hcop_2_t]
    exact ⟨Nat.prime_two.squarefree, htAbs⟩
  have hfund : IsFundamental (ups * t) := by
    have hu4 : ups = 1 ∨ ups = -4 ∨ ups = 8 ∨ ups = -8 := by simpa using hups_mem
    rcases hu4 with rfl | rfl | rfl | rfl
    · simp only [one_mul]
      exact fundamental_of_squarefree_mod_four ht_sqfree ht_mod
    · refine Or.inr ⟨-t, ?_, ?_, ?_, ?_⟩
      · intro h
        exact ht_ne (by nlinarith)
      · exact Int.squarefree_natAbs.mp (by simpa using htAbs)
      · omega
      · ring
    · refine Or.inr ⟨2 * t, ?_, ?_, ?_, ?_⟩
      · intro h
        exact ht_ne (by nlinarith)
      · exact hsq_2t
      · omega
      · ring
    · refine Or.inr ⟨-2 * t, ?_, ?_, ?_, ?_⟩
      · intro h
        exact ht_ne (by nlinarith)
      · exact hsq_neg2t
      · omega
      · ring
  rw [hdelta_def]
  exact hfund

/-- Associativity of primitive twists: for `Δ = δ e` in the fixed-ramification split
(`δ ∈ 𝒜_g`, `e` an odd fundamental discriminant with `(e, 2 q_g) = 1`, `Δ` fundamental),
`(g_δ ⊗ χ_e)^new = (g ⊗ χ_Δ)^new`, where `g_δ = (g ⊗ χ_δ)^new` is the seed `primitiveSeed g δ`. -/
theorem primitiveTwist_primitiveSeed_eq_primitiveTwist
    (g : HolomorphicNewform) {delta e : ℤ} (hdelta : delta ∈ fixedDiscriminants g)
    (he : IsFundamental e)
    (hD : IsFundamental (delta * e)) :
    primitiveTwist (primitiveSeed g delta) e = primitiveTwist g (delta * e) := by
  classical
  let a : HolomorphicNewform := primitiveTwist (primitiveSeed g delta) e
  change a = primitiveTwist g (delta * e)
  have hδfund : IsFundamental delta := isFundamental_mem_fixedDiscriminants hdelta
  -- the two primitive twists used below
  have hδtwist : IsQuadraticTwist g (primitiveTwist g delta) delta := by
    have hEUδ := existsUnique_isQuadraticTwist g delta hδfund
    have hδexists : ∃ h, IsQuadraticTwist g h delta := ⟨hEUδ.choose, hEUδ.choose_spec.1⟩
    rw [primitiveTwist, dite_eq_left hδexists]
    exact hδexists.choose_spec
  have he_twist : IsQuadraticTwist (primitiveTwist g delta) a e := by
    have hEUe := existsUnique_isQuadraticTwist (primitiveTwist g delta) e he
    have he_exists : ∃ h, IsQuadraticTwist (primitiveTwist g delta) h e :=
      ⟨hEUe.choose, hEUe.choose_spec.1⟩
    unfold a
    change IsQuadraticTwist (primitiveTwist g delta)
      (if h : ∃ g', IsQuadraticTwist (primitiveTwist g delta) g' e then h.choose
        else primitiveTwist g delta) e
    rw [dite_eq_left he_exists]
    exact he_exists.choose_spec
  -- `a` is the primitive twist of `g` by `delta * e`
  have ha : IsQuadraticTwist g a (delta * e) := by
    constructor
    · exact he_twist.1.trans hδtwist.1
    · intro p hp hpex
      have hpex' : ¬ p ∣ 2 * level g * level a * (delta.natAbs * e.natAbs) := by
        simpa [Int.natAbs_mul, mul_assoc, mul_left_comm, mul_comm] using hpex
      have hnot2qg : ¬ p ∣ 2 * level g := by
        intro h
        exact hpex' (dvd_trans h ⟨level a * (delta.natAbs * e.natAbs), by ring⟩)
      have hnot2 : ¬ p ∣ 2 := by
        intro h
        exact hnot2qg (dvd_trans h (dvd_mul_right 2 (level g)))
      have hnotqa : ¬ p ∣ level a := by
        intro h
        exact hpex' (dvd_trans h ⟨2 * level g * (delta.natAbs * e.natAbs), by ring⟩)
      have hnotδ : ¬ p ∣ delta.natAbs := by
        intro h
        exact hpex' (dvd_trans h ⟨2 * level g * level a * e.natAbs, by ring⟩)
      have hnote : ¬ p ∣ e.natAbs := by
        intro h
        exact hpex' (dvd_trans h ⟨2 * level g * level a * delta.natAbs, by ring⟩)
      have hp_notseed : ¬ p ∣ level (primitiveTwist g delta) := by
        intro hps
        have hps_seed : p ∣ level (primitiveSeed g delta) := by simpa [primitiveSeed] using hps
        exact hnot2qg (prime_dvd_level_primitiveSeed g hdelta hp hps_seed)
      have hed : ¬ p ∣ 2 * level (primitiveTwist g delta) * level a * e.natAbs := by
        intro h
        rcases (Nat.Prime.dvd_mul hp).mp h with h2prod | hpe
        · rcases (Nat.Prime.dvd_mul hp).mp h2prod with hp2ptw | hqalv
          · rcases (Nat.Prime.dvd_mul hp).mp hp2ptw with hp2 | hpseed
            · exact hnot2 hp2
            · exact hp_notseed hpseed
          · exact hnotqa hqalv
        · exact hnote hpe
      have hδd : ¬ p ∣ 2 * level g * level (primitiveTwist g delta) * delta.natAbs := by
        intro h
        rcases (Nat.Prime.dvd_mul hp).mp h with h2prod | hpd
        · rcases (Nat.Prime.dvd_mul hp).mp h2prod with hp2qg | hpseed
          · exact hnot2qg hp2qg
          · exact hp_notseed hpseed
        · exact hnotδ hpd
      calc
        ((normalizedHeckeCoeff a p : ℝ) : ℂ)
            = ((normalizedHeckeCoeff (primitiveTwist g delta) p : ℝ) : ℂ) *
                quadraticCharacter e (p : ℤ)
            := he_twist.2 p hp hed
        _ = ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter delta (p : ℤ) *
                quadraticCharacter e (p : ℤ)
            := by rw [hδtwist.2 p hp hδd]
        _ = ((normalizedHeckeCoeff g p : ℝ) : ℂ) *
                (quadraticCharacter delta (p : ℤ) * quadraticCharacter e (p : ℤ))
            := by ring
        _ = ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter (delta * e) (p : ℤ) := by
          rw [quadraticCharacter_mul_of_bad_decomposition g hdelta he (p : ℤ)]
  -- uniqueness of the primitive twist of `g` by `delta * e`
  have hEU : ∃! h : HolomorphicNewform, IsQuadraticTwist g h (delta * e) :=
    existsUnique_isQuadraticTwist g (delta * e) hD
  have hEUexists : ∃ h, IsQuadraticTwist g h (delta * e) := ⟨hEU.choose, hEU.choose_spec.1⟩
  rw [primitiveTwist, dite_eq_left hEUexists]
  exact (hEU.choose_spec.2 a ha).trans
    (hEU.choose_spec.2 hEUexists.choose hEUexists.choose_spec).symm


end AnalyticRankExpDecay

end
