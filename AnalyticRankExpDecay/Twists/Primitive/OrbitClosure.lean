module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NumberTheory.Quadratic.Jacobi
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.Primitive.Existence

/-!
# Closure of the fixed twist orbit

We prove that if `h ∈ ℋ_g` and `δ ∈ 𝒜_g` then `(h ⊗ χ_δ)^new ∈ ℋ_g`.

For `δ₀, δ ∈ 𝒜_g` write `δ₀ = υ₀ ∏_{J₀} p^*`, `δ = υ ∏_J p^*`. Then `δ₀ δ = δ'' s²` with
`δ'' = υ'' ∏_{(J₀ ∪ J) \ (J₀ ∩ J)} p^* ∈ 𝒜_g` (`υ₀ υ = υ'' 4^j`) and `s` a product of `2` and primes
of `J₀ ∩ J`. So `χ_{δ₀}(p) χ_δ(p) = χ_{δ''}(p)` at every prime `p ∤ 2 q_g` (Legendre symbols). The
levels of `h = (g ⊗ χ_{δ₀})^new` and of `(h ⊗ χ_δ)^new` have only primes dividing `2 q_g`
(`level (primitiveTwist g Δ) ∣ q_g (4|Δ|)²`), so `(h ⊗ χ_δ)^new` is a quadratic twist of `g` by
`δ''`, and by uniqueness (`isQuadraticTwist_unique`) it is `(g ⊗ χ_{δ''})^new ∈ ℋ_g`.

## Main results

* `level_primitiveTwist_dvd`: the level of `(g ⊗ χ_Δ)^new` divides `q_g (4|Δ|)²`.
* `prime_dvd_level_primitiveSeed`: every prime dividing `q_{g_δ}` divides `2 q_g`.
* `exists_mem_fixedDiscriminants_mul`: the character table of `𝒜_g`.
* `primitiveTwist_mem_fixedTwistOrbit`: the orbit is closed under primitive twisting.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open AnalyticRankExpDecay

/-- The level of `(g ⊗ χ_Δ)^new` divides `q_g (4|Δ|)²`. -/
theorem level_primitiveTwist_dvd (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    level (primitiveTwist g Δ) ∣ g.q * (4 * Δ.natAbs) * (4 * Δ.natAbs) := by
  let := neZero_modulus hΔ
  rw [primitiveTwist_eq_kroneckerTwistForm g hΔ]
  exact (toNewform g).primitiveTwistLevel_dvd (kroneckerChar Δ) (dvd_mul_right _ _)
    (Dvd.intro_left _ (mul_assoc _ _ _).symm)

/-- A prime dividing the level of `(g ⊗ χ_Δ)^new` divides `2 q_g` or `Δ`. -/
theorem prime_dvd_of_dvd_level_primitiveTwist (g : HolomorphicNewform) {Δ : ℤ} (hΔ : Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (h : p ∣ level (primitiveTwist g Δ)) :
    p ∣ 2 * level g ∨ p ∣ Δ.natAbs := by
  have h' := h.trans (level_primitiveTwist_dvd g hΔ)
  have h4 : p ∣ 4 → p ∣ 2 := fun h4 => hp.dvd_of_dvd_pow (n := 2) (by simpa using h4)
  rcases (Nat.Prime.dvd_mul hp).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl (h2.mul_left 2)
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · exact Or.inl ((h4 h3).mul_right _)
      · exact Or.inr h3
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h3 | h3
    · exact Or.inl ((h4 h3).mul_right _)
    · exact Or.inr h3

/-- A prime in `S_g \ {2}`. -/
theorem prime_of_mem_erase_badPrimes {g : HolomorphicNewform} {p : ℕ}
    (hp : p ∈ (badPrimes g).erase 2) : p.Prime ∧ p ∣ 2 * level g := by
  have hp' : p ∈ (2 * level g).primeFactors := by simpa [badPrimes] using (Finset.mem_erase.mp hp).2
  exact ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1⟩

/-- A prime dividing an element of `𝒜_g` divides `2 q_g`. -/
theorem prime_dvd_of_mem_fixedDiscriminants {g : HolomorphicNewform} {d : ℤ}
    (hd : d ∈ fixedDiscriminants g) {p : ℕ} (hp : p.Prime) (hpd : p ∣ d.natAbs) :
    p ∣ 2 * level g := by
  obtain ⟨⟨u, J⟩, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hu, hJ⟩ := Finset.mem_product.mp hx
  have hJsub : J ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpd' : (p : ℤ) ∣ u * ∏ q ∈ J, primeDiscriminant q := Int.natCast_dvd.mpr hpd
  rcases hpZ.dvd_or_dvd hpd' with h | h
  · have hu' : u = 1 ∨ u = -4 ∨ u = 8 ∨ u = -8 := by simpa using hu
    have hun : u.natAbs ∣ 8 := by rcases hu' with rfl | rfl | rfl | rfl <;> norm_num
    have h8 : p ∣ 8 := (Int.natCast_dvd.mp h).trans hun
    have : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by simpa using h8)
    exact this.mul_right _
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpZ _).mp h
    obtain ⟨hqp, hq2⟩ := prime_of_mem_erase_badPrimes (hJsub hq)
    have : p ∣ q := by simpa using Int.natCast_dvd.mp hpq
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp this]

/-- For `δ ∈ 𝒜_g`, every prime dividing `q_{g_δ}` divides `2 q_g`. -/
theorem prime_dvd_level_primitiveSeed (g : HolomorphicNewform) {d : ℤ}
    (hd : d ∈ fixedDiscriminants g) {p : ℕ} (hp : p.Prime)
    (h : p ∣ level (primitiveSeed g d)) : p ∣ 2 * level g := by
  rcases prime_dvd_of_dvd_level_primitiveTwist g (ne_zero_of_mem_fixedDiscriminants hd) hp h
    with h | h
  · exact h
  · exact prime_dvd_of_mem_fixedDiscriminants hd hp h

/-- The two-primary parts multiply: `υ₀ υ = υ'' 4^j` with `υ'' ∈ {1, -4, 8, -8}`. -/
theorem two_part_mul_eq {u₀ u : ℤ} (hu₀ : u₀ ∈ ({1, -4, 8, -8} : Finset ℤ))
    (hu : u ∈ ({1, -4, 8, -8} : Finset ℤ)) :
    ∃ u'' ∈ ({1, -4, 8, -8} : Finset ℤ), ∃ j : ℕ, u₀ * u = u'' * ((2 : ℤ) ^ j) ^ 2 := by
  have hu₀' : u₀ = 1 ∨ u₀ = -4 ∨ u₀ = 8 ∨ u₀ = -8 := by simpa using hu₀
  have hu' : u = 1 ∨ u = -4 ∨ u = 8 ∨ u = -8 := by simpa using hu
  rcases hu₀' with rfl | rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp, 0, by norm_num⟩
  · exact ⟨-4, by simp, 0, by norm_num⟩
  · exact ⟨8, by simp, 0, by norm_num⟩
  · exact ⟨-8, by simp, 0, by norm_num⟩
  · exact ⟨-4, by simp, 0, by norm_num⟩
  · exact ⟨1, by simp, 2, by norm_num⟩
  · exact ⟨-8, by simp, 1, by norm_num⟩
  · exact ⟨8, by simp, 1, by norm_num⟩
  · exact ⟨8, by simp, 0, by norm_num⟩
  · exact ⟨-8, by simp, 1, by norm_num⟩
  · exact ⟨1, by simp, 3, by norm_num⟩
  · exact ⟨-4, by simp, 2, by norm_num⟩
  · exact ⟨-8, by simp, 0, by norm_num⟩
  · exact ⟨8, by simp, 1, by norm_num⟩
  · exact ⟨-4, by simp, 2, by norm_num⟩
  · exact ⟨1, by simp, 3, by norm_num⟩

/-- `χ_{a s²}(p) = χ_a(p)` at an odd prime `p ∤ s`. -/
theorem quadraticCharacter_mul_sq {a s : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hps : ¬ (p : ℤ) ∣ s) :
    quadraticCharacter (a * s ^ 2) (p : ℤ) = quadraticCharacter a (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quadraticCharacter_prime_eq _ hp, quadraticCharacter_prime_eq _ hp,
    kroneckerLocal_eq_legendreSym _ hp2, kroneckerLocal_eq_legendreSym _ hp2, legendreSym.mul,
    legendreSym.sq_one' p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]), mul_one]

/-- `χ_{ab}(p) = χ_a(p) χ_b(p)` at an odd prime. -/
theorem quadraticCharacter_mul_left_prime (a b : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    quadraticCharacter (a * b) (p : ℤ) = quadraticCharacter a (p : ℤ) * quadraticCharacter b p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quadraticCharacter_prime_eq _ hp, quadraticCharacter_prime_eq _ hp,
    quadraticCharacter_prime_eq _ hp, kroneckerLocal_eq_legendreSym _ hp2,
    kroneckerLocal_eq_legendreSym _ hp2, kroneckerLocal_eq_legendreSym _ hp2, legendreSym.mul]
  push_cast
  rfl

/-- **The character table of `𝒜_g`**: for `δ₀, δ ∈ 𝒜_g` there is `δ'' ∈ 𝒜_g` with
`χ_{δ₀}(p) χ_δ(p) = χ_{δ''}(p)` at every prime `p ∤ 2 q_g`. -/
theorem exists_mem_fixedDiscriminants_mul {g : HolomorphicNewform} {δ₀ δ : ℤ}
    (h₀ : δ₀ ∈ fixedDiscriminants g) (h : δ ∈ fixedDiscriminants g) :
    ∃ δ'' ∈ fixedDiscriminants g, ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * level g →
      quadraticCharacter δ₀ (p : ℤ) * quadraticCharacter δ (p : ℤ) =
        quadraticCharacter δ'' (p : ℤ) := by
  classical
  obtain ⟨⟨u₀, J₀⟩, hx₀, rfl⟩ := Finset.mem_image.mp h₀
  obtain ⟨⟨u, J⟩, hx, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hu₀, hJ₀⟩ := Finset.mem_product.mp hx₀
  obtain ⟨hu, hJ⟩ := Finset.mem_product.mp hx
  have hJ₀s : J₀ ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ₀
  have hJs : J ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ
  obtain ⟨u'', hu'', j, hj⟩ := two_part_mul_eq hu₀ hu
  set K := (J₀ ∪ J) \ (J₀ ∩ J)
  have hK : K ⊆ (badPrimes g).erase 2 :=
    Finset.sdiff_subset.trans (Finset.union_subset hJ₀s hJs)
  refine ⟨u'' * ∏ q ∈ K, primeDiscriminant q,
    Finset.mem_image.mpr ⟨(u'', K), Finset.mem_product.mpr ⟨hu'', Finset.mem_powerset.mpr hK⟩,
      rfl⟩, fun p hp hpg => ?_⟩
  set f := primeDiscriminant
  set s : ℤ := 2 ^ j * ∏ q ∈ J₀ ∩ J, f q
  have hprod : (u₀ * ∏ q ∈ J₀, f q) * (u * ∏ q ∈ J, f q) =
      (u'' * ∏ q ∈ K, f q) * s ^ 2 := by
    have e1 := Finset.prod_union_inter (s₁ := J₀) (s₂ := J) (f := f)
    have e2 := Finset.prod_sdiff (Finset.inter_subset_union (s := J₀) (t := J)) (f := f)
    calc (u₀ * ∏ q ∈ J₀, f q) * (u * ∏ q ∈ J, f q)
        = (u₀ * u) * ((∏ q ∈ J₀, f q) * ∏ q ∈ J, f q) := by ring
      _ = (u'' * ((2 : ℤ) ^ j) ^ 2) * ((∏ q ∈ K, f q) * (∏ q ∈ J₀ ∩ J, f q) *
            ∏ q ∈ J₀ ∩ J, f q) := by rw [hj, ← e1, ← e2]
      _ = (u'' * ∏ q ∈ K, f q) * s ^ 2 := by ring
  have hp2 : p ≠ 2 := fun h2 => hpg (by rw [h2]; exact dvd_mul_right 2 _)
  have hps : ¬ (p : ℤ) ∣ s := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro hd
    rcases hpZ.dvd_or_dvd hd with h2 | h2
    · have : p ∣ 2 ^ j := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpZ _).mp h2
      obtain ⟨hqp, hq2⟩ := prime_of_mem_erase_badPrimes (hJs (Finset.mem_inter.mp hq).2)
      have : p ∣ q := by simpa [f] using Int.natCast_dvd.mp hpq
      rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp this] at hpg
      exact hpg hq2
  rw [← quadraticCharacter_mul_left_prime _ _ hp hp2, hprod, quadraticCharacter_mul_sq hp hp2 hps]

/-- `(g ⊗ χ_Δ)^new` is a quadratic twist of `g` by `Δ ≠ 0`. -/
theorem isQuadraticTwist_primitiveTwist_of_ne_zero (g : HolomorphicNewform) {Δ : ℤ}
    (hΔ : Δ ≠ 0) : IsQuadraticTwist g (primitiveTwist g Δ) Δ := by
  rw [primitiveTwist_eq_kroneckerTwistForm g hΔ]
  exact isQuadraticTwist_kroneckerTwistForm g hΔ

/-- **Closure of the fixed twist orbit** (Atkin–Li): if `h ∈ ℋ_g` and `δ ∈ 𝒜_g` then
`(h ⊗ χ_δ)^new ∈ ℋ_g`. -/
theorem primitiveTwist_mem_fixedTwistOrbit (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g)
    {δ : ℤ} (hδ : δ ∈ fixedDiscriminants g) : primitiveTwist h δ ∈ fixedTwistOrbit g := by
  classical
  obtain ⟨δ₀, hδ₀, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨δ'', hδ'', hχ⟩ := exists_mem_fixedDiscriminants_mul hδ₀ hδ
  refine Finset.mem_image.mpr ⟨δ'', hδ'', ?_⟩
  have h0 := ne_zero_of_mem_fixedDiscriminants hδ₀
  have h1 := ne_zero_of_mem_fixedDiscriminants hδ
  have h2 := ne_zero_of_mem_fixedDiscriminants hδ''
  set H := primitiveTwist g δ₀
  have tw₀ : IsQuadraticTwist g H δ₀ := isQuadraticTwist_primitiveTwist_of_ne_zero g h0
  have tw₁ : IsQuadraticTwist H (primitiveTwist H δ) δ :=
    isQuadraticTwist_primitiveTwist_of_ne_zero H h1
  have tw : IsQuadraticTwist g (primitiveTwist H δ) δ'' := by
    refine ⟨tw₁.1.trans tw₀.1, fun p hp hpd => ?_⟩
    have hpg : ¬ p ∣ 2 * level g := fun hd => hpd ((hd.mul_right _).mul_right _)
    have hpδ₀ : ¬ p ∣ δ₀.natAbs := fun hd => hpg (prime_dvd_of_mem_fixedDiscriminants hδ₀ hp hd)
    have hpδ : ¬ p ∣ δ.natAbs := fun hd => hpg (prime_dvd_of_mem_fixedDiscriminants hδ hp hd)
    have hpH : ¬ p ∣ level H := fun hd => by
      rcases prime_dvd_of_dvd_level_primitiveTwist g h0 hp hd with h | h
      · exact hpg h
      · exact hpδ₀ h
    have hpH' : ¬ p ∣ level (primitiveTwist H δ) :=
      fun hd => hpd ((hd.mul_left _).mul_right _)
    have hc : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr
      (fun h2 => hpg (by rw [h2]; exact dvd_mul_right 2 _))
    have hcg : p.Coprime (level g) := (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hd => hpg (hd.mul_left 2))
    have hnd (a b c : ℕ) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc' : ¬ p ∣ c) : ¬ p ∣ 2 * a * b * c :=
      (Nat.Prime.coprime_iff_not_dvd hp).mp
        (((hc.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha)).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb)).mul_right
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc'))
    rw [tw₁.2 p hp (hnd _ _ _ hpH hpH' hpδ), tw₀.2 p hp (hnd _ _ _
      (fun hd => hpg (hd.mul_left 2)) hpH hpδ₀), mul_assoc, hχ p hp hpg]
  exact isQuadraticTwist_unique h2 tw (isQuadraticTwist_primitiveTwist_of_ne_zero g h2)

/-- Primes outside `S_g` do not divide the level of a member of `ℋ_g`. -/
theorem not_dvd_level_of_mem_orbit {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {p : ℕ} (hp : p.Prime) (hpS : p ∉ badPrimes g) :
    ¬ p ∣ level h := by
  classical
  intro hpd
  unfold fixedTwistOrbit at hh
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hh
  have := prime_dvd_level_primitiveSeed g hd hp hpd
  apply hpS
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  exact ⟨hp, this, by have := g.level_ne_zero; omega⟩

end AnalyticRankExpDecay
