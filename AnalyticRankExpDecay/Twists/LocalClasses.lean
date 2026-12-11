module

public import AnalyticRankExpDecay.Twists.Defs

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.Twists.Discriminants
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The class modulus, the fixed-ramification split and local classes

Arithmetic of the class modulus `Q_g = 8 ∏_{p ∣ q_g, p > 2} p`: its prime divisors are those of
`2 q_g`, and coprimality with `Q_g` is coprimality with `2 q_g`. Every fundamental discriminant
`Δ` splits uniquely as `Δ = δ e` with `δ ∈ 𝒜_g` and `e` an odd fundamental discriminant coprime
to `2 q_g`, and these `e` are covered by the local classes `𝒞_{g,s,a}`. On a local class the
values `χ_Δ(p)` at the primes `p ∣ Q_g` are constant.

## Main results

* `coprime_classModulus_iff`: `(n, Q_g) = 1 ↔ (n, 2 q_g) = 1`.
* `fundamental_bad_decomposition`: the unique fixed-ramification split `Δ = δ e`.
* `iUnion_localClass_eq`: the local classes cover the odd fundamental discriminants coprime to
  `2 q_g`.
* `quadraticCharacter_eq_of_modEq`: `χ_Δ(p) = χ_{Δ'}(p)` for `Δ ≡ Δ' (mod Q)` and `p ∣ Q`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The class modulus and coprimality -/

/-- `8` divides the class modulus `Q_g`. -/
lemma eight_dvd_classModulus (g : HolomorphicNewform) : 8 ∣ classModulus g := by
  unfold classModulus
  exact dvd_mul_right 8 (∏ p ∈ (level g).primeFactors.filter (2 < ·), p)

/-- `2` divides the class modulus `Q_g`. -/
lemma two_dvd_classModulus (g : HolomorphicNewform) : 2 ∣ classModulus g := by
  unfold classModulus
  exact dvd_trans (by decide : 2 ∣ 8)
    (dvd_mul_right 8 (∏ p ∈ (level g).primeFactors.filter (2 < ·), p))

/-- `4` divides the class modulus `Q_g`. -/
lemma four_dvd_classModulus (g : HolomorphicNewform) : 4 ∣ classModulus g := by
  unfold classModulus
  exact dvd_trans (by decide : 4 ∣ 8)
    (dvd_mul_right 8 (∏ p ∈ (level g).primeFactors.filter (2 < ·), p))

/-- Every prime divisor of the class modulus `Q_g` divides `2 q_g`. -/
lemma prime_dvd_level_of_dvd_classModulus {g : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpQ : p ∣ classModulus g) : p ∣ 2 * level g := by
  unfold classModulus at hpQ
  rcases (Nat.Prime.dvd_mul hp).mp hpQ with h8 | hprod
  · have hp2eq : p = 2 := by
      have hp2 : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow (p := p) (m := 2) (n := 3) hp
        (by simpa using h8)
      have hle : p ≤ 2 := Nat.le_of_dvd (m := p) (n := 2) (by decide : 0 < 2) hp2
      have hpge : 2 ≤ p := hp.two_le
      omega
    subst p
    exact ⟨level g, by ring⟩
  · rcases (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) (fun q : ℕ => q)).mp hprod with
      ⟨q, hq, hpq⟩
    have hqmem : q ∈ (level g).primeFactors := (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
    have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    have hqlevel : q ∣ level g := (Nat.mem_primeFactors.mp hqmem).2.1
    rw [hpq_eq]
    exact hqlevel.trans (dvd_mul_left (level g) 2)

/-- Every prime divisor of `2 q_g` divides the class modulus `Q_g`. -/
lemma prime_dvd_classModulus_of_dvd_level {g : HolomorphicNewform} {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ 2 * level g) : p ∣ classModulus g := by
  by_cases hp2 : p = 2
  · subst p
    unfold classModulus
    exact dvd_trans (by decide : 2 ∣ 8)
      (dvd_mul_right 8 (∏ p ∈ (level g).primeFactors.filter (2 < ·), p))
  · have hplevel : p ∣ level g := by
      rcases (Nat.Prime.dvd_mul hp).mp hpq with h | h
      · exfalso
        apply hp2
        have hle : p ≤ 2 := Nat.le_of_dvd (m := p) (n := 2) (by decide : 0 < 2) h
        have hpge : 2 ≤ p := hp.two_le
        omega
      · exact h
    have hpodd : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hlevel_ne : level g ≠ 0 := by
      unfold level
      exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) g.one_le_q)
    have hmem : p ∈ (level g).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, hplevel, hlevel_ne⟩
    have hmem' : p ∈ (level g).primeFactors.filter (2 < ·) :=
      Finset.mem_filter.mpr ⟨hmem, hpodd⟩
    have hpdvd : p ∣ ∏ q ∈ (level g).primeFactors.filter (2 < ·), q :=
      Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem'
    unfold classModulus
    exact hpdvd.trans (dvd_mul_left (∏ q ∈ (level g).primeFactors.filter (2 < ·), q) 8)

/-- Coprimality with the class modulus `Q_g` is equivalent to coprimality with `2 q_g`. -/
lemma coprime_classModulus_iff {g : HolomorphicNewform} {m : ℕ} :
    Nat.Coprime m (classModulus g) ↔ Nat.Coprime m (2 * level g) := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkm hk2
    have hkQ : k ∣ classModulus g := prime_dvd_classModulus_of_dvd_level hk hk2
    have hkg : k ∣ m.gcd (classModulus g) := Nat.dvd_gcd hkm hkQ
    have hg : m.gcd (classModulus g) = 1 := h
    have hk1 : k ∣ 1 := by simpa [hg] using hkg
    exact hk.ne_one (Nat.dvd_one.mp hk1)
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkm hk2
    have hkQ : k ∣ 2 * level g := prime_dvd_level_of_dvd_classModulus hk hk2
    have hkg : k ∣ m.gcd (2 * level g) := Nat.dvd_gcd hkm hkQ
    have hg : m.gcd (2 * level g) = 1 := h
    have hk1 : k ∣ 1 := by simpa [hg] using hkg
    exact hk.ne_one (Nat.dvd_one.mp hk1)

/-- `IsCoprime` on the integers agrees with `Nat.Coprime` of the absolute values. -/
lemma isCoprime_int_iff_natAbs {a : ℤ} {n : ℕ} :
    IsCoprime a (n : ℤ) ↔ Nat.Coprime a.natAbs n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  rfl

/-- If `r ≡ a (mod Q)` and `a` is a unit modulo `Q`, then `r` is a unit modulo `Q`. -/
lemma isCoprime_of_modEq {a r : ℤ} {Q : ℕ} (hcop : IsCoprime a (Q : ℤ))
    (hr : r ≡ a [ZMOD (Q : ℤ)]) : IsCoprime r (Q : ℤ) := by
  rcases hcop with ⟨x, y, hxy⟩
  rcases (Int.ModEq.dvd hr) with ⟨c, hc⟩
  refine ⟨x, x * c + y, ?_⟩
  have ha : a = r + (Q : ℤ) * c := by omega
  have hgoal : x * r + (x * c + y) * (Q : ℤ) = x * a + y * (Q : ℤ) := by
    rw [ha]
    ring
  rw [hgoal]
  exact hxy

/-- If `r ≡ a (mod Q)` and `a` is a unit modulo `Q`, then `(r, Q) = 1`. -/
lemma coprime_natAbs_of_modEq {a r : ℤ} {Q : ℕ} (hcop : IsCoprime a (Q : ℤ))
    (hr : r ≡ a [ZMOD (Q : ℤ)]) : Nat.Coprime r.natAbs Q := by
  rw [← isCoprime_int_iff_natAbs]
  exact isCoprime_of_modEq hcop hr

/-- A number coprime to a positive multiple of `2` is odd. -/
lemma odd_of_coprime {r Q : ℕ} (h : Nat.Coprime r Q) (h2 : 2 ∣ Q) : Odd r := by
  have h2r : ¬ 2 ∣ r := by
    intro h2r
    have hg : 2 ∣ r.gcd Q := Nat.dvd_gcd h2r h2
    have hg1 : r.gcd Q = 1 := h
    have h21 : 2 ∣ 1 := by
      rw [hg1] at hg
      exact hg
    exact (by decide : ¬ 2 ∣ 1) h21
  rw [Nat.odd_iff]
  have hlt : r % 2 < 2 := Nat.mod_lt r (by decide : 0 < 2)
  by_contra h
  have : r % 2 = 0 := by omega
  exact h2r (Nat.dvd_of_mod_eq_zero this)

/-- Every prime factor of the absolute value of an odd integer is odd. -/
lemma odd_of_mem_primeFactors_of_odd {e : ℤ} (ho : Odd e) {p : ℕ}
    (hp : p ∈ e.natAbs.primeFactors) : Odd p := by
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpdvd : p ∣ e.natAbs := (Nat.mem_primeFactors.mp hp).2.1
  have hoddAbs : Odd e.natAbs := by simpa using ho.natAbs
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    have h2dvd : 2 ∣ e.natAbs := by simpa [hp2] using hpdvd
    have h0 : e.natAbs % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    have h1 : e.natAbs % 2 = 1 := Nat.odd_iff.mp hoddAbs
    omega
  rw [Nat.odd_iff]
  have hlt : p % 2 < 2 := Nat.mod_lt p (by decide : 0 < 2)
  by_contra h
  have hp0 : p % 2 = 0 := by omega
  have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp0
  have hp2eq : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpprime).mp h2p |>.symm
  exact hp_ne_two hp2eq

/-- The elements of `S_g \ {2}` are odd primes. -/
lemma prime_odd_of_mem_erase_badPrimes {g : HolomorphicNewform} {p : ℕ}
    (hp : p ∈ (badPrimes g).erase 2) : Odd p ∧ p.Prime := by
  have hp_bad : p ∈ badPrimes g := (Finset.mem_erase.mp hp).2
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hp_bad' : p ∈ (2 * level g).primeFactors := by simpa [badPrimes] using hp_bad
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp_bad').1
  constructor
  · rw [Nat.odd_iff]
    have hlt : p % 2 < 2 := Nat.mod_lt p (by decide : 0 < 2)
    by_contra h
    have hp0 : p % 2 = 0 := by omega
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp0
    have hp2eq : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpprime).mp h2p |>.symm
    exact hp_ne2 hp2eq
  · exact hpprime

/-- Elements of `𝒜_g` are nonzero. -/
theorem ne_zero_of_mem_fixedDiscriminants {g : HolomorphicNewform} {d : ℤ}
    (hd : d ∈ fixedDiscriminants g) : d ≠ 0 := by
  obtain ⟨⟨u, J⟩, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hu, hJ⟩ := Finset.mem_product.mp hx
  have hJsub : J ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ
  have hu0 : u ≠ 0 := by
    have hu' : u = 1 ∨ u = -4 ∨ u = 8 ∨ u = -8 := by simpa using hu
    rcases hu' with rfl | rfl | rfl | rfl <;> norm_num
  refine mul_ne_zero hu0 (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
  have hq0 := (prime_odd_of_mem_erase_badPrimes (hJsub hq)).2.ne_zero
  intro h
  have := congrArg Int.natAbs h
  rw [primeDiscriminant_natAbs] at this
  exact hq0 (by simpa using this)

/-! ### The unique fixed-ramification split -/

/-- Every fundamental `Δ` has a unique representation `Δ = δ e` with `δ ∈ 𝒜_g`, `e` an odd
fundamental discriminant, and `(e, 2 q_g) = 1`. -/
theorem fundamental_bad_decomposition (g : HolomorphicNewform) {Delta : ℤ}
    (hD : IsFundamental Delta) :
    ∃! x : ℤ × ℤ, x.1 ∈ fixedDiscriminants g ∧ IsFundamental x.2 ∧ Odd x.2 ∧
      Nat.Coprime x.2.natAbs (2 * level g) ∧ Delta = x.1 * x.2 := by
  obtain ⟨ups, e, hups, he, ho, hDelta⟩ := hD.exists_two_part
  let P : Finset ℕ := e.natAbs.primeFactors
  let J : Finset ℕ := P.filter (fun p => p ∣ 2 * level g)
  let K : Finset ℕ := P.filter (fun p => ¬ p ∣ 2 * level g)
  let d : ℤ := ∏ p ∈ J, primeDiscriminant p
  let e₀ : ℤ := ∏ p ∈ K, primeDiscriminant p
  let delta : ℤ := ups * d
  have he_prod : e = ∏ p ∈ P, primeDiscriminant p := by
    simpa [P] using eq_prod_primeDiscriminant he ho
  have hsplit : (∏ p ∈ J, primeDiscriminant p) * (∏ p ∈ K, primeDiscriminant p)
      = ∏ p ∈ P, primeDiscriminant p := by
    simpa [J, K, P] using
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ 2 * level g)
        (fun p => primeDiscriminant p))
  have hDelta' : Delta = delta * e₀ := by
    dsimp [delta, e₀, d]
    rw [hDelta, he_prod, ← hsplit]
    ring
  have hsqe_natAbs : Squarefree e.natAbs :=
    Int.squarefree_natAbs.mpr (he.squarefree_of_odd ho)
  have hdelta_mem : delta ∈ fixedDiscriminants g := by
    unfold fixedDiscriminants
    refine Finset.mem_image.mpr ⟨(ups, J), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨hups, ?_⟩
      exact Finset.mem_powerset.mpr (by
        intro p hp
        have hpJ : p ∈ P := (Finset.mem_filter.mp hp).1
        have hpdvd : p ∣ 2 * level g := (Finset.mem_filter.mp hp).2
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hpJ).1
        have hlevel_ne : 2 * level g ≠ 0 := by
          have hpos : 0 < 2 * level g := by
            have hlev : 0 < level g := by
              unfold level
              exact lt_of_lt_of_le (by decide : 0 < 1) g.one_le_q
            omega
          exact ne_of_gt hpos
        have hp_bad : p ∈ badPrimes g := by
          unfold badPrimes
          exact Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hlevel_ne⟩
        have hp_ne_two : p ≠ 2 := by
          intro hp2eq
          have hoddAbs : Odd e.natAbs := by simpa using ho.natAbs
          have hpdvd_e : p ∣ e.natAbs := (Nat.mem_primeFactors.mp hpJ).2.1
          have h2dvd : 2 ∣ e.natAbs := by simpa [hp2eq] using hpdvd_e
          have h0 : e.natAbs % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
          have h1 : e.natAbs % 2 = 1 := Nat.odd_iff.mp hoddAbs
          omega
        exact Finset.mem_erase.mpr ⟨hp_ne_two, hp_bad⟩)
    · rfl
  have he0_4 : e₀ % 4 = 1 := by
    dsimp [e₀]
    apply prod_primeDiscriminant_mod_four
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    exact odd_of_mem_primeFactors_of_odd ho hpP
  have he0_odd : Odd e₀ := odd_of_mod_four_one he0_4
  have he0_fund : IsFundamental e₀ := fundamental_of_squarefree_mod_four (by
    -- `e₀` is squarefree because `|e₀| = ∏_{p ∈ K} p` divides the squarefree `|e|`
    have hK_dvd : (∏ p ∈ K, p) ∣ e.natAbs := by
      refine ⟨∏ p ∈ J, p, ?_⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsqe_natAbs]
      rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ 2 * level g)
        (fun p : ℕ => p)]
      ring
    have hsq_K : Squarefree (∏ p ∈ K, p) := Squarefree.squarefree_of_dvd hK_dvd hsqe_natAbs
    apply Int.squarefree_natAbs.mp
    change Squarefree (∏ p ∈ K, primeDiscriminant p).natAbs
    rw [prod_primeDiscriminant_natAbs]
    exact hsq_K) he0_4
  have he0_cop : Nat.Coprime e₀.natAbs (2 * level g) := by
    dsimp [e₀]
    rw [prod_primeDiscriminant_natAbs]
    apply Nat.Coprime.prod_left
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hpP).1
    exact (Nat.Prime.coprime_iff_not_dvd hpprime).mpr (Finset.mem_filter.mp hp).2
  refine ⟨(delta, e₀), ?_, ?_⟩
  · exact ⟨hdelta_mem, he0_fund, he0_odd, he0_cop, hDelta'⟩
  · rintro ⟨delta', e'⟩ ⟨hdelta'_mem, he', ho', hcop', hDelta''⟩
    rcases (Finset.mem_image.mp hdelta'_mem) with ⟨x, hx, hxdef⟩
    rcases (Finset.mem_product.mp hx) with ⟨hups', hJ'⟩
    have hJ'sub : x.2 ⊆ (badPrimes g).erase 2 := Finset.mem_powerset.mp hJ'
    let ups' : ℤ := x.1
    let J' : Finset ℕ := x.2
    let d' : ℤ := ∏ p ∈ J', primeDiscriminant p
    have hdelta'_def : delta' = ups' * d' := by
      dsimp [ups', J', d']
      exact hxdef.symm
    have hJ'_prime : ∀ p ∈ J', p.Prime := by
      intro p hp
      have hp_bad' : p ∈ (2 * level g).primeFactors := by
        simpa [badPrimes] using (Finset.mem_erase.mp (hJ'sub hp)).2
      exact (Nat.mem_primeFactors.mp hp_bad').1
    have hd'_4 : d' % 4 = 1 := by
      dsimp [d']
      apply prod_primeDiscriminant_mod_four
      intro p hp
      exact (prime_odd_of_mem_erase_badPrimes (hJ'sub hp)).1
    have he''_4 : (d' * e') % 4 = 1 := by
      rw [Int.mul_emod, hd'_4, he'.mod_four_of_odd ho']
      norm_num
    have hDelta2 : Delta = ups' * (d' * e') := by
      rw [hDelta'']
      rw [← hxdef]
      change (x.1 * ∏ p ∈ x.2, primeDiscriminant p) * e' = ups' * (d' * e')
      dsimp [ups', J', d']
      ring
    have hEq : ups * e = ups' * (d' * e') := hDelta.symm.trans hDelta2
    have hpair := two_part_unique hups hups' (he.mod_four_of_odd ho) he''_4 hEq
    have hups_eq : ups = ups' := congrArg Prod.fst hpair
    have he_eq : e = d' * e' := congrArg Prod.snd hpair
    have hJ'_dvd2 : ∀ p ∈ J', p ∣ 2 * level g := by
      intro p hp
      have hp_bad' : p ∈ (2 * level g).primeFactors := by
        simpa [badPrimes] using (Finset.mem_erase.mp (hJ'sub hp)).2
      exact (Nat.mem_primeFactors.mp hp_bad').2.1
    have hJ'_sub_J : J' ⊆ J := by
      intro p hpJ'
      have hpdvd2 : p ∣ 2 * level g := hJ'_dvd2 p hpJ'
      have hpprime : p.Prime := hJ'_prime p hpJ'
      have hpdvd_d' : p ∣ d'.natAbs := by
        dsimp [d']
        rw [prod_primeDiscriminant_natAbs]
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpJ'
      have hnatAbs : e.natAbs = d'.natAbs * e'.natAbs := by
        rw [he_eq, Int.natAbs_mul]
      have hpdvd_e : p ∣ e.natAbs := by
        rw [hnatAbs]
        exact (dvd_mul_of_dvd_right hpdvd_d' e'.natAbs).trans (by rw [mul_comm])
      have hpP : p ∈ P := by
        dsimp [P]
        exact Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd_e, (by
          exact ne_of_gt (Int.natAbs_pos.mpr he.ne_zero))⟩
      exact Finset.mem_filter.mpr ⟨hpP, hpdvd2⟩
    have hJ_sub_J' : J ⊆ J' := by
      intro p hpJ
      have hpP : p ∈ P := (Finset.mem_filter.mp hpJ).1
      have hpdvd2 : p ∣ 2 * level g := (Finset.mem_filter.mp hpJ).2
      have hpprime : p.Prime := (Nat.mem_primeFactors.mp hpP).1
      have hpdvd_e : p ∣ e.natAbs := (Nat.mem_primeFactors.mp hpP).2.1
      have hnatAbs : e.natAbs = d'.natAbs * e'.natAbs := by
        rw [he_eq, Int.natAbs_mul]
      have hcases : p ∣ d'.natAbs ∨ p ∣ e'.natAbs := by
        rw [hnatAbs] at hpdvd_e
        exact (Nat.Prime.dvd_mul hpprime).mp hpdvd_e
      rcases hcases with hpd' | hpe'
      · dsimp [d'] at hpd'
        rw [prod_primeDiscriminant_natAbs] at hpd'
        rcases (Prime.dvd_finsetProd_iff (Nat.Prime.prime hpprime) (fun q : ℕ => q)).mp hpd' with
          ⟨q, hq, hpq⟩
        have hqprime : q.Prime := hJ'_prime q hq
        have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
        simpa [hpq_eq] using hq
      · exfalso
        have hg : p ∣ e'.natAbs.gcd (2 * level g) := Nat.dvd_gcd hpe' hpdvd2
        have hg1 : e'.natAbs.gcd (2 * level g) = 1 := hcop'
        have hp1 : p ∣ 1 := by simpa [hg1] using hg
        exact hpprime.ne_one (Nat.dvd_one.mp hp1)
    have hJ'_eq_J : J' = J := Finset.Subset.antisymm hJ'_sub_J hJ_sub_J'
    have he'_eq : e' = e₀ := by
      have he_eq_de0 : e = (∏ p ∈ J, primeDiscriminant p) * e₀ := by
        dsimp [e₀]
        exact he_prod.trans hsplit.symm
      have hprod_eq : (∏ p ∈ J', primeDiscriminant p) * e' =
          (∏ p ∈ J', primeDiscriminant p) * e₀ := by
        rw [he_eq.symm]
        rw [hJ'_eq_J]
        rw [he_eq_de0.symm]
      have hprod_ne : (∏ p ∈ J', primeDiscriminant p) ≠ 0 := by
        exact Finset.prod_ne_zero_iff.mpr (fun p hp => by
          intro hz
          have hp0 : p = 0 := by simpa [primeDiscriminant_natAbs] using congrArg Int.natAbs hz
          exact (hJ'_prime p hp).ne_zero hp0)
      exact mul_left_cancel₀ hprod_ne hprod_eq
    have hdelta'_eq : delta' = delta := by
      rw [hdelta'_def]
      change ups' * (∏ p ∈ J', primeDiscriminant p) = delta
      rw [hJ'_eq_J]
      change ups' * (∏ p ∈ J, primeDiscriminant p) = ups * (∏ p ∈ J, primeDiscriminant p)
      rw [hups_eq]
    exact Prod.ext hdelta'_eq he'_eq

/-! ### Local classes cover the odd coprime discriminants -/

/-- The union of the classes `𝒞_{g,s,a}`, over `s ∈ {-1, 1}` and integers `a` that are units
modulo `Q_g` (representing the residue class `a mod Q_g`) with `s a ≡ 1 (mod 4)`, is exactly the
set of odd fundamental `e` coprime to `2 q_g`. -/
theorem iUnion_localClass_eq (g : HolomorphicNewform) :
    (⋃ s ∈ ({-1, 1} : Set ℤ), ⋃ a ∈ {a : ℤ | IsCoprime a (classModulus g : ℤ) ∧ s * a ≡ 1 [ZMOD 4]},
        localClass g s a) =
      {e : ℤ | IsFundamental e ∧ Odd e ∧ Nat.Coprime e.natAbs (2 * level g)} := by
  ext e
  constructor
  · intro he
    rw [Set.mem_iUnion₂] at he
    rcases he with ⟨s, hs, he'⟩
    rw [Set.mem_iUnion₂] at he'
    rcases he' with ⟨a, ha, hea⟩
    rcases ha with ⟨hcop_a, hsa⟩
    rcases hea with ⟨r, hr_pos, hsq_r, hr_eq, he_r⟩
    have hscases : s = -1 ∨ s = 1 := by simpa using hs
    have hcop_rQ : Nat.Coprime r (classModulus g) := by
      have hcop_r : Nat.Coprime (r : ℤ).natAbs (classModulus g) :=
        coprime_natAbs_of_modEq hcop_a hr_eq
      simpa using hcop_r
    have hcop_r2q : Nat.Coprime r (2 * level g) :=
      (coprime_classModulus_iff (g := g)).mp hcop_rQ
    have hodd_r : Odd r := odd_of_coprime hcop_rQ (two_dvd_classModulus g)
    have hen : e.natAbs = r := by
      rw [he_r]
      rcases hscases with rfl | rfl <;> simp
    have hodd_e : Odd e := by
      rw [he_r]
      have hodd_s : Odd s := by
        rcases hscases with rfl | rfl <;> norm_num
      exact Odd.mul hodd_s (by exact_mod_cast hodd_r)
    have he4 : e % 4 = 1 := by
      rw [he_r]
      have hr4 : (r : ℤ) ≡ a [ZMOD (4 : ℤ)] :=
        Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (four_dvd_classModulus g)) hr_eq
      have hsr1 : s * (r : ℤ) ≡ 1 [ZMOD (4 : ℤ)] :=
        (Int.ModEq.mul_left s hr4).trans hsa
      rw [Int.ModEq] at hsr1
      norm_num at hsr1
      exact hsr1
    have hsq_e : Squarefree e := by
      apply Int.squarefree_natAbs.mp
      simpa [hen] using hsq_r
    have hcop_e : Nat.Coprime e.natAbs (2 * level g) := by
      simpa [hen] using hcop_r2q
    exact ⟨fundamental_of_squarefree_mod_four hsq_e he4, hodd_e, hcop_e⟩
  · intro he
    rcases he with ⟨hfund, hodd, hcop⟩
    let r : ℕ := e.natAbs
    let s : ℤ := e.sign
    let a : ℤ := (r : ℤ)
    have he_ne : e ≠ 0 := hfund.ne_zero
    have hr_pos : 0 < r := by
      dsimp [r]
      exact Int.natAbs_pos.mpr he_ne
    have hsq_r : Squarefree r := by
      dsimp [r]
      exact Int.squarefree_natAbs.mpr (IsFundamental.squarefree_of_odd hfund hodd)
    have hr_eq : (r : ℤ) ≡ a [ZMOD (classModulus g : ℤ)] := by
      dsimp [a]
      exact Int.ModEq.refl (r : ℤ)
    have he_sr : e = s * (r : ℤ) := by
      dsimp [s, r]
      exact (Int.sign_mul_natAbs e).symm
    have hs : s ∈ ({-1, 1} : Set ℤ) := by
      dsimp [s]
      rcases lt_or_gt_of_ne he_ne with hlt | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]
        simp
      · rw [Int.sign_eq_one_of_pos hgt]
        simp
    have hcop_rQ : Nat.Coprime r (classModulus g) := (coprime_classModulus_iff (g := g)).mpr hcop
    have hcop_a : IsCoprime a (classModulus g : ℤ) := by
      dsimp [a]
      exact isCoprime_int_iff_natAbs.mpr hcop_rQ
    have hsa : s * a ≡ 1 [ZMOD (4 : ℤ)] := by
      have hsa_eq : s * a = e := by
        dsimp [s, a, r]
        rw [Int.sign_mul_natAbs]
      rw [hsa_eq, Int.ModEq]
      rw [hfund.mod_four_of_odd hodd]
      norm_num
    have he_local : e ∈ localClass g s a := by
      unfold localClass
      exact ⟨r, hr_pos, hsq_r, hr_eq, he_sr⟩
    rw [Set.mem_iUnion₂]
    refine ⟨s, ⟨hs, ?_⟩⟩
    rw [Set.mem_iUnion₂]
    exact ⟨a, ⟨⟨hcop_a, hsa⟩, he_local⟩⟩

/-! ### Values of the quadratic character on local classes -/

open scoped Classical in
/-- The local value at `2` depends only on the residue modulo `8`. -/
lemma kroneckerLocal_two_eq_of_modEq {Delta Delta' : ℤ} (h : Delta % 8 = Delta' % 8) :
    kroneckerLocal Delta 2 = kroneckerLocal Delta' 2 := by
  unfold kroneckerLocal
  by_cases h0 : Delta % 2 = 0
  · have h0' : Delta' % 2 = 0 := by omega
    simp [h0, h0']
  · have h0' : Delta' % 2 ≠ 0 := by omega
    by_cases h8 : Delta % 8 = 1 ∨ Delta % 8 = 7
    · have h8' : Delta' % 8 = 1 ∨ Delta' % 8 = 7 := by omega
      simp [h0, h0', h8, h8']
    · have h8' : ¬ (Delta' % 8 = 1 ∨ Delta' % 8 = 7) := by omega
      simp [h0, h0', h8, h8']

open scoped Classical in
/-- The local value at an odd prime `p` depends only on the residue modulo `p`. -/
lemma kroneckerLocal_odd_eq_of_modEq {Delta Delta' : ℤ} {p : ℕ}
    (hp2 : p ≠ 2) (h : Delta ≡ Delta' [ZMOD (p : ℤ)]) :
    kroneckerLocal Delta p = kroneckerLocal Delta' p := by
  unfold kroneckerLocal
  simp only [hp2, ↓reduceIte]
  by_cases h0 : (p : ℤ) ∣ Delta
  · have h0' : (p : ℤ) ∣ Delta' := by
      rw [Int.dvd_iff_emod_eq_zero] at h0 ⊢
      rw [h] at h0
      exact h0
    simp [h0, h0']
  · have h0' : ¬ (p : ℤ) ∣ Delta' := by
      intro hh
      rw [Int.dvd_iff_emod_eq_zero] at h0 hh
      exact h0 (by rw [h]; exact hh)
    have hcast : (Delta : ZMod p) = (Delta' : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff Delta Delta' p).mpr h
    simp [h0, h0', hcast]

/-- If `Δ ≡ Δ' (mod Q)` and `p ∣ Q`, then `χ_Δ(p) = χ_{Δ'}(p)`; for `p = 2` we use
`8 ∣ Q` (so in particular `Q` divisible by `8`). -/
lemma quadraticCharacter_eq_of_modEq {Delta Delta' : ℤ} {Q p : ℕ} (hp : p.Prime)
    (hQp : p ∣ Q) (h8 : 8 ∣ Q) (h : Delta ≡ Delta' [ZMOD (Q : ℤ)]) :
    quadraticCharacter Delta (p : ℤ) = quadraticCharacter Delta' (p : ℤ) := by
  rw [quadraticCharacter_prime hp, quadraticCharacter_prime hp]
  by_cases hp2 : p = 2
  · subst p
    apply kroneckerLocal_two_eq_of_modEq
    exact Int.ModEq.of_dvd (Int.ofNat_dvd.mpr h8) h
  · apply kroneckerLocal_odd_eq_of_modEq hp2
    exact Int.ModEq.of_dvd (Int.ofNat_dvd.mpr hQp) h


section

open MeasureTheory Set

lemma dvd_classModulus_of_mem_badPrimes (f : HolomorphicNewform) {p : ℕ}
    (hp : p ∈ badPrimes f) :
    p ∣ classModulus f := by
  have hp' : p ∈ (2 * level f).primeFactors := by simpa [badPrimes] using hp
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp').1
  have hd : p ∣ 2 * level f := (Nat.mem_primeFactors.mp hp').2.1
  have hq : 1 ≤ level f := f.one_le_q
  by_cases hp2 : p = 2
  · subst hp2; unfold classModulus; exact Dvd.dvd.mul_right (by norm_num) _
  · rcases (Nat.Prime.dvd_mul hpp).mp hd with h2 | hl
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2) hp2
    · unfold classModulus
      apply Dvd.dvd.mul_left
      apply Finset.dvd_prod_of_mem
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hpp, hl, by omega⟩, by have := hpp.two_le; omega⟩

end

end AnalyticRankExpDecay

end
