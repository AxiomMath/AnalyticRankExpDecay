module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.Bilinear.Identity
import AnalyticRankExpDecay.Mollifier.FullModelFactorization
import AnalyticRankExpDecay.Mollifier.RecombinedWeight
import AnalyticRankExpDecay.Mollifier.Transfer.Centered
import AnalyticRankExpDecay.Mollifier.Transfer.Uncentered
import AnalyticRankExpDecay.Mollifier.TwistGrowth
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.Primitive.Local
import Mathlib.Tactic.Lemma

/-!
# Upper bounds on an actual primitive class

A primitive class `𝒞_{g,s,a}` (`s = ±1`, `(a, Q_g) = 1`, `s a ≡ 1 mod 4`) collects the
fundamental discriminants `s r` with prescribed local behaviour at the bad primes `S_g`. On such a
class the full mollified numerator `K^full(χ_{sr}) T^full_{s,r}(H)` is the mollified numerator of
the twist `h = (g ⊗ χ_{8s})^new` with the twisted mollifier `k'_u = c k_u χ_{8s}(u)` and the
recombined weight `H^η`, where `η = η_{Q_g,s,a}` are the class states. Dropping the class
restriction and applying the transfer to `h` bounds the class sum by the model expectation with
fixed states `η` (after changing the good-prime coordinates by `χ_{8s}(p)`), and the error by
`𝓔 𝓜(H^η)² ≪ 𝓔 𝓜(H)²` (`transferSeminorm_recombinedWeight_le`).

## Main results

* `primitiveClass_centered_le`: the centered class bound, error
  `C' 𝓔 max(1, 𝓜(H))²`.
* `primitiveClass_uncentered_le`: the uncentered class bound, error `C' 𝓔 𝓜(H)²`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.4 (restriction to a fixed
  congruence class).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Mollifier

/-! ### The twist `h = (g ⊗ χ_{8s})^new` -/

private lemma isFundamental_eight_mul {s : ℤ} (hs : s = 1 ∨ s = -1) :
    IsFundamental (8 * s) := by
  right
  refine ⟨2 * s, ?_, ?_, ?_, by ring⟩
  · rcases hs with rfl | rfl <;> norm_num
  · rw [← Int.squarefree_natAbs]
    rcases hs with rfl | rfl
    · exact Nat.prime_two.prime.irreducible.squarefree
    · exact Nat.prime_two.prime.irreducible.squarefree
  · rcases hs with rfl | rfl <;> norm_num

private lemma not_dvd_eight_mul {s : ℤ} (hs : s = 1 ∨ s = -1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 8 * s := by
  intro h
  have h8 : (p : ℤ) ∣ 8 := by
    rcases hs with rfl | rfl
    · simpa using h
    · simpa using h
  have h8' : p ∣ 2 ^ 3 := by exact_mod_cast h8
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8'))

private lemma dvd_level_primitiveTwist_eight_iff (g : HolomorphicNewform)
    {s : ℤ}
    (hs : s = 1 ∨ s = -1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ level (primitiveTwist g (8 * s)) ↔ p ∣ level g := by
  have := Fact.mk hp
  obtain ⟨-, hv⟩ := primitiveTwist_prime_of_not_dvd g (8 * s) (isFundamental_eight_mul hs) p hp
    (not_dvd_eight_mul hs hp hp2)
  have h1 : level (primitiveTwist g (8 * s)) ≠ 0 := by
    have := (primitiveTwist g (8 * s)).one_le_q; unfold level; omega
  have h2 : level g ≠ 0 := by have := g.one_le_q; unfold level; omega
  rw [dvd_iff_multiplicity_ne_zero h1, dvd_iff_multiplicity_ne_zero h2]
  rw [Nat.padicValNat_def, Nat.padicValNat_def] at hv
  rw [hv]

private lemma badPrimes_primitiveTwist_eight (g : HolomorphicNewform)
    {s : ℤ}
    (hs : s = 1 ∨ s = -1) : badPrimes (primitiveTwist g (8 * s)) = badPrimes g := by
  ext p
  unfold badPrimes
  have h1 : 2 * level (primitiveTwist g (8 * s)) ≠ 0 := by
    have := (primitiveTwist g (8 * s)).one_le_q; unfold level; omega
  have h2 : 2 * level g ≠ 0 := by have := g.one_le_q; unfold level; omega
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, h2⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact dvd_mul_of_dvd_left h _
    · by_cases hp2 : p = 2
      · subst hp2; exact dvd_mul_right 2 _
      · exact dvd_mul_of_dvd_right ((dvd_level_primitiveTwist_eight_iff g hs hp hp2).mp h) 2
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, h1⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact dvd_mul_of_dvd_left h _
    · by_cases hp2 : p = 2
      · subst hp2; exact dvd_mul_right 2 _
      · exact dvd_mul_of_dvd_right ((dvd_level_primitiveTwist_eight_iff g hs hp hp2).mpr h) 2

private lemma badProduct_primitiveTwist_eight (g : HolomorphicNewform)
    {s : ℤ}
    (hs : s = 1 ∨ s = -1) : badProduct (primitiveTwist g (8 * s)) = badProduct g := by
  unfold badProduct
  rw [badPrimes_primitiveTwist_eight g hs]

/-- A prime of `S_g` does not divide an integer coprime to `P_g`. -/
private lemma not_mem_badPrimes_of_coprime {g : HolomorphicNewform} {n p : ℕ}
    (hcop : Nat.Coprime n (badProduct g)) (hp : p.Prime) (hpn : p ∣ n) : p ∉ badPrimes g := by
  intro hS
  have h1 : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hS
  have := Nat.dvd_gcd hpn h1
  rw [hcop.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- An integer coprime to `P_g` is coprime to `2 q_g`. -/
private lemma coprime_two_mul_level_of_coprime {g : HolomorphicNewform} {n : ℕ}
    (hcop : Nat.Coprime n (badProduct g)) : Nat.Coprime n (2 * level g) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  apply not_mem_badPrimes_of_coprime hcop hp h1
  unfold badPrimes
  have := g.one_le_q
  exact Nat.mem_primeFactors.mpr ⟨hp, h2, by unfold level; omega⟩

/-- `λ_h(n) = λ_g(n) χ_{8s}(n)` for `n` coprime to `P_g`, where `h = (g ⊗ χ_{8s})^new`. -/
private lemma normalizedHeckeCoeff_primitiveTwist_eight
    (g : HolomorphicNewform) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n (badProduct g)) :
    ((normalizedHeckeCoeff (primitiveTwist g (8 * s)) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter (8 * s) (n : ℤ) := by
  rw [normalizedHeckeCoeff_eq_prod_primeFactors _ hn,
    normalizedHeckeCoeff_eq_prod_primeFactors _ hn,
    quadraticCharacter_natCast_eq_prod_primeFactors (8 * s) (by omega)]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpS := not_mem_badPrimes_of_coprime hcop hpp (Nat.dvd_of_mem_primeFactors hp)
  have hp2 : p ≠ 2 := fun h => hpS (h ▸ g.two_mem_badPrimes)
  have hph : ¬ p ∣ level g := by
    intro hd
    apply hpS
    unfold badPrimes
    have := g.one_le_q
    exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hd 2, by unfold level; omega⟩
  rw [normalizedHeckeCoeff_primitiveTwist_prime_pow g (isFundamental_eight_mul hs) hpp
    (not_dvd_eight_mul hs hpp hp2) hph]
  ring

/-! ### The twisted mollifier and the class identity -/

/-- The twisted mollifier coefficients `k'_u = c k_u χ_{8s}(u)`. -/
private noncomputable def twistedMollifier (c : ℂ) (s : ℤ) (k : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  Finsupp.onFinset k.support (fun u => c * k u * quadraticCharacter (8 * s) (u : ℤ)) (by
    intro u hu
    rw [Finsupp.mem_support_iff]
    intro h
    apply hu
    rw [h]
    ring)

private lemma twistedMollifier_apply (c : ℂ) (s : ℤ) (k : ℕ →₀ ℂ) (u : ℕ) :
    twistedMollifier c s k u = c * k u * quadraticCharacter (8 * s) (u : ℤ) :=
  Finsupp.onFinset_apply

private lemma support_twistedMollifier (c : ℂ) (s : ℤ) (k : ℕ →₀ ℂ) :
    (twistedMollifier c s k).support ⊆ k.support :=
  Finsupp.support_onFinset_subset

private lemma finitePolynomialEval_eq_sum_of_support_subset {k : ℕ →₀ ℂ} {T : Finset ℕ}
    (hT : k.support ⊆ T) (ξ : ℕ → ℂ) :
    finitePolynomialEval k ξ = ∑ u ∈ T, k u * ξ u := by
  unfold finitePolynomialEval
  apply Finset.sum_subset hT
  intro u _ hu
  rw [Finsupp.notMem_support_iff.mp hu, zero_mul]

private theorem twisted_model_identity (g : HolomorphicNewform)
    (KS : (ℕ → ℂ) → ℂ) (k : ℕ →₀ ℂ) (N t : ℝ) (H : ℝ → ℝ → ℂ) (η ξ : ℕ → ℂ)
    (hH : ∀ x : ℝ, 2 * N < x → H t x = 0) (hξ : ∀ p ∈ badPrimes g, ξ p = η p) :
    fixedLocalMollifier (badPrimes g) KS k ξ * fullModelNumerator g N t H ξ =
      KS (fun p => if p ∈ badPrimes g then η p else 0) *
        (finitePolynomialEval k (multiplicativeState ξ) *
          modelNumerator g N t (recombinedWeight g N η H) ξ) := by
  classical
  unfold fixedLocalMollifier
  rw [fullModelNumerator_eq g N t H η ξ hH hξ]
  have : (fun p => if p ∈ badPrimes g then ξ p else 0) =
      (fun p => if p ∈ badPrimes g then η p else 0) := by
    funext p
    split_ifs with hp
    · exact hξ p hp
    · rfl
  rw [this]
  ring

/-- On the actual class, the full class expression equals the transfer expression of the twisted
data `(h, k', H^η)`. -/
private lemma twisted_class_identity (g : HolomorphicNewform) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (KS : (ℕ → ℂ) → ℂ) (k : ℕ →₀ ℂ)
    (hk : ∀ u ∈ k.support, 0 < u ∧ Nat.Coprime u (badProduct g)) (D N : ℝ) (H : ℝ → ℝ → ℂ)
    (hH : ∀ t x : ℝ, 2 * N < x → H t x = 0) {a : ℤ} {r : ℕ}
    (hr : s * (r : ℤ) ∈ localClass g s a) :
    fixedLocalMollifier (badPrimes g) KS k
        (fun p : ℕ => quadraticCharacter (s * (r : ℤ)) (p : ℤ)) *
      fullClassNumerator g D N H s (r : ℤ) =
    transferMollifier (twistedMollifier (KS (fun p => if p ∈ badPrimes g then
        progressionState (classModulus g) s a p else 0)) s k) (r : ℤ) *
      transferNumerator (primitiveTwist g (8 * s)) D N
        (recombinedWeight g N (progressionState (classModulus g) s a) H) (r : ℤ) := by
  classical
  set η := progressionState (classModulus g) s a with hη
  set ξ : ℕ → ℂ := fun p => quadraticCharacter (s * (r : ℤ)) (p : ℤ) with hξdef
  have hSp : ∀ p ∈ badPrimes g, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hmod : s * (r : ℤ) ≡ s * a [ZMOD (classModulus g : ℤ)] := by
    obtain ⟨r', -, -, hr', he⟩ := hr
    rw [he]
    exact Int.ModEq.mul_left s hr'
  have hξS : ∀ p ∈ badPrimes g, ξ p = η p := by
    intro p hp
    have hpQ : p ∣ classModulus g :=
      prime_dvd_classModulus_of_dvd_level (hSp p hp) (Nat.dvd_of_mem_primeFactors hp)
    simp only [ξ, η, progressionState, ite_eq_left hpQ]
    exact quadraticCharacter_eq_of_modEq (hSp p hp) hpQ (eight_dvd_classModulus g) hmod
  have hms : ∀ n : ℕ, 0 < n → multiplicativeState ξ n = quadraticCharacter (s * r) n :=
    fun n hn => (quadraticCharacter_natCast_eq_multiplicativeState _ hn).symm
  have hsplit : ∀ n : ℕ, 0 < n → Nat.Coprime n (badProduct g) →
      multiplicativeState ξ n = quadraticCharacter (8 * r) n * quadraticCharacter (8 * s) n := by
    intro n hn hc
    rw [hms n hn]
    exact quadraticCharacter_mul_eq_of_coprime g s r (coprime_two_mul_level_of_coprime hc)
  have hfull : fullClassNumerator g D N H s r = fullModelNumerator g N ((r : ℝ) / D) H ξ := by
    unfold fullClassNumerator fullModelNumerator
    apply Finset.sum_congr rfl
    intro n hn
    rw [hms n (by simp only [Finset.mem_Icc] at hn; omega)]
    simp only [Int.cast_natCast]
  rw [hfull, twisted_model_identity g KS k N _ H η ξ (hH _) hξS]
  have e1 : KS (fun p => if p ∈ badPrimes g then η p else 0) *
      finitePolynomialEval k (multiplicativeState ξ) =
      transferMollifier (twistedMollifier (KS (fun p => if p ∈ badPrimes g then η p else 0)) s k)
        (r : ℤ) := by
    unfold transferMollifier
    rw [finitePolynomialEval_eq_sum_of_support_subset (le_refl _),
        finitePolynomialEval_eq_sum_of_support_subset (support_twistedMollifier _ _ _),
          Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [twistedMollifier_apply, ite_eq_left (hk u hu).1, hsplit u (hk u hu).1 (hk u hu).2]
    ring
  have e2 : modelNumerator g N ((r : ℝ) / D) (recombinedWeight g N η H) ξ =
      transferNumerator (primitiveTwist g (8 * s)) D N (recombinedWeight g N η H) (r : ℤ) := by
    unfold modelNumerator transferNumerator
    rw [badProduct_primitiveTwist_eight g hs]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with hc
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hsplit n (by omega) hc, normalizedHeckeCoeff_primitiveTwist_eight g hs hn1 hc]
      simp only [Int.cast_natCast]
      ring
    · rfl
  rw [← e1, ← e2]
  ring

/-! ### The model side: changing good-prime coordinates by `χ_{8s}(p)` -/

private lemma primeStateLaw_rev (ν : ℕ → ℝ) (p : ℕ) (i : Fin 3) :
    primeStateLaw ν p i.rev = primeStateLaw ν p i := by
  fin_cases i <;> rfl

/-- The integer law is invariant under `ξ_p ↦ ε_p ξ_p` for signs `ε_p = ±1`. -/
private lemma finitePrimeExpectation_flip (ν : ℕ → ℝ) (Q : Finset ℕ) (ε : ℕ → ℂ)
    (hε : ∀ p ∈ Q, ε p = 1 ∨ ε p = -1) (A : (ℕ → ℂ) → ℂ) :
    finitePrimeExpectation ν ∅ 0 Q A =
      finitePrimeExpectation ν ∅ 0 Q (fun ξ => A (fun p => ε p * ξ p)) := by
  classical
  let φ : (↥(Q \ (∅ : Finset ℕ)) → Fin 3) → (↥(Q \ (∅ : Finset ℕ)) → Fin 3) :=
    fun σ p => if ε p = -1 then (σ p).rev else σ p
  have hφφ : Function.Involutive φ := by
    intro σ
    funext p
    simp only [φ]
    split_ifs <;> simp
  have hext : ∀ σ, finitePrimeExtension ∅ 0 Q (φ σ) =
      fun p => ε p * finitePrimeExtension ∅ 0 Q σ p := by
    intro σ
    funext p
    unfold finitePrimeExtension
    by_cases hp : p ∈ Q \ (∅ : Finset ℕ)
    · rw [dite_eq_left hp, dite_eq_left hp]
      have hpQ : p ∈ Q := (Finset.mem_sdiff.mp hp).1
      simp only [φ]
      rcases hε p hpQ with h | h
      · rw [ite_eq_right (by rw [h]; norm_num), h, one_mul]
      · rw [ite_eq_left h, h]
        generalize σ ⟨p, hp⟩ = i
        fin_cases i <;> simp [Fin.rev] <;> norm_num
    · rw [dite_eq_right hp, dite_eq_right hp]
      simp
  have hw : ∀ σ, (∏ p : ↥(Q \ (∅ : Finset ℕ)), ((primeStateLaw ν p (φ σ p) : ℝ) : ℂ)) =
      ∏ p : ↥(Q \ (∅ : Finset ℕ)), ((primeStateLaw ν p (σ p) : ℝ) : ℂ) := by
    intro σ
    apply Finset.prod_congr rfl
    intro p _
    simp only [φ]
    split_ifs
    · rw [primeStateLaw_rev]
    · rfl
  unfold finitePrimeExpectation
  symm
  apply Fintype.sum_equiv hφφ.toPerm
  intro σ
  simp only [Function.Involutive.coe_toPerm]
  rw [hext σ, hw σ]

private lemma multiplicativeState_mul_pointwise (ε ξ : ℕ → ℂ) (n : ℕ) :
    multiplicativeState (fun p => ε p * ξ p) n =
      multiplicativeState ε n * multiplicativeState ξ n := by
  unfold multiplicativeState
  simp_rw [mul_pow]
  exact Finsupp.prod_mul

/-- The full model expectation over `𝔼_{int,S_g,η}` equals the model expectation of the twisted
data `(h, k', H^η)` with no fixed primes. -/
private lemma twisted_model_expectation (g : HolomorphicNewform) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (KS : (ℕ → ℂ) → ℂ) (k : ℕ →₀ ℂ) (U N t : ℝ)
    (hk : ∀ u ∈ k.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (H : ℝ → ℝ → ℂ) (hH : ∀ x : ℝ, 2 * N < x → H t x = 0) (η : ℕ → ℂ) (z : ℂ) :
    integerPrimeExpectation (badPrimes g)
        ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime) η
        (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
          fullModelNumerator g N t H xi - z‖ ^ 2 : ℝ)) : ℂ)) =
      integerPrimeExpectation ∅ ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
        (fun xi => ((‖finitePolynomialEval
            (twistedMollifier (KS (fun p => if p ∈ badPrimes g then η p else 0)) s k)
            (multiplicativeState xi) *
          modelNumerator (primitiveTwist g (8 * s)) N t (recombinedWeight g N η H) xi - z‖ ^ 2
            : ℝ) : ℂ)) := by
  classical
  set c := KS (fun p => if p ∈ badPrimes g then η p else 0) with hc
  set P := (Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime with hP
  set P' := (Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime with hP'
  set Q := P \ badPrimes g with hQ
  set Hη := recombinedWeight g N η H with hHη
  have hSp : ∀ p ∈ badPrimes g, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set ε : ℕ → ℂ := fun p => quadraticCharacter (8 * s) (p : ℤ) with hεdef
  let A' : (ℕ → ℂ) → ℂ := fun ξ => ((‖c * (finitePolynomialEval k (multiplicativeState ξ) *
      modelNumerator g N t Hη ξ) - z‖ ^ 2 : ℝ) : ℂ)
  let B' : (ℕ → ℂ) → ℂ := fun ξ => ((‖finitePolynomialEval (twistedMollifier c s k)
      (multiplicativeState ξ) * modelNumerator (primitiveTwist g (8 * s)) N t Hη ξ - z‖ ^ 2
        : ℝ) : ℂ)
  have hagree : ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ Q, ξ p = ζ p) → ∀ n : ℕ, 0 < n →
      n ≤ max ⌊2 * N⌋₊ ⌊U⌋₊ → Nat.Coprime n (badProduct g) →
        multiplicativeState ξ n = multiplicativeState ζ n := by
    intro ξ ζ hξζ n hn hle hcop
    apply multiplicativeState_congr_primeFactors
    intro p hp
    apply hξζ
    rw [hQ, Finset.mem_sdiff, hP, Finset.mem_filter, Finset.mem_range]
    have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨by omega, Nat.prime_of_mem_primeFactors hp⟩, fun h =>
      not_dvd_of_coprime_prod hSp hcop h (Nat.dvd_of_mem_primeFactors hp)⟩
  have hfpe : ∀ k₀ : ℕ →₀ ℂ, k₀.support ⊆ k.support → ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ Q, ξ p = ζ p) →
      finitePolynomialEval k₀ (multiplicativeState ξ) =
        finitePolynomialEval k₀ (multiplicativeState ζ) := by
    intro k₀ hk₀ ξ ζ hξζ
    unfold finitePolynomialEval
    apply Finset.sum_congr rfl
    intro u hu
    have hu1 := hk u (hk₀ hu)
    have huU : u ≤ ⌊U⌋₊ := Nat.le_floor hu1.2.1
    rw [hagree ξ ζ hξζ u hu1.1 (le_trans huU (le_max_right _ _)) hu1.2.2]
  have hmN : ∀ g' : HolomorphicNewform, badProduct g' = badProduct g → ∀ ξ ζ : ℕ → ℂ,
      (∀ p ∈ Q, ξ p = ζ p) → modelNumerator g' N t Hη ξ = modelNumerator g' N t Hη ζ := by
    intro g' hg' ξ ζ hξζ
    unfold modelNumerator
    rw [hg']
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    split_ifs with hcop
    · rw [hagree ξ ζ hξζ n (by omega) (le_trans hn.2 (le_max_left _ _)) hcop]
    · rfl
  have hA'dep : ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ Q, ξ p = ζ p) → A' ξ = A' ζ := by
    intro ξ ζ hξζ
    simp only [A']
    rw [hfpe k (le_refl _) ξ ζ hξζ, hmN g rfl ξ ζ hξζ]
  have hB'dep : ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ Q, ξ p = ζ p) → B' ξ = B' ζ := by
    intro ξ ζ hξζ
    simp only [B']
    rw [hfpe _ (support_twistedMollifier c s k) ξ ζ hξζ,
      hmN _ (badProduct_primitiveTwist_eight g hs) ξ ζ hξζ]
  have hε : ∀ p ∈ Q, ε p = 1 ∨ ε p = -1 := by
    intro p hp
    rw [hQ, Finset.mem_sdiff, hP, Finset.mem_filter] at hp
    have hpp := hp.1.2
    have hp2 : p ≠ 2 := fun h => hp.2 (h ▸ g.two_mem_badPrimes)
    have hsq : ε p ^ 2 = 1 := by
      simp only [ε]
      rw [quadraticCharacter_prime hpp]
      exact kroneckerLocal_sq_of_not_dvd hpp (not_dvd_eight_mul hs hpp hp2)
    rw [pow_two] at hsq
    exact mul_self_eq_one_iff.mp hsq
  have hQP' : Q ⊆ P' := by
    intro p hp
    rw [hQ, Finset.mem_sdiff, hP, Finset.mem_filter, Finset.mem_range] at hp
    rw [hP', Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.1.2⟩
    have := hp.1.1
    have : max ⌊2 * N⌋₊ ⌊U⌋₊ ≤ ⌊U⌋₊ + ⌊2 * N⌋₊ := max_le (by omega) (by omega)
    omega
  have step1 : integerPrimeExpectation (badPrimes g) P η
      (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
          fullModelNumerator g N t H xi - z‖ ^ 2 : ℝ)) : ℂ)) =
      finitePrimeExpectation (fun p => 1 / (p : ℝ)) (badPrimes g) η P A' := by
    unfold integerPrimeExpectation
    apply finitePrimeExpectation_congr
    intro σ
    have hξ := fun p (hp : p ∈ badPrimes g) =>
      finitePrimeExtension_of_mem (badPrimes g) P η σ hp
    simp only [A']
    rw [twisted_model_identity g KS k N t H η _ hH hξ]
  rw [step1, finitePrimeExpectation_eq_of_dependsOn _ (badPrimes g) P Q η 0 Finset.sdiff_subset
    (fun p hp => (Finset.mem_sdiff.mp hp).2) A' hA'dep, finitePrimeExpectation_flip _ Q ε hε A']
  unfold integerPrimeExpectation
  rw [finitePrimeExpectation_eq_of_dependsOn _ ∅ P' Q 0 0 hQP'
      (fun p _ => Finset.notMem_empty p) B' hB'dep]
  congr 1
  funext ξ
  have hmsε : ∀ n : ℕ, 0 < n → multiplicativeState (fun p => ε p * ξ p) n =
      quadraticCharacter (8 * s) (n : ℤ) * multiplicativeState ξ n := by
    intro n hn
    rw [multiplicativeState_mul_pointwise, ← quadraticCharacter_natCast_eq_multiplicativeState _ hn]
  have e1 : c * finitePolynomialEval k (multiplicativeState (fun p => ε p * ξ p)) =
      finitePolynomialEval (twistedMollifier c s k) (multiplicativeState ξ) := by
    rw [finitePolynomialEval_eq_sum_of_support_subset (le_refl _),
        finitePolynomialEval_eq_sum_of_support_subset (support_twistedMollifier _ _ _),
          Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [twistedMollifier_apply, hmsε u (hk u hu).1]
    ring
  have e2 : modelNumerator g N t Hη (fun p => ε p * ξ p) =
      modelNumerator (primitiveTwist g (8 * s)) N t Hη ξ := by
    unfold modelNumerator
    rw [badProduct_primitiveTwist_eight g hs]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with hcop
    · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hmsε n (by omega), normalizedHeckeCoeff_primitiveTwist_eight g hs hn1 hcop]
      ring
    · rfl
  simp only [A', B']
  rw [← e1, ← e2, mul_assoc]

/-! ### Admissibility of the twisted data, and the class-sum comparison -/

/-- The twisted data `(h, k', H')` is admissible with the envelope constant `C (K + 1)`. -/
private lemma transferAdmissible_twisted (g : HolomorphicNewform) {s : ℤ}
    (hs : s = 1 ∨ s = -1) {C : ℝ} {I : Set ℝ} {D U N eps : ℝ} {k : ℕ →₀ ℂ}
    {H : ℝ → ℝ → ℂ} (hadm : TransferAdmissible g C I D U N eps k H) (c : ℂ) (K : ℝ)
    (hcK : ‖c‖ ≤ K) (H' : ℝ → ℝ → ℂ) (h15 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H'))
    (h16 : ∀ t x : ℝ, ¬ (t ∈ I ∧ x ∈ Set.Icc (1 / 2 : ℝ) (2 * N)) → H' t x = 0)
    (h17 : BddAbove (transferSeminormValues H')) :
    TransferAdmissible (primitiveTwist g (8 * s)) (C * (K + 1)) I D U N eps
      (twistedMollifier c s k) H' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, -, -⟩ := hadm
  have hK1 : 0 < K + 1 := by linarith [norm_nonneg c]
  refine ⟨h1, h2, mul_pos h3 hK1, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, ?_, h15, h16, h17⟩
  · intro u hu
    rw [badProduct_primitiveTwist_eight g hs]
    exact h13 u (support_twistedMollifier c s k hu)
  · intro u
    have hbound : ‖twistedMollifier c s k u‖ ≤ (K + 1) * ‖k u‖ := by
      rw [twistedMollifier_apply, norm_mul, norm_mul]
      by_cases hu : u ∈ k.support
      · have hcop := (h13 u hu).2.2
        have h2d : 2 ∣ badProduct g := Finset.dvd_prod_of_mem _ (g.two_mem_badPrimes)
        have hodd : Odd u := by
          have h2c : Nat.Coprime u 2 := Nat.Coprime.coprime_dvd_right h2d hcop
          rcases Nat.even_or_odd u with he | ho
          · exfalso
            have := Nat.Coprime.coprime_dvd_left (even_iff_two_dvd.mp he) h2c
            norm_num at this
          · exact ho
        have hχ := norm_quadraticCharacter_le_one (8 * s) (u : ℤ)
        calc ‖c‖ * ‖k u‖ * ‖quadraticCharacter (8 * s) (u : ℤ)‖ ≤ ‖c‖ * ‖k u‖ * 1 := by
              gcongr
          _ ≤ (K + 1) * ‖k u‖ := by nlinarith [norm_nonneg (k u)]
      · rw [Finsupp.notMem_support_iff.mp hu]
        simp
    calc ‖twistedMollifier c s k u‖ ≤ (K + 1) * ‖k u‖ := hbound
      _ ≤ (K + 1) * (C * Real.log D * Real.log (2 + Real.log D) * (divisorFunction 6 u : ℝ) *
            (u : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr; exact h14 u
      _ = _ := by ring

open scoped Classical in
/-- Dropping the class restriction enlarges a nonnegative sum. -/
private lemma class_sum_le_odd_sum {Φ : ℝ → ℝ} (hΦc : HasCompactSupport Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    {D : ℝ} (hD : 0 < D) (Cl : Set ℤ) (s : ℤ) (F : ℕ → ℝ) (G : ℤ → ℝ) (hG0 : ∀ r, 0 ≤ G r)
    (hFG : ∀ r : ℕ, s * (r : ℤ) ∈ Cl → F r = G r ∧ Odd (r : ℤ)) :
    (∑' r : ℕ, if s * (r : ℤ) ∈ Cl then Φ ((r : ℝ) / D) * F r else 0) ≤
      (∑' r : ℤ, if Odd r then ((Φ ((r : ℝ) / D) : ℝ) : ℂ) * ((G r : ℝ) : ℂ) else 0).re := by
  obtain ⟨Fs, hFs⟩ := exists_finset_weight_eq_zero hΦc hD
  set T : ℤ → ℝ := fun r => if Odd r then Φ ((r : ℝ) / D) * G r else 0 with hT
  have hT0 : ∀ r, 0 ≤ T r := by
    intro r
    simp only [T]
    split_ifs
    · exact mul_nonneg (hΦ0 _) (hG0 r)
    · exact le_refl 0
  have hTs : Summable T := summable_of_ne_finset_zero (s := Fs) (fun r hr => by
    simp only [T, hFs r hr, zero_mul, ite_self])
  have hcx : (∑' r : ℤ, if Odd r then ((Φ ((r : ℝ) / D) : ℝ) : ℂ) * ((G r : ℝ) : ℂ) else 0) =
      ((∑' r : ℤ, T r : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext r
    simp only [T]
    split_ifs <;> push_cast <;> rfl
  rw [hcx, Complex.ofReal_re]
  set X : ℕ → ℝ := fun r => if s * (r : ℤ) ∈ Cl then Φ ((r : ℝ) / D) * F r else 0 with hX
  have hX0 : ∀ r, 0 ≤ X r := by
    intro r
    simp only [X]
    split_ifs with h
    · rw [(hFG r h).1]
      exact mul_nonneg (hΦ0 _) (hG0 _)
    · exact le_refl 0
  have hXT : ∀ r : ℕ, X r ≤ T (r : ℤ) := by
    intro r
    simp only [X]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hFG r h
      simp only [T, ite_eq_left h2, h1, Int.cast_natCast]
      exact le_refl _
    · exact hT0 _
  have hXs : Summable X :=
    Summable.of_nonneg_of_le hX0 hXT (hTs.comp_injective Nat.cast_injective)
  exact Summable.tsum_le_tsum_of_inj (fun r : ℕ => (r : ℤ)) Nat.cast_injective
    (fun c _ => hT0 c) hXT hXs hTs

/-- An element `s r` of an admissible class has `r` odd. -/
private lemma odd_of_mem_localClass {g : HolomorphicNewform} {s a : ℤ} (hs : s = 1 ∨ s = -1)
    (ha : IsCoprime a (classModulus g : ℤ)) {r : ℕ} (hr : s * (r : ℤ) ∈ localClass g s a) :
    Odd (r : ℤ) := by
  obtain ⟨r', -, -, hr', he⟩ := hr
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hrr : (r : ℤ) = r' := mul_left_cancel₀ hs0 he
  have h2Q : (2 : ℤ) ∣ (classModulus g : ℤ) := by exact_mod_cast two_dvd_classModulus g
  have haodd : Odd a := by
    rcases Int.even_or_odd a with he | ho
    · exfalso
      have hu := ha.isUnit_of_dvd' (even_iff_two_dvd.mp he) h2Q
      rw [Int.isUnit_iff] at hu
      omega
    · exact ho
  have hmod2 : (r' : ℤ) ≡ a [ZMOD 2] := Int.ModEq.of_dvd h2Q hr'
  rw [hrr, Int.odd_iff]
  rw [Int.odd_iff] at haodd
  rw [Int.ModEq] at hmod2
  omega

/-- The fixed states of a class lie in `{-1, 0, 1}`. -/
private lemma progressionState_mem (g : HolomorphicNewform) (s a : ℤ) :
    ∀ p ∈ badPrimes g, progressionState (classModulus g) s a p = -1 ∨
      progressionState (classModulus g) s a p = 0 ∨ progressionState (classModulus g) s a p
          = 1 := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  unfold progressionState
  split_ifs
  · rw [quadraticCharacter_prime hpp]
    unfold kroneckerLocal
    split_ifs <;> simp
  · simp

/-- The bound `‖K_S(η)‖ ≤ ∑_{states} ‖K_S(·)‖` for states in `{-1,0,1}`. -/
private lemma norm_fixedLocalFactor_le_sum (g : HolomorphicNewform) (KS : (ℕ → ℂ) → ℂ) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ badPrimes g, eta p = -1 ∨ eta p = 0 ∨ eta p = 1) :
    ‖KS (fun p => if p ∈ badPrimes g then eta p else 0)‖ ≤
      ∑ st : ↥(badPrimes g) → Fin 3, ‖KS (fun p =>
        if h : p ∈ badPrimes g then (((st ⟨p, h⟩ : Fin 3) : ℕ) : ℂ) - 1 else 0)‖ := by
  classical
  let extS : (↥(badPrimes g) → Fin 3) → ℕ → ℂ := fun st p =>
    if h : p ∈ badPrimes g then (((st ⟨p, h⟩ : Fin 3) : ℕ) : ℂ) - 1 else 0
  let s₀ : ↥(badPrimes g) → Fin 3 := fun p =>
    if eta p = -1 then 0 else if eta p = 0 then 1 else 2
  have hw : (fun p => if p ∈ badPrimes g then eta p else 0) = extS s₀ := by
    funext p
    by_cases hp : p ∈ badPrimes g
    · simp only [hp, ite_true, extS, dite_eq_left hp, s₀]
      have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
      have h1m : (1 : ℂ) ≠ -1 := by norm_num
      have h0m : (0 : ℂ) ≠ -1 := by norm_num
      rcases heta p hp with h | h | h <;> simp [h, h10, h1m, h0m]
      norm_num
    · simp [hp, extS]
  rw [hw]
  exact Finset.single_le_sum (f := fun st => ‖KS (extS st)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ s₀)

open scoped Classical in
/-- Centered upper bound on an actual primitive class.

Fix `g`, `C > 0`, `I`, a fixed local factor `K_S`, and a smooth `Φ ≥ 0` with compact support in
`I`. There is a constant `C'` (depending only on these, not on the finitely many admissible classes)
such that for every admissible class `𝒞_{g,s,a}` (`s = ±1`, `(a, Q_g) = 1`, `s a ≡ 1 mod 4`) and
all `(D, U, N, ε, k, H)` with `𝖠_{g,C,I}(D,U,N,ε;k,H)`,
`∑_{sr ∈ 𝒞_{g,s,a}} Φ(r/D) |K^full(χ_{sr}) T^full_{s,r}(H) - 1|²
  ≤ (D/2) ∫ Φ(t) 𝔼_{int,S_g,η} |K^full(ξ) T^full(t,ξ;H) - 1|² dt + C' 𝓔 · max{1, 𝓜(H)}²`,
where the class states are `η = η_{Q_g,s,a}` (`progressionState`). The sum is over `r ∈ ℕ` with
`s r ∈ 𝒞_{g,s,a}` (finitely many nonzero terms). The finite prime set `𝒫` of the integer
expectation is the set of primes `≤ max(⌊2N⌋, ⌊U⌋)`. -/
theorem primitiveClass_centered_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ)
    (I : Set ℝ)
    (KS : (ℕ → ℂ) → ℂ) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦI : tsupport Φ ⊆ I) (hΦ0 : ∀ x, 0 ≤ Φ x) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (s a : ℤ) (D U N eps : ℝ) (k : ℕ →₀ ℂ) (H : ℝ → ℝ → ℂ),
        (s = 1 ∨ s = -1) → IsCoprime a (classModulus g : ℤ) → s * a ≡ 1 [ZMOD 4] →
        TransferAdmissible g C I D U N eps k H →
          (∑' r : ℕ, if s * (r : ℤ) ∈ localClass g s a then
              Φ ((r : ℝ) / D) *
                ‖fixedLocalMollifier (badPrimes g) KS k
                      (fun p : ℕ => quadraticCharacter (s * (r : ℤ)) (p : ℤ)) *
                    fullClassNumerator g D N H s (r : ℤ) - 1‖ ^ 2
            else 0) ≤
            ((((D / 2 : ℝ) : ℂ) *
              ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
                integerPrimeExpectation (badPrimes g)
                  ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
                  (progressionState (classModulus g) s a)
                  (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
                    fullModelNumerator g N t H xi - 1‖ ^ 2 : ℝ)) : ℂ))).re +
              C' * transferError D U N eps * (max 1 (transferSeminorm H)) ^ 2) := by
  classical
  let extS : (↥(badPrimes g) → Fin 3) → ℕ → ℂ := fun st p =>
    if h : p ∈ badPrimes g then (((st ⟨p, h⟩ : Fin 3) : ℕ) : ℂ) - 1 else 0
  set K : ℝ := ∑ st : ↥(badPrimes g) → Fin 3, ‖KS (extS st)‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨B₁, hB₁0, hB₁⟩ :=
    transfer_centered hRP (primitiveTwist g (8 * 1)) (C * (K + 1)) I Φ hΦ hΦc hΦI
  obtain ⟨B₂, hB₂0, hB₂⟩ :=
    transfer_centered hRP (primitiveTwist g (8 * -1)) (C * (K + 1)) I Φ hΦ hΦc hΦI
  obtain ⟨Cg, hCg0, hCg⟩ := transferSeminorm_recombinedWeight_le hRP g
  set Cg' : ℝ := max Cg 1 with hCg'
  have hCg'1 : 1 ≤ Cg' := le_max_right _ _
  refine ⟨(B₁ + B₂) * Cg' ^ 2, by positivity, ?_⟩
  intro s a D U N eps k H hs ha hsa hadm
  obtain ⟨hIc, hIpos, hC0, hD16, hU1, hN1, hUD, hND, hUND, heps0, heps1, heps2, hksupp, hkbd,
    hHsm, hHsupp, hHbdd⟩ := id hadm
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD16
  have hD1 : 1 < D := by
    have := Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)
    linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hE0 : 0 ≤ transferError D U N eps := transferError_nonneg hadm
  have hH2N : ∀ t x : ℝ, 2 * N < x → H t x = 0 := fun t x hx =>
    hHsupp t x (fun h => by linarith [h.2.2])
  have hk' : ∀ u ∈ k.support, 0 < u ∧ Nat.Coprime u (badProduct g) :=
    fun u hu => ⟨(hksupp u hu).1, (hksupp u hu).2.2⟩
  set η := progressionState (classModulus g) s a with hη
  have heta : ∀ p ∈ badPrimes g, η p = -1 ∨ η p = 0 ∨ η p = 1 := progressionState_mem g s a
  set c : ℂ := KS (fun p => if p ∈ badPrimes g then η p else 0) with hc
  have hcK : ‖c‖ ≤ K := norm_fixedLocalFactor_le_sum g KS η heta
  have hη1 : ∀ p ∈ badPrimes g, ‖η p‖ ≤ 1 := by
    intro p hp
    rcases heta p hp with h | h | h <;> simp [h]
  obtain ⟨hBη, hMη⟩ := hCg N H η hN1 hHsm hHbdd hη1
  set Hη := recombinedWeight g N η H with hHη
  have hadm' : TransferAdmissible (primitiveTwist g (8 * s)) (C * (K + 1)) I D U N eps
      (twistedMollifier c s k) Hη :=
    transferAdmissible_twisted g hs hadm c K hcK Hη (contDiff_recombinedWeight g N η H hHsm)
      (recombinedWeight_eq_zero g I N η H hHsupp) hBη
  have htr : ∃ B : ℝ, B ≤ B₁ + B₂ ∧
      ‖(∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier (twistedMollifier c s k) r *
                  transferNumerator (primitiveTwist g (8 * s)) D N Hη r - 1‖ ^ 2 : ℝ) : ℂ)
          else 0) -
        ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
            (fun xi => ((‖finitePolynomialEval (twistedMollifier c s k) (multiplicativeState xi) *
                modelNumerator (primitiveTwist g (8 * s)) N t Hη xi - 1‖ ^ 2 : ℝ) : ℂ))‖ ≤
        B * (transferError D U N eps * (max 1 (transferSeminorm Hη)) ^ 2) := by
    rcases hs with rfl | rfl
    · exact ⟨B₁, by linarith, hB₁ D U N eps _ _ hadm'⟩
    · exact ⟨B₂, by linarith, hB₂ D U N eps _ _ hadm'⟩
  obtain ⟨B, hBle, hBbd⟩ := htr
  -- the class sum is at most the odd sum
  have hsum := class_sum_le_odd_sum hΦc hΦ0 hD0 (localClass g s a) s
    (fun r : ℕ => ‖fixedLocalMollifier (badPrimes g) KS k
        (fun p : ℕ => quadraticCharacter (s * (r : ℤ)) (p : ℤ)) *
          fullClassNumerator g D N H s (r : ℤ) - 1‖ ^ 2)
    (fun r : ℤ => ‖transferMollifier (twistedMollifier c s k) r *
        transferNumerator (primitiveTwist g (8 * s)) D N Hη r - 1‖ ^ 2)
    (fun r => sq_nonneg _) (fun r hr => ⟨by
      rw [twisted_class_identity g hs KS k hk' D N H hH2N hr], odd_of_mem_localClass hs ha hr⟩)
  -- the model sides agree
  have hM : (((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
            (fun xi => ((‖finitePolynomialEval (twistedMollifier c s k) (multiplicativeState xi) *
                modelNumerator (primitiveTwist g (8 * s)) N t Hη xi - 1‖ ^ 2 : ℝ) : ℂ))) =
      (((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation (badPrimes g)
            ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
            (progressionState (classModulus g) s a)
            (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
              fullModelNumerator g N t H xi - 1‖ ^ 2 : ℝ)) : ℂ))) := by
    congr 1
    congr 1
    funext t
    congr 1
    exact (twisted_model_expectation g hs KS k U N t hksupp H (hH2N t) η 1).symm
  rw [hM] at hBbd
  -- the seminorm of the recombined weight
  have hM0 : 0 ≤ transferSeminorm H := transferSeminorm_nonneg H
  have hmax : max 1 (transferSeminorm Hη) ≤ Cg' * max 1 (transferSeminorm H) := by
    apply max_le
    · nlinarith [le_max_left 1 (transferSeminorm H)]
    · calc transferSeminorm Hη ≤ Cg * transferSeminorm H := hMη
        _ ≤ Cg' * max 1 (transferSeminorm H) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) hM0 (by linarith)
  have hmax2 : (max 1 (transferSeminorm Hη)) ^ 2 ≤ Cg' ^ 2 * (max 1 (transferSeminorm H)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hmax 2
  set Z := (∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier (twistedMollifier c s k) r *
                  transferNumerator (primitiveTwist g (8 * s)) D N Hη r - 1‖ ^ 2 : ℝ) : ℂ)
          else 0) with hZ
  set M := (((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation (badPrimes g)
            ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
            (progressionState (classModulus g) s a)
            (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
              fullModelNumerator g N t H xi - 1‖ ^ 2 : ℝ)) : ℂ))) with hMdef
  have hre : Z.re ≤ M.re + ‖Z - M‖ := by
    have := Complex.re_le_norm (Z - M)
    rw [Complex.sub_re] at this
    linarith
  have herr : B * (transferError D U N eps * (max 1 (transferSeminorm Hη)) ^ 2) ≤
      (B₁ + B₂) * Cg' ^ 2 * transferError D U N eps * (max 1 (transferSeminorm H)) ^ 2 := by
    have h0 : 0 ≤ transferError D U N eps * (max 1 (transferSeminorm Hη)) ^ 2 := by positivity
    calc B * (transferError D U N eps * (max 1 (transferSeminorm Hη)) ^ 2)
        ≤ (B₁ + B₂) * (transferError D U N eps * (max 1 (transferSeminorm Hη)) ^ 2) :=
          mul_le_mul_of_nonneg_right hBle h0
      _ ≤ (B₁ + B₂) * (transferError D U N eps *
            (Cg' ^ 2 * (max 1 (transferSeminorm H)) ^ 2)) := by gcongr
      _ = _ := by ring
  linarith

open scoped Classical in
/-- Uncentered upper bound on an actual primitive class.

Same setting as `primitiveClass_centered_le` (fixed `g`, `C`, `I`, `K_S`, and smooth `Φ ≥ 0` with
compact
support in `I`; the constant `C'` does not depend on the admissible class), with the square
`|K^full(χ_{sr}) T^full_{s,r}(H)|²` in place of the centered one, and the error `C' 𝓔 𝓜(H)²`:
`∑_{sr ∈ 𝒞_{g,s,a}} Φ(r/D) |K^full(χ_{sr}) T^full_{s,r}(H)|²
  ≤ (D/2) ∫ Φ(t) 𝔼_{int,S_g,η} |K^full(ξ) T^full(t,ξ;H)|² dt + C' 𝓔 𝓜(H)²`,
with `η = η_{Q_g,s,a}`. -/
theorem primitiveClass_uncentered_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ)
    (I : Set ℝ)
    (KS : (ℕ → ℂ) → ℂ) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
        (hΦ0 : ∀ x, 0 ≤ Φ x) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (s a : ℤ) (D U N eps : ℝ) (k : ℕ →₀ ℂ) (H : ℝ → ℝ → ℂ),
        (s = 1 ∨ s = -1) → IsCoprime a (classModulus g : ℤ) → s * a ≡ 1 [ZMOD 4] →
        TransferAdmissible g C I D U N eps k H →
          (∑' r : ℕ, if s * (r : ℤ) ∈ localClass g s a then
              Φ ((r : ℝ) / D) *
                ‖fixedLocalMollifier (badPrimes g) KS k
                      (fun p : ℕ => quadraticCharacter (s * (r : ℤ)) (p : ℤ)) *
                    fullClassNumerator g D N H s (r : ℤ)‖ ^ 2
            else 0) ≤
            ((((D / 2 : ℝ) : ℂ) *
              ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
                integerPrimeExpectation (badPrimes g)
                  ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
                  (progressionState (classModulus g) s a)
                  (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
                    fullModelNumerator g N t H xi‖ ^ 2 : ℝ)) : ℂ))).re +
              C' * transferError D U N eps * (transferSeminorm H) ^ 2) := by
  classical
  let extS : (↥(badPrimes g) → Fin 3) → ℕ → ℂ := fun st p =>
    if h : p ∈ badPrimes g then (((st ⟨p, h⟩ : Fin 3) : ℕ) : ℂ) - 1 else 0
  set K : ℝ := ∑ st : ↥(badPrimes g) → Fin 3, ‖KS (extS st)‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨B₁, hB₁0, hB₁⟩ :=
    transfer_uncentered hRP (primitiveTwist g (8 * 1)) (C * (K + 1)) I Φ hΦ hΦc
  obtain ⟨B₂, hB₂0, hB₂⟩ :=
    transfer_uncentered hRP (primitiveTwist g (8 * -1)) (C * (K + 1)) I Φ hΦ hΦc
  obtain ⟨Cg, hCg0, hCg⟩ := transferSeminorm_recombinedWeight_le hRP g
  set Cg' : ℝ := max Cg 1 with hCg'
  have hCg'1 : 1 ≤ Cg' := le_max_right _ _
  refine ⟨(B₁ + B₂) * Cg' ^ 2, by positivity, ?_⟩
  intro s a D U N eps k H hs ha hsa hadm
  obtain ⟨hIc, hIpos, hC0, hD16, hU1, hN1, hUD, hND, hUND, heps0, heps1, heps2, hksupp, hkbd,
    hHsm, hHsupp, hHbdd⟩ := id hadm
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD16
  have hD1 : 1 < D := by
    have := Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)
    linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hE0 : 0 ≤ transferError D U N eps := transferError_nonneg hadm
  have hH2N : ∀ t x : ℝ, 2 * N < x → H t x = 0 := fun t x hx =>
    hHsupp t x (fun h => by linarith [h.2.2])
  have hk' : ∀ u ∈ k.support, 0 < u ∧ Nat.Coprime u (badProduct g) :=
    fun u hu => ⟨(hksupp u hu).1, (hksupp u hu).2.2⟩
  set η := progressionState (classModulus g) s a with hη
  have heta : ∀ p ∈ badPrimes g, η p = -1 ∨ η p = 0 ∨ η p = 1 := progressionState_mem g s a
  set c : ℂ := KS (fun p => if p ∈ badPrimes g then η p else 0) with hc
  have hcK : ‖c‖ ≤ K := norm_fixedLocalFactor_le_sum g KS η heta
  have hη1 : ∀ p ∈ badPrimes g, ‖η p‖ ≤ 1 := by
    intro p hp
    rcases heta p hp with h | h | h <;> simp [h]
  obtain ⟨hBη, hMη⟩ := hCg N H η hN1 hHsm hHbdd hη1
  set Hη := recombinedWeight g N η H with hHη
  have hadm' : TransferAdmissible (primitiveTwist g (8 * s)) (C * (K + 1)) I D U N eps
      (twistedMollifier c s k) Hη :=
    transferAdmissible_twisted g hs hadm c K hcK Hη (contDiff_recombinedWeight g N η H hHsm)
      (recombinedWeight_eq_zero g I N η H hHsupp) hBη
  have htr : ∃ B : ℝ, B ≤ B₁ + B₂ ∧
      ‖(∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier (twistedMollifier c s k) r *
                  transferNumerator (primitiveTwist g (8 * s)) D N Hη r‖ ^ 2 : ℝ) : ℂ)
          else 0) -
        ((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
            (fun xi => ((‖finitePolynomialEval (twistedMollifier c s k) (multiplicativeState xi) *
                modelNumerator (primitiveTwist g (8 * s)) N t Hη xi‖ ^ 2 : ℝ) : ℂ))‖ ≤
        B * (transferError D U N eps * transferSeminorm Hη ^ 2) := by
    rcases hs with rfl | rfl
    · exact ⟨B₁, by linarith, hB₁ D U N eps _ _ hadm'⟩
    · exact ⟨B₂, by linarith, hB₂ D U N eps _ _ hadm'⟩
  obtain ⟨B, hBle, hBbd⟩ := htr
  -- the class sum is at most the odd sum
  have hsum := class_sum_le_odd_sum hΦc hΦ0 hD0 (localClass g s a) s
    (fun r : ℕ => ‖fixedLocalMollifier (badPrimes g) KS k
        (fun p : ℕ => quadraticCharacter (s * (r : ℤ)) (p : ℤ)) *
          fullClassNumerator g D N H s (r : ℤ)‖ ^ 2)
    (fun r : ℤ => ‖transferMollifier (twistedMollifier c s k) r *
        transferNumerator (primitiveTwist g (8 * s)) D N Hη r‖ ^ 2)
    (fun r => sq_nonneg _) (fun r hr => ⟨by
      rw [twisted_class_identity g hs KS k hk' D N H hH2N hr], odd_of_mem_localClass hs ha hr⟩)
  -- the model sides agree
  have hM : (((D / 2 : ℝ) : ℂ) * ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊U⌋₊ + ⌊2 * N⌋₊ + 1)).filter Nat.Prime) 0
            (fun xi => ((‖finitePolynomialEval (twistedMollifier c s k) (multiplicativeState xi) *
                modelNumerator (primitiveTwist g (8 * s)) N t Hη xi‖ ^ 2 : ℝ) : ℂ))) =
      (((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation (badPrimes g)
            ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
            (progressionState (classModulus g) s a)
            (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
              fullModelNumerator g N t H xi‖ ^ 2 : ℝ)) : ℂ))) := by
    congr 1
    congr 1
    funext t
    congr 1
    have := twisted_model_expectation g hs KS k U N t hksupp H (hH2N t) η 0
    simp only [sub_zero] at this
    exact this.symm
  rw [hM] at hBbd
  -- the seminorm of the recombined weight
  have hM0 : 0 ≤ transferSeminorm H := transferSeminorm_nonneg H
  have hMη0 : 0 ≤ transferSeminorm Hη := transferSeminorm_nonneg Hη
  have hmax : transferSeminorm Hη ≤ Cg' * transferSeminorm H :=
    le_trans hMη (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
  have hmax2 : transferSeminorm Hη ^ 2 ≤ Cg' ^ 2 * (transferSeminorm H) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hMη0 hmax 2
  set Z := (∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              ((‖transferMollifier (twistedMollifier c s k) r *
                  transferNumerator (primitiveTwist g (8 * s)) D N Hη r‖ ^ 2 : ℝ) : ℂ)
          else 0) with hZ
  set M := (((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation (badPrimes g)
            ((Finset.range (max ⌊2 * N⌋₊ ⌊U⌋₊ + 1)).filter Nat.Prime)
            (progressionState (classModulus g) s a)
            (fun xi => (((‖fixedLocalMollifier (badPrimes g) KS k xi *
              fullModelNumerator g N t H xi‖ ^ 2 : ℝ)) : ℂ))) with hMdef
  have hre : Z.re ≤ M.re + ‖Z - M‖ := by
    have := Complex.re_le_norm (Z - M)
    rw [Complex.sub_re] at this
    linarith
  have herr : B * (transferError D U N eps * transferSeminorm Hη ^ 2) ≤
      (B₁ + B₂) * Cg' ^ 2 * transferError D U N eps * (transferSeminorm H) ^ 2 := by
    have h0 : 0 ≤ transferError D U N eps * transferSeminorm Hη ^ 2 := by positivity
    calc B * (transferError D U N eps * transferSeminorm Hη ^ 2)
        ≤ (B₁ + B₂) * (transferError D U N eps * transferSeminorm Hη ^ 2) :=
          mul_le_mul_of_nonneg_right hBle h0
      _ ≤ (B₁ + B₂) * (transferError D U N eps *
            (Cg' ^ 2 * (transferSeminorm H) ^ 2)) := by gcongr
      _ = _ := by ring
  linarith


end AnalyticRankExpDecay

end
