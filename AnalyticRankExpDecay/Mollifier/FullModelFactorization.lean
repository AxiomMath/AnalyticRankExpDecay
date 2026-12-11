module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import Mathlib.Tactic.TypeStar

/-!
# The full numerator as a model numerator

Shared machinery for the fixed-local-factor recombination. Write `S_g` for the bad primes of `g`
and `P_g = ∏_{p ∈ S_g} p`. Every `n ≥ 1` factors uniquely as `n = b n₀` with the primes of `b` in
`S_g` and `n₀` coprime to `P_g`; by the Hecke relations and the multiplicativity of the prime
states this turns the full numerator `T^full(t, ξ; H)` into the model numerator
`T(t, ξ; H^η)` of the recombined weight `H^η = recombinedWeight g N η H`, as soon as the prime
state `ξ` agrees with the fixed state `η` on `S_g`.

The file also records how the explicit finite prime expectations marginalize over coordinates
that an observable does not read, the expression of the Kronecker symbol at a positive integer as
a multiplicative state, and the smoothness and support of the recombined weight.

## Main results

* `Mollifier.finitePrimeExpectation_eq_of_dependsOn`: an observable reading only the coordinates
  in `Q ⊆ P \ S` has the same expectation over `Q` with no fixed primes.
* `Mollifier.quadraticCharacter_natCast_eq_multiplicativeState`: `χ_Δ(n)` is the multiplicative
  state of the
  values `χ_Δ(p)`.
* `Mollifier.fullModelNumerator_eq`: `T^full(t, ξ; H) = T(t, ξ; H^η)` when `ξ = η` on `S_g`.
* `Mollifier.contDiff_recombinedWeight`, `Mollifier.recombinedWeight_eq_zero`: smoothness and
  support of `H^η`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.4 (restriction to a fixed
  congruence class).
-/

@[expose] public section

namespace AnalyticRankExpDecay

namespace Mollifier

open Finset

open scoped Pointwise

/-! ### Finite prime expectations -/

theorem sum_primeStateLaw_ofReal (ν : ℕ → ℝ) (p : ℕ) :
    ∑ j : Fin 3, ((primeStateLaw ν p j : ℝ) : ℂ) = 1 := by
  have h : ∑ j : Fin 3, primeStateLaw ν p j = 1 := by
    simp [primeStateLaw, Fin.sum_univ_succ]
    ring
  rw [← Complex.ofReal_sum, h, Complex.ofReal_one]

/-- Summing independent coordinates not used by an observable leaves its expectation unchanged. -/
theorem sum_mul_prod_eq_sum_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Prop) [DecidablePred T] (w : ι → Fin 3 → ℂ)
    (hw : ∀ i, ∑ j : Fin 3, w i j = 1) (A : ({i // T i} → Fin 3) → ℂ) :
    (∑ ξ : ι → Fin 3, A (fun i => ξ i) * ∏ i, w i (ξ i)) =
      ∑ ξ : {i // T i} → Fin 3, A ξ * ∏ i : {i // T i}, w i (ξ i) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd T (fun _ => Fin 3)
  have hsplit (ξ : ι → Fin 3) :
      (∏ i, w i (ξ i)) =
        (∏ i : {i // T i}, w i (ξ i)) * ∏ i : {i // ¬T i}, w i (ξ i) :=
    (Fintype.prod_subtype_mul_prod_subtype T (fun i => w i (ξ i))).symm
  have he : (∑ ξ : ι → Fin 3, A (fun i => ξ i) * ∏ i, w i (ξ i)) =
      ∑ ζ : ({i // T i} → Fin 3) × ({i // ¬T i} → Fin 3),
        (A ζ.1 * ∏ i : {i // T i}, w i (ζ.1 i)) *
          ∏ i : {i // ¬T i}, w i (ζ.2 i) := by
    apply Fintype.sum_equiv e
    intro ξ
    rw [hsplit]
    exact (mul_assoc _ _ _).symm
  rw [he, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ξ _
  dsimp only
  rw [← Finset.mul_sum]
  have hn : (∑ ζ : {i // ¬T i} → Fin 3, ∏ i : {i // ¬T i}, w i (ζ i)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i // ¬T i}) (j : Fin 3) => w i j)]
    simp_rw [hw]
    simp
  rw [hn, mul_one]

/-- An observable depending only on the coordinates in `Q ⊆ P \ S` has the same expectation as
over `Q` alone with no fixed primes. -/
theorem finitePrimeExpectation_eq_of_dependsOn (ν : ℕ → ℝ) (S P Q : Finset ℕ) (η η' : ℕ → ℂ)
    (hQP : Q ⊆ P) (hQS : ∀ p ∈ Q, p ∉ S) (A : (ℕ → ℂ) → ℂ)
    (hA : ∀ ξ ζ : ℕ → ℂ, (∀ p ∈ Q, ξ p = ζ p) → A ξ = A ζ) :
    finitePrimeExpectation ν S η P A = finitePrimeExpectation ν ∅ η' Q A := by
  classical
  let T : ↥(P \ S) → Prop := fun p => (p : ℕ) ∈ Q
  have hmem : ∀ p : ↥(Q \ (∅ : Finset ℕ)), (p : ℕ) ∈ P \ S := fun p => by
    have h := (Finset.mem_sdiff.mp p.2).1
    exact Finset.mem_sdiff.mpr ⟨hQP h, hQS _ h⟩
  let e : {p : ↥(P \ S) // T p} ≃ ↥(Q \ (∅ : Finset ℕ)) :=
    { toFun := fun p => ⟨p.1.1, Finset.mem_sdiff.mpr ⟨p.2, Finset.notMem_empty _⟩⟩
      invFun := fun p => ⟨⟨p.1, hmem p⟩, (Finset.mem_sdiff.mp p.2).1⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  let ep := Equiv.piCongrLeft (fun _ : ↥(Q \ (∅ : Finset ℕ)) => Fin 3) e
  let B : ({p : ↥(P \ S) // T p} → Fin 3) → ℂ :=
    fun ζ => A (finitePrimeExtension ∅ η' Q (ep ζ))
  have hobs (s : ↥(P \ S) → Fin 3) :
      A (finitePrimeExtension S η P s) = B (fun p => s p) := by
    apply hA
    intro p hp
    have h1 : p ∈ P \ S := Finset.mem_sdiff.mpr ⟨hQP hp, hQS p hp⟩
    have h2 : p ∈ Q \ (∅ : Finset ℕ) := Finset.mem_sdiff.mpr ⟨hp, Finset.notMem_empty _⟩
    have h3 : (⟨p, h2⟩ : ↥(Q \ (∅ : Finset ℕ))) = e ⟨⟨p, h1⟩, hp⟩ := rfl
    simp only [finitePrimeExtension, dite_eq_left h1, dite_eq_left h2]
    rw [h3, Equiv.piCongrLeft_apply_apply]
  unfold finitePrimeExpectation
  simp_rw [hobs]
  rw [sum_mul_prod_eq_sum_subtype T (fun p j => ((primeStateLaw ν p j : ℝ) : ℂ))
    (fun p => sum_primeStateLaw_ofReal ν p) B]
  apply Fintype.sum_equiv ep
  intro ζ
  congr 1
  apply Fintype.prod_equiv e
  intro p
  change ((primeStateLaw ν (p.1 : ℕ) (ζ p) : ℝ) : ℂ) =
    ((primeStateLaw ν (p.1 : ℕ) (ep ζ (e p)) : ℝ) : ℂ)
  rw [Equiv.piCongrLeft_apply_apply]

/-! ### Multiplicative states and the Kronecker symbol -/

/-- The Kronecker symbol at a positive integer is the multiplicative state of its prime values. -/
theorem quadraticCharacter_natCast_eq_multiplicativeState (Δ : ℤ) {n : ℕ} (hn : 0 < n) :
    quadraticCharacter Δ (n : ℤ) =
      multiplicativeState (fun p => quadraticCharacter Δ (p : ℤ)) n := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hneg : ¬ ((n : ℤ) < 0 ∧ Δ < 0) := fun h => by omega
  unfold quadraticCharacter multiplicativeState
  rw [ite_eq_right hn0, ite_eq_right hneg, one_mul, Int.natAbs_natCast]
  apply Finsupp.prod_congr
  intro p hp
  have hpp : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  have hp0 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hpneg : ¬ (((p : ℕ) : ℤ) < 0 ∧ Δ < 0) := fun h => by omega
  dsimp only
  rw [ite_eq_right hp0, ite_eq_right hpneg, one_mul, Int.natAbs_natCast, hpp.factorization,
    Finsupp.prod_single_index (by simp), pow_one]

/-! ### Splitting off the `S`-part -/

theorem not_dvd_of_coprime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n p : ℕ}
    (hn : Nat.Coprime n (∏ q ∈ S, q)) (hp : p ∈ S) : ¬ p ∣ n := by
  intro hpn
  have h := Nat.Coprime.coprime_dvd_left hpn hn
  exact (Nat.Prime.coprime_iff_not_dvd (hS p hp)).mp h (Finset.dvd_prod_of_mem _ hp)

/-- An integer with primes in `S` is coprime to every integer coprime to `∏_{q ∈ S} q`. -/
theorem coprime_of_primeFactors_subset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b n : ℕ}
    (hb0 : b ≠ 0) (hb : b.primeFactors ⊆ S) (hn : Nat.Coprime n (∏ q ∈ S, q)) :
    Nat.Coprime b n := by
  apply Nat.coprime_of_dvd
  intro k hk hkb hkn
  have hkS : k ∈ S := hb (Nat.mem_primeFactors.mpr ⟨hk, hkb, hb0⟩)
  exact not_dvd_of_coprime_prod hS hn hkS hkn

/-- The `S`-part of the factorization of `b n` is that of `b`. -/
theorem factorization_mul_filter_mem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b n : ℕ}
    (hb0 : b ≠ 0) (hn0 : n ≠ 0) (hb : b.primeFactors ⊆ S) (hn : Nat.Coprime n (∏ q ∈ S, q)) :
    (b * n).factorization.filter (· ∈ S) = b.factorization := by
  classical
  ext p
  rw [Finsupp.filter_apply, Nat.factorization_mul hb0 hn0, Finsupp.add_apply]
  split_ifs with hp
  · rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime_prod hS hn hp), add_zero]
  · have h : p ∉ b.primeFactors := fun h => hp (hb h)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
    rw [h]

/-- A prime dividing `∏_{q ∈ S} q` lies in `S`, for a set `S` of primes. -/
theorem mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {k : ℕ} (hk : k.Prime)
    (h : k ∣ ∏ q ∈ S, q) : k ∈ S := by
  obtain ⟨q, hq, hkq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hk) _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hk (hS q hq)).mp hkq]

/-- Every `n ≥ 1` splits as `b n₀` with the primes of `b` in `S` and `n₀` coprime to `∏_{p∈S} p`. -/
theorem exists_mul_eq_of_coprime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∃ b n₀ : ℕ, b ≠ 0 ∧ n₀ ≠ 0 ∧ b.primeFactors ⊆ S ∧ Nat.Coprime n₀ (∏ q ∈ S, q) ∧
      b * n₀ = n := by
  classical
  let f₁ := n.factorization.filter (· ∈ S)
  let f₂ := n.factorization.filter (fun p => ¬ p ∈ S)
  have hpr : ∀ f : ℕ →₀ ℕ, f.support ⊆ n.factorization.support → ∀ p ∈ f.support, p.Prime :=
    fun f hf p hp => Nat.prime_of_mem_primeFactors
        (by simpa [Nat.support_factorization] using hf hp)
  have h₁ : ∀ p ∈ f₁.support, p.Prime := hpr f₁ (fun p hp => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hp; exact hp.1)
  have h₂ : ∀ p ∈ f₂.support, p.Prime := hpr f₂ (fun p hp => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hp; exact hp.1)
  refine ⟨f₁.prod (· ^ ·), f₂.prod (· ^ ·), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finsupp.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (h₁ p hp).ne_zero
  · exact Finsupp.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (h₂ p hp).ne_zero
  · intro p hp
    rw [← Nat.support_factorization, Nat.factorization_prod_pow_eq_self h₁] at hp
    rw [Finsupp.support_filter, Finset.mem_filter] at hp
    exact hp.2
  · apply Nat.coprime_of_dvd
    intro k hk hkn hkS
    have hkS' := mem_of_prime_dvd_prod hS hk hkS
    have hne : f₂.prod (· ^ ·) ≠ 0 :=
      Finsupp.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (h₂ p hp).ne_zero
    have hk' : k ∈ (f₂.prod (· ^ ·)).primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkn, hne⟩
    rw [← Nat.support_factorization, Nat.factorization_prod_pow_eq_self h₂,
      Finsupp.support_filter, Finset.mem_filter] at hk'
    exact hk'.2 hkS'
  · rw [← Finsupp.prod_add_index' (h := fun p k => p ^ k) (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), Finsupp.filter_add_filter_not]
    apply Nat.eq_of_factorization_eq
    · exact Finsupp.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _
        (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).ne_zero
    · exact hn
    · intro p
      rw [Nat.factorization_prod_pow_eq_self]
      intro q hq
      exact Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)

/-- The splitting `n = b n₀` of `exists_mul_eq_of_coprime_prod` is unique. -/
theorem eq_of_mul_eq_of_coprime_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b n b' n' : ℕ}
    (hb0 : b ≠ 0) (hn0 : n ≠ 0) (hb : b.primeFactors ⊆ S) (hn : Nat.Coprime n (∏ q ∈ S, q))
    (hb0' : b' ≠ 0) (hn0' : n' ≠ 0) (hb' : b'.primeFactors ⊆ S)
    (hn' : Nat.Coprime n' (∏ q ∈ S, q)) (h : b * n = b' * n') : b = b' ∧ n = n' := by
  classical
  have h1 := factorization_mul_filter_mem hS hb0 hn0 hb hn
  have h2 := factorization_mul_filter_mem hS hb0' hn0' hb' hn'
  rw [h] at h1
  have hbb : b = b' := Nat.eq_of_factorization_eq hb0 hb0' fun p => by rw [← h1, h2]
  subst hbb
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb0) h⟩

/-! ### The full numerator as a model numerator with the recombined weight -/

/-- **Full = model with the recombined weight.** If `H(t, x) = 0` for `x > 2N` and the prime state
`ξ` equals the fixed state `η` on `S_g`, then `T^full(t, ξ; H) = T(t, ξ; H^η)`. -/
theorem fullModelNumerator_eq (g : HolomorphicNewform) (N t : ℝ)
    (H : ℝ → ℝ → ℂ) (η ξ : ℕ → ℂ) (hH : ∀ x : ℝ, 2 * N < x → H t x = 0)
    (hξ : ∀ p ∈ badPrimes g, ξ p = η p) :
    fullModelNumerator g N t H ξ = modelNumerator g N t (recombinedWeight g N η H) ξ := by
  classical
  have hS : ∀ p ∈ badPrimes g, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hP : badProduct g = ∏ q ∈ badPrimes g, q := rfl
  symm
  unfold modelNumerator recombinedWeight fixedPrimeNumeratorWeight fullModelNumerator
  rw [← Finset.sum_filter]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 * x.1 ≤ ⌊2 * N⌋₊)]
  swap
  · intro x _ hne
    by_contra hle
    apply hne
    have hlt : 2 * N < ((x.2 * x.1 : ℕ) : ℝ) := by
      have h1 : ⌊2 * N⌋₊ + 1 ≤ x.2 * x.1 := by omega
      have h2 : 2 * N < (⌊2 * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      calc 2 * N < (⌊2 * N⌋₊ : ℝ) + 1 := h2
        _ ≤ ((x.2 * x.1 : ℕ) : ℝ) := by exact_mod_cast h1
    have : H t ((x.2 : ℝ) * (x.1 : ℝ)) = 0 := by
      rw [← Nat.cast_mul]; exact hH _ hlt
    simp [this]
  apply Finset.sum_bij (fun x _ => x.2 * x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hx.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
    obtain ⟨h1, h2⟩ := eq_of_mul_eq_of_coprime_prod hS (by omega) (by omega) hx.1.2.2 (hP ▸
        hx.1.1.2)
      (by omega) (by omega) hy.1.2.2 (hP ▸ hy.1.1.2) hxy
    exact Prod.ext h2 h1
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    obtain ⟨b, n₀, hb0, hn0, hb, hn₀, hbn⟩ := exists_mul_eq_of_coprime_prod hS (n := n) (by omega)
    have hbn' : b ≤ n := hbn ▸ Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hn0)
    have hnn' : n₀ ≤ n := hbn ▸ Nat.le_mul_of_pos_left n₀ (Nat.pos_of_ne_zero hb0)
    refine ⟨(n₀, b), ?_, hbn⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨⟨by omega, by omega⟩, hP ▸ hn₀⟩, ⟨by omega, by omega⟩, hb⟩, by omega⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨⟨hn1, _⟩, hcop⟩, ⟨hb1, _⟩, hb⟩, _⟩ := hx
    have hcop' : Nat.Coprime x.1 (∏ q ∈ badPrimes g, q) := hP ▸ hcop
    have hbn : Nat.Coprime x.2 x.1 :=
      coprime_of_primeFactors_subset hS (by omega) hb hcop'
    have hlam := ofReal_normalizedHeckeCoeff_mul_of_coprime g hb1 hn1 hbn
    have hst : multiplicativeState ξ (x.2 * x.1) =
        multiplicativeState η x.2 * multiplicativeState ξ x.1 := by
      rw [multiplicativeState_mul ξ (by omega) (by omega)]
      congr 1
      exact multiplicativeState_congr_primeFactors fun p hp => hξ p (hb hp)
    have hσ : Real.smoothTransition (2 * (x.1 : ℝ) - 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : (1 : ℝ) ≤ x.1 := by exact_mod_cast hn1
      linarith
    have hw : ((x.2 * x.1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (x.2 : ℝ) ^ (-(1 / 2 : ℝ)) * (x.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rw [hlam, hst, hσ, hw, natCast_cpow_neg_half, natCast_cpow_neg_half]
    push_cast
    ring

/-! ### The transfer seminorm and the recombined weight -/

theorem transferSeminorm_nonneg (H : ℝ → ℝ → ℂ) : 0 ≤ transferSeminorm H := by
  apply Real.sSup_nonneg
  rintro a ⟨h, -, m, -, t, x, rfl⟩
  exact norm_nonneg _

/-- The recombined weight `H^η` of a smooth `H` is smooth. -/
theorem contDiff_recombinedWeight (g : HolomorphicNewform) (N : ℝ) (η : ℕ → ℂ)
    (H : ℝ → ℝ → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (recombinedWeight g N η H)) := by
  classical
  have hσ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      ((Real.smoothTransition (2 * p.2 - 1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hb : ∀ b : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => H p.1 ((b : ℝ) * p.2)) := fun b =>
    hH.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have : Function.uncurry (recombinedWeight g N η H) = fun p : ℝ × ℝ =>
      ∑ b ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun b => b.primeFactors ⊆ badPrimes g),
        ((normalizedHeckeCoeff g b : ℝ) : ℂ) * multiplicativeState η b *
          (b : ℂ) ^ (-(1 / 2 : ℂ)) *
            (((Real.smoothTransition (2 * p.2 - 1) : ℝ) : ℂ) * H p.1 ((b : ℝ) * p.2)) := by
    funext p
    simp only [Function.uncurry, recombinedWeight, fixedPrimeNumeratorWeight]
  rw [this]
  exact ContDiff.sum fun b _ => contDiff_const.mul (hσ.mul (hb b))

/-- The recombined weight vanishes outside `I × [1/2, 2N]` when `H` does. -/
theorem recombinedWeight_eq_zero (g : HolomorphicNewform) (I : Set ℝ) (N : ℝ) (η : ℕ → ℂ)
    (H : ℝ → ℝ → ℂ) (hH : ∀ t x : ℝ, ¬ (t ∈ I ∧ x ∈ Set.Icc (1 / 2 : ℝ) (2 * N)) → H t x = 0) :
    ∀ t x : ℝ, ¬ (t ∈ I ∧ x ∈ Set.Icc (1 / 2 : ℝ) (2 * N)) →
      recombinedWeight g N η H t x = 0 := by
  classical
  intro t x htx
  unfold recombinedWeight fixedPrimeNumeratorWeight
  apply Finset.sum_eq_zero
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_Icc] at hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1.1
  by_cases hx : x < 1 / 2
  · have : Real.smoothTransition (2 * x - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [this]
  · have hx : 1 / 2 ≤ x := not_lt.mp hx
    have hz : H t ((b : ℝ) * x) = 0 := by
      apply hH
      rintro ⟨ht, hbx1, hbx2⟩
      apply htx
      refine ⟨ht, hx, ?_⟩
      nlinarith
    simp [hz]

/-! ### Finite prime expectations: congruence and fixed coordinates -/

/-- The expectation only reads its observable at the extended assignments. -/
theorem finitePrimeExpectation_congr (ν : ℕ → ℝ) (S P : Finset ℕ) (η : ℕ → ℂ) (A B : (ℕ → ℂ) → ℂ)
    (h : ∀ s, A (finitePrimeExtension S η P s) = B (finitePrimeExtension S η P s)) :
    finitePrimeExpectation ν S η P A = finitePrimeExpectation ν S η P B := by
  unfold finitePrimeExpectation
  apply Finset.sum_congr rfl
  intro s _
  rw [h s]

/-- The extended assignment takes the fixed value `η p` at a fixed prime `p ∈ S`. -/
theorem finitePrimeExtension_of_mem (S P : Finset ℕ) (η : ℕ → ℂ) (s : ↥(P \ S) → Fin 3)
    {p : ℕ} (hp : p ∈ S) : finitePrimeExtension S η P s p = η p := by
  unfold finitePrimeExtension
  have : p ∉ P \ S := fun h => (Finset.mem_sdiff.mp h).2 hp
  rw [dite_eq_right this, ite_eq_left hp]

end Mollifier

end AnalyticRankExpDecay

end
