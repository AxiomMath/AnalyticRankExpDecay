module

public import Mathlib.Analysis.CStarAlgebra.Classes

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Euler products in three variables

Two facts about convergent infinite products of complex numbers (absolute convergence of
`∑ ‖f i - 1‖` gives `HasProd f (∏' i, f i)`, and a finite set of nonzero factors may be deleted),
and the Euler product of an absolutely summable function `T` on triples of positive integers which
is multiplicative on coprime triples: `∑ T = ∏_p ∑_{x} T(p^{x₁}, p^{x₂}, p^{x₃})`. The proof encodes
a triple of exponents in one natural number (`Nat.pairEquiv`) and reduces to the one-variable Euler
product `EulerProduct.eulerProduct_hasProd` for the multiplicative function `m ↦ T(Φ(m))`, where
`Φ(m) = (∏ p^{c₁(v_p m)}, ∏ p^{c₂(v_p m)}, ∏ p^{c₃(v_p m)})`.

## Main results

* `hasProd_tprod_of_summable_norm_sub_one`: `∑ ‖f i - 1‖ < ∞` implies `HasProd f (∏' i, f i)`.
* `hasProd_ite_mem_one`: deleting finitely many nonzero factors from a convergent product.
* `hasProd_tsum_triple_of_multiplicative`: the Euler product in three variables.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Infinite products -/

/-- Deleting a finite set of factors from a convergent product. -/
lemma hasProd_ite_mem_one {ι : Type*} [DecidableEq ι] {f : ι → ℂ} {a : ℂ}
    (hf : HasProd f a) (T : Finset ι) (hT : ∀ i ∈ T, f i ≠ 0) :
    HasProd (fun i => if i ∈ T then 1 else f i) (a * ∏ i ∈ T, (f i)⁻¹) := by
  have h2 : HasProd (fun i => if i ∈ T then (f i)⁻¹ else 1) (∏ i ∈ T, (f i)⁻¹) := by
    have : HasProd (fun i => if i ∈ T then (f i)⁻¹ else 1)
        (∏ i ∈ T, (fun i => if i ∈ T then (f i)⁻¹ else 1) i) :=
      hasProd_prod_of_ne_finset_one (fun b hb => ite_eq_right hb)
    rwa [Finset.prod_congr rfl (fun i hi => ite_eq_left hi)] at this
  convert hf.mul h2 using 1
  funext i
  by_cases hi : i ∈ T
  · simp only [hi, ite_true]
    exact (mul_inv_cancel₀ (hT i hi)).symm
  · simp [hi]


/-! ### Euler products for multiplicative functions of three variables -/


/-- The bijection `ℕ ≃ ℕ × ℕ × ℕ` used to encode three exponents in one; `0 ↦ (0,0,0)`. -/
private def tripleCode : ℕ ≃ ℕ × ℕ × ℕ :=
  Nat.pairEquiv.symm.trans ((Equiv.refl ℕ).prodCongr Nat.pairEquiv.symm)

private lemma tripleCode_zero : tripleCode 0 = (0, 0, 0) := by
  have h : Nat.pairEquiv.symm 0 = (0, 0) := by
    rw [Equiv.symm_apply_eq]
    change 0 = Nat.pair 0 0
    simp [Nat.pair]
  simp only [tripleCode, Equiv.trans_apply, Equiv.prodCongr_apply, h, Equiv.refl_apply,
    Prod.map]

private lemma tripleCode_symm_zero : tripleCode.symm (0, 0, 0) = 0 := by
  rw [Equiv.symm_apply_eq, tripleCode_zero]

/-- A component `∏_p p^{c(v_p m)}` of the encoding map. -/
private def tripleComp (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  m.factorization.prod fun p e => p ^ c e

private def code1 (e : ℕ) : ℕ := (tripleCode e).1

private def code2 (e : ℕ) : ℕ := (tripleCode e).2.1

private def code3 (e : ℕ) : ℕ := (tripleCode e).2.2

private lemma code1_zero : code1 0 = 0 := by
  simp [code1, tripleCode_zero]

private lemma code2_zero : code2 0 = 0 := by
  simp [code2, tripleCode_zero]

private lemma code3_zero : code3 0 = 0 := by
  simp [code3, tripleCode_zero]

private lemma tripleComp_pos (c : ℕ → ℕ) (m : ℕ) : 0 < tripleComp c m := by
  unfold tripleComp Finsupp.prod
  refine Finset.prod_pos fun p hp => pow_pos ?_ _
  exact (Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)).pos

private lemma tripleComp_factorization (c : ℕ → ℕ) (hc : c 0 = 0) (m : ℕ) :
    (tripleComp c m).factorization = m.factorization.mapRange c hc := by
  unfold tripleComp
  rw [← Finsupp.prod_mapRange_index (hf := hc) (h := fun p e => p ^ e) (fun p => pow_zero p)]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  have : p ∈ m.factorization.support := Finsupp.support_mapRange hp
  exact Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ this)

private lemma tripleComp_mul (c : ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) :
    tripleComp c (m * n) = tripleComp c m * tripleComp c n := by
  unfold tripleComp
  rw [Nat.factorization_mul hm hn]
  refine Finsupp.prod_add_index_of_disjoint ?_ _
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

private lemma tripleComp_primeFactors_subset (c : ℕ → ℕ) (hc : c 0 = 0) (m : ℕ) :
    (tripleComp c m).primeFactors ⊆ m.primeFactors := by
  intro p hp
  rw [← Nat.support_factorization, tripleComp_factorization c hc] at hp
  rw [← Nat.support_factorization]
  exact Finsupp.support_mapRange hp

private lemma tripleComp_prime_pow (c : ℕ → ℕ) (hc : c 0 = 0) {p : ℕ} (hp : p.Prime)
    (e : ℕ) : tripleComp c (p ^ e) = p ^ c e := by
  unfold tripleComp
  rw [hp.factorization_pow, Finsupp.prod_single_index (by rw [hc, pow_zero])]

/-- The encoding `ℕ → ℕ × ℕ × ℕ`, `0 ↦ (0,0,0)`, `m ↦ Φ(m)`. -/
private def tripleMap (m : ℕ) : ℕ × ℕ × ℕ :=
  if m = 0 then (0, 0, 0)
  else (tripleComp code1 m, tripleComp code2 m, tripleComp code3 m)

private lemma tripleMap_injective : Function.Injective tripleMap := by
  intro m n hmn
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · rw [hm, hn]
    · exfalso
      simp only [tripleMap, hm, hn, ite_true, ite_false, Prod.mk.injEq] at hmn
      have := tripleComp_pos code1 n
      omega
  · by_cases hn : n = 0
    · exfalso
      simp only [tripleMap, hm, hn, ite_true, ite_false, Prod.mk.injEq] at hmn
      have := tripleComp_pos code1 m
      omega
    · simp only [tripleMap, hm, hn, ite_false, Prod.mk.injEq] at hmn
      obtain ⟨h1, h2, h3⟩ := hmn
      apply Nat.eq_of_factorization_eq hm hn
      intro p
      have e1 := congrArg (fun k => k.factorization p) h1
      have e2 := congrArg (fun k => k.factorization p) h2
      have e3 := congrArg (fun k => k.factorization p) h3
      simp only [tripleComp_factorization _ code1_zero,
        tripleComp_factorization _ code2_zero,
        tripleComp_factorization _ code3_zero, Finsupp.mapRange_apply] at e1 e2 e3
      apply tripleCode.injective
      exact Prod.ext e1 (Prod.ext e2 e3)

private lemma exists_tripleMap_eq {x : ℕ × ℕ × ℕ} (h1 : x.1 ≠ 0) (h2 : x.2.1 ≠ 0)
    (h3 : x.2.2 ≠ 0) : ∃ m, tripleMap m = x := by
  classical
  have hprod : x.1 * x.2.1 * x.2.2 ≠ 0 := by positivity
  let G : ℕ →₀ ℕ := Finsupp.onFinset (x.1 * x.2.1 * x.2.2).primeFactors
    (fun p => if p.Prime then tripleCode.symm
      (x.1.factorization p, x.2.1.factorization p, x.2.2.factorization p) else 0) (by
      intro p hp
      by_cases hpp : p.Prime
      · rw [ite_eq_left hpp] at hp
        have hne : x.1.factorization p ≠ 0 ∨ x.2.1.factorization p ≠ 0 ∨
            x.2.2.factorization p ≠ 0 := by
          by_contra hc
          push Not at hc
          rw [hc.1, hc.2.1, hc.2.2, tripleCode_symm_zero] at hp
          exact hp rfl
        rw [Nat.mem_primeFactors]
        refine ⟨hpp, ?_, hprod⟩
        rcases hne with h | h | h
        · exact ((Nat.dvd_of_factorization_pos h).mul_right _).mul_right _
        · exact ((Nat.dvd_of_factorization_pos h).mul_left _).mul_right _
        · exact (Nat.dvd_of_factorization_pos h).mul_left _
      · rw [ite_eq_right hpp] at hp
        exact absurd rfl hp)
  have hG : ∀ p ∈ G.support, p.Prime := by
    intro p hp
    rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hp
    by_contra hpp
    exact hp (ite_eq_right hpp)
  have hmf : (G.prod (· ^ ·)).factorization = G := Nat.factorization_prod_pow_eq_self hG
  have hm0 : G.prod (· ^ ·) ≠ 0 := by
    unfold Finsupp.prod
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hG p hp).ne_zero
  refine ⟨G.prod (· ^ ·), ?_⟩
  simp only [tripleMap, hm0, ite_false]
  have key : ∀ (c : ℕ → ℕ) (hc : c 0 = 0) (y : ℕ), y ≠ 0 →
      (∀ p, p.Prime → c (G p) = y.factorization p) →
      tripleComp c (G.prod (· ^ ·)) = y := by
    intro c hc y hy hcy
    apply Nat.eq_of_factorization_eq (tripleComp_pos c _).ne' hy
    intro p
    rw [tripleComp_factorization c hc, Finsupp.mapRange_apply, hmf]
    by_cases hpp : p.Prime
    · exact hcy p hpp
    · rw [Finsupp.onFinset_apply, ite_eq_right hpp, hc,
        Nat.factorization_eq_zero_of_not_prime _ hpp]
  have hGp : ∀ p, p.Prime → G p = tripleCode.symm
      (x.1.factorization p, x.2.1.factorization p, x.2.2.factorization p) := by
    intro p hpp
    rw [Finsupp.onFinset_apply, ite_eq_left hpp]
  refine Prod.ext (key _ code1_zero _ h1 fun p hp => ?_)
    (Prod.ext (key _ code2_zero _ h2 fun p hp => ?_)
      (key _ code3_zero _ h3 fun p hp => ?_))
  · rw [hGp p hp, code1, Equiv.apply_symm_apply]
  · rw [hGp p hp, code2, Equiv.apply_symm_apply]
  · rw [hGp p hp, code3, Equiv.apply_symm_apply]

private lemma tripleComp_coprime {m n : ℕ} (hmn : m.Coprime n) :
    Nat.Coprime
      (tripleComp code1 m * tripleComp code2 m *
        tripleComp code3 m)
      (tripleComp code1 n * tripleComp code2 n *
        tripleComp code3 n) := by
  have hpos := fun c k => (tripleComp_pos c k).ne'
  have hsub : ∀ k : ℕ, (tripleComp code1 k * tripleComp code2 k *
      tripleComp code3 k).primeFactors ⊆ k.primeFactors := by
    intro k
    rw [Nat.primeFactors_mul (mul_ne_zero (hpos _ _) (hpos _ _)) (hpos _ _),
      Nat.primeFactors_mul (hpos _ _) (hpos _ _)]
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact tripleComp_primeFactors_subset _ code1_zero k
    · exact tripleComp_primeFactors_subset _ code2_zero k
    · exact tripleComp_primeFactors_subset _ code3_zero k
  rw [← Nat.disjoint_primeFactors (mul_ne_zero (mul_ne_zero (hpos _ _) (hpos _ _)) (hpos _ _))
    (mul_ne_zero (mul_ne_zero (hpos _ _) (hpos _ _)) (hpos _ _))]
  exact Disjoint.mono (hsub m) (hsub n) (Nat.Coprime.disjoint_primeFactors hmn)

/-- **Euler product in three variables.** A function `T` on triples of positive integers which is
multiplicative on coprime triples and absolutely summable is the product over the primes of its
local sums. -/
theorem hasProd_tsum_triple_of_multiplicative (T : ℕ × ℕ × ℕ → ℂ) (h1 : T (1, 1, 1) = 1)
    (h0 : ∀ x : ℕ × ℕ × ℕ, (x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0) → T x = 0)
    (hmul : ∀ x y : ℕ × ℕ × ℕ, 0 < x.1 → 0 < x.2.1 → 0 < x.2.2 → 0 < y.1 → 0 < y.2.1 →
      0 < y.2.2 → Nat.Coprime (x.1 * x.2.1 * x.2.2) (y.1 * y.2.1 * y.2.2) →
      T (x.1 * y.1, x.2.1 * y.2.1, x.2.2 * y.2.2) = T x * T y)
    (hs : Summable fun x => ‖T x‖) :
    HasProd (fun p : Nat.Primes => ∑' x : ℕ × ℕ × ℕ,
      T ((p : ℕ) ^ x.1, (p : ℕ) ^ x.2.1, (p : ℕ) ^ x.2.2)) (∑' x, T x) := by
  set F : ℕ → ℂ := fun m => T (tripleMap m) with hFdef
  have hoff : ∀ x ∉ Set.range tripleMap, T x = 0 := by
    intro x hx
    by_contra hT
    apply hx
    exact exists_tripleMap_eq (fun h => hT (h0 x (Or.inl h)))
      (fun h => hT (h0 x (Or.inr (Or.inl h)))) (fun h => hT (h0 x (Or.inr (Or.inr h))))
  have hF0 : F 0 = 0 := by
    simp only [F, tripleMap, ite_true]
    exact h0 _ (Or.inl rfl)
  have hF1 : F 1 = 1 := by
    simp only [F, tripleMap, one_ne_zero, ite_false]
    simp only [tripleComp, Nat.factorization_one, Finsupp.prod_zero_index]
    exact h1
  have hFmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n := by
    intro m n hmn
    by_cases hm : m = 0
    · subst hm
      rw [Nat.coprime_zero_left] at hmn
      subst hmn
      simp [hF0, hF1]
    by_cases hn : n = 0
    · subst hn
      rw [Nat.coprime_zero_right] at hmn
      subst hmn
      simp [hF0, hF1]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [F, tripleMap, hm, hn, hmn0, ite_false]
    rw [tripleComp_mul _ hm hn hmn, tripleComp_mul _ hm hn hmn,
      tripleComp_mul _ hm hn hmn]
    exact hmul (tripleComp code1 m, tripleComp code2 m,
      tripleComp code3 m) (tripleComp code1 n, tripleComp code2 n,
      tripleComp code3 n) (tripleComp_pos _ _) (tripleComp_pos _ _) (tripleComp_pos _ _)
      (tripleComp_pos _ _) (tripleComp_pos _ _) (tripleComp_pos _ _)
      (tripleComp_coprime hmn)
  have hFs : Summable fun m => ‖F m‖ :=
    (tripleMap_injective.summable_iff (f := fun x => ‖T x‖)
      (fun x hx => by simp [hoff x hx])).mpr hs
  have hE := EulerProduct.eulerProduct_hasProd hF1 hFmul hFs hF0
  have hlhs : ∀ p : Nat.Primes, ∑' e, F ((p : ℕ) ^ e) =
      ∑' x : ℕ × ℕ × ℕ, T ((p : ℕ) ^ x.1, (p : ℕ) ^ x.2.1, (p : ℕ) ^ x.2.2) := by
    intro p
    rw [← tripleCode.tsum_eq]
    congr 1
    funext e
    simp only [F, tripleMap, pow_ne_zero _ p.2.ne_zero, ite_false]
    rw [tripleComp_prime_pow _ code1_zero p.2,
      tripleComp_prime_pow _ code2_zero p.2,
      tripleComp_prime_pow _ code3_zero p.2]
    rfl
  have hrhs : ∑' m, F m = ∑' x, T x :=
    tripleMap_injective.tsum_eq (fun x hx => by
      by_contra h
      exact hx (hoff x h))
  rw [← hrhs]
  exact (funext hlhs) ▸ hE

end AnalyticRankExpDecay

end
