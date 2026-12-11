module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Local.Factor

/-!
# Prime-by-prime separation implies local factorization

A prime `p` *separates* the cusp data of `g` (`PrimeSeparates g p`) if, in the coordinates
`(v_p(c₀), v_p(n))` against the prime-to-`p` data, the array `β(c₀, n)` (`c₀ ∣ q`, `n` nonzero and
`q`-smooth) has rank one:
`β(c₀, n) β(c₁, m) = β(c₀ ⊗_p c₁, n ⊗_p m) β(c₁ ⊗_p c₀, m ⊗_p n)`, where `c ⊗_p c'` takes the
`p`-part from `c` and the prime-to-`p` part from `c'` (`swapP`).

If every prime of `q` separates, `β` is a constant times a product of local functions
(`cuspCoeffLocal_of_separates`): fix a base point `(c*, n*)` with `β ≠ 0` (if there is none,
`C = 0`) and peel off one prime at a time,
`β(c₀, n) = β(c*, n*)^{1 - ω} ∏_p β(c* ⊗_p c₀, n* ⊗_p n)`; as `β ≥ 0`, no division is needed off
the support. A product formula `β(c, n) = F(v_p c, v_p n) G(c/p^{v_p c}, n/p^{v_p n})` gives
separation at `p` (`primeSeparates_of_beta_formula`); this is how both kinds of primes are treated.

## Main definitions

* `swapP p c c'`: the `p`-part of `c` times the prime-to-`p` part of `c'`.
* `PrimeSeparates g p`: rank one of `β` across the `p`-coordinate.

## Main results

* `cuspCoeffLocal_of_separates`: separation at every prime of `q` gives `CuspCoeffLocal g`.
* `primeSeparates_of_beta_formula`: a product formula for `β` gives `PrimeSeparates g p`.
-/

@[expose] public noncomputable section

open Complex

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local

open Hecke

/-- `c ⊗_p c'`: the `p`-part of `c` times the prime-to-`p` part of `c'`. -/
def swapP (p c c' : ℕ) : ℕ := p ^ c.factorization p * (c' / p ^ c'.factorization p)

/-- Rank one of `β` across the `p`-coordinate. -/
def PrimeSeparates (g : HolomorphicNewform) (p : ℕ) : Prop :=
  ∀ c₀ c₁ n m : ℕ, c₀ ∣ level g → c₁ ∣ level g → n ≠ 0 → m ≠ 0 →
    CuspDirichlet.IsSmooth g.q n → CuspDirichlet.IsSmooth g.q m →
      beta g c₀ n * beta g c₁ m =
        beta g (swapP p c₀ c₁) (swapP p n m) * beta g (swapP p c₁ c₀) (swapP p m n)

theorem swapP_ne_zero {p : ℕ} (hp : p.Prime) (c : ℕ) {c' : ℕ} (hc' : c' ≠ 0) :
    swapP p c c' ≠ 0 := by
  unfold swapP
  refine mul_ne_zero (pow_ne_zero _ hp.ne_zero) ?_
  exact Nat.ne_of_gt (Nat.ordCompl_pos p hc')

/-- `v_r(c ⊗_p c') = v_p(c)` for `r = p` and `v_r(c')` otherwise. -/
theorem factorization_swapP {p : ℕ} (hp : p.Prime) (c : ℕ) {c' : ℕ} (hc' : c' ≠ 0) (r : ℕ) :
    (swapP p c c').factorization r = if r = p then c.factorization p else c'.factorization r := by
  unfold swapP
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.ne_of_gt (Nat.ordCompl_pos p hc')),
    Finsupp.add_apply, Nat.factorization_ordCompl, hp.factorization_pow, Finsupp.single_apply]
  by_cases h : r = p
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Finsupp.erase_ne h]; simp

/-- `(p^b m)` has `p`-adic valuation `b` and `p`-free part `m`, for `p ∤ m`. -/
theorem factorization_pow_mul {p b m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hm0 : m ≠ 0) :
    (p ^ b * m).factorization p = b ∧ (p ^ b * m) / p ^ (p ^ b * m).factorization p = m := by
  have h1 : (p ^ b * m).factorization p = b := by
    rw [Nat.factorization_mul (pow_ne_zero b hp.ne_zero) hm0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  exact ⟨h1, by rw [h1, Nat.mul_div_cancel_left _ (pow_pos hp.pos b)]⟩

/-- `mixProd T a b ∣ q` for `a, b ∣ q`. -/
theorem mixProd_dvd {q a b : ℕ} (hq : q ≠ 0) (ha : a ∣ q) (hb : b ∣ q) (T : Finset ℕ) :
    mixProd T a b ∣ q := by
  have ha0 : a ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ ha))
  have hb0 : b ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ hb))
  rw [← Nat.factorization_le_iff_dvd (mixProd_ne_zero _ _ _) hq]
  intro r
  rw [mixProd_factorization_apply]
  split_ifs
  · exact (Nat.factorization_le_iff_dvd hb0 hq).mpr hb r
  · exact (Nat.factorization_le_iff_dvd ha0 hq).mpr ha r

/-- **Separation at every prime of `q` gives the local factorization** of `β`. -/
theorem cuspCoeffLocal_of_separates (g : HolomorphicNewform)
    (h : ∀ p ∈ g.q.primeFactors, PrimeSeparates g p) : CuspCoeffLocal g := by
  classical
  have hq0 : g.q ≠ 0 := NeZero.ne g.q
  set P := g.q.primeFactors
  -- the domain
  let D : ℕ × ℕ → Prop := fun x => x.1 ∣ g.q ∧ x.2 ≠ 0 ∧ CuspDirichlet.IsSmooth g.q x.2
  by_cases hB : ∃ B : ℕ × ℕ, D B ∧ beta g B.1 B.2 ≠ 0
  swap
  · push Not at hB
    refine ⟨0, fun _ _ _ => 0, fun c₀ hc n hn hs => ?_⟩
    rw [zero_mul]
    exact hB (c₀, n) ⟨hc, hn, hs⟩
  obtain ⟨⟨c₀', n₀'⟩, ⟨hcB, hnB, hsB⟩, hβB⟩ := hB
  have hcB0 : c₀' ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hcB))
  set b0 := beta g c₀' n₀'
  -- `ρ_p(b, e) = β(B with p-coordinates (b, e))`
  refine ⟨b0 / b0 ^ P.card, fun p b e => beta g (p ^ b * (c₀' / p ^ c₀'.factorization p))
    (p ^ e * (n₀' / p ^ n₀'.factorization p)), fun c hc n hn hs => ?_⟩
  have hc0 : c ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hc))
  -- the interpolating points
  have key : ∀ T ⊆ P, beta g (mixProd T c₀' c) (mixProd T n₀' n) * b0 ^ T.card =
      b0 * ∏ p ∈ T, beta g (swapP p c c₀') (swapP p n n₀') := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      have h1 : mixProd ∅ c₀' c = c₀' := Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) hcB0
        (fun r => by rw [mixProd_factorization_apply]; simp)
      have h2 : mixProd ∅ n₀' n = n₀' := Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) hnB
        (fun r => by rw [mixProd_factorization_apply]; simp)
      rw [h1, h2, Finset.card_empty, pow_zero, mul_one, Finset.prod_empty, mul_one]
    | insert p T hpT ih =>
      have hpP : p ∈ P := hT (Finset.mem_insert_self _ _)
      have hp := Nat.prime_of_mem_primeFactors hpP
      have ih' := ih (fun r hr => hT (Finset.mem_insert_of_mem hr))
      have hsep := h p hpP (mixProd (insert p T) c₀' c) c₀' (mixProd (insert p T) n₀' n) n₀'
        (mixProd_dvd hq0 hcB hc _) hcB (mixProd_ne_zero _ _ _) hnB
        ((isSmooth_mixProd (S := insert p T) (q := g.q)
          (fun r hr => Nat.dvd_of_mem_primeFactors (hT hr)) hnB).mpr hsB) hsB
      have e1 : swapP p (mixProd (insert p T) c₀' c) c₀' = swapP p c c₀' := by
        apply Nat.eq_of_factorization_eq (swapP_ne_zero hp _ hcB0) (swapP_ne_zero hp _ hcB0)
        intro r
        rw [factorization_swapP hp _ hcB0, factorization_swapP hp _ hcB0,
          mixProd_factorization_apply, ite_eq_left (Finset.mem_insert_self _ _)]
      have e2 : swapP p (mixProd (insert p T) n₀' n) n₀' = swapP p n n₀' := by
        apply Nat.eq_of_factorization_eq (swapP_ne_zero hp _ hnB) (swapP_ne_zero hp _ hnB)
        intro r
        rw [factorization_swapP hp _ hnB, factorization_swapP hp _ hnB,
          mixProd_factorization_apply, ite_eq_left (Finset.mem_insert_self _ _)]
      have e3 : swapP p c₀' (mixProd (insert p T) c₀' c) = mixProd T c₀' c := by
        apply Nat.eq_of_factorization_eq (swapP_ne_zero hp _ (mixProd_ne_zero _ _ _))
          (mixProd_ne_zero _ _ _)
        intro r
        rw [factorization_swapP hp _ (mixProd_ne_zero _ _ _), mixProd_factorization_apply,
          mixProd_factorization_apply]
        by_cases hr : r = p
        · subst hr; simp [hpT]
        · simp [hr, Finset.mem_insert]
      have e4 : swapP p n₀' (mixProd (insert p T) n₀' n) = mixProd T n₀' n := by
        apply Nat.eq_of_factorization_eq (swapP_ne_zero hp _ (mixProd_ne_zero _ _ _))
          (mixProd_ne_zero _ _ _)
        intro r
        rw [factorization_swapP hp _ (mixProd_ne_zero _ _ _), mixProd_factorization_apply,
          mixProd_factorization_apply]
        by_cases hr : r = p
        · subst hr; simp [hpT]
        · simp [hr, Finset.mem_insert]
      rw [e1, e2, e3, e4] at hsep
      rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]
      linear_combination b0 ^ T.card * hsep + beta g (swapP p c c₀') (swapP p n n₀') * ih'
  have hP := key P (subset_refl _)
  have h1 : mixProd P c₀' c = c :=
      Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) hc0 (fun r => by
    rw [mixProd_factorization_apply]
    split_ifs with hr
    · rfl
    · have h1 : c.factorization r = 0 := by
        by_contra h'
        exact hr (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
          (Nat.support_factorization c ▸ Finsupp.mem_support_iff.mpr h'),
          (Nat.dvd_of_mem_primeFactors (Nat.support_factorization c ▸
            Finsupp.mem_support_iff.mpr h')).trans hc, hq0⟩)
      have h2 : c₀'.factorization r = 0 := by
        by_contra h'
        exact hr (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
          (Nat.support_factorization c₀' ▸ Finsupp.mem_support_iff.mpr h'),
          (Nat.dvd_of_mem_primeFactors (Nat.support_factorization c₀' ▸
            Finsupp.mem_support_iff.mpr h')).trans hcB, hq0⟩)
      rw [h1, h2])
  have h2 : mixProd P n₀' n = n :=
      Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) hn (fun r => by
    rw [mixProd_factorization_apply]
    split_ifs with hr
    · rfl
    · have h1 : n.factorization r = 0 := by
        by_contra h'
        have hr' := Nat.prime_of_mem_primeFactors
          (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h')
        exact hr (Nat.mem_primeFactors.mpr ⟨hr', hs r hr' (Nat.dvd_of_mem_primeFactors
          (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h')), hq0⟩)
      have h2 : n₀'.factorization r = 0 := by
        by_contra h'
        have hr' := Nat.prime_of_mem_primeFactors
          (Nat.support_factorization n₀' ▸ Finsupp.mem_support_iff.mpr h')
        exact hr (Nat.mem_primeFactors.mpr ⟨hr', hsB r hr' (Nat.dvd_of_mem_primeFactors
          (Nat.support_factorization n₀' ▸ Finsupp.mem_support_iff.mpr h')), hq0⟩)
      rw [h1, h2])
  rw [h1, h2] at hP
  have hpow : b0 ^ P.card ≠ 0 := pow_ne_zero _ hβB
  rw [div_mul_eq_mul_div, eq_div_iff hpow, hP]
  congr 1

/-- **A product formula separates `p`**: if
`β(c, n) = F(v_p c, v_p n) G(c / p^{v_p c}, n / p^{v_p n})` for `c ∣ q` and `n ≠ 0`, then
`PrimeSeparates g p`. -/
theorem primeSeparates_of_beta_formula (g : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (h : ∃ (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ), ∀ c : ℕ, c ∣ level g → ∀ n : ℕ, n ≠ 0 →
      beta g c n = ((F (c.factorization p) (n.factorization p) *
        G (c / p ^ c.factorization p) (n / p ^ n.factorization p) : ℝ) : ℂ)) :
    PrimeSeparates g p := by
  obtain ⟨F, G, hFG⟩ := h
  have hq0 : g.q ≠ 0 := NeZero.ne g.q
  intro c₀ c₁ n m hc₀ hc₁ hn hm _ _
  have hc₀0 : c₀ ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hc₀))
  have hc₁0 : c₁ ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hc₁))
  have hsw : ∀ a a' : ℕ, a' ≠ 0 → (swapP p a a').factorization p = a.factorization p ∧
      swapP p a a' / p ^ (swapP p a a').factorization p = a' / p ^ a'.factorization p ∧
      swapP p a a' ≠ 0 := by
    intro a a' ha'
    have h := factorization_pow_mul (b := a.factorization p) hp (Nat.not_dvd_ordCompl hp ha')
      (Nat.ordCompl_pos p ha').ne'
    exact ⟨h.1, h.2, swapP_ne_zero hp a ha'⟩
  have hswdvd : ∀ a a', a ∣ level g → a' ∣ level g → swapP p a a' ∣ level g := by
    intro a a' ha ha'
    have ha0 : a ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ ha))
    have ha'0 : a' ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ ha'))
    unfold level at ha ha' ⊢
    rw [← Nat.factorization_le_iff_dvd (swapP_ne_zero hp a ha'0) hq0]
    intro r
    rw [factorization_swapP hp a ha'0 r]
    split_ifs with hr
    · rw [hr]; exact (Nat.factorization_le_iff_dvd ha0 hq0).mpr ha p
    · exact (Nat.factorization_le_iff_dvd ha'0 hq0).mpr ha' r
  obtain ⟨h1a, h1b, h1c⟩ := hsw c₀ c₁ hc₁0
  obtain ⟨h2a, h2b, h2c⟩ := hsw c₁ c₀ hc₀0
  obtain ⟨h3a, h3b, h3c⟩ := hsw n m hm
  obtain ⟨h4a, h4b, h4c⟩ := hsw m n hn
  rw [hFG c₀ hc₀ n hn, hFG c₁ hc₁ m hm, hFG _ (hswdvd c₀ c₁ hc₀ hc₁) _ h3c,
    hFG _ (hswdvd c₁ c₀ hc₁ hc₀) _ h4c, h1b, h2b, h3b, h4b, h1a, h2a, h3a, h4a]
  push_cast
  ring

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local
