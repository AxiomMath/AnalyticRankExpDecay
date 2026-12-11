module

public import AnalyticRankExpDecay.Shimura.ZeroOrder.Hecke.Factor

/-!
# Local factorization of the `q`-smooth cusp data implies `CuspSmoothRankOne`

`CuspCoeffLocal g` says that there are a constant `C` and local functions `ρ_p` with
`β(c₀, n) = C ∏_{p ∣ q} ρ_p(v_p(c₀), v_p(n))` for every `c₀ ∣ q` and every nonzero `q`-smooth `n`
(adelically: the global Whittaker function is a product of local ones). Then the Euler product
over `q`-smooth numbers writes `𝓟(c₀; s) = C ∏_{p ∣ q} ∑_{e ≥ 0} ρ_p(v_p c₀, e) p^{-es}`, which is
multiplicative in `c₀` coordinatewise; `v_p(gcd) = min` and `v_p(lcm) = max` give the rank-one
identity (`cuspSmoothRankOne_of_local`).

## Main definitions

* `CuspCoeffLocal`: the local factorization of `β(c₀, n)`.
* `mixProd S n m`: the number with the `p`-adic valuations of `m` at `p ∈ S` and of `n` elsewhere.

## Main results

* `mixProd_mul_mixProd`: `mixProd S n m · mixProd S m n = n m`.
* `cuspSmoothRankOne_of_local`: `CuspCoeffLocal g → CuspSmoothRankOne g`.
-/

@[expose] public noncomputable section

open Complex

namespace AnalyticRankExpDecay.Shimura.ZeroOrder.Local

open Hecke

/-- Local factorization of the grouped `q`-smooth cusp coefficients. -/
def CuspCoeffLocal (g : HolomorphicNewform) : Prop :=
  ∃ (C : ℂ) (ρ : ℕ → ℕ → ℕ → ℂ), ∀ c₀ : ℕ, c₀ ∣ level g → ∀ n : ℕ, n ≠ 0 →
    CuspDirichlet.IsSmooth g.q n →
      beta g c₀ n = C * ∏ p ∈ g.q.primeFactors, ρ p (c₀.factorization p) (n.factorization p)

/-! ### Swapping the parts of a pair at a set of primes -/

open Classical in
/-- The factorization taking `n` off `S` and `m` on `S`. -/
def mixF (S : Finset ℕ) (n m : ℕ) : ℕ →₀ ℕ :=
  n.factorization.filter (· ∉ S) + m.factorization.filter (· ∈ S)

/-- `n' = ∏_{p ∉ S} p^{v_p n} ∏_{p ∈ S} p^{v_p m}`. -/
def mixProd (S : Finset ℕ) (n m : ℕ) : ℕ := (mixF S n m).prod (· ^ ·)

theorem mixF_prime (S : Finset ℕ) (n m : ℕ) : ∀ p ∈ (mixF S n m).support, p.Prime := by
  intro p hp
  classical
  have : p ∈ n.factorization.support ∨ p ∈ m.factorization.support := by
    by_contra h
    push Not at h
    simp only [Finsupp.mem_support_iff, not_not] at h
    simp [mixF, Finsupp.filter_apply, h.1, h.2] at hp
  rcases this with h | h <;> exact Nat.prime_of_mem_primeFactors (by simpa using h)

theorem factorization_mixProd (S : Finset ℕ) (n m : ℕ) : (mixProd S n m).factorization = mixF S n
    m :=
  Nat.factorization_prod_pow_eq_self (mixF_prime S n m)

theorem mixProd_ne_zero (S : Finset ℕ) (n m : ℕ) : mixProd S n m ≠ 0 := by
  rw [mixProd, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (mixF_prime S n m p hp).ne_zero)

theorem mixProd_factorization_apply (S : Finset ℕ) (n m p : ℕ) :
    (mixProd S n m).factorization p = if p ∈ S then m.factorization p else n.factorization p := by
  classical
  rw [factorization_mixProd, mixF, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  split_ifs <;> simp_all

/-- The swap of a pair at `S` (identity if a coordinate vanishes). -/
def swapPair (S : Finset ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  if z.1 = 0 ∨ z.2 = 0 then z else (mixProd S z.1 z.2, mixProd S z.2 z.1)

theorem swapPair_swapPair (S : Finset ℕ) (z : ℕ × ℕ) : swapPair S (swapPair S z) = z := by
  by_cases h : z.1 = 0 ∨ z.2 = 0
  · simp [swapPair, h]
  · push Not at h
    have h1 : swapPair S z = (mixProd S z.1 z.2, mixProd S z.2 z.1) := by
      simp [swapPair, h.1, h.2]
    have h2 : swapPair S (mixProd S z.1 z.2, mixProd S z.2 z.1) =
        (mixProd S (mixProd S z.1 z.2) (mixProd S z.2 z.1), mixProd S (mixProd S z.2 z.1)
            (mixProd S z.1 z.2)) := by
      simp [swapPair, mixProd_ne_zero]
    rw [h1, h2]
    ext
    · apply Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) h.1
      intro p
      rw [mixProd_factorization_apply, mixProd_factorization_apply, mixProd_factorization_apply]
      split_ifs <;> rfl
    · apply Nat.eq_of_factorization_eq (mixProd_ne_zero _ _ _) h.2
      intro p
      rw [mixProd_factorization_apply, mixProd_factorization_apply, mixProd_factorization_apply]
      split_ifs <;> rfl

/-- `mixProd S n m · mixProd S m n = n m`. -/
theorem mixProd_mul_mixProd (S : Finset ℕ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    mixProd S n m * mixProd S m n = n * m := by
  apply Nat.eq_of_factorization_eq (mul_ne_zero (mixProd_ne_zero _ _ _) (mixProd_ne_zero _ _ _))
    (mul_ne_zero hn hm)
  intro p
  rw [Nat.factorization_mul (mixProd_ne_zero _ _ _) (mixProd_ne_zero _ _ _), Nat.factorization_mul
      hn hm,
    Finsupp.add_apply, Finsupp.add_apply, mixProd_factorization_apply, mixProd_factorization_apply]
  split_ifs <;> ring

/-- For a set `S` of primes of `q`, `mixProd S n m` is `q`-smooth if and only if `n` is. -/
theorem isSmooth_mixProd {q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p ∣ q) {n m : ℕ} (hn : n ≠ 0) :
    CuspDirichlet.IsSmooth q (mixProd S n m) ↔ CuspDirichlet.IsSmooth q n := by
  constructor
  · intro h p hp hpn
    by_cases hpS : p ∈ S
    · exact hS p hpS
    · apply h p hp
      rw [hp.dvd_iff_one_le_factorization (mixProd_ne_zero _ _ _), mixProd_factorization_apply,
        ite_eq_right hpS]
      exact (hp.dvd_iff_one_le_factorization hn).mp hpn
  · intro h p hp hpn
    by_cases hpS : p ∈ S
    · exact hS p hpS
    · rw [hp.dvd_iff_one_le_factorization (mixProd_ne_zero _ _ _), mixProd_factorization_apply,
        ite_eq_right hpS, ← hp.dvd_iff_one_le_factorization hn] at hpn
      exact h p hp hpn

/-- **Local factorization gives rank one** of the `q`-smooth parts. -/
theorem cuspSmoothRankOne_of_local (g : HolomorphicNewform) (h : CuspCoeffLocal g) :
    CuspSmoothRankOne g := by
  obtain ⟨C, ρ, hρ⟩ := h
  intro c₀ c₁ h₀ h₁ s hs
  have hq0 : g.q ≠ 0 := NeZero.ne g.q
  have hc₀ : c₀ ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ h₀))
  have hc₁ : c₁ ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ h₁))
  classical
  set S := g.q.primeFactors.filter (fun p => c₁.factorization p < c₀.factorization p) with hS
  have hSq : ∀ p ∈ S, p ∣ g.q := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsum : ∀ c, c ∣ level g → Summable (fun n => ‖LSeries.term (smoothPart g c) s n‖) :=
    fun c _ => summable_norm_iff.mpr (lseriesSummable_smoothPart g c hs)
  have hgl : Nat.gcd c₀ c₁ ∣ level g := (Nat.gcd_dvd_left _ _).trans h₀
  have hll : Nat.lcm c₀ c₁ ∣ level g := Nat.lcm_dvd h₀ h₁
  unfold smoothRS LSeries
  rw [tsum_mul_tsum_of_summable_norm (hsum c₀ h₀) (hsum c₁ h₁),
    tsum_mul_tsum_of_summable_norm (hsum _ hgl) (hsum _ hll)]
  let e : ℕ × ℕ ≃ ℕ × ℕ := ⟨swapPair S, swapPair S, swapPair_swapPair S, swapPair_swapPair S⟩
  rw [← e.tsum_eq]
  refine tsum_congr (fun z => ?_)
  obtain ⟨n, m⟩ := z
  by_cases hz : n = 0 ∨ m = 0
  · have : e (n, m) = (n, m) := by simp [e, swapPair, hz]
    rw [this]
    rcases hz with rfl | rfl <;> simp
  push Not at hz
  have hez : e (n, m) = (mixProd S n m, mixProd S m n) := by simp [e, swapPair, hz.1, hz.2]
  rw [hez]
  simp only
  rw [LSeries.term_of_ne_zero hz.1, LSeries.term_of_ne_zero hz.2,
    LSeries.term_of_ne_zero (mixProd_ne_zero _ _ _), LSeries.term_of_ne_zero
        (mixProd_ne_zero _ _ _)]
  have hpow : (((mixProd S n m : ℕ) : ℂ) ^ s) * (((mixProd S m n : ℕ) : ℂ) ^ s) =
      ((n : ℂ) ^ s) * ((m : ℂ) ^ s) := by
    rw [← natCast_mul_natCast_cpow, ← natCast_mul_natCast_cpow, ← Nat.cast_mul, ← Nat.cast_mul,
      mixProd_mul_mixProd S hz.1 hz.2]
  rw [div_mul_div_comm, div_mul_div_comm, hpow]
  congr 1
  have hsn := isSmooth_mixProd hSq hz.1 (m := m) (q := g.q)
  have hsm := isSmooth_mixProd hSq hz.2 (m := n) (q := g.q)
  unfold smoothPart
  by_cases hn : CuspDirichlet.IsSmooth g.q n
  · by_cases hm : CuspDirichlet.IsSmooth g.q m
    · rw [ite_eq_left (show n ≠ 0 ∧ CuspDirichlet.IsSmooth g.q n from ⟨hz.1, hn⟩),
        ite_eq_left (show m ≠ 0 ∧ CuspDirichlet.IsSmooth g.q m from ⟨hz.2, hm⟩),
        ite_eq_left (show mixProd S n m ≠ 0 ∧ CuspDirichlet.IsSmooth g.q (mixProd S n m) from
          ⟨mixProd_ne_zero _ _ _, hsn.mpr hn⟩),
        ite_eq_left (show mixProd S m n ≠ 0 ∧ CuspDirichlet.IsSmooth g.q (mixProd S m n) from
          ⟨mixProd_ne_zero _ _ _, hsm.mpr hm⟩),
        hρ c₀ h₀ _ (mixProd_ne_zero _ _ _) (hsn.mpr hn), hρ c₁ h₁ _ (mixProd_ne_zero _ _ _)
            (hsm.mpr hm),
        hρ _ hgl n hz.1 hn, hρ _ hll m hz.2 hm, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_mul_mul_comm C, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [Nat.factorization_gcd hc₀ hc₁, Nat.factorization_lcm hc₀ hc₁, Finsupp.inf_apply,
        Finsupp.sup_apply, mixProd_factorization_apply, mixProd_factorization_apply]
      by_cases hpS : p ∈ S
      · have hlt : c₁.factorization p < c₀.factorization p := (Finset.mem_filter.mp hpS).2
        rw [ite_eq_left hpS, ite_eq_left hpS, min_eq_right hlt.le, max_eq_left hlt.le]
        ring
      · have hle : c₀.factorization p ≤ c₁.factorization p := by
          by_contra hc; exact hpS (Finset.mem_filter.mpr ⟨hp, by omega⟩)
        rw [ite_eq_right hpS, ite_eq_right hpS, min_eq_left hle, max_eq_right hle]
    · rw [ite_eq_right (show ¬ (m ≠ 0 ∧ CuspDirichlet.IsSmooth g.q m) from fun h => hm h.2),
        ite_eq_right (show ¬ (mixProd S m n ≠ 0 ∧ CuspDirichlet.IsSmooth g.q (mixProd S m n)) from
          fun h => hm (hsm.mp h.2))]; simp
  · rw [ite_eq_right (show ¬ (n ≠ 0 ∧ CuspDirichlet.IsSmooth g.q n) from fun h => hn h.2),
      ite_eq_right (show ¬ (mixProd S n m ≠ 0 ∧ CuspDirichlet.IsSmooth g.q (mixProd S n m)) from
        fun h => hn (hsn.mp h.2))]; simp

end AnalyticRankExpDecay.Shimura.ZeroOrder.Local
