module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.NumberTheory.Squarefree.WeightedProgressionCount
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState

/-!
# The square good part of a squarefree progression average

Let `Q ≥ 1` with `8 ∣ Q`, `Φ ∈ C_c^∞((0, ∞))`, and `n = n_Q n₂²` with `n_Q` supported on the
primes of `Q` and `(n₂, Q) = 1`. For squarefree `r ≡ a (mod Q)` the Kronecker symbol splits as
`χ_{sr}(n) = χ_fixed(n_Q) · 1_{(n₂, r) = 1}` (`quadraticCharacter_mul_sq_eq`): on primes of `Q` it
only sees `sr` modulo `Q`, and on the odd primes of `n₂` it is a square. The sum over `r` is then
a squarefree count in a progression with a coprimality condition, whose asymptotic
(`Squarefree.exists_norm_tsum_squarefree_progression_sub_le`) gives the main term
`χ_fixed(n_Q) d_Q D (∫ Φ) ∏_{p ∣ n₂} p/(p+1)` with error `O(D^{1/2} n^{1/4})`.

## Main results

* `principal_progression_average`: the asymptotic of
  `∑_{r ≡ a (Q)} μ²(r) χ_{sr}(n) Φ(r/D)` when the non-`Q` part of `n` is a square.
-/

@[expose] public section

namespace AnalyticRankExpDecay

private theorem quadraticCharacter_natCast_eq_multiplicativeState (Δ : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadraticCharacter Δ (n : ℤ) = multiplicativeState (kroneckerLocal Δ) n := by
  have h0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have h1 : ¬ ((n : ℤ) < 0 ∧ Δ < 0) := fun h => by omega
  rw [quadraticCharacter, ite_eq_right h0, ite_eq_right h1, one_mul, Int.natAbs_natCast]
  rfl

private theorem kroneckerLocal_congr_of_dvd {Q : ℕ} {Δ Δ' : ℤ} {p : ℕ} (hpQ : p ∣ Q)
    (h8 : 8 ∣ Q) (h : Δ ≡ Δ' [ZMOD Q]) : kroneckerLocal Δ p = kroneckerLocal Δ' p := by
  have hmod : ∀ m : ℕ, m ∣ Q → Δ ≡ Δ' [ZMOD m] := fun m hm =>
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hm) h
  unfold kroneckerLocal
  by_cases h2 : p = 2
  · have h8' := hmod 8 h8
    have h2' : Δ % 2 = Δ' % 2 := by
      have := Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 8) h8'
      exact this
    rw [ite_eq_left h2, ite_eq_left h2]
    have h8'' : Δ % 8 = Δ' % 8 := by exact_mod_cast h8'
    rw [h2', h8'']
  · rw [ite_eq_right h2, ite_eq_right h2]
    have hc : ((Δ : ZMod p)) = ((Δ' : ZMod p)) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (hmod p hpQ)
    have hd : ((p : ℤ) ∣ Δ) ↔ ((p : ℤ) ∣ Δ') := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hc]
    have hs : IsSquare (Δ : ZMod p) ↔ IsSquare (Δ' : ZMod p) := by rw [hc]
    by_cases h1 : (p : ℤ) ∣ Δ'
    · rw [ite_eq_left (hd.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (hd.mp h)), ite_eq_right h1]
      by_cases h3 : IsSquare (Δ' : ZMod p)
      · rw [ite_eq_left (hs.mpr h3), ite_eq_left h3]
      · rw [ite_eq_right (fun h => h3 (hs.mp h)), ite_eq_right h3]

private theorem kroneckerLocal_sq_eq_one {Δ : ℤ} {p : ℕ} (h2 : p ≠ 2) (hd : ¬ (p : ℤ) ∣ Δ) :
    kroneckerLocal Δ p ^ 2 = 1 := by
  unfold kroneckerLocal
  rw [ite_eq_right h2, ite_eq_right hd]
  split_ifs <;> norm_num

private theorem quadraticCharacter_mul_sq_eq {Q : ℕ} (h8 : 8 ∣ Q) {s a : ℤ}
    (hs : s = -1 ∨ s = 1) {r : ℕ}
    (hr : (r : ℤ) ≡ a [ZMOD Q]) {nQ n2 : ℕ} (hnQ : 0 < nQ) (hn2 : 0 < n2)
    (hQp : ∀ p : ℕ, p.Prime → p ∣ nQ → p ∣ Q) (hc : Nat.Coprime n2 Q) :
    quadraticCharacter (s * r) ((nQ * n2 ^ 2 : ℕ) : ℤ) =
      progressionFixedCharacter Q s a nQ * (if n2.Coprime r then 1 else 0) := by
  classical
  have hsr : s * (r : ℤ) ≡ s * a [ZMOD Q] := Int.ModEq.mul_left s hr
  rw [quadraticCharacter_natCast_eq_multiplicativeState _ (by positivity),
    multiplicativeState_mul _ hnQ.ne' (by positivity),
    pow_two, multiplicativeState_mul _ hn2.ne' hn2.ne']
  congr 1
  · change nQ.factorization.prod (fun p e => kroneckerLocal (s * r) p ^ e) =
      nQ.factorization.prod (fun p e => progressionState Q s a p ^ e)
    refine Finsupp.prod_congr fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    have hpQ := hQp p hp.1 hp.2.1
    rw [progressionState, ite_eq_left hpQ, quadraticCharacter_prime_eq _ hp.1,
      kroneckerLocal_congr_of_dvd hpQ h8 hsr]
  · change n2.factorization.prod (fun p e => kroneckerLocal (s * r) p ^ e) *
      n2.factorization.prod (fun p e => kroneckerLocal (s * r) p ^ e) = _
    rw [← Finsupp.prod_mul]
    have hodd : ∀ p ∈ n2.factorization.support, p.Prime ∧ p ∣ n2 ∧ p ≠ 2 := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      refine ⟨hp.1, hp.2.1, fun h => ?_⟩
      subst h
      have h2Q : 2 ∣ Q := (by norm_num : 2 ∣ 8).trans h8
      have h1 : 2 ∣ Nat.gcd n2 Q := Nat.dvd_gcd hp.2.1 h2Q
      rw [hc.gcd_eq_one] at h1
      exact absurd (Nat.dvd_one.mp h1) (by norm_num)
    have hdvd : ∀ p : ℕ, ((p : ℤ) ∣ s * r ↔ p ∣ r) := by
      intro p
      rcases hs with rfl | rfl
      · rw [neg_one_mul, Int.dvd_neg]; exact Int.natCast_dvd_natCast
      · rw [one_mul]; exact Int.natCast_dvd_natCast
    split_ifs with hcop
    · refine Finset.prod_eq_one fun p hp => ?_
      obtain ⟨hpp, hpn, hp2⟩ := hodd p hp
      have hnr : ¬ (p : ℤ) ∣ s * r := by
        rw [hdvd]; intro hpr
        have h1 : p ∣ Nat.gcd n2 r := Nat.dvd_gcd hpn hpr
        rw [hcop.gcd_eq_one] at h1
        exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
      dsimp only
      rw [← mul_pow, ← pow_two, kroneckerLocal_sq_eq_one hp2 hnr, one_pow]
    · obtain ⟨p, hpp, hpn, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      have hp : p ∈ n2.factorization.support := by
        rw [Nat.support_factorization, Nat.mem_primeFactors]; exact ⟨hpp, hpn, hn2.ne'⟩
      refine Finset.prod_eq_zero hp ?_
      obtain ⟨_, _, hp2⟩ := hodd p hp
      have he : n2.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      dsimp only
      rw [kroneckerLocal_eq_zero_of_dvd hpp ((hdvd p).mpr hpr), zero_pow he, zero_mul]

private theorem norm_progressionFixedCharacter_le {Q : ℕ} {s a : ℤ} (n : ℕ) :
    ‖progressionFixedCharacter Q s a n‖ ≤ 1 := by
  change ‖n.factorization.prod (fun p e => progressionState Q s a p ^ e)‖ ≤ 1
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [progressionState]
  split_ifs
  · rw [quadraticCharacter_prime_eq _ hp.1]; exact norm_kroneckerLocal_le_one _ _
  · simp

private theorem sqrt_le_rpow_quarter {nQ n2 : ℕ} (hnQ : 0 < nQ) :
    Real.sqrt n2 ≤ ((nQ * n2 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  have he : Real.sqrt n2 = ((n2 : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n2)]
    norm_num
  rw [he]
  apply Real.rpow_le_rpow (sq_nonneg _) _ (by norm_num)
  push_cast
  have hk1 : (1 : ℝ) ≤ nQ := by exact_mod_cast hnQ
  nlinarith [sq_nonneg (n2 : ℝ)]

private theorem exists_support_Icc {Φ : ℝ → ℂ} (hΦc : HasCompactSupport Φ)
    (hΦsupp : tsupport Φ ⊆ Set.Ioi 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ Function.support Φ ⊆ Set.Icc A B := by
  by_cases hne : (tsupport Φ).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := IsCompact.exists_isMinOn hΦc hne continuousOn_id
    obtain ⟨x1, hx1, hmax⟩ := IsCompact.exists_isMaxOn hΦc hne continuousOn_id
    have hA : 0 < x0 := hΦsupp hx0
    refine ⟨x0, x1, hA, hA.le.trans (hmin hx1), fun x hx => ?_⟩
    have hx := subset_tsupport Φ hx
    exact ⟨hmin hx, hmax hx⟩
  · refine ⟨1, 1, one_pos, zero_le_one, fun x hx => ?_⟩
    exact absurd ⟨x, subset_tsupport Φ hx⟩ hne

/-- **Square good-part average with squarefreeness.** Let `Q ≥ 1` with `8 ∣ Q`, and let
`Φ : ℝ → ℂ` be `C^∞` with compact support in `(0, ∞)`. There is a constant `C ≥ 0`, depending only
on `Q` and `Φ`, such that for all `a` coprime to `Q`, all `s ∈ {-1, 1}` with `s a ≡ 1 (mod 4)`,
all `D ≥ 1` and all `n = n_Q n_2²` with `n_Q, n_2 ≥ 1`, `n_Q` supported on the primes of `Q` and
`(n_2, Q) = 1`,
`∑_{r > 0 squarefree, r ≡ a (Q)} χ_{sr}(n) Φ(r/D)`
differs from `χ_fixed(n_Q) · d_Q · D · (∫ Φ) · ∏_{p ∣ n_2} p/(p+1)` by at most `C D^{1/2} n^{1/4}`.
Here `χ_{sr}` is the Kronecker symbol `quadraticCharacter (s * r)` and `χ_fixed` is
`progressionFixedCharacter Q s a` (the prescribed state `η_{Q,s,a}`). The sum over `r` is a `tsum`
over `ℕ` (the summand is supported on the finite set of `r` with `r/D ∈ supp Φ`). -/
theorem principal_progression_average {Q : ℕ} (hQ : 1 ≤ Q) (h8 : 8 ∣ Q)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ)
    (hΦsupp : tsupport Φ ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a s : ℤ) (D : ℝ) (n nQ n2 : ℕ),
      IsCoprime a (Q : ℤ) → (s = -1 ∨ s = 1) → s * a ≡ 1 [ZMOD 4] → 1 ≤ D →
      0 < nQ → 0 < n2 → n = nQ * n2 ^ 2 → (∀ p : ℕ, p.Prime → p ∣ nQ → p ∣ Q) →
      Nat.Coprime n2 Q →
      ‖(∑' r : ℕ, if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (Q : ℤ)] then
            quadraticCharacter (s * (r : ℤ)) (n : ℤ) * Φ ((r : ℝ) / D) else 0) -
          (progressionFixedCharacter Q s a nQ * (squarefreeProgressionDensity Q : ℂ) * (D : ℂ) *
            (∫ x : ℝ, Φ x) * ∏ p ∈ n2.primeFactors, ((p : ℂ) / ((p : ℂ) + 1)))‖ ≤
        C * D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  obtain ⟨A, B, hA, hB, hs⟩ := exists_support_Icc hΦc hΦsupp
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast le_top)
  obtain ⟨K, hK, hb⟩ := Squarefree.exists_norm_tsum_squarefree_progression_sub_le Φ hΦ1 hΦc hA hB hs
  refine ⟨K, hK.le, ?_⟩
  intro a s D n nQ n2 ha hsg _ hD hnQ hn2 hn hQp hc
  subst hn
  have hDp : 0 < D := lt_of_lt_of_le one_pos hD
  have haQ : a.natAbs.Coprime Q := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp ha
    rwa [Int.gcd, Int.natAbs_natCast] at h
  set χf := progressionFixedCharacter Q s a nQ with hχf
  set T : ℂ := ∑' r : ℕ, if Squarefree r ∧ n2.Coprime r ∧ Int.ModEq Q (r : ℤ) a
    then Φ ((r : ℝ) / D) else 0 with hT
  have hsum : (∑' r : ℕ, if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (Q : ℤ)] then
      quadraticCharacter (s * (r : ℤ)) ((nQ * n2 ^ 2 : ℕ) : ℤ) * Φ ((r : ℝ) / D) else 0) =
      χf * T := by
    rw [hT, ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    by_cases hsq : Squarefree r
    · have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact not_squarefree_zero hsq)
      by_cases hm : (r : ℤ) ≡ a [ZMOD (Q : ℤ)]
      · rw [ite_eq_left ⟨hr0, hsq, hm⟩, quadraticCharacter_mul_sq_eq h8 hsg hm hnQ hn2 hQp hc]
        by_cases hcop : n2.Coprime r
        · rw [ite_eq_left hcop, ite_eq_left ⟨hsq, hcop, hm⟩, mul_one]
        · rw [ite_eq_right hcop, ite_eq_right (fun h => hcop h.2.1)]; ring
      · rw [ite_eq_right (fun h => hm h.2.2), ite_eq_right (fun h => hm h.2.2), mul_zero]
    · rw [ite_eq_right (fun h => hsq h.2.1), ite_eq_right (fun h => hsq h.1), mul_zero]
  rw [hsum]
  have hmain : χf * (squarefreeProgressionDensity Q : ℂ) * (D : ℂ) * (∫ x : ℝ, Φ x) *
      ∏ p ∈ n2.primeFactors, ((p : ℂ) / ((p : ℂ) + 1)) =
      χf * (((squarefreeProgressionDensity Q * ∏ p ∈ n2.primeFactors, ((p : ℝ) / (p + 1)) : ℝ) :
        ℂ) * (D : ℂ) * (∫ x : ℝ, Φ x)) := by
    push_cast; ring
  rw [hmain, ← mul_sub, norm_mul]
  have hbound := hb Q n2 (by omega) hn2.ne' hc a haQ D hD
  have hroot := sqrt_le_rpow_quarter (n2 := n2) hnQ
  rw [← Real.sqrt_eq_rpow]
  calc ‖χf‖ * _ ≤ 1 * (K * Real.sqrt n2 * Real.sqrt D) :=
        mul_le_mul (norm_progressionFixedCharacter_le nQ) hbound (norm_nonneg _) zero_le_one
    _ ≤ K * Real.sqrt D * ((nQ * n2 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        rw [one_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_left hroot (mul_nonneg hK.le (Real.sqrt_nonneg _))

end AnalyticRankExpDecay

end
