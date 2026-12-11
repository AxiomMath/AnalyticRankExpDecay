module

public import Mathlib.Data.Nat.Squarefree

public import AnalyticRankExpDecay.Basic

import AnalyticRankExpDecay.NumberTheory.Quadratic.JacobiProgression
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.NumberTheory.Squarefree.WeightedProgressionCount
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Tactic.Lemma

/-!
# Squarefree sums of a quadratic character in a residue class

Fix `Q ≥ 1` with `8 ∣ Q` and a test function `Φ ∈ C_c^∞((0, ∞))`. For `n = n_Q n₁ n₂²` with `n_Q`
supported on the primes of `Q`, `(n₁ n₂, Q) = 1` and `n₁ > 1` squarefree, the weighted sum of
`χ_{sr}(n)` over the squarefree `r ≡ a (mod Q)` saves a square root:
`∑_{r ≡ a (Q)} μ²(r) χ_{sr}(n) Φ(r/D) ≪_{Q,Φ} D^{1/2} n^{1/4} √(log 2n)`.

The character factors as `χ_{sr}(n_Q) χ_{sr}(m)` with `m = n₁ n₂²`. The first factor depends on
`sr` modulo `Q` only, so it is the constant `χ_{sa}(n_Q)`; the second is the Jacobi symbol `(sr/m)`
for an odd non-square `m`, and the Pólya–Vinogradov bound for squarefree progressions
(`JacobiProgression.norm_sum_squarefree_jacobiSymC_residue_mul_le`) concludes.

## Main results

* `exists_norm_tsum_quadraticCharacter_le`: the square-root bound above, uniformly in `a`, `s`, `D`
  and `n`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Auxiliary facts for the nonprincipal progression bound -/

/-- A character value at a modulus supported on the primes of `Q`, `8 ∣ Q`, depends only on the
numerator modulo `Q`. -/
private lemma quadraticCharacter_congr_of_dvd_imp_dvd {Q k : ℕ} (h8 : 8 ∣ Q) (hk0 : k ≠ 0)
    (hk : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ Q) {e e' : ℤ} (he : e ≡ e' [ZMOD (Q : ℤ)]) :
    quadraticCharacter e (k : ℤ) = quadraticCharacter e' (k : ℤ) := by
  rw [quadraticCharacter_natCast_of_ne_zero e hk0, quadraticCharacter_natCast_of_ne_zero e' hk0]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.support_factorization] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpQ := hk p hpp (Nat.dvd_of_mem_primeFactors hp)
  dsimp only
  congr 1
  by_cases hp2 : p = 2
  · subst hp2
    apply kroneckerLocal_two_eq_of_modEq
    exact he.of_dvd (by exact_mod_cast h8)
  · apply kroneckerLocal_odd_eq_of_modEq hp2
    exact he.of_dvd (by exact_mod_cast hpQ)

/-- A nontrivial squarefree part remains nonsquare after multiplication by a nonzero square. -/
private lemma not_isSquare_squarefree_mul_sq (u v : ℕ) (hu : Squarefree u) (hu1 : 1 < u)
    (hv : v ≠ 0) : ¬ IsSquare (u * v ^ 2) := by
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hu0 : u ≠ 0 := by omega
  have he : u.factorization p = 1 := by
    have hl := (Nat.squarefree_iff_factorization_le_one hu0).mp hu p
    have hh := hp.factorization_pos_of_dvd hu0 hpu
    omega
  rintro ⟨t, ht⟩
  have hf := congrArg (fun n : ℕ => n.factorization p) ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at ht
    rcases ht with h | h
    · exact hu0 h
    · exact hv h
  rw [Nat.factorization_mul hu0 (pow_ne_zero _ hv), Nat.factorization_pow,
    Nat.factorization_mul ht0 ht0] at hf
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, he] at hf
  omega

/-- Let `Q ≥ 1`, `8 ∣ Q`, `a ∈ ℤ`, `(a, Q) = 1`, `s ∈ {-1, 1}`, `sa ≡ 1 (mod 4)`, `D ≥ 1`, and
fixed `Φ ∈ C_c^∞((0, ∞))`. If `n = n_Q n₁ n₂²`, `n_Q` is supported on primes of `Q`,
`(n₁n₂, Q) = 1`, `n₁` is squarefree, and `n₁ > 1`, then
`∑_{r > 0 squarefree, r ≡ a (Q)} χ_{sr}(n) Φ(r/D) ≪_{Q,Φ} D^{1/2} n^{1/4} √(log 2n)`:
the implied constant depends on `Q` and `Φ` only, and is uniform in `a, s, D, n, n_Q, n₁, n₂`. -/
theorem exists_norm_tsum_quadraticCharacter_le (Q : ℕ) (hQ : 1 ≤ Q) (h8 : 8 ∣ Q) (Φ : ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ) (hΦs : tsupport Φ ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a s : ℤ) (D : ℝ) (n nQ n₁ n₂ : ℕ),
      Int.gcd a (Q : ℤ) = 1 → (s = -1 ∨ s = 1) → s * a ≡ 1 [ZMOD 4] → 1 ≤ D →
      0 < nQ → 0 < n₂ → n = nQ * n₁ * n₂ ^ 2 → (∀ p : ℕ, p.Prime → p ∣ nQ → p ∣ Q) →
      Nat.Coprime (n₁ * n₂) Q → Squarefree n₁ → 1 < n₁ →
        ‖∑' r : ℕ, (if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (Q : ℤ)] then
            quadraticCharacter (s * (r : ℤ)) (n : ℤ) * ((Φ ((r : ℝ) / D) : ℝ) : ℂ) else 0)‖ ≤
          C * D ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ))) := by
  classical
  obtain ⟨C0, hC0, hPV⟩ := JacobiProgression.exists_polyaVinogradovBound
  set F : ℝ → ℂ := fun x => ((Φ x : ℝ) : ℂ) with hFdef
  have hF1 : ContDiff ℝ 1 F := Complex.ofRealCLM.contDiff.comp (hΦ.of_le (by simp))
  have hFc : HasCompactSupport F := hΦc.comp_left Complex.ofReal_zero
  have hsuppF : Function.support F = Function.support Φ := by
    ext x; simp [hFdef]
  obtain ⟨A, B, hA, hAB, hsupp⟩ : ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ Function.support F ⊆ Set.Icc A B := by
    rcases (tsupport Φ).eq_empty_or_nonempty with he | hne
    · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
      rw [hsuppF]
      intro x hx
      have := subset_tsupport Φ hx
      rw [he] at this
      exact absurd this (Set.notMem_empty x)
    · obtain ⟨A, hAmem, hAmin⟩ := hΦc.isCompact.exists_isMinOn hne continuousOn_id
      obtain ⟨B, hB⟩ := hΦc.isCompact.bddAbove
      have hA0 : 0 < A := hΦs hAmem
      refine ⟨A, B, hA0, hB hAmem, ?_⟩
      rw [hsuppF]
      intro x hx
      have hxt := subset_tsupport Φ hx
      exact ⟨hAmin hxt, hB hxt⟩
  have hB0 : 0 ≤ B := hA.le.trans hAB
  obtain ⟨U, hU0, hU⟩ := Squarefree.exists_norm_le_of_hasCompactSupport F hF1.continuous hFc
  obtain ⟨L, hL⟩ := Squarefree.compact_weight_lipschitz F hF1 hFc
  refine ⟨3 * (U + B * L) * Real.sqrt B * Real.sqrt C0, by positivity, ?_⟩
  intro a s D n nQ n₁ n₂ haQ hs hsa hD hnQ hn₂ hn hnQp hcop hsq hn₁
  have hD0 : 0 < D := by linarith
  set m : ℕ := n₁ * n₂ ^ 2 with hm
  have hn' : n = nQ * m := by rw [hn, hm]; ring
  have hcop1 : n₁.Coprime Q := (Nat.coprime_mul_iff_left.mp hcop).1
  have hcop2 : n₂.Coprime Q := (Nat.coprime_mul_iff_left.mp hcop).2
  have hmQ : m.Coprime Q := Nat.Coprime.mul_left hcop1 (hcop2.pow_left 2)
  have hm_odd : Odd m := by
    have h2 : Nat.Coprime 2 m :=
      Nat.Coprime.coprime_dvd_left (dvd_trans (by norm_num) h8) hmQ.symm
    exact (Nat.coprime_two_left.mp h2)
  have hm_ns : ¬ IsSquare m := not_isSquare_squarefree_mul_sq n₁ n₂ hsq hn₁ hn₂.ne'
  have ha' : a.natAbs.Coprime Q := by simpa [Int.gcd] using haQ
  have hm0 : m ≠ 0 := hm_odd.pos.ne'
  have hnQ0 : nQ ≠ 0 := hnQ.ne'
  set N : ℕ := ⌊B * D⌋₊ with hN
  have hsum_eq : (∑' r : ℕ, (if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (Q : ℤ)] then
        quadraticCharacter (s * (r : ℤ)) (n : ℤ) * ((Φ ((r : ℝ) / D) : ℝ) : ℂ) else 0)) =
      quadraticCharacter (s * a) (nQ : ℤ) *
        ∑ r ∈ (Finset.Icc 1 N).filter Squarefree, if Int.ModEq Q (r : ℤ) a then
          JacobiProgression.jacobiSymC (s * r) m * F ((r : ℝ) / D) else 0 := by
    rw [Finset.mul_sum, tsum_eq_sum (s := Finset.Icc 1 N), Finset.sum_filter]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
      by_cases hsr : Squarefree r
      · by_cases hc : (r : ℤ) ≡ a [ZMOD (Q : ℤ)]
        · rw [ite_eq_left ⟨hr0, hsr, hc⟩, ite_eq_left hsr, ite_eq_left hc]
          have h1 : quadraticCharacter (s * (r : ℤ)) (n : ℤ) =
              quadraticCharacter (s * (r : ℤ)) (nQ : ℤ) *
                quadraticCharacter (s * (r : ℤ)) (m : ℤ) := by
            rw [hn']
            exact quadraticCharacter_natCast_mul _ hnQ0 hm0
          have h2 : quadraticCharacter (s * (r : ℤ)) (nQ : ℤ) =
              quadraticCharacter (s * a) (nQ : ℤ) :=
            quadraticCharacter_congr_of_dvd_imp_dvd h8 hnQ0 hnQp (hc.mul_left s)
          have h3 : quadraticCharacter (s * (r : ℤ)) (m : ℤ) = JacobiProgression.jacobiSymC (s * r)
              m := by
            rw [quadraticCharacter_natCast_eq_jacobiSym _ hm_odd]
            rfl
          rw [h1, h2, h3]
          simp only [hFdef]
          ring
        · rw [ite_eq_right (fun h => hc h.2.2), ite_eq_left hsr, ite_eq_right hc, mul_zero]
      · rw [ite_eq_right (fun h => hsr h.2.1), ite_eq_right hsr]
    · intro r hr
      split_ifs with hc
      · have hr0 := hc.1
        have hrN : N < r := by
          by_contra h
          exact hr (Finset.mem_Icc.mpr ⟨hr0, by omega⟩)
        have hBD : B * D < r := by
          have := Nat.lt_floor_add_one (B * D)
          have h2 : ((N + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hrN
          push_cast at h2
          linarith
        have hΦ0 : Φ ((r : ℝ) / D) = 0 := by
          by_contra hne
          have hmem : ((r : ℝ) / D) ∈ Function.support F := by
            rw [hsuppF]; exact hne
          have := (hsupp hmem).2
          rw [div_le_iff₀ hD0] at this
          linarith
        rw [hΦ0]
        simp
      · rfl
  rw [hsum_eq, norm_mul]
  have hW :=
      JacobiProgression.norm_sum_squarefree_jacobiSymC_residue_mul_le hC0.le hPV m Q N hm_odd hm_ns
    (by omega) hmQ.symm a s ha' D U hD0 F L hL hU
  have hχ := norm_quadraticCharacter_le_one (s * a) (nQ : ℤ)
  -- numerical bounds
  have hNle : (N : ℝ) ≤ B * D := Nat.floor_le (by positivity)
  have hfac : U + (N : ℝ) * (L : ℝ) / D ≤ U + B * L := by
    have : (N : ℝ) * (L : ℝ) / D ≤ B * L := by
      rw [div_le_iff₀ hD0]
      nlinarith [L.coe_nonneg]
    linarith
  have hsqN : Real.sqrt N ≤ Real.sqrt B * Real.sqrt D := by
    rw [← Real.sqrt_mul hB0]
    exact Real.sqrt_le_sqrt hNle
  have hn1 : 1 ≤ n := by rw [hn']; exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hnQ0 hm0)
  have hmn : m ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left m hnQ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_odd.pos
  have hpvK : JacobiProgression.polyaVinogradovBound C0 m ≤ C0 * Real.sqrt n * Real.log
      (2 * n) := by
    unfold JacobiProgression.polyaVinogradovBound
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hlog : Real.log (2 * m) ≤ Real.log (2 * n) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl0 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hsq : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt hmnR
    gcongr
  have hroot : Real.sqrt (C0 * Real.sqrt n * Real.log (2 * n)) =
      Real.sqrt C0 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ))) := by
    have hl0 : 0 ≤ Real.log (2 * (n : ℝ)) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      exact Real.log_nonneg (by linarith)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC0.le]
    have he : Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [he]
  have hDsq : D ^ (1 / 2 : ℝ) = Real.sqrt D := (Real.sqrt_eq_rpow D).symm
  rw [hDsq]
  have hS0 : 0 ≤ Real.sqrt (JacobiProgression.polyaVinogradovBound C0 m) := Real.sqrt_nonneg _
  have hsqK : Real.sqrt (JacobiProgression.polyaVinogradovBound C0 m) ≤
      Real.sqrt C0 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ))) := by
    rw [← hroot]; exact Real.sqrt_le_sqrt hpvK
  calc ‖quadraticCharacter (s * a) (nQ : ℤ)‖ * ‖∑ r ∈ (Finset.Icc 1 N).filter Squarefree,
        if Int.ModEq Q (r : ℤ) a then JacobiProgression.jacobiSymC (s * r) m * F ((r : ℝ) / D) else
            0‖
      ≤ 1 * ((U + (N : ℝ) * (L : ℝ) / D) *
          (3 * Real.sqrt N * Real.sqrt (JacobiProgression.polyaVinogradovBound C0 m))) :=
        mul_le_mul hχ hW (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((U + B * L) * (3 * (Real.sqrt B * Real.sqrt D) *
        (Real.sqrt C0 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log (2 * (n : ℝ)))))) := by
        have hN0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        have hf0 : 0 ≤ U + (N : ℝ) * (L : ℝ) / D := by positivity
        gcongr
    _ = _ := by ring

end AnalyticRankExpDecay

end
