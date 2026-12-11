module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.Deletion.LengthRemoval
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Induction.WeakBound
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.Twists.Primitive.Existence
import Mathlib.Tactic.Lemma

/-!
# The length-independent special-coefficient norm

Write `B_h(M, N, t) = ∑_{M ≤ |m| < 2M, m fundamental} |P_h(m; N, t)|²` for Li's second moment
(`liMoment`), where `P_h` is the polynomial `∑_{(n, P_g) = 1} λ_h(n) χ_m(n) n^{-1/2-it} G(n/N)`
with the bad primes of `g` deleted. Feeding the weak bound of the induction
(`uniformBound_liMoment`) into the conditional length lemma (`liMoment_le_of_weakLiRange`) gives
`B_h(M, N, t) ≪_g M (1 + |t|)³ log (2 + |t|)`, uniformly in `N ≥ 1` and over the finite twist orbit
`h ∈ ℋ_g`.

The special coefficients `λ_g(n) χ_m(n) n^{-1/2-it} G(n/N)` carry no coprimality condition. Every
`n ≥ 1` factors uniquely as `n = b n₀` with `b` supported on the bad primes of `g` and
`(n₀, P_g) = 1`, so the full polynomial is `∑_b λ_g(b) χ_m(b) b^{-1/2-it} P_g(m; N/b, t)`. Cauchy–
Schwarz with the weights `d(b) b^{-1/2}`, whose sum over the `b` supported on the bad primes
converges, reduces the special-coefficient norm to the deleted moments at the lengths `N/b`.

## Main results

* `liMoment_strong_deleted`: `B_h(M, N, t) ≪_g M (1 + |t|)³ log (2 + |t|)` for `h ∈ ℋ_g`,
  `M, N ≥ 1`.
* `liStrong_specialCoefficientNorm`: the same bound for the special coefficients
  `λ_g(n) χ_m(n)`, without the coprimality condition.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- **Deleted length-independent norm.** For a newform `g`, `h ∈ ℋ_g` (the finite twist orbit of
`g`), real `M, N ≥ 1` and `t ∈ ℝ`, `B_h(M, N, t) ≪_g M (1 + |t|)³ log (2 + |t|)`, with one
comparison constant for the entire finite orbit: the uniform bound holds on the set of all
quadruples `(h, M, N, t)` with `h ∈ ℋ_g`, `M ≥ 1`, `N ≥ 1`. -/
theorem liMoment_strong_deleted (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    UniformBound
      {x : HolomorphicNewform × ℝ × ℝ × ℝ |
        x.1 ∈ fixedTwistOrbit g ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1}
      (fun x : HolomorphicNewform × ℝ × ℝ × ℝ => liMoment g x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x : HolomorphicNewform × ℝ × ℝ × ℝ =>
        x.2.1 * (1 + |x.2.2.2|) ^ 3 * Real.log (2 + |x.2.2.2|)) := by
  classical
  -- The weak bound gives one constant for the whole orbit, everywhere.
  rcases uniformBound_liMoment hRP g with ⟨Cw, hCw0, hw⟩
  -- Take the conditional-length threshold `A₀ = max 1 Cw`, so `1 ≤ A₀` and every bound
  -- below holds with the same `A₀`.
  let A0 : ℝ := max 1 Cw
  have hA0 : 1 ≤ A0 := le_max_left _ _
  have hCwA : Cw ≤ A0 := le_max_right _ _
  -- The weak bound implies `WeakLiRange g A₀ M₀` for every `M₀ ≥ 1` (conductor range).
  have hWeak : ∀ M₀ : ℝ, 1 ≤ M₀ → WeakLiRange g A0 M₀ := by
    intro M₀ hM₀ h hh M hM1 hMle N hN t
    let x : HolomorphicNewform × ℝ × ℝ × ℝ := (h, M, N, t)
    have hx : x ∈ {x : HolomorphicNewform × ℝ × ℝ × ℝ |
        x.1 ∈ fixedTwistOrbit g ∧ 1 ≤ x.2.1 ∧ 0 < x.2.2.1} := ⟨hh, hM1, hN⟩
    have hb := hw x hx
    have hG0 : 0 ≤ (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
      have hNM0 : 0 ≤ N / M :=
        div_nonneg (le_of_lt hN) (le_of_lt (lt_of_lt_of_le zero_lt_one hM1))
      have hlog0 : 0 ≤ Real.log (2 + N / M) := (Real.log_pos (by nlinarith)).le
      have h1 : 0 ≤ 1 + |t| := by positivity
      have h2 : 0 ≤ M + N * Real.log (2 + N / M) := by nlinarith [mul_nonneg (le_of_lt hN) hlog0]
      exact mul_nonneg (sq_nonneg (1 + |t|)) h2
    have hb' : liMoment g h M N t ≤ A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
      refine (le_trans (le_abs_self _) hb).trans ?_
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_right hCwA hG0)
    simpa [x, mul_assoc] using hb'
  -- The conditional length lemma supplies the uniform constant.
  rcases liMoment_le_of_weakLiRange hRP g with ⟨C, hC0, hcond⟩
  refine ⟨C * A0, mul_nonneg hC0 (le_trans zero_le_one hA0), ?_⟩
  intro x hx
  rcases hx with ⟨hh, hM1, hN1⟩
  let M : ℝ := x.2.1
  let N : ℝ := x.2.2.1
  let t : ℝ := x.2.2.2
  have hM : 1 ≤ M := hM1
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hb := hcond A0 M hA0 hM (hWeak M hM) x.1 hh M hM (le_rfl : M ≤ M) N hNpos t
  have hb' : liMoment g x.1 M N t ≤ (C * A0) * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := by
    have h1 : liMoment g x.1 M N t ≤ C * A0 * M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
      simpa [mul_assoc] using hb
    nlinarith
  have li_nonneg : 0 ≤ liMoment g x.1 M N t := by
    unfold liMoment
    exact Finset.sum_nonneg fun m hm => sq_nonneg _
  have hn : liMoment g x.1 M N t = ‖liMoment g x.1 M N t‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg li_nonneg]
  rw [← hn]
  simpa [M, N, t] using hb'

/-! ### Factoring out the part supported on the bad primes -/

/-- The full summand `λ_g(n) χ_m(n) n^{-1/2-it} G(n/N)`. -/
private noncomputable def coefficientTerm (g : HolomorphicNewform) (m : ℤ) (N t : ℝ) (n : ℕ) : ℂ :=
  ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
    (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * ((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)

/-- The deleted summand (`(n, P_g) = 1`). -/
private noncomputable def deletedTerm (g : HolomorphicNewform) (m : ℤ) (N t : ℝ) (n : ℕ) : ℂ :=
  if Nat.Coprime n (badProduct g) then coefficientTerm g m N t n else 0

/-- The extracted factor `λ_g(b) χ_m(b) b^{-1/2-it}`. -/
private noncomputable def extractedFactor (g : HolomorphicNewform) (m : ℤ) (t : ℝ) (b : ℕ) : ℂ :=
  ((normalizedHeckeCoeff g b : ℝ) : ℂ) * quadraticCharacter m (b : ℤ) *
    (b : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)

private lemma coefficientTerm_eq_zero_of_lt (g : HolomorphicNewform) (m : ℤ) {N : ℝ}
    (hN : 0 < N) (t : ℝ) {n : ℕ} (hn : 2 * N < n) : coefficientTerm g m N t n = 0 := by
  have h2 : 2 < (n : ℝ) / N := by rw [lt_div_iff₀ hN]; linarith
  unfold coefficientTerm
  rw [liCutoff_eq_zero_of_ge h2.le]
  simp

/-- The deleted polynomial, written over any range `1 ≤ n ≤ K` with `K ≥ ⌊2N'⌋`. -/
private lemma liPolynomialG_eq_sum_deletedTerm (g : HolomorphicNewform) (m : ℤ) {N' : ℝ}
    (hN' : 0 < N') (t : ℝ) {K : ℕ} (hK : ⌊2 * N'⌋₊ ≤ K) :
    liPolynomialG g g m N' t = ∑ n ∈ Finset.Icc 1 K, deletedTerm g m N' t n := by
  have key : ∀ n : ℕ, ⌊2 * N'⌋₊ < n → deletedTerm g m N' t n = 0 := by
    intro n hn
    have h1 : 2 * N' < n := (Nat.floor_lt (by positivity)).mp hn
    unfold deletedTerm
    rw [coefficientTerm_eq_zero_of_lt g m hN' t h1]
    simp
  have h1 : ⌊2 * N'⌋₊ ≤ ⌊4 * N'⌋₊ := Nat.floor_mono (by linarith)
  have e : liPolynomialG g g m N' t = ∑ n ∈ Finset.Icc 1 ⌊4 * N'⌋₊, deletedTerm g m N' t n := rfl
  rw [e, ← Finset.sum_subset (Finset.Icc_subset_Icc_right h1), ← Finset.sum_subset
    (Finset.Icc_subset_Icc_right hK)]
  · intro n hn hn'
    simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
    exact key n (hn' hn.1)
  · intro n hn hn'
    simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
    exact key n (hn' hn.1)

private lemma extractedFactor_mul_deletedTerm (g : HolomorphicNewform)
    (m : ℤ) {N : ℝ} (hN : 0 < N) (t : ℝ) {b n₀ : ℕ} (hb : 0 < b) (hn₀ : 0 < n₀)
    (hbn : Nat.Coprime b n₀) (hcop : Nat.Coprime n₀ (badProduct g)) :
    extractedFactor g m t b * deletedTerm g m (N / b) t n₀ = coefficientTerm g m N t (b * n₀) := by
  unfold extractedFactor deletedTerm coefficientTerm
  rw [ite_eq_left hcop, quadraticCharacter_natCast_mul m hb.ne' hn₀.ne',
      ofReal_normalizedHeckeCoeff_mul_of_coprime g hb hn₀ hbn]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e1 : ((b * n₀ : ℕ) : ℝ) / N = (n₀ : ℝ) / (N / b) := by
    push_cast; field_simp
  rw [e1]
  have e2 : ((b * n₀ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      (b : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        (n₀ : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [e2]
  ring

/-- Every `n ≥ 1` splits as `b n₀` with `b` supported on `S` and `(n₀, P) = 1`. -/
private lemma exists_mul_coprime_of_supported (S : Finset ℕ) (P : ℕ)
    (hPS : ∀ p, p.Prime → p ∣ P → p ∈ S) :
    ∀ n, 0 < n → ∃ b n₀, 0 < b ∧ (∀ p, p.Prime → p ∣ b → p ∈ S) ∧ 0 < n₀ ∧
      Nat.Coprime n₀ P ∧ n = b * n₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hc : Nat.Coprime n P
    · refine ⟨1, n, one_pos, fun p hp hd => ?_, hn, hc, by ring⟩
      have := Nat.le_of_dvd one_pos hd
      have := hp.two_le
      omega
    · obtain ⟨p, hp, hpn, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      obtain ⟨k, rfl⟩ := hpn
      have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith
      obtain ⟨b, n₀, hb, hbS, hn₀, hcop, rfl⟩ := ih k hlt hk
      refine ⟨p * b, n₀, Nat.mul_pos hp.pos hb, ?_, hn₀, hcop, by ring⟩
      intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]; exact hPS p hp hpP
      · exact hbS q hq h

private lemma coprime_of_supported (S : Finset ℕ) (P : ℕ) (hSP : ∀ p ∈ S, p ∣ P) {b n₀ : ℕ}
    (hbS : ∀ p, p.Prime → p ∣ b → p ∈ S) (hcop : Nat.Coprime n₀ P) : Nat.Coprime b n₀ := by
  apply Nat.coprime_of_dvd
  intro k hk hkb hkn
  have hkP : k ∣ P := hSP k (hbS k hk hkb)
  have : k ∣ Nat.gcd n₀ P := Nat.dvd_gcd hkn hkP
  rw [hcop.gcd_eq_one] at this
  exact hk.not_dvd_one this

private lemma prime_mem_badPrimes_of_dvd_badProduct (g : HolomorphicNewform) :
    ∀ p, p.Prime → p ∣ badProduct g → p ∈ badPrimes g := by
  intro p hp hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp hd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  exact hq

private lemma dvd_badProduct_of_mem_badPrimes (g : HolomorphicNewform) :
    ∀ p ∈ badPrimes g, p ∣ badProduct g :=
  fun _ hp => Finset.dvd_prod_of_mem _ hp

private lemma self_mem_fixedTwistOrbit (g : HolomorphicNewform) :
    g ∈ fixedTwistOrbit g := by
  classical
  have hfund : IsFundamental 1 := Or.inl ⟨one_ne_zero, squarefree_one, by norm_num⟩
  have hself : IsQuadraticTwist g g 1 := by
    refine ⟨rfl, fun p hp _ => ?_⟩
    have : quadraticCharacter 1 (p : ℤ) = 1 := by
      unfold quadraticCharacter
      rw [ite_eq_right (by exact_mod_cast hp.ne_zero)]
      have hn : ¬ ((p : ℤ) < 0 ∧ (1 : ℤ) < 0) := by omega
      rw [ite_eq_right hn, one_mul, Finsupp.prod]
      apply Finset.prod_eq_one
      intro q hq
      simp only [Int.natAbs_natCast, Nat.support_factorization] at hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have : kroneckerLocal 1 q = 1 := by
        by_cases hq2 : q = 2
        · subst hq2; simp [kroneckerLocal]
        · rw [kroneckerLocal, ite_eq_right hq2,
            ite_eq_right (fun h => hqp.not_dvd_one (by exact_mod_cast h)), ite_eq_left ⟨1, by simp⟩]
      rw [this, one_pow]
    rw [this, mul_one]
  have huniq := existsUnique_isQuadraticTwist g 1 hfund
  have hpt : primitiveTwist g 1 = g := by
    unfold primitiveTwist
    have hex : ∃ h : HolomorphicNewform, IsQuadraticTwist g h 1 := ⟨g, hself⟩
    rw [dite_eq_left hex]
    exact huniq.unique hex.choose_spec hself
  unfold fixedTwistOrbit
  rw [Finset.mem_image]
  refine ⟨1, ?_, hpt⟩
  unfold fixedDiscriminants
  rw [Finset.mem_image]
  exact ⟨(1, ∅), by simp, by simp⟩

/-- The deleted moment at every positive length. -/
private lemma liMoment_self_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ M N' t : ℝ, 1 ≤ M → 0 < N' →
      liMoment g g M N' t ≤ C₂ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := by
  classical
  obtain ⟨C₁, hC₁, h⟩ := liMoment_strong_deleted hRP g
  refine ⟨max C₁ 14, le_max_of_le_left hC₁, fun M N' t hM hN' => ?_⟩
  have hR0 : 0 ≤ M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
    have : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    positivity
  by_cases hN1 : 1 ≤ N'
  · have := h (g, M, N', t) ⟨self_mem_fixedTwistOrbit g, hM, hN1⟩
    simp only at this
    calc liMoment g g M N' t ≤ ‖liMoment g g M N' t‖ := le_abs_self _
      _ ≤ C₁ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
  · push Not at hN1
    have hP1 : ∀ m : ℤ, ‖liPolynomialG g g m N' t‖ ^ 2 ≤ 1 := by
      intro m
      have hK : ⌊2 * N'⌋₊ ≤ 1 :=
        Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr (by norm_num; linarith))
      rw [liPolynomialG_eq_sum_deletedTerm g m hN' t hK]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have : ‖deletedTerm g m N' t 1‖ ≤ 1 := by
        unfold deletedTerm coefficientTerm
        split_ifs
        · rw [norm_mul, norm_mul, norm_mul, normalizedHeckeCoeff_one]
          simp only [Nat.cast_one, Complex.one_cpow, norm_one, Complex.ofReal_one, one_mul,
            mul_one, Complex.norm_real, Real.norm_eq_abs]
          have h1 := norm_quadraticCharacter_le_one m 1
          rw [abs_of_nonneg (liCutoff_nonneg _)]
          calc ‖quadraticCharacter m 1‖ * liCutoff (1 / N') ≤ 1 * 1 :=
                mul_le_mul h1 (liCutoff_le_one _) (liCutoff_nonneg _) zero_le_one
            _ = 1 := by ring
        · simp
      calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = 1 := by ring
    have hcard : ((liDyadicRange M).card : ℝ) ≤ 4 * M + 3 := by
      have hsub : liDyadicRange M ⊆ Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉ := Finset.filter_subset _ _
      have hc0 : 0 ≤ ⌈2 * M⌉ := Int.ceil_nonneg (by linarith)
      have hcardI : ((Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).card : ℤ) = 2 * ⌈2 * M⌉ + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      have h1 : ((liDyadicRange M).card : ℝ) ≤ ((Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 : ((Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).card : ℝ) = 2 * (⌈2 * M⌉ : ℝ) + 1 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hcardI
        push_cast at this
        exact this
      have h3 : (⌈2 * M⌉ : ℝ) < 2 * M + 1 := Int.ceil_lt_add_one _
      linarith
    have hlog : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log (2 + |t|) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      linarith
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
    calc liMoment g g M N' t
        ≤ ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), (1 : ℝ) := by
          unfold liMoment
          exact Finset.sum_le_sum (fun m _ => hP1 m)
      _ = (((liDyadicRange M).filter (fun m => IsFundamental m)).card : ℝ) := by simp
      _ ≤ ((liDyadicRange M).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 14 * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := by
          have : M * (1 / 2) ≤ M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
            have := mul_le_mul hpow hlog (by norm_num) (by linarith)
            nlinarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0

open scoped Classical in
/-- Length-independent norm of the special coefficients. For a fixed newform `g` there is a
constant `C` (depending on `g` only) such that for all real `M, N ≥ 1` and all real `t`,
`∑_{M ≤ |m| < 2M, m fundamental} |∑_{n ≥ 1} λ_g(n) χ_m(n) n^{-1/2-it} G(n/N)|² ≤
C · M (1+|t|)³ log(2+|t|)`, with `G = liCutoff`. The series over `n ≥ 1` is the literal finite
coefficientwise twist (no coprimality condition with `m` or with the level): `G(n/N)` vanishes for
`n > 2N`, so it is the sum over `1 ≤ n ≤ ⌊2N⌋`. -/
theorem liStrong_specialCoefficientNorm (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N t : ℝ, 1 ≤ M → 1 ≤ N →
      ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
            ((normalizedHeckeCoeff g n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
              (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
                ((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)‖ ^ 2 ≤
        C * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := by
  classical
  obtain ⟨C₂, hC₂, hmom⟩ := liMoment_self_le hRP g
  have hsum := summable_divisorFunction_smooth (badPrimes g) (le_refl (0 : ℝ))
  set A : ℝ := ∑' b : {b : ℕ // 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g},
      (divisorFunction 2 b.1 : ℝ) * (1 + Real.log (b.1 : ℝ)) ^ (0 : ℝ) *
        (b.1 : ℝ) ^ (-(1 / 2 : ℝ)) with hA
  have hA0 : 0 ≤ A := tsum_nonneg (fun b => by positivity)
  refine ⟨A ^ 2 * C₂, by positivity, fun M N t hM hN => ?_⟩
  have hR0 : 0 ≤ M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
    have : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    positivity
  have hN0 : 0 < N := by linarith
  change ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
      ‖∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, coefficientTerm g m N t n‖ ^ 2 ≤ _
  set K : ℕ := ⌊2 * N⌋₊ with hK
  let Q : ℕ → Prop := fun b => 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
  set B : Finset ℕ := (Finset.Icc 1 K).filter Q with hBdef
  let a : ℕ → ℝ := fun b => (divisorFunction 2 b : ℝ) * (b : ℝ) ^ (-(1 / 2 : ℝ))
  have ha0 : ∀ b, 0 ≤ a b := fun b => by positivity
  have hB : ∀ b ∈ B, 0 < b ∧ (∀ p, p.Prime → p ∣ b → p ∈ badPrimes g) ∧ b ≤ K := by
    intro b hb
    simp only [hBdef, Q, Finset.mem_filter, Finset.mem_Icc] at hb
    exact ⟨hb.2.1, hb.2.2, hb.1.2⟩
  have hNbpos : ∀ b ∈ B, 0 < N / b := fun b hb =>
    div_pos hN0 (by exact_mod_cast (hB b hb).1)
  -- the factorization identity
  have hid : ∀ m : ℤ, ∑ n ∈ Finset.Icc 1 K, coefficientTerm g m N t n =
      ∑ b ∈ B, extractedFactor g m t b * liPolynomialG g g m (N / b) t := by
    intro m
    have hNb : ∀ b ∈ B, ⌊2 * (N / b)⌋₊ ≤ K := by
      intro b hb
      apply Nat.floor_mono
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (hB b hb).1
      have : N / b ≤ N := div_le_self (by linarith) hb1
      linarith
    have hexp : ∑ b ∈ B, extractedFactor g m t b * liPolynomialG g g m (N / b) t =
        ∑ b ∈ B, ∑ n₀ ∈ Finset.Icc 1 K, extractedFactor g m t b * deletedTerm g m (N / b) t n₀ :=
      Finset.sum_congr rfl (fun b hb => by
        rw [liPolynomialG_eq_sum_deletedTerm g m (hNbpos b hb) t (hNb b hb), Finset.mul_sum])
    rw [hexp]
    rw [← Finset.sum_product' (f := fun b n₀ => extractedFactor g m t b *
        deletedTerm g m (N / b) t n₀)]
    symm
    apply Finset.sum_bij_ne_zero (fun x _ _ => x.1 * x.2)
    · intro x hx hne
      rw [Finset.mem_product] at hx
      obtain ⟨hb0, -, -⟩ := hB x.1 hx.1
      have hn₀ : 1 ≤ x.2 := (Finset.mem_Icc.mp hx.2).1
      have hcop : Nat.Coprime x.2 (badProduct g) := by
        by_contra h
        apply hne
        simp [deletedTerm, h]
      have hle : ((x.1 * x.2 : ℕ) : ℝ) ≤ 2 * N := by
        by_contra h
        push Not at h
        apply hne
        have hb' : (0 : ℝ) < x.1 := by exact_mod_cast hb0
        have : coefficientTerm g m (N / x.1) t x.2 = 0 := by
          apply coefficientTerm_eq_zero_of_lt g m (div_pos hN0 hb') t
          rw [mul_div_assoc', div_lt_iff₀ hb']
          push_cast at h
          linarith
        simp [deletedTerm, this]
      rw [Finset.mem_Icc]
      exact ⟨Nat.mul_pos hb0 hn₀, Nat.le_floor hle⟩
    · intro x hx hne y hy hne' hxy
      rw [Finset.mem_product] at hx hy
      obtain ⟨hxb, hxS, -⟩ := hB x.1 hx.1
      obtain ⟨hyb, hyS, -⟩ := hB y.1 hy.1
      have hxc : Nat.Coprime x.2 (badProduct g) := by
        by_contra h; apply hne; simp [deletedTerm, h]
      have hyc : Nat.Coprime y.2 (badProduct g) := by
        by_contra h; apply hne'; simp [deletedTerm, h]
      have h1 : Nat.Coprime x.1 y.2 := coprime_of_supported _ _
          (dvd_badProduct_of_mem_badPrimes g) hxS hyc
      have h2 : Nat.Coprime y.1 x.2 := coprime_of_supported _ _
          (dvd_badProduct_of_mem_badPrimes g) hyS hxc
      have d1 : x.1 ∣ y.1 := h1.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
      have d2 : y.1 ∣ x.1 := h2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩
      have e1 : x.1 = y.1 := Nat.dvd_antisymm d1 d2
      have e2 : x.2 = y.2 := by
        rw [e1] at hxy
        exact Nat.eq_of_mul_eq_mul_left hyb hxy
      exact Prod.ext e1 e2
    · intro n hn hne
      have hn1 := Finset.mem_Icc.mp hn
      obtain ⟨b, n₀, hb, hbS, hn₀, hcop, rfl⟩ :=
        exists_mul_coprime_of_supported (badPrimes g) (badProduct g)
            (prime_mem_badPrimes_of_dvd_badProduct g) n (by omega)
      have hbK : b ≤ K := le_trans (Nat.le_mul_of_pos_right b hn₀) hn1.2
      have hn₀K : n₀ ≤ K := le_trans (Nat.le_mul_of_pos_left n₀ hb) hn1.2
      have hbB : b ∈ B := by
        simp only [hBdef, Q, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hb, hbK⟩, hb, hbS⟩
      refine ⟨(b, n₀), Finset.mem_product.mpr ⟨hbB, Finset.mem_Icc.mpr ⟨hn₀, hn₀K⟩⟩, ?_, rfl⟩
      simp only
      rw [extractedFactor_mul_deletedTerm g m hN0 t hb hn₀
          (coprime_of_supported _ _ (dvd_badProduct_of_mem_badPrimes g) hbS hcop) hcop]
      exact hne
    · intro x hx hne
      rw [Finset.mem_product] at hx
      obtain ⟨hxb, hxS, -⟩ := hB x.1 hx.1
      have hxc : Nat.Coprime x.2 (badProduct g) := by
        by_contra h; apply hne; simp [deletedTerm, h]
      have hn₀ : 0 < x.2 := (Finset.mem_Icc.mp hx.2).1
      exact extractedFactor_mul_deletedTerm g m hN0 t hxb hn₀
          (coprime_of_supported _ _ (dvd_badProduct_of_mem_badPrimes g) hxS hxc) hxc
  -- the coefficient bound
  have hc : ∀ m : ℤ, ∀ b ∈ B, ‖extractedFactor g m t b‖ ≤ a b := by
    intro m b hb
    have hb0 := (hB b hb).1
    unfold extractedFactor
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hb0, Complex.norm_real,
      Real.norm_eq_abs]
    have hre : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP g b hb0
    have h2 := norm_quadraticCharacter_le_one m b
    have h3 : (0 : ℝ) ≤ (b : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc |normalizedHeckeCoeff g b| * ‖quadraticCharacter m (b : ℤ)‖ * (b : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (divisorFunction 2 b : ℝ) * 1 * (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = a b := by simp [a]
  have hnorm : ∀ m : ℤ, ‖∑ n ∈ Finset.Icc 1 K, coefficientTerm g m N t n‖ ≤
      ∑ b ∈ B, a b * ‖liPolynomialG g g m (N / b) t‖ := by
    intro m
    rw [hid m]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc m b hb) (norm_nonneg _)
  have hsq : ∀ m : ℤ, ‖∑ n ∈ Finset.Icc 1 K, coefficientTerm g m N t n‖ ^ 2 ≤
      (∑ b ∈ B, a b) * ∑ b ∈ B, a b * ‖liPolynomialG g g m (N / b) t‖ ^ 2 := by
    intro m
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm m) 2).trans ?_
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun b _ => ha0 b)
      (fun b _ => by have := ha0 b; positivity) (fun b _ => le_of_eq (by ring))
  have hAB : ∑ b ∈ B, a b ≤ A := by
    have e : ∑ b ∈ B, a b = ∑ x ∈ (Finset.Icc 1 K).subtype Q,
        ((divisorFunction 2 x.1 : ℝ) * (1 + Real.log (x.1 : ℝ)) ^ (0 : ℝ) *
          (x.1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_subtype_eq_sum_filter (f := fun b : ℕ => (divisorFunction 2 b : ℝ) *
        (1 + Real.log (b : ℝ)) ^ (0 : ℝ) * (b : ℝ) ^ (-(1 / 2 : ℝ)))]
      simp [a, Real.rpow_zero, hBdef]
    rw [e]
    exact hsum.sum_le_tsum _ (fun x _ => by positivity)
  have hAB0 : 0 ≤ ∑ b ∈ B, a b := Finset.sum_nonneg (fun b _ => ha0 b)
  calc ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
        ‖∑ n ∈ Finset.Icc 1 K, coefficientTerm g m N t n‖ ^ 2
      ≤ ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
          (∑ b ∈ B, a b) * ∑ b ∈ B, a b * ‖liPolynomialG g g m (N / b) t‖ ^ 2 :=
        Finset.sum_le_sum (fun m _ => hsq m)
    _ = (∑ b ∈ B, a b) * ∑ b ∈ B, a b * liMoment g g M (N / b) t := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.mul_sum]
        rfl
    _ ≤ (∑ b ∈ B, a b) * ∑ b ∈ B, a b * (C₂ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|))) := by
        gcongr with b hb
        exact hmom M (N / b) t hM (hNbpos b hb)
    _ = (∑ b ∈ B, a b) * (∑ b ∈ B, a b) * (C₂ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|))) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ A * A * (C₂ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|))) := by
        gcongr
    _ = A ^ 2 * C₂ * (M * (1 + |t|) ^ 3 * Real.log (2 + |t|)) := by ring

end AnalyticRankExpDecay
