module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Algebra.Order.Chebyshev

import AnalyticRankExpDecay.SecondMoment.Deletion.ConditionalLength
import AnalyticRankExpDecay.SecondMoment.Deletion.DyadicSum
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Removing the numerator length

Under the weak range hypothesis `𝖶_g(A₀; M_*)`, the Li moment `B_h(M, N, t)` is bounded
independently of the numerator length `N`. For `N ≤ M (1 + |t|)` the hypothesis itself applies;
for `N > M (1 + |t|)` the deleted functional equation replaces each `P_h(m; N, t)` by dual sums of
length `≪ M (1 + |t|) / N` over the fixed bad primes, whose square-sums are bounded by the dual
moment bound `sum_dualSum_sq_le`. A separate pointwise bound handles a fixed initial range of
conductors.

## Main results

* `liMoment_le_of_weakLiRange`: under `𝖶_g(A₀; M_*)`,
  `B_h(M, N, t) ≤ C A₀ M (1 + |t|)³ log (2 + |t|)` for `1 ≤ M ≤ M_*` and all `N > 0`.
* `liMoment_le_initial_range`: `B_h(M, N, t) ≤ C (1 + |t|)²` for `1 ≤ M ≤ M₀`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The dual scale in the long-length case. -/
private lemma dualScale_le_of_long_length {a b q : ℕ} {S2 Q : ℝ} (ha : (a : ℝ) ≤ S2)
    (hq : (q : ℝ) ≤ Q)
    (hb : 1 ≤ b) {M E N t : ℝ} (hE0 : 0 < E) (hEM : E ≤ M) (hN : M * (1 + |t|) < N) :
    (a : ℝ) * (q : ℝ) * E ^ 2 * (1 + |t|) ^ 2 / (4 * Real.pi ^ 2 * (b : ℝ) * N) ≤
      (S2 * Q / (4 * Real.pi ^ 2)) * E * (1 + |t|) := by
  set T := 1 + |t|
  have hT : 0 < T := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le hE0 hEM
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN0 : 0 < N := lt_of_le_of_lt (by positivity : 0 ≤ M * T) hN
  have hpi : 0 < Real.pi ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hET : E * T ≤ N := by nlinarith
  have hS2 : 0 ≤ S2 := le_trans (Nat.cast_nonneg a) ha
  have hQ : 0 ≤ Q := le_trans (Nat.cast_nonneg q) hq
  have e1 : S2 * Q / (4 * Real.pi ^ 2) * E * T * (4 * Real.pi ^ 2 * (b : ℝ) * N) =
      S2 * Q * E * T * (b * N) := by field_simp
  rw [e1]
  have h1 : (a : ℝ) * q ≤ S2 * Q := mul_le_mul ha hq (Nat.cast_nonneg _) hS2
  have h2 : E * T * (E * T) ≤ E * T * (b * N) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  calc (a : ℝ) * q * E ^ 2 * T ^ 2 = ((a : ℝ) * q) * (E * T * (E * T)) := by ring
    _ ≤ (S2 * Q) * (E * T * (b * N)) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = S2 * Q * E * T * (b * N) := by ring

/-- **The long-length case** `N > M (1+|t|)` of the conditional length estimate. -/
private lemma liMoment_le_of_long_length (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A0 Mstar : ℝ, 0 ≤ A0 → 1 ≤ Mstar → WeakLiRange g A0 Mstar →
      ∀ h ∈ fixedTwistOrbit g, ∀ M : ℝ, 1 ≤ M → M ≤ Mstar → ∀ N t : ℝ, M * (1 + |t|) < N →
        liMoment g h M N t ≤ C * A0 * M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
  classical
  obtain ⟨CY, hCY0, hCY⟩ := sum_dualSum_sq_le hRP g
  obtain ⟨CY2, hCY20, hCY2⟩ := dualSumNorm_le hRP g
  obtain ⟨Qmax, hQmax⟩ : ∃ Q : ℕ, ∀ x ∈ (fixedTwistOrbit g) ×ˢ (fixedDiscriminants g),
      level (primitiveTwist x.1 x.2) ≤ Q :=
    ⟨_, fun x hx => Finset.le_sup (f := fun x : HolomorphicNewform × ℤ =>
      level (primitiveTwist x.1 x.2)) hx⟩
  obtain ⟨Mass, hMassdef⟩ : ∃ x : ℝ, x = ∑' b, fixedPrimeWeight g b := ⟨_, rfl⟩
  have hMass0 : 0 ≤ Mass := hMassdef ▸ tsum_nonneg (fixedPrimeWeight_nonneg g)
  obtain ⟨nA, hnAdef⟩ : ∃ x : ℝ, x = ((badProduct g ^ 2).divisors.card : ℝ) := ⟨_, rfl⟩
  have hnA0 : 0 ≤ nA := by rw [hnAdef]; positivity
  obtain ⟨BE, hBEdef⟩ : ∃ x : ℝ, x = (4 : ℝ) ^ (badPrimes g).card := ⟨_, rfl⟩
  have hBE0 : 0 ≤ BE := by rw [hBEdef]; positivity
  obtain ⟨nD, hnDdef⟩ : ∃ x : ℝ, x = ((fixedDiscriminants g).card : ℝ) := ⟨_, rfl⟩
  have hnD0 : 0 ≤ nD := by rw [hnDdef]; positivity
  obtain ⟨c₁, hc₁def⟩ : ∃ x : ℝ, x = ((badProduct g ^ 2 : ℕ) : ℝ) * Qmax / (4 * Real.pi ^ 2) :=
    ⟨_, rfl⟩
  have hc₁ : 0 ≤ c₁ := by rw [hc₁def]; positivity
  obtain ⟨C₂, hC₂def⟩ : ∃ x : ℝ,
      x = 1 / Real.log 2 + c₁ * (Real.log (2 + c₁) / Real.log 2 + 1) := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂def]
    have : 0 ≤ Real.log (2 + c₁) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨nA * BE ^ 2 * Mass * (nA * Mass * (nD * (CY * C₂))), by positivity, ?_⟩
  intro A0 Mstar hA0 hMs hW h hh M hM1 hMM N t hNl
  set T := 1 + |t| with hTdef
  have hT1 : 1 ≤ T := by simp [T]
  have hN : 0 < N := lt_of_le_of_lt (by positivity) hNl
  have hlt : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  unfold liMoment
  set F := (liDyadicRange M).filter (fun m => IsFundamental m) with hFdef
  have hF : ∀ m ∈ F, IsFundamental m ∧ M ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * M := by
    intro m hm
    obtain ⟨hmR, hmF⟩ := Finset.mem_filter.mp hm
    unfold liDyadicRange at hmR
    exact ⟨hmF, (Finset.mem_filter.mp hmR).2⟩
  have hex : ∀ m ∈ F, ∃ x : ℤ × ℤ, x.1 ∈ fixedDiscriminants g ∧ IsFundamental x.2 ∧ Odd x.2 ∧
      Nat.Coprime x.2.natAbs (2 * level g) ∧ m = x.1 * x.2 := fun m hm =>
    (fundamental_bad_decomposition g (hF m hm).1).exists
  choose! dec hdec using hex
  have hdvdS : badProduct g ∣ 2 * level g := Nat.prod_primeFactors_dvd _
  have hgcdOf : ∀ e : ℤ, Nat.Coprime e.natAbs (2 * level g) → Int.gcd e (badProduct g : ℤ) = 1 := by
    intro e he
    rw [Int.gcd, Int.natAbs_natCast]; exact Nat.Coprime.coprime_dvd_right hdvdS he
  set divs := (badProduct g ^ 2).divisors with hdivs
  set Yd : ℤ → ℕ → ℕ → ℝ := fun m a b => dualSumNorm g h N t a b (dec m).1 (dec m).2 with hYd
  have hY0 : ∀ m a b, 0 ≤ Yd m a b := fun m a b => norm_nonneg _
  -- uniform bounds for summability
  have hYb : ∀ m ∈ F, ∀ a ∈ divs, ∃ B : ℝ, ∀ b, fixedPrimeWeight g b * Yd m a b ≤
      fixedPrimeWeight g b * B := by
    intro m hm a ha
    obtain ⟨hδ, he, heo, hcop, hsplit⟩ := hdec m hm
    refine ⟨CY2 * dualNumeratorScale a 1 (primitiveTwist h (dec m).1) |((dec m).2 : ℝ)| N t, ?_⟩
    intro b
    by_cases hb : 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
    · apply mul_le_mul_of_nonneg_left _ (fixedPrimeWeight_nonneg g b)
      exact hCY2 h hh _ hδ _ he heo (hgcdOf _ hcop) (hsplit ▸ (hF m hm).1) N t hN a
        (Nat.pos_of_mem_divisors ha) (Nat.dvd_of_mem_divisors ha) b hb.1 hb.2
    · have : fixedPrimeWeight g b = 0 := by unfold fixedPrimeWeight; rw [ite_eq_right hb]
      simp [this]
  have hs1 : ∀ m ∈ F, ∀ a ∈ divs, Summable (fun b => fixedPrimeWeight g b * Yd m a b) := by
    intro m hm a ha
    obtain ⟨B, hB⟩ := hYb m hm a ha
    exact Summable.of_nonneg_of_le (fun b => mul_nonneg (fixedPrimeWeight_nonneg g b)
        (hY0 m a b)) hB
      ((summable_fixedPrimeWeight g).mul_right B)
  have hs2 : ∀ m ∈ F, ∀ a ∈ divs, Summable (fun b => fixedPrimeWeight g b * Yd m a b ^ 2) := by
    intro m hm a ha
    obtain ⟨B, hB⟩ := hYb m hm a ha
    refine Summable.of_nonneg_of_le (fun b => mul_nonneg (fixedPrimeWeight_nonneg g b)
        (sq_nonneg _))
      (fun b => ?_) ((summable_fixedPrimeWeight g).mul_right (B ^ 2))
    by_cases hc : fixedPrimeWeight g b = 0
    · simp [hc]
    · have hcpos : 0 < fixedPrimeWeight g b := lt_of_le_of_ne (fixedPrimeWeight_nonneg g b)
        (Ne.symm hc)
      have h1 : Yd m a b ≤ B := le_of_mul_le_mul_left (hB b) hcpos
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hY0 m a b) h1 2) hcpos.le
  -- Step 1: the pointwise bound
  have hPm : ∀ m ∈ F, ‖liPolynomialG g h m N t‖ ^ 2 ≤
      nA * BE ^ 2 * Mass * ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 := by
    intro m hm
    obtain ⟨hδ, he, heo, hcop, hsplit⟩ := hdec m hm
    have h1 := norm_liPolynomialG_le_dualSumNorm hRP g h hh m
        (hF m hm).1 _ _ hδ he heo hcop hsplit N hN t
    rw [← hBEdef] at h1
    have h2 : ‖liPolynomialG g h m N t‖ ^ 2 ≤
        (∑ a ∈ divs, BE * ∑' b, fixedPrimeWeight g b * Yd m a b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    calc (∑ a ∈ divs, BE * ∑' b, fixedPrimeWeight g b * Yd m a b) ^ 2
        ≤ (divs.card : ℝ) * ∑ a ∈ divs, (BE * ∑' b, fixedPrimeWeight g b * Yd m a b) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ nA * ∑ a ∈ divs, BE ^ 2 * Mass * ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 := by
          rw [← hnAdef]
          apply mul_le_mul_of_nonneg_left _ hnA0
          apply Finset.sum_le_sum
          intro a ha
          rw [mul_pow]
          have := tsum_mul_sq_le_tsum_mul_tsum (c := fixedPrimeWeight g) (Y := Yd m a)
              (fixedPrimeWeight_nonneg g) (hY0 m a)
            (summable_fixedPrimeWeight g) (hs1 m hm a ha) (hs2 m hm a ha)
          rw [← hMassdef] at this
          calc BE ^ 2 * (∑' b, fixedPrimeWeight g b * Yd m a b) ^ 2 ≤
              BE ^ 2 * (Mass * ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = BE ^ 2 * Mass * ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 := by ring
      _ = nA * BE ^ 2 * Mass * ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 := by
          rw [← Finset.mul_sum]; ring
  -- Step 3: the bound for each `(a, b)`
  set R0 : ℝ := nD * (CY * A0 * T ^ 2 * (C₂ * M * T * Real.log (2 + |t|))) with hR0def
  have hR0 : 0 ≤ R0 := by positivity
  have hab : ∀ a ∈ divs, ∀ b, fixedPrimeWeight g b * ∑ m ∈ F,
      Yd m a b ^ 2 ≤ fixedPrimeWeight g b * R0 := by
    intro a ha b
    by_cases hb : 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
    swap
    · have : fixedPrimeWeight g b = 0 := by unfold fixedPrimeWeight; rw [ite_eq_right hb]
      simp [this]
    apply mul_le_mul_of_nonneg_left _ (fixedPrimeWeight_nonneg g b)
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have had : a ∣ badProduct g ^ 2 := Nat.dvd_of_mem_divisors ha
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => (dec m).1)
      (t := fixedDiscriminants g) (fun m hm => (hdec m hm).1)]
    have hδbound : ∀ δ ∈ fixedDiscriminants g,
        ∑ m ∈ F with (dec m).1 = δ, Yd m a b ^ 2 ≤
          CY * A0 * T ^ 2 * (C₂ * M * T * Real.log (2 + |t|)) := by
      intro δ hδ
      set Fδ := F.filter (fun m => (dec m).1 = δ)
      have hsum1 : ∑ m ∈ Fδ, Yd m a b ^ 2 = ∑ m ∈ Fδ, dualSumNorm g h N t a b δ (dec m).2 ^ 2 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        change dualSumNorm g h N t a b (dec m).1 (dec m).2 ^ 2 = _
        rw [(Finset.mem_filter.mp hm).2]
      have hinj : Set.InjOn (fun m => (dec m).2) Fδ := by
        intro m1 hm1 m2 hm2 heq
        have h1 := (hdec m1 (Finset.mem_filter.mp hm1).1).2.2.2.2
        have h2 := (hdec m2 (Finset.mem_filter.mp hm2).1).2.2.2.2
        rw [h1, h2, (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2]
        simp only at heq
        rw [heq]
      rw [hsum1, ← Finset.sum_image (f := fun e => dualSumNorm g h N t a b δ e ^ 2) hinj]
      have hRpos : 0 ≤ CY * A0 * T ^ 2 * (C₂ * M * T * Real.log (2 + |t|)) := by positivity
      rcases Finset.eq_empty_or_nonempty Fδ with hemp | ⟨m0, hm0⟩
      · rw [hemp]; simpa using hRpos
      have hδ0 : δ ≠ 0 := by
        intro h0
        have h1 := (hdec m0 (Finset.mem_filter.mp hm0).1).2.2.2.2
        rw [(Finset.mem_filter.mp hm0).2, h0, zero_mul] at h1
        exact IsFundamental.ne_zero (hF m0 (Finset.mem_filter.mp hm0).1).1 h1
      have hδ1 : (1 : ℝ) ≤ |(δ : ℝ)| := by
        have : (1 : ℤ) ≤ |δ| := Int.one_le_abs hδ0
        exact_mod_cast this
      set E : ℝ := M / |(δ : ℝ)| with hEdef
      have hE0 : 0 < E := div_pos (by linarith) (by linarith)
      have hEM : E ≤ M := div_le_self (by linarith) hδ1
      have hEs : ∀ e ∈ Fδ.image (fun m => (dec m).2), IsFundamental e ∧ Odd e ∧
          Int.gcd e (badProduct g) = 1 ∧ IsFundamental (δ * e) ∧ E ≤ |(e : ℝ)| ∧
          |(e : ℝ)| < 2 * E := by
        intro e he
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hmF, hmδ⟩ := Finset.mem_filter.mp hm
        obtain ⟨-, hfe, hoe, hce, hsp⟩ := hdec m hmF
        rw [hmδ] at hsp
        obtain ⟨hmf, hlo, hhi⟩ := hF m hmF
        have habs : |(m : ℝ)| = |(δ : ℝ)| * |((dec m).2 : ℝ)| := by
          have hc : (m : ℝ) = (δ : ℝ) * ((dec m).2 : ℝ) := by exact_mod_cast hsp
          rw [hc, abs_mul]
        have hδpos : 0 < |(δ : ℝ)| := by linarith
        refine ⟨hfe, hoe, hgcdOf _ hce, hsp ▸ hmf, ?_, ?_⟩
        · rw [hEdef, div_le_iff₀ hδpos]; nlinarith
        · rw [hEdef, mul_div_assoc', lt_div_iff₀ hδpos]; nlinarith
      have hY := hCY A0 Mstar hA0 hW h hh δ hδ E hE0 (max_le (hEM.trans hMM) hMs) _ hEs N t hN
        a ha1 had b hb.1 hb.2
      refine le_trans hY ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hqQ : (level (primitiveTwist h δ) : ℝ) ≤ Qmax := by
        exact_mod_cast hQmax (h, δ) (Finset.mem_product.mpr ⟨hh, hδ⟩)
      have haS : (a : ℝ) ≤ ((badProduct g ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.divisor_le ha
      have hK0 : 0 ≤ dualNumeratorScale a b (primitiveTwist h δ) E N t := by
        unfold dualNumeratorScale; positivity
      have hK := dualScale_le_of_long_length haS hqQ hb.1 hE0 hEM hNl
      rw [← hc₁def] at hK
      have hR := max_add_mul_log_le hc₁ hM1 hE0 hEM hK0 (by unfold dualNumeratorScale; exact hK)
      rw [← hC₂def] at hR
      linarith
    calc ∑ δ ∈ fixedDiscriminants g, ∑ m ∈ F with (dec m).1 = δ, Yd m a b ^ 2
        ≤ ∑ δ ∈ fixedDiscriminants g, CY * A0 * T ^ 2 * (C₂ * M * T * Real.log (2 + |t|)) :=
          Finset.sum_le_sum hδbound
      _ = R0 := by rw [Finset.sum_const, nsmul_eq_mul, ← hnDdef]
  -- Steps 2 and 4: assembling
  have step2 : ∑ m ∈ F, ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 =
      ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * ∑ m ∈ F, Yd m a b ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Summable.tsum_finsetSum (fun m hm => hs2 m hm a ha)]
    congr 1; funext b; rw [Finset.mul_sum]
  have step4 : ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * ∑ m ∈ F,
      Yd m a b ^ 2 ≤ nA * (Mass * R0) := by
    calc ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * ∑ m ∈ F, Yd m a b ^ 2
        ≤ ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * R0 := by
          apply Finset.sum_le_sum
          intro a ha
          have hsL : Summable (fun b => fixedPrimeWeight g b * ∑ m ∈ F, Yd m a b ^ 2) := by
            refine (summable_sum fun m hm => hs2 m hm a ha).congr fun b => ?_
            rw [Finset.mul_sum]
          exact Summable.tsum_le_tsum (hab a ha) hsL ((summable_fixedPrimeWeight g).mul_right R0)
      _ = ∑ a ∈ divs, Mass * R0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [tsum_mul_right, hMassdef]
      _ = nA * (Mass * R0) := by rw [Finset.sum_const, nsmul_eq_mul, ← hnAdef]
  calc ∑ m ∈ F, ‖liPolynomialG g h m N t‖ ^ 2
      ≤ ∑ m ∈ F, nA * BE ^ 2 * Mass * ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * Yd m a b ^ 2 :=
        Finset.sum_le_sum hPm
    _ = nA * BE ^ 2 * Mass * ∑ a ∈ divs, ∑' b, fixedPrimeWeight g b * ∑ m ∈ F, Yd m a b ^ 2 := by
        rw [← Finset.mul_sum, step2]
    _ ≤ nA * BE ^ 2 * Mass * (nA * (Mass * R0)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = _ := by rw [hR0def]; ring

/-- Conditional removal of the numerator length. For the fixed newform `g` there is a constant `C`
(depending only on `g`) such that, whenever `A₀ ≥ 1`, `M_* ≥ 1` and the weak range hypothesis
`𝖶_g(A₀; M_*)` holds, then for every `h ∈ ℋ_g`, every real `1 ≤ M ≤ M_*`, every real `N > 0`
and every real `t`,
`B_h(M, N, t) ≤ C A₀ M (1 + |t|)³ log (2 + |t|)`. -/
theorem liMoment_le_of_weakLiRange (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A0 Mstar : ℝ, 1 ≤ A0 → 1 ≤ Mstar → WeakLiRange g A0 Mstar →
      ∀ h ∈ fixedTwistOrbit g, ∀ M : ℝ, 1 ≤ M → M ≤ Mstar → ∀ N : ℝ, 0 < N → ∀ t : ℝ,
        liMoment g h M N t ≤ C * A0 * M * (1 + |t|) ^ 3 * Real.log (2 + |t|) := by
  obtain ⟨CL, hCL0, hCL⟩ := liMoment_le_of_long_length hRP g
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨CL + (1 / Real.log 2 + 2), by positivity, ?_⟩
  intro A0 Mstar hA0 hMs hW h hh M hM1 hMM N hN t
  set T := 1 + |t| with hTdef
  have hT1 : 1 ≤ T := by simp [T]
  have hlt : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hX : 0 ≤ A0 * M * T ^ 3 * Real.log (2 + |t|) := by
    have : 0 ≤ Real.log (2 + |t|) := hl2.le.trans hlt
    positivity
  by_cases hNl : M * T < N
  · refine (hCL A0 Mstar (by linarith) hMs hW h hh M hM1 hMM N t hNl).trans ?_
    have : CL * A0 * M * T ^ 3 * Real.log (2 + |t|) ≤
        (CL + (1 / Real.log 2 + 2)) * (A0 * M * T ^ 3 * Real.log (2 + |t|)) := by
      have h3 : 0 ≤ (1 / Real.log 2 + 2) * (A0 * M * T ^ 3 * Real.log (2 + |t|)) := by positivity
      nlinarith
    linarith
  · push Not at hNl
    refine (hW h hh M hM1 hMM N hN t).trans ?_
    have hM0 : 0 < M := by linarith
    have hNM : N / M ≤ T := by rw [div_le_iff₀ hM0]; linarith
    have hlogNM : Real.log (2 + N / M) ≤ Real.log (2 + T) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogT : Real.log (2 + T) ≤ 2 * Real.log (2 + |t|) := by
      rw [← Real.log_rpow (by linarith [abs_nonneg t])]
      apply Real.log_le_log (by positivity)
      rw [show ((2 + |t|) ^ (2 : ℝ)) = (2 + |t|) ^ 2 by norm_cast]
      simp only [T]; nlinarith [abs_nonneg t]
    have hlogNM0 : 0 ≤ Real.log (2 + N / M) := Real.log_nonneg (by
      have : 0 ≤ N / M := by positivity
      linarith)
    have h1 : N * Real.log (2 + N / M) ≤ M * T * (2 * Real.log (2 + |t|)) :=
      mul_le_mul hNl (hlogNM.trans hlogT) hlogNM0 (by positivity)
    have h2 : M ≤ M * T * Real.log (2 + |t|) / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      have : M * Real.log 2 ≤ M * Real.log (2 + |t|) := mul_le_mul_of_nonneg_left hlt hM0.le
      have : M * Real.log (2 + |t|) ≤ M * T * Real.log (2 + |t|) := by
        have : 0 ≤ M * Real.log (2 + |t|) := mul_nonneg hM0.le (hl2.le.trans hlt)
        nlinarith
      linarith
    have hA0' : 0 ≤ A0 * T ^ 2 := by positivity
    calc A0 * T ^ 2 * (M + N * Real.log (2 + N / M))
        ≤ A0 * T ^ 2 * (M * T * Real.log (2 + |t|) / Real.log 2 +
            M * T * (2 * Real.log (2 + |t|))) := by gcongr
      _ = (1 / Real.log 2 + 2) * (A0 * M * T ^ 3 * Real.log (2 + |t|)) := by
          field_simp
      _ ≤ (CL + (1 / Real.log 2 + 2)) * (A0 * M * T ^ 3 * Real.log (2 + |t|)) := by
          nlinarith
      _ = (CL + (1 / Real.log 2 + 2)) * A0 * M * T ^ 3 * Real.log (2 + |t|) := by ring

/-- Uniform initial conductor range. For the fixed newform `g` and each fixed `M₀ ≥ 1` there is a
constant `C` (depending only on `g` and `M₀`) such that
`B_h(M, N, t) ≤ C (1 + |t|)²` for all `h ∈ ℋ_g`, `1 ≤ M ≤ M₀`, `N > 0` and `t ∈ ℝ`. -/
theorem liMoment_le_initial_range (hRP : RamanujanPetersson) (g : HolomorphicNewform) (M0 : ℝ)
    (hM0 : 1 ≤ M0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ fixedTwistOrbit g, ∀ M : ℝ, 1 ≤ M → M ≤ M0 → ∀ N : ℝ, 0 < N →
      ∀ t : ℝ, liMoment g h M N t ≤ C * (1 + |t|) ^ 2 := by
  classical
  obtain ⟨CF, hCF0, hCF⟩ := norm_liPolynomialG_le_of_deletedFE hRP g
  set C1 : ℝ := 8 + CF * (4 * M0 ^ 2)
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨(4 * M0 + 3) * C1 ^ 2, by positivity, ?_⟩
  intro h hh M hM1 hMM0 N hN t
  set T : ℝ := 1 + |t|
  have hT1 : 1 ≤ T := by simp [T]
  have hT : 0 < T := by linarith
  -- the pointwise bound `‖P_h(m;N,t)‖ ≤ C₁ T`
  have hP : ∀ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
      ‖liPolynomialG g h m N t‖ ≤ C1 * T := by
    intro m hm
    obtain ⟨hmR, hmF⟩ := Finset.mem_filter.mp hm
    have hm2 : |(m : ℝ)| < 2 * M := by
      unfold liDyadicRange at hmR
      exact (Finset.mem_filter.mp hmR).2.2
    have hmsq : (m : ℝ) ^ 2 ≤ 4 * M0 ^ 2 := by
      have h0 : 0 ≤ |(m : ℝ)| := abs_nonneg _
      have : |(m : ℝ)| ≤ 2 * M0 := by linarith
      calc (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M0) ^ 2 := by gcongr
        _ = 4 * M0 ^ 2 := by ring
    by_cases hNT : N ≤ T
    · have h1 := norm_liPolynomial_le hRP g h (fun x => (liCutoff x : ℂ)) (B := 1)
        (by norm_num) (fun x => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg x)]
          exact liCutoff_le_one x) m hN.le t
      unfold liPolynomialG
      calc _ ≤ 8 * 1 * N := h1
        _ ≤ 8 * T := by linarith
        _ ≤ C1 * T := by
          apply mul_le_mul_of_nonneg_right _ hT.le
          have : 0 ≤ CF * (4 * M0 ^ 2) := by positivity
          linarith
    · push Not at hNT
      have h1 := hCF h hh m hmF N hN t
      calc _ ≤ CF * ((m : ℝ) ^ 2 * T ^ 2 / N) := h1
        _ ≤ CF * (4 * M0 ^ 2 * T ^ 2 / T) := by
          apply mul_le_mul_of_nonneg_left _ hCF0
          rw [div_le_div_iff₀ hN hT]
          have : 0 ≤ T ^ 2 := by positivity
          have h4 : (m : ℝ) ^ 2 * T ^ 2 ≤ 4 * M0 ^ 2 * T ^ 2 := by gcongr
          have h5 : 0 ≤ 4 * M0 ^ 2 * T ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h4 hT.le, mul_le_mul_of_nonneg_left hNT.le h5]
        _ = CF * (4 * M0 ^ 2) * T := by field_simp
        _ ≤ C1 * T := by
          apply mul_le_mul_of_nonneg_right _ hT.le
          linarith
  -- the number of discriminants
  have hcard : (((liDyadicRange M).filter (fun m => IsFundamental m)).card : ℝ) ≤ 4 * M0 + 3 := by
    have h1 : ((liDyadicRange M).filter (fun m => IsFundamental m)).card ≤
        (Finset.Icc (-⌈2 * M⌉) ⌈2 * M⌉).card := by
      refine (Finset.card_filter_le _ _).trans ?_
      unfold liDyadicRange
      exact Finset.card_filter_le _ _
    rw [Int.card_Icc] at h1
    have hc0 : 0 ≤ ⌈2 * M⌉ := Int.ceil_nonneg (by linarith)
    have hz : (0 : ℤ) ≤ ⌈2 * M⌉ + 1 - -⌈2 * M⌉ := by omega
    have h2 : ((((⌈2 * M⌉ + 1 - -⌈2 * M⌉).toNat : ℕ) : ℤ) : ℝ) =
        ((⌈2 * M⌉ + 1 - -⌈2 * M⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hz]
    have h3 : (⌈2 * M⌉ : ℝ) < 2 * M + 1 := Int.ceil_lt_add_one _
    have h1' : (((liDyadicRange M).filter (fun m => IsFundamental m)).card : ℝ) ≤
        (((⌈2 * M⌉ + 1 - -⌈2 * M⌉).toNat : ℕ) : ℝ) := by exact_mod_cast h1
    rw [show (((⌈2 * M⌉ + 1 - -⌈2 * M⌉).toNat : ℕ) : ℝ) =
        ((((⌈2 * M⌉ + 1 - -⌈2 * M⌉).toNat : ℕ) : ℤ) : ℝ) by norm_cast, h2] at h1'
    push_cast at h1'
    linarith
  unfold liMoment
  calc ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), ‖liPolynomialG g h m N t‖ ^ 2
      ≤ ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m), (C1 * T) ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        exact pow_le_pow_left₀ (norm_nonneg _) (hP m hm) 2
    _ = (((liDyadicRange M).filter (fun m => IsFundamental m)).card : ℝ) * (C1 * T) ^ 2 := by
        simp
    _ ≤ (4 * M0 + 3) * (C1 * T) ^ 2 := by gcongr
    _ = (4 * M0 + 3) * C1 ^ 2 * T ^ 2 := by ring

end AnalyticRankExpDecay

end
