module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.SecondMoment.Deletion.LengthRemoval
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleSeries
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorFactor
import AnalyticRankExpDecay.SecondMoment.LiInflation
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SecondMoment.Separated.NonzeroTerm
import AnalyticRankExpDecay.SecondMoment.ZeroFrequency
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The inflated all-integer Li moment

Under an earlier conductor range `𝖶_g(A₀; j)` (`WeakLiRange g A₀ j`), the all-integer Li mean
square at the inflated scale `X = A_infl(A, M, N, t) · M` satisfies
`B_h^all(X, N, t) + B_h^all(2X, N, t) ≪_g X (1 + |t|)^{1/4} + A₀ N (1 + |t|)^{3 + 2/5}`.

A signed squarefree frequency `k` determines the fundamental discriminant `Δ(k)`
(`frequencyDiscriminant`), injectively and with `|k| ≤ |Δ(k)| ≤ 4|k|`; so a dyadic block of
frequencies has its discriminants among the fundamental discriminants of three consecutive dyadic
ranges, and the conductor bound of `𝖶_g(A₀; j)` controls the weighted frequency sum
`∑*_{0<|k|≤K} |k|^{-3/5} ‖P_h(Δ(k); L, τ)‖²`. The all-integer moment is the zero-frequency term
plus a double Mellin integral over the nonzero frequencies; the first is bounded by
`liZeroTerm_norm_le`, the second by `liNonzeroTerm_norm_le` together with the weighted frequency
bound, after summing the dyadic pieces with the weights `e^{-c √log(2 · 2^{j₁} 2^{j₂})}`.

## Main results

* `integerLiMoment_inflated_le`: the inflated-scale bound for `B_h^all` under `𝖶_g(A₀; j)`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Signed squarefree frequencies and their discriminants -/

private lemma abs_frequencyDiscriminant_bounds (k : ℤ) :
    |k| ≤ |frequencyDiscriminant k| ∧ |frequencyDiscriminant k| ≤ 4 * |k| := by
  unfold frequencyDiscriminant
  split_ifs
  · exact ⟨le_rfl, by linarith [abs_nonneg k]⟩
  · rw [abs_mul]
    norm_num
    linarith [abs_nonneg k]

private lemma not_squarefree_four_mul (c : ℤ) : ¬ Squarefree (4 * c) := by
  intro hc
  have hu := hc 2 ⟨c, by ring⟩
  norm_num [Int.isUnit_iff] at hu

private lemma frequencyDiscriminant_injOn_squarefree : Set.InjOn frequencyDiscriminant
    {k : ℤ | Squarefree k} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  unfold frequencyDiscriminant at hab
  split_ifs at hab with h1 h2 h2
  · exact hab
  · exact absurd (hab ▸ ha) (not_squarefree_four_mul b)
  · exact absurd (hab.symm ▸ hb) (not_squarefree_four_mul a)
  · linarith

open Classical in
/-- A block of squarefree frequencies with `2^r ≤ |k| < 2^{r+1}` has its discriminants among the
fundamental discriminants of three consecutive dyadic ranges. -/
private lemma sum_squarefree_block_le (f : ℤ → ℝ) (hf : ∀ m, 0 ≤ f m) (r : ℕ) (T : Finset ℤ)
    (hT : ∀ k ∈ T, Squarefree k ∧ (2 : ℝ) ^ r ≤ |(k : ℝ)| ∧ |(k : ℝ)| < 2 ^ (r + 1)) :
    ∑ k ∈ T, f (frequencyDiscriminant k) ≤
      ∑ i ∈ Finset.range 3,
        ∑ m ∈ (liDyadicRange ((2 : ℝ) ^ (r + i))).filter IsFundamental, f m := by
  rw [← Finset.sum_image (f := f)
    (fun a ha b hb hab => frequencyDiscriminant_injOn_squarefree (hT a ha).1 (hT b hb).1 hab)]
  set S : ℕ → Finset ℤ := fun i => (liDyadicRange ((2 : ℝ) ^ (r + i))).filter IsFundamental
    with hS
  have hsub : T.image frequencyDiscriminant ⊆ S 0 ∪ S 1 ∪ S 2 := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hsq, hlo, hhi⟩ := hT k hk
    have hΔ := LiNumerator.isFundamental_frequencyDiscriminant hsq hsq.ne_zero
    obtain ⟨hab1, hab2⟩ := abs_frequencyDiscriminant_bounds k
    have e1 : |(k : ℝ)| ≤ |(frequencyDiscriminant k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hab1
    have e2 : |(frequencyDiscriminant k : ℝ)| ≤ 4 * |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hab2
    have hp : (0 : ℝ) < 2 ^ r := by positivity
    have p1 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
    have p2 : (2 : ℝ) ^ (r + 2) = 4 * 2 ^ r := by ring
    have p3 : (2 : ℝ) ^ (r + 0) = 2 ^ r := by ring
    rw [p1] at hhi
    simp only [Finset.mem_union, hS, Finset.mem_filter]
    set D := |(frequencyDiscriminant k : ℝ)|
    by_cases c1 : D < 2 * 2 ^ r
    · refine Or.inl (Or.inl ⟨mem_liDyadicRange_of_le ?_ ?_, hΔ⟩)
      · rw [p3]; linarith
      · rw [p3]; linarith
    by_cases c2 : D < 4 * 2 ^ r
    · refine Or.inl (Or.inr ⟨mem_liDyadicRange_of_le ?_ ?_, hΔ⟩)
      · rw [p1]; linarith
      · rw [p1]; linarith
    · refine Or.inr ⟨mem_liDyadicRange_of_le ?_ ?_, hΔ⟩
      · rw [p2]; linarith
      · rw [p2]; linarith
  have hunion : ∀ A B : Finset ℤ, ∑ m ∈ A ∪ B, f m ≤ ∑ m ∈ A, f m + ∑ m ∈ B, f m := by
    intro A B
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
    have h0 : 0 ≤ ∑ m ∈ A ∩ B, f m := Finset.sum_nonneg (fun _ _ => hf _)
    linarith
  calc ∑ m ∈ T.image frequencyDiscriminant, f m
      ≤ ∑ m ∈ S 0 ∪ S 1 ∪ S 2, f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
    _ ≤ ∑ m ∈ S 0, f m + ∑ m ∈ S 1, f m + ∑ m ∈ S 2, f m := by
        linarith [hunion (S 0 ∪ S 1) (S 2), hunion (S 0) (S 1)]
    _ = ∑ i ∈ Finset.range 3, ∑ m ∈ S i, f m := by
        simp [Finset.sum_range_succ]

open Classical in
/-- Dyadic summation of the weighted frequency sum: if every fundamental dyadic moment of `f` at
`1 ≤ M ≤ j` is at most `B M`, then `∑*_{0<|k|≤K} |k|^{-3/5} f(Δ(k)) ≪ B K^{2/5}` for `4K ≤ j`. -/
private lemma sum_weighted_squarefree_le (f : ℤ → ℝ) (hf : ∀ m, 0 ≤ f m) (B j K : ℝ) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hKj : 4 * K ≤ j)
    (hmom : ∀ M : ℝ, 1 ≤ M → M ≤ j →
      ∑ m ∈ (liDyadicRange M).filter IsFundamental, f m ≤ B * M) :
    ∑ k ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
        |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * f (frequencyDiscriminant k) ≤
      7 * ((2 : ℝ) ^ (2 / 5 : ℝ) / ((2 : ℝ) ^ (2 / 5 : ℝ) - 1)) * B * K ^ (2 / 5 : ℝ) := by
  set q : ℝ := (2 : ℝ) ^ (2 / 5 : ℝ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hqq : 0 ≤ q / (q - 1) := div_nonneg (by linarith) (by linarith)
  set S := (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k) with hSdef
  by_cases hK1 : K < 1
  · have hS : S = ∅ := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hk hsq
      have h0 : ⌊K⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hK, hK1⟩
      have : k = 0 := by omega
      exact hsq.ne_zero this
    rw [hS, Finset.sum_empty]
    positivity
  push Not at hK1
  set R := Nat.log 2 ⌊K⌋₊ with hR
  have hfl : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK1)
  have h2R : 2 ^ R ≤ ⌊K⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2RK : (2 : ℝ) ^ R ≤ K := by
    have : ((2 ^ R : ℕ) : ℝ) ≤ (⌊K⌋₊ : ℝ) := by exact_mod_cast h2R
    push_cast at this
    exact this.trans (Nat.floor_le hK)
  have hmaps : ∀ k ∈ S, Nat.log 2 k.natAbs ∈ Finset.range (R + 1) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    have h1 : |k| ≤ ⌊K⌋ := abs_le.mpr hk.1
    have h2 : ((⌊K⌋₊ : ℕ) : ℤ) = ⌊K⌋ := Int.natCast_floor_eq_floor hK
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ Finset.range (R + 1),
      ∑ k ∈ S with Nat.log 2 k.natAbs = r,
          |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * f (frequencyDiscriminant k) ≤ 7 * B * q ^ r := by
    intro r hr
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have hpr : (0 : ℝ) < 2 ^ r := by positivity
    have hT : ∀ k ∈ S.filter (fun k : ℤ => Nat.log 2 k.natAbs = r),
        Squarefree k ∧ (2 : ℝ) ^ r ≤ |(k : ℝ)| ∧ |(k : ℝ)| < 2 ^ (r + 1) := by
      intro k hk
      simp only [S, Finset.mem_filter] at hk
      obtain ⟨⟨_, hsq⟩, hlog⟩ := hk
      have hk0 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hsq.ne_zero
      have a1 := Nat.pow_log_le_self 2 hk0
      have a2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k.natAbs
      rw [hlog] at a1 a2
      have habs : |(k : ℝ)| = ((k.natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [habs]
      exact ⟨hsq, by exact_mod_cast a1, by exact_mod_cast a2⟩
    have hpow : ((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) * (2 : ℝ) ^ r = q ^ r := by
      rw [hq, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 5 : ℝ)) r,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    calc ∑ k ∈ S with Nat.log 2 k.natAbs = r,
          |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * f (frequencyDiscriminant k)
        ≤ ∑ k ∈ S with Nat.log 2 k.natAbs = r,
            ((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) * f (frequencyDiscriminant k) := by
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_right _ (hf _)
          exact Real.rpow_le_rpow_of_nonpos hpr (hT k hk).2.1 (by norm_num)
      _ = ((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) *
            ∑ k ∈ S with Nat.log 2 k.natAbs = r, f (frequencyDiscriminant k) := by
          rw [Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) * ∑ i ∈ Finset.range 3,
            ∑ m ∈ (liDyadicRange ((2 : ℝ) ^ (r + i))).filter IsFundamental, f m :=
          mul_le_mul_of_nonneg_left (sum_squarefree_block_le f hf r _ hT) (by positivity)
      _ ≤ ((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) * ∑ i ∈ Finset.range 3, B * (2 : ℝ) ^ (r + i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          apply hmom
          · exact one_le_pow₀ (by norm_num)
          · have h1 : (2 : ℝ) ^ (r + i) ≤ 2 ^ (R + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h4 : (2 : ℝ) ^ (R + 2) = 4 * 2 ^ R := by ring
            linarith
      _ = 7 * B * (((2 : ℝ) ^ r) ^ (-(3 / 5 : ℝ)) * (2 : ℝ) ^ r) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_add]
          ring
      _ = 7 * B * q ^ r := by rw [hpow]
  have hqR : q ^ R ≤ K ^ (2 / 5 : ℝ) := by
    have : q ^ R = ((2 : ℝ) ^ R) ^ (2 / 5 : ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) h2RK (by norm_num)
  calc ∑ r ∈ Finset.range (R + 1), ∑ k ∈ S with Nat.log 2 k.natAbs = r,
        |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * f (frequencyDiscriminant k)
      ≤ ∑ r ∈ Finset.range (R + 1), 7 * B * q ^ r := Finset.sum_le_sum hfib
    _ = 7 * B * ((q ^ (R + 1) - 1) / (q - 1)) := by rw [← Finset.mul_sum, geom_sum_eq hq1.ne']
    _ ≤ 7 * B * (q ^ (R + 1) / (q - 1)) := by
        gcongr
        linarith
    _ = 7 * (q / (q - 1)) * B * q ^ R := by
        rw [pow_succ]
        field_simp
    _ ≤ 7 * (q / (q - 1)) * B * K ^ (2 / 5 : ℝ) := by gcongr

/-! ### Elementary analytic bounds -/

/-- `(1+|τ|)^3 log(2+|τ|) ≤ 10 (1+|t|)^{16/5} a^4` when `1 + |τ| ≤ (1+|t|) a` and `a ≥ 1`. -/
private lemma one_add_abs_pow_three_mul_log_le (τ t a : ℝ) (ha : 1 ≤ a)
    (hτ : 1 + |τ| ≤ (1 + |t|) * a) :
    (1 + |τ|) ^ 3 * Real.log (2 + |τ|) ≤ 10 * (1 + |t|) ^ (16 / 5 : ℝ) * a ^ 4 := by
  have h0 : 0 ≤ |τ| := abs_nonneg τ
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hlog : Real.log (2 + |τ|) ≤ 10 * (1 + |τ|) ^ (1 / 5 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := 2 + |τ|) (ε := 1 / 5) (by linarith) (by norm_num)
    have h2 : (2 + |τ|) ^ (1 / 5 : ℝ) ≤ (2 * (1 + |τ|)) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (2 * (1 + |τ|)) ^ (1 / 5 : ℝ) = 2 ^ (1 / 5 : ℝ) * (1 + |τ|) ^ (1 / 5 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h5 : 0 ≤ (1 + |τ|) ^ (1 / 5 : ℝ) := by positivity
    calc Real.log (2 + |τ|) ≤ (2 + |τ|) ^ (1 / 5 : ℝ) / (1 / 5) := h1
      _ = 5 * (2 + |τ|) ^ (1 / 5 : ℝ) := by ring
      _ ≤ 5 * (2 ^ (1 / 5 : ℝ) * (1 + |τ|) ^ (1 / 5 : ℝ)) := by rw [← h3]; gcongr
      _ ≤ 5 * (2 * (1 + |τ|) ^ (1 / 5 : ℝ)) := by gcongr
      _ = 10 * (1 + |τ|) ^ (1 / 5 : ℝ) := by ring
  have hpow : (1 + |τ|) ^ 3 * (1 + |τ|) ^ (1 / 5 : ℝ) = (1 + |τ|) ^ (16 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    norm_num
  have hmono : (1 + |τ|) ^ (16 / 5 : ℝ) ≤ ((1 + |t|) * a) ^ (16 / 5 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hτ (by norm_num)
  have hsplit : ((1 + |t|) * a) ^ (16 / 5 : ℝ) = (1 + |t|) ^ (16 / 5 : ℝ) * a ^ (16 / 5 : ℝ) :=
    Real.mul_rpow (by linarith) (by linarith)
  have ha4 : a ^ (16 / 5 : ℝ) ≤ a ^ 4 := by
    calc a ^ (16 / 5 : ℝ) ≤ a ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
      _ = a ^ 4 := by norm_cast
  have hc : 0 ≤ (1 + |τ|) ^ 3 := by positivity
  have ht' : 0 ≤ (1 + |t|) ^ (16 / 5 : ℝ) := by positivity
  calc (1 + |τ|) ^ 3 * Real.log (2 + |τ|) ≤ (1 + |τ|) ^ 3 * (10 * (1 + |τ|) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hc
    _ = 10 * (1 + |τ|) ^ (16 / 5 : ℝ) := by rw [← hpow]; ring
    _ ≤ 10 * ((1 + |t|) ^ (16 / 5 : ℝ) * a ^ (16 / 5 : ℝ)) := by rw [← hsplit]; gcongr
    _ ≤ 10 * ((1 + |t|) ^ (16 / 5 : ℝ) * a ^ 4) := by gcongr
    _ = 10 * (1 + |t|) ^ (16 / 5 : ℝ) * a ^ 4 := by ring

/-- `e^{-c √log(2 · 2^{j₁} 2^{j₂})} ≪_c (j₁+1)^{-2} (j₂+1)^{-2}`. -/
private lemma exp_neg_sqrt_log_le {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j₁ j₂ : ℕ,
      Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) ≤
        D * (1 / ((j₁ : ℝ) + 1) ^ 2) * (1 / ((j₂ : ℝ) + 1) ^ 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Nat.factorial 8 : ℝ) / (c ^ 8 * Real.log 2 ^ 4), by positivity, ?_⟩
  intro j₁ j₂
  set n : ℝ := (j₁ : ℝ) + j₂ + 1 with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    have a1 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg _
    linarith
  have hL : Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂) = n * Real.log 2 := by
    have : (2 : ℝ) * 2 ^ j₁ * 2 ^ j₂ = 2 ^ (j₁ + j₂ + 1) := by ring
    rw [this, Real.log_pow, hn]
    push_cast
    ring
  rw [hL]
  set y : ℝ := c * Real.sqrt (n * Real.log 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy8 : y ^ 8 = c ^ 8 * (n * Real.log 2) ^ 4 := by
    rw [hy, mul_pow]
    congr 1
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (-y) * y ^ 8 ≤ Nat.factorial 8 := by
    have h1 := Real.pow_div_factorial_le_exp y hy0 8
    have h2 : 0 < (Nat.factorial 8 : ℝ) := by positivity
    rw [div_le_iff₀ h2] at h1
    have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-y) * y ^ 8 ≤ Real.exp (-y) * (Real.exp y * Nat.factorial 8) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Nat.factorial 8 := by rw [← mul_assoc, h3, one_mul]
  have hprod : ((j₁ : ℝ) + 1) ^ 2 * ((j₂ : ℝ) + 1) ^ 2 ≤ n ^ 4 := by
    have a1 : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg _
    have hb : ((j₁ : ℝ) + 1) * ((j₂ : ℝ) + 1) ≤ n ^ 2 := by rw [hn]; nlinarith
    have hb0 : 0 ≤ ((j₁ : ℝ) + 1) * ((j₂ : ℝ) + 1) := by positivity
    calc ((j₁ : ℝ) + 1) ^ 2 * ((j₂ : ℝ) + 1) ^ 2 = (((j₁ : ℝ) + 1) * ((j₂ : ℝ) + 1)) ^ 2 := by
          ring
      _ ≤ (n ^ 2) ^ 2 := pow_le_pow_left₀ hb0 hb 2
      _ = n ^ 4 := by ring
  have hpos1 : 0 < ((j₁ : ℝ) + 1) ^ 2 := by positivity
  have hpos2 : 0 < ((j₂ : ℝ) + 1) ^ 2 := by positivity
  have hcl : 0 < c ^ 8 * Real.log 2 ^ 4 := by positivity
  rw [show -c * Real.sqrt (n * Real.log 2) = -y by rw [hy]; ring]
  rw [show (Nat.factorial 8 : ℝ) / (c ^ 8 * Real.log 2 ^ 4) * (1 / ((j₁ : ℝ) + 1) ^ 2) *
      (1 / ((j₂ : ℝ) + 1) ^ 2) = (Nat.factorial 8 : ℝ) /
        (c ^ 8 * Real.log 2 ^ 4 * (((j₁ : ℝ) + 1) ^ 2 * ((j₂ : ℝ) + 1) ^ 2)) by
      field_simp]
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-y) * (c ^ 8 * Real.log 2 ^ 4 * (((j₁ : ℝ) + 1) ^ 2 * ((j₂ : ℝ) + 1) ^ 2))
      ≤ Real.exp (-y) * (c ^ 8 * Real.log 2 ^ 4 * n ^ 4) := by
        gcongr
    _ = Real.exp (-y) * y ^ 8 := by rw [hy8]; ring
    _ ≤ Nat.factorial 8 := hexp

private lemma summable_inv_succ_sq : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
  have := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  refine this.congr (fun j => ?_)
  rw [abs_of_nonneg (by positivity)]
  norm_cast

/-- The weight `(1+|u|)^{-5} (1+|v|)^{-5}` is integrable on `ℝ²`. -/
private lemma integrable_one_add_abs_rpow_neg_five_mul :
    MeasureTheory.Integrable (fun uv : ℝ × ℝ =>
      (1 + |uv.1|) ^ (-(5 : ℝ)) * (1 + |uv.2|) ^ (-(5 : ℝ))) := by
  have h1 : MeasureTheory.Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(5 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have h2 := h1.mul_prod h1
  rw [MeasureTheory.Measure.volume_eq_prod]
  simpa only [Real.norm_eq_abs] using h2

/-- `X · X^{-3/5} N^{1/5} (N²/(4X))^{2/5} ≤ N`. -/
private lemma inflation_scale_le (X N : ℝ) (hX : 0 < X) (hN : 0 < N) :
    X * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (N ^ 2 / (4 * X)) ^ (2 / 5 : ℝ) ≤ N := by
  have e1 : X * X ^ (-(3 / 5 : ℝ)) = X ^ (2 / 5 : ℝ) := by
    calc X * X ^ (-(3 / 5 : ℝ)) = X ^ (1 : ℝ) * X ^ (-(3 / 5 : ℝ)) := by rw [Real.rpow_one]
      _ = X ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hX]; norm_num
  have e2 : X ^ (2 / 5 : ℝ) * (N ^ 2 / (4 * X)) ^ (2 / 5 : ℝ) = (N ^ 2 / 4) ^ (2 / 5 : ℝ) := by
    rw [← Real.mul_rpow hX.le (by positivity)]
    congr 1
    field_simp
  have e3 : (N ^ 2 / 4) ^ (2 / 5 : ℝ) ≤ (N ^ 2) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg N]) (by norm_num)
  have e4 : (N ^ 2) ^ (2 / 5 : ℝ) = N ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have e5 : N ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) = N := by
    rw [← Real.rpow_add hN]
    norm_num
  have h0 : 0 ≤ N ^ (1 / 5 : ℝ) := by positivity
  calc X * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * (N ^ 2 / (4 * X)) ^ (2 / 5 : ℝ)
      = N ^ (1 / 5 : ℝ) * (X ^ (2 / 5 : ℝ) * (N ^ 2 / (4 * X)) ^ (2 / 5 : ℝ)) := by
        rw [e1]; ring
    _ = N ^ (1 / 5 : ℝ) * (N ^ 2 / 4) ^ (2 / 5 : ℝ) := by rw [e2]
    _ ≤ N ^ (1 / 5 : ℝ) * N ^ (4 / 5 : ℝ) := by rw [← e4]; gcongr
    _ = N := e5

/-- The product of two polynomial norms in the weighted frequency sum, by `xy ≤ x² + y²` and the
weighted second-moment bound at each of the two heights. -/
private lemma sum_norm_mul_liPolynomial_le (P : ℤ → ℝ → ℝ → ℂ) (S : Finset ℤ) (c7 C0 A₀ Kp t : ℝ)
    (hc7 : 0 ≤ c7) (hC0 : 0 ≤ C0) (hA₀ : 0 ≤ A₀) (hKp : 0 ≤ Kp)
    (hwt : ∀ L τ : ℝ, 0 < L →
      ∑ k ∈ S, |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖P k L τ‖ ^ 2 ≤
        c7 * (C0 * A₀ * (1 + |τ|) ^ 3 * Real.log (2 + |τ|)) * Kp)
    (L1 L2 u v : ℝ) (hL1 : 0 < L1) (hL2 : 0 < L2) :
    ∑ k ∈ S, |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖P k L1 (t + u) * P k L2 (-t + v)‖ ≤
      c7 * C0 * A₀ * Kp * 20 * (1 + |t|) ^ (16 / 5 : ℝ) * (1 + |u|) ^ 4 * (1 + |v|) ^ 4 := by
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hb1 := one_add_abs_pow_three_mul_log_le (t + u) t (1 + |u|) (by linarith) (by
    have h1 := abs_add_le t u
    have h2 := mul_nonneg ht0 hu0
    have h3 : (1 + |t|) * (1 + |u|) = 1 + |t| + |u| + |t| * |u| := by ring
    linarith only [h1, h2, h3])
  have hb2 := one_add_abs_pow_three_mul_log_le (-t + v) t (1 + |v|) (by linarith) (by
    have h1 := abs_add_le (-t) v
    rw [abs_neg] at h1
    have h2 := mul_nonneg ht0 hv0
    have h3 : (1 + |t|) * (1 + |v|) = 1 + |t| + |v| + |t| * |v| := by ring
    linarith only [h1, h2, h3])
  have hw1 := hwt L1 (t + u) hL1
  have hw2 := hwt L2 (-t + v) hL2
  have hsplit : ∑ k ∈ S, |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖P k L1 (t + u) * P k L2 (-t + v)‖ ≤
      ∑ k ∈ S, |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖P k L1 (t + u)‖ ^ 2 +
        ∑ k ∈ S, |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖P k L2 (-t + v)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e1 := two_mul_le_add_sq ‖P k L1 (t + u)‖ ‖P k L2 (-t + v)‖
    have e2 := mul_nonneg (norm_nonneg (P k L1 (t + u))) (norm_nonneg (P k L2 (-t + v)))
    linarith only [e1, e2]
  have hu4 : 1 ≤ (1 + |u|) ^ 4 := one_le_pow₀ (by linarith)
  have hv4 : 1 ≤ (1 + |v|) ^ 4 := one_le_pow₀ (by linarith)
  have hE : 0 ≤ c7 * C0 * A₀ * Kp := by positivity
  set Y := (c7 * C0 * A₀ * Kp) * (10 * (1 + |t|) ^ (16 / 5 : ℝ)) with hY
  have hx : 0 ≤ Y := by positivity
  have f1 : Y * (1 + |u|) ^ 4 ≤ Y * (1 + |u|) ^ 4 * (1 + |v|) ^ 4 :=
    le_mul_of_one_le_right (by positivity) hv4
  have f2 : Y * (1 + |v|) ^ 4 ≤ Y * (1 + |u|) ^ 4 * (1 + |v|) ^ 4 := by
    calc Y * (1 + |v|) ^ 4 = Y * (1 + |v|) ^ 4 * 1 := by ring
      _ ≤ Y * (1 + |v|) ^ 4 * (1 + |u|) ^ 4 := mul_le_mul_of_nonneg_left hu4 (by positivity)
      _ = Y * (1 + |u|) ^ 4 * (1 + |v|) ^ 4 := by ring
  calc _ ≤ _ := hsplit
    _ ≤ c7 * (C0 * A₀ * (1 + |t + u|) ^ 3 * Real.log (2 + |t + u|)) * Kp +
        c7 * (C0 * A₀ * (1 + |-t + v|) ^ 3 * Real.log (2 + |-t + v|)) * Kp :=
        add_le_add hw1 hw2
    _ = (c7 * C0 * A₀ * Kp) * ((1 + |t + u|) ^ 3 * Real.log (2 + |t + u|)) +
        (c7 * C0 * A₀ * Kp) * ((1 + |-t + v|) ^ 3 * Real.log (2 + |-t + v|)) := by
        ring
    _ ≤ (c7 * C0 * A₀ * Kp) * (10 * (1 + |t|) ^ (16 / 5 : ℝ) * (1 + |u|) ^ 4) +
        (c7 * C0 * A₀ * Kp) * (10 * (1 + |t|) ^ (16 / 5 : ℝ) * (1 + |v|) ^ 4) := by
        gcongr
    _ = Y * (1 + |u|) ^ 4 + Y * (1 + |v|) ^ 4 := by rw [hY]; ring
    _ ≤ 2 * (Y * (1 + |u|) ^ 4 * (1 + |v|) ^ 4) := by linarith only [f1, f2]
    _ = _ := by rw [hY]; ring

/-- A double series of nonnegative terms dominated by a product `Q a_i a_j` of summable weights. -/
private lemma tsum_tsum_le_of_le_mul (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (ha : Summable a)
    (Q : ℝ) (hf0 : ∀ i j, 0 ≤ f i j) (hf : ∀ i j, f i j ≤ Q * a i * a j) :
    ∑' i, ∑' j, f i j ≤ Q * (∑' j, a j) * (∑' j, a j) := by
  have hin : ∀ i, Summable (fun j => f i j) := fun i =>
    Summable.of_nonneg_of_le (hf0 i) (hf i) (ha.mul_left (Q * a i))
  have hin_le : ∀ i, ∑' j, f i j ≤ Q * (∑' j, a j) * a i := by
    intro i
    calc ∑' j, f i j ≤ ∑' j, Q * a i * a j :=
          Summable.tsum_le_tsum (hf i) (hin i) (ha.mul_left (Q * a i))
      _ = Q * (∑' j, a j) * a i := by rw [tsum_mul_left]; ring
  have hout : Summable (fun i => ∑' j, f i j) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (hf0 i)) hin_le
      (ha.mul_left (Q * ∑' j, a j))
  calc ∑' i, ∑' j, f i j ≤ ∑' i, Q * (∑' j, a j) * a i :=
        Summable.tsum_le_tsum hin_le hout (ha.mul_left _)
    _ = Q * (∑' j, a j) * (∑' j, a j) := by rw [tsum_mul_left]

open Classical in
/-- Inflated norm under earlier conductor bounds: there is a constant `C` depending only on `g`
such that for every integer `j ≥ 2`, real `M` with `j < M ≤ j + 1`, `N > 2`, real `t`, `A ≥ 100` and
`A₀ ≥ 1`, if `𝖶_g(A₀; j)` holds (`WeakLiRange g A₀ j`) and `X = A_infl(A, M, N, t) · M`, then for
every `h ∈ ℋ_g` (`fixedTwistOrbit g`),
`B_h^all(X, N, t) + B_h^all(2X, N, t) ≤ C (X (1 + |t|)^{1/4} + A₀ N (1 + |t|)^{3 + 2/5})`. -/
theorem integerLiMoment_inflated_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (M N t A A₀ : ℝ), 2 ≤ j → (j : ℝ) < M → M ≤ (j : ℝ) + 1 →
      2 < N → 100 ≤ A → 1 ≤ A₀ → WeakLiRange g A₀ (j : ℝ) →
        ∀ h ∈ fixedTwistOrbit g,
          integerLiMoment g h (inflationParameter A M N t * M) N t +
              integerLiMoment g h (2 * (inflationParameter A M N t * M)) N t ≤
            C * ((inflationParameter A M N t * M) * (1 + |t|) ^ ((1 : ℝ) / 4) +
              A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5)) := by
  obtain ⟨C0, hC0, hcond⟩ := liMoment_le_of_weakLiRange hRP g
  obtain ⟨C1, hC1, hzero⟩ := liZeroTerm_norm_le hRP g
  obtain ⟨C2, c, hC2, hc, hnz⟩ := liNonzeroTerm_norm_le hRP g
  obtain ⟨c9, hc9, hexp⟩ := exp_neg_sqrt_log_le hc
  set a : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) ^ 2 with ha_def
  have ha : Summable a := summable_inv_succ_sq
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  set σ : ℝ := ∑' j, a j with hσ
  have hσ0 : 0 ≤ σ := tsum_nonneg ha0
  set F : ℝ × ℝ → ℝ := fun uv => (1 + |uv.1|) ^ (-(5 : ℝ)) * (1 + |uv.2|) ^ (-(5 : ℝ))
    with hF_def
  have hF : MeasureTheory.Integrable F := integrable_one_add_abs_rpow_neg_five_mul
  have hF0 : ∀ uv, 0 ≤ F uv := fun uv => by positivity
  set I : ℝ := ∫ uv, F uv with hI
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg hF0
  set q : ℝ := (2 : ℝ) ^ (2 / 5 : ℝ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  set c7 : ℝ := 7 * (q / (q - 1)) with hc7
  have hc70 : 0 ≤ c7 := by
    have : 0 ≤ q / (q - 1) := div_nonneg (by linarith) (by linarith)
    positivity
  set Cbig : ℝ := C2 * (c9 * 16 * I * σ * σ) * (c7 * C0 * 20) with hCbig
  have hCbig0 : 0 ≤ Cbig := by positivity
  refine ⟨C1 + Cbig + 1, by positivity, ?_⟩
  intro j M N t A A₀ hj hjM hMj hN hA hA0 hW h hh
  have hj1 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM : 2 < M := by linarith
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hinfl : 100 ≤ inflationParameter A M N t := by
    unfold inflationParameter
    have h1 : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (max 1 (N / M)) ^ 2 := one_le_pow₀ (le_max_left _ _)
    have h3 : 100 ≤ A * (1 + |t|) ^ 3 := by nlinarith
    nlinarith
  set X := inflationParameter A M N t * M with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; nlinarith
  have hXpos : 0 < X := by linarith
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  -- majorization and the Poisson identity
  have hmaj := integerLiMoment_add_le_smoothedLiMoment g h X N t hXpos
  have hpois := smoothedLiMoment_eq_zero_add_nonzero g h X N t hXpos hNpos
  have hSle : smoothedLiMoment g h X N t ≤
      ‖liZeroTerm g h X N t‖ + X * ‖liNonzeroTerm g h X N t‖ := by
    calc smoothedLiMoment g h X N t ≤ ‖((smoothedLiMoment g h X N t : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ = ‖liZeroTerm g h X N t + (X : ℂ) * liNonzeroTerm g h X N t‖ := by rw [hpois]
      _ ≤ ‖liZeroTerm g h X N t‖ + ‖(X : ℂ) * liNonzeroTerm g h X N t‖ := norm_add_le _ _
      _ = ‖liZeroTerm g h X N t‖ + X * ‖liNonzeroTerm g h X N t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hXpos.le]
  have hZ := hzero h hh X N t hX1 hN1
  -- the conductor range
  set K := liFrequencyCap X N with hKdef
  have hKeq : K = N ^ 2 / (4 * X) := by rw [hKdef]; unfold liFrequencyCap; rfl
  have hK0 : 0 ≤ K := by rw [hKeq]; positivity
  have hKj : 4 * K ≤ (j : ℝ) := by
    have h1 := four_mul_liFrequencyCap_le M N A t (by linarith) hNpos (by linarith)
    have h2 : 100 ≤ A * (1 + |t|) ^ 3 := by
      have : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have h3 : M / (A * (1 + |t|) ^ 3) ≤ M / 100 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h2
    have h4 : 4 * K ≤ M / 100 := le_trans h1 h3
    linarith
  -- the conditional length bound in the form used by `sum_weighted_squarefree_le`
  have hmom : ∀ L τ : ℝ, 0 < L → ∀ M' : ℝ, 1 ≤ M' → M' ≤ (j : ℝ) →
      ∑ m ∈ (liDyadicRange M').filter IsFundamental, ‖liPolynomialG g h m L τ‖ ^ 2 ≤
        (C0 * A₀ * (1 + |τ|) ^ 3 * Real.log (2 + |τ|)) * M' := by
    intro L τ hL M' h1 h2
    have := hcond A₀ j hA0 (by linarith) hW h hh M' h1 h2 L hL τ
    unfold liMoment at this
    calc _ ≤ C0 * A₀ * M' * (1 + |τ|) ^ 3 * Real.log (2 + |τ|) := this
      _ = _ := by ring
  have hwt : ∀ L τ : ℝ, 0 < L →
      ∑ k ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
          |(k : ℝ)| ^ (-(3 / 5 : ℝ)) * ‖liPolynomialG g h (frequencyDiscriminant k) L τ‖ ^ 2 ≤
        c7 * (C0 * A₀ * (1 + |τ|) ^ 3 * Real.log (2 + |τ|)) * K ^ (2 / 5 : ℝ) := by
    intro L τ hL
    have hlog : 0 ≤ Real.log (2 + |τ|) :=
      Real.log_nonneg (by linarith [abs_nonneg τ])
    exact sum_weighted_squarefree_le (fun m => ‖liPolynomialG g h m L τ‖ ^ 2)
        (fun m => by positivity)
      _ j K (by positivity) hK0 hKj (hmom L τ hL)
  -- the inner frequency sum
  set D : ℝ := c7 * C0 * A₀ * K ^ (2 / 5 : ℝ) * 20 * (1 + |t|) ^ (16 / 5 : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hinner : ∀ (j₁ j₂ : ℕ) (ℓ₁ ℓ₂ : ℤ) (u v : ℝ),
      ∑ k₁ ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
          |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
            ‖liPolynomialG g h (frequencyDiscriminant k₁)
                (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + u) *
              liPolynomialG g h (frequencyDiscriminant k₁)
                (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + v)‖ ≤
        D * (1 + |u|) ^ 4 * (1 + |v|) ^ 4 := by
    intro j₁ j₂ ℓ₁ ℓ₂ u v
    have hL1 : 0 < liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁ := by
      unfold liSeparatedLength; positivity
    have hL2 : 0 < liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂ := by
      unfold liSeparatedLength; positivity
    exact sum_norm_mul_liPolynomial_le (fun k L τ =>
        liPolynomialG g h (frequencyDiscriminant k) L τ) _
      c7 C0 A₀ (K ^ (2 / 5 : ℝ)) t hc70 hC0 (by linarith) (by positivity) hwt _ _ u v hL1 hL2
  -- the height integrals
  have hrp : ∀ x : ℝ, 0 < x → x ^ (-(5 : ℝ)) = 1 / x ^ 5 := fun x hx => by
    rw [Real.rpow_neg hx.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hint : ∀ (j₁ j₂ : ℕ) (ℓ₁ ℓ₂ : ℤ),
      ∫ uv : ℝ × ℝ,
        (∑ k₁ ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
            |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
              ‖liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
          (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) ≤ D * I := by
    intro j₁ j₂ ℓ₁ ℓ₂
    rw [hI, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_of_nonneg
    · refine MeasureTheory.ae_of_all _ (fun uv => ?_)
      simp only [Pi.zero_apply]
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg (fun k _ => by positivity)
    · exact hF.const_mul D
    · refine MeasureTheory.ae_of_all _ (fun uv => ?_)
      have h1 := hinner j₁ j₂ ℓ₁ ℓ₂ uv.1 uv.2
      have hu : 0 < 1 + |uv.1| := by positivity
      have hv : 0 < 1 + |uv.2| := by positivity
      have hp : 0 < ((1 + |uv.1|) * (1 + |uv.2|)) ^ 9 := by positivity
      calc _ ≤ D * (1 + |uv.1|) ^ 4 * (1 + |uv.2|) ^ 4 / ((1 + |uv.1|) * (1 + |uv.2|)) ^ 9 :=
            div_le_div_of_nonneg_right h1 hp.le
        _ = D * F uv := by
            rw [hF_def]
            simp only
            rw [hrp _ hu, hrp _ hv]
            field_simp
  have hint0 : ∀ (j₁ j₂ : ℕ) (ℓ₁ ℓ₂ : ℤ),
      0 ≤ ∫ uv : ℝ × ℝ,
        (∑ k₁ ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
            |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
              ‖liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                liPolynomialG g h (frequencyDiscriminant k₁)
                  (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
          (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) := by
    intro j₁ j₂ ℓ₁ ℓ₂
    apply MeasureTheory.integral_nonneg
    intro uv
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun k _ => by positivity)
  have hcard : ({-1, 0, 1, 2} : Finset ℤ).card = 4 := by rfl
  -- the double dyadic sum
  have htsum : (∑' j₁ : ℕ, ∑' j₂ : ℕ,
      Real.exp (-c * Real.sqrt (Real.log (2 * (2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂))) *
      ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
        ∫ uv : ℝ × ℝ,
          (∑ k₁ ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
              |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                ‖liPolynomialG g h (frequencyDiscriminant k₁)
                    (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                  liPolynomialG g h (frequencyDiscriminant k₁)
                    (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
            (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9)) ≤ c9 * 16 * D * I * σ * σ := by
    apply tsum_tsum_le_of_le_mul _ a ha (c9 * 16 * D * I)
    · intro j₁ j₂
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg (fun ℓ₁ _ => Finset.sum_nonneg (fun ℓ₂ _ => hint0 j₁ j₂ ℓ₁ ℓ₂)))
    · intro j₁ j₂
      have hl : ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ),
          ∫ uv : ℝ × ℝ,
            (∑ k₁ ∈ (Finset.Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => Squarefree k),
                |(k₁ : ℝ)| ^ (-(3 / 5 : ℝ)) *
                  ‖liPolynomialG g h (frequencyDiscriminant k₁)
                      (liSeparatedLength N ((2 : ℝ) ^ j₁) ℓ₁) (t + uv.1) *
                    liPolynomialG g h (frequencyDiscriminant k₁)
                      (liSeparatedLength N ((2 : ℝ) ^ j₂) ℓ₂) (-t + uv.2)‖) /
              (((1 + |uv.1|) * (1 + |uv.2|)) ^ 9) ≤ 16 * (D * I) := by
        calc _ ≤ ∑ ℓ₁ ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ ℓ₂ ∈ ({-1, 0, 1, 2} : Finset ℤ), D * I :=
              Finset.sum_le_sum (fun ℓ₁ _ => Finset.sum_le_sum (fun ℓ₂ _ => hint j₁ j₂ ℓ₁ ℓ₂))
          _ = 16 * (D * I) := by
              rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
              push_cast
              ring
      have he := hexp j₁ j₂
      calc _ ≤ (c9 * a j₁ * a j₂) * (16 * (D * I)) :=
            mul_le_mul he hl
              (Finset.sum_nonneg (fun ℓ₁ _ => Finset.sum_nonneg (fun ℓ₂ _ => hint0 j₁ j₂ ℓ₁ ℓ₂)))
              (by positivity)
        _ = c9 * 16 * D * I * a j₁ * a j₂ := by ring
  have hT := hnz h hh X N hX1 hN1 t
  have hT2 : ‖liNonzeroTerm g h X N t‖ ≤ C2 * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) *
      (1 + |t|) ^ (1 / 5 : ℝ) * (c9 * 16 * D * I * σ * σ) := by
    refine hT.trans ?_
    gcongr
  have hXT : X * ‖liNonzeroTerm g h X N t‖ ≤ Cbig * A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5) := by
    have e : (1 + |t|) ^ (1 / 5 : ℝ) * (1 + |t|) ^ (16 / 5 : ℝ) =
        (1 + |t|) ^ ((3 : ℝ) + 2 / 5) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hs := inflation_scale_le X N hXpos hNpos
    rw [← hKeq] at hs
    have hnn : 0 ≤ Cbig * A₀ * ((1 + |t|) ^ (1 / 5 : ℝ) * (1 + |t|) ^ (16 / 5 : ℝ)) := by
      positivity
    calc X * ‖liNonzeroTerm g h X N t‖ ≤ X * (C2 * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) *
          (1 + |t|) ^ (1 / 5 : ℝ) * (c9 * 16 * D * I * σ * σ)) :=
          mul_le_mul_of_nonneg_left hT2 hXpos.le
      _ = Cbig * A₀ * ((1 + |t|) ^ (1 / 5 : ℝ) * (1 + |t|) ^ (16 / 5 : ℝ)) *
          (X * X ^ (-(3 / 5 : ℝ)) * N ^ (1 / 5 : ℝ) * K ^ (2 / 5 : ℝ)) := by
          rw [hD, hCbig]; ring
      _ ≤ Cbig * A₀ * ((1 + |t|) ^ (1 / 5 : ℝ) * (1 + |t|) ^ (16 / 5 : ℝ)) * N :=
          mul_le_mul_of_nonneg_left hs hnn
      _ = Cbig * A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5) := by rw [e]; ring
  have p1 : 0 ≤ X * (1 + |t|) ^ ((1 : ℝ) / 4) := by positivity
  have p2 : 0 ≤ A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5) := by positivity
  have q1 := mul_nonneg (by linarith : (0 : ℝ) ≤ Cbig + 1) p1
  have q2 := mul_nonneg (by linarith : (0 : ℝ) ≤ C1 + 1) p2
  have expand : (C1 + Cbig + 1) * (X * (1 + |t|) ^ ((1 : ℝ) / 4) +
      A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5)) =
      C1 * X * (1 + |t|) ^ ((1 : ℝ) / 4) + Cbig * A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5) +
      ((Cbig + 1) * (X * (1 + |t|) ^ ((1 : ℝ) / 4)) +
        (C1 + 1) * (A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5))) := by ring
  calc integerLiMoment g h X N t + integerLiMoment g h (2 * X) N t
      ≤ smoothedLiMoment g h X N t := hmaj
    _ ≤ ‖liZeroTerm g h X N t‖ + X * ‖liNonzeroTerm g h X N t‖ := hSle
    _ ≤ C1 * X * (1 + |t|) ^ ((1 : ℝ) / 4) + Cbig * A₀ * N * (1 + |t|) ^ ((3 : ℝ) + 2 / 5) :=
        add_le_add hZ hXT
    _ ≤ _ := by rw [expand]; linarith only [q1, q2]



end AnalyticRankExpDecay
