module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Count.MatchingParityCount
import AnalyticRankExpDecay.Mollifier.AveragingWeight
import AnalyticRankExpDecay.Twists.Associativity
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.NativeClasses
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The rank tail in the logarithmic range

`exists_rankCountGE_le_of_le_log` bounds the tail count `F_f(D, n)` by `C_f D e^{-ϱ n / 3}` for
every integer `4 J_f + 20 ≤ n ≤ ⌊log D / 128⌋`. The family `𝓕(D)` is covered by the finitely many
local classes `𝒞_{f,s,a}` (`s = ±1`, `a` a unit modulo `Q_f` with `s a ≡ 1 mod 4`), all of whose
members are fundamental discriminants; in each class a rank `> n` is detected by the matching
parity count `nativeParityRankCount_le` at a derivative order `j` of size `≍ n`.

## Main results

* `exists_rankCountGE_le_of_le_log`: the tail count in the logarithmic range.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.4, bound (120).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- Every element of a native class `𝒞_{g,s,a}` with `s = ±1` and `s a ≡ 1 (mod 4)` is a
fundamental discriminant (`≡ 1 mod 4` and squarefree, since `8 ∣ Q_g`). -/
private lemma isFundamental_of_mem_localClass (g : HolomorphicNewform) {s a : ℤ}
    (hs : s = -1 ∨ s = 1) (hsa : s * a ≡ 1 [ZMOD 4]) {e : ℤ} (he : e ∈ localClass g s a) :
    IsFundamental e := by
  obtain ⟨r, hr0, hrsq, hra, rfl⟩ := he
  left
  have h4 : (4 : ℤ) ∣ (classModulus g : ℤ) := by
    unfold classModulus
    push_cast
    exact Dvd.dvd.mul_right (by norm_num) _
  have hra4 : (r : ℤ) ≡ a [ZMOD 4] := Int.ModEq.of_dvd h4 hra
  have he4 : s * r ≡ 1 [ZMOD 4] := (hra4.mul_left s).trans hsa
  refine ⟨?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> omega
  · rw [← Int.squarefree_natAbs]
    rcases hs with rfl | rfl <;> simpa using hrsq
  · exact he4

/-- A term bounded by a nonnegative triple sum. -/
private lemma le_sum_sum_sum_of_nonneg {α β γ : Type*} (S : Finset α) (T : α → Finset β)
    (U : α → β → Finset γ) (F : α → β → γ → ℝ) (hF : ∀ x y z, 0 ≤ F x y z) {x : α} {y : β}
    {z : γ} (hx : x ∈ S) (hy : y ∈ T x) (hz : z ∈ U x y) :
    F x y z ≤ ∑ x ∈ S, ∑ y ∈ T x, ∑ z ∈ U x y, F x y z := by
  refine le_trans (Finset.single_le_sum (fun z _ => hF x y z) hz) ?_
  refine le_trans (Finset.single_le_sum (f := fun y => ∑ z ∈ U x y, F x y z)
    (fun y _ => Finset.sum_nonneg (fun z _ => hF x y z)) hy) ?_
  exact Finset.single_le_sum (f := fun x => ∑ y ∈ T x, ∑ z ∈ U x y, F x y z)
    (fun x _ => Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun z _ => hF x y z))) hx

/-- A term bounded by a triple sum of naturals. -/
private lemma le_sum_sum_sum_nat {α β γ : Type*} (S : Finset α) (T : α → Finset β)
    (U : α → β → Finset γ) (F : α → β → γ → ℕ) {x : α} {y : β}
    {z : γ} (hx : x ∈ S) (hy : y ∈ T x) (hz : z ∈ U x y) :
    F x y z ≤ ∑ x ∈ S, ∑ y ∈ T x, ∑ z ∈ U x y, F x y z := by
  refine le_trans (Finset.single_le_sum (fun z _ => Nat.zero_le (F x y z)) hz) ?_
  refine le_trans (Finset.single_le_sum (f := fun y => ∑ z ∈ U x y, F x y z)
    (fun y _ => Nat.zero_le _) hy) ?_
  exact Finset.single_le_sum (f := fun x => ∑ y ∈ T x, ∑ z ∈ U x y, F x y z)
    (fun x _ => Nat.zero_le _) hx

open scoped Classical in
/-- One native component: the high-rank count in `𝒞_{g,s,a}` at scale `X` is `≪ X e^{-ϱ n/3}`,
by the matching-parity count at the two consecutive anchors `⌊n/2⌋ - 1` and `⌊n/2⌋`. -/
private lemma localClass_component_count (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (s : ℤ) (a : ℕ)
    (hs : s = -1 ∨ s = 1) (ha : Nat.Coprime a (classModulus g))
    (hsa : s * (a : ℤ) ≡ 1 [ZMOD 4]) :
    ∃ J₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, J₀ ≤ J → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ,
      4 * J + 20 ≤ n → (n : ℝ) ≤ Real.log X / 64 →
      ((((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ))).card : ℕ) : ℝ) ≤
        C * X * Real.exp (-(orderFraction * (n : ℝ) / 3)) := by
  obtain ⟨J₀, C, hCpos, hpar⟩ := nativeParityRankCount_le hRP g s (a : ℤ) hs.symm
    (Nat.isCoprime_iff_coprime.mpr ha) hsa (1 / 4) (1 / 2) 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) averagingWeight averagingWeight_contDiff averagingWeight_nonneg
    tsupport_averagingWeight_subset
  refine ⟨J₀, 2 * C, by positivity, fun J hJ => ?_⟩
  obtain ⟨X₀, hX₀⟩ := hpar J hJ
  refine ⟨max X₀ 1, fun X hX n hn hnL => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, j = n / 2 - 1 := ⟨_, rfl⟩
  have hj12 : n / 2 = j₁ + 1 := by omega
  have hJj₁ : J ≤ j₁ := by omega
  have hJj₂ : J ≤ j₁ + 1 := by omega
  have h3j₁ : n ≤ 3 * j₁ := by omega
  have h2j₂ : 2 * (j₁ + 1) ≤ n := by omega
  have h2j₁ : 2 * j₁ ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hϱ : 0 < orderFraction := by unfold orderFraction; positivity
  have hϱ8 : orderFraction ≤ 1 / 8 := by unfold orderFraction; norm_num
  -- the anchors lie in the admissible range
  have hjL : ∀ j : ℕ, 2 * j ≤ n → (j : ℝ) ≤ logScale X / 64 := by
    intro j hj
    have hj' : (2 * j : ℝ) ≤ n := by exact_mod_cast hj
    unfold logScale
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  -- the rank condition of the anchors
  have hrank : ∀ j : ℕ, 2 * j ≤ n → ∀ r : ℕ, (n : ℝ) ≤ r →
      j + 2 * ⌊orderFraction * j⌋₊ < r := by
    intro j hj r hr
    have hfl : (⌊orderFraction * j⌋₊ : ℝ) ≤ orderFraction * j :=
      Nat.floor_le (by positivity)
    have hj' : (2 * j : ℝ) ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hlt : ((j + 2 * ⌊orderFraction * j⌋₊ : ℕ) : ℝ) < r := by
      push_cast
      nlinarith
    exact_mod_cast hlt
  -- the root numbers of the class are signs
  have hsign : ∀ e ∈ localClass g s (a : ℤ),
      primitiveRootNumber g e = (-1 : ℂ) ^ j₁ ∨ primitiveRootNumber g e = (-1 : ℂ) ^ (j₁ + 1) := by
    intro e he
    have hfund := isFundamental_of_mem_localClass g hs hsa he
    rw [pow_succ]
    rcases primitiveRootNumber_eq_one_or_eq_neg_one g e with h | h <;> rcases neg_one_pow_eq_or ℂ j₁
        with h' | h' <;>
      simp [h, h']
  -- membership in the native averaging family
  have hfam : ∀ e ∈ (Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter
      (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ)),
      e ∈ nativeAveragingFamily g s (a : ℤ) X (1 / 2) 3 := by
    intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨_, hloc, hlo, hhi, _⟩ := he
    unfold nativeAveragingFamily
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hc : |(e : ℝ)| ≤ (⌈3 * X⌉ : ℝ) := le_trans (by linarith) (Int.le_ceil (3 * X))
    have hc' : |e| ≤ ⌈3 * X⌉ := by
      have : ((|e| : ℤ) : ℝ) ≤ (⌈3 * X⌉ : ℝ) := by rw [Int.cast_abs]; exact hc
      exact_mod_cast this
    exact ⟨abs_le.mp hc', hloc, by linarith, by linarith⟩
  -- weight domination
  have hweight : ((((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter
      (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ))).card : ℕ) : ℝ) ≤
      ∑ e ∈ (Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ)),
        averagingWeight (|(e : ℝ)| / X) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum (fun e he => ?_)
    simp only [Finset.mem_filter] at he
    obtain ⟨_, _, hlo, hhi, _⟩ := he
    rw [averagingWeight_eq_one]
    · rw [le_div_iff₀ hXpos]; linarith
    · rw [div_le_iff₀ hXpos]; linarith
  refine le_trans hweight ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun e => primitiveRootNumber g e = (-1 : ℂ) ^ j₁)]
  have hb₁ := hX₀ X hX0 j₁ hJj₁ (hjL j₁ h2j₁)
  have hb₂ := hX₀ X hX0 (j₁ + 1) hJj₂ (hjL (j₁ + 1) h2j₂)
  have hs₁ : ∑ e ∈ ((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter
      (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ))).filter
          (fun e => primitiveRootNumber g e = (-1 : ℂ) ^ j₁),
        averagingWeight (|(e : ℝ)| / X) ≤
      C * X * Real.exp (-(orderFraction * (j₁ : ℝ))) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e _ _ => averagingWeight_nonneg _)) hb₁
    intro e he
    have he' := Finset.mem_filter.mp he
    have he'' := Finset.mem_filter.mp he'.1
    rw [Finset.mem_filter]
    exact ⟨hfam e he'.1, hrank j₁ h2j₁ _ he''.2.2.2.2, he'.2⟩
  have hs₂ : ∑ e ∈ ((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter
      (fun e : ℤ => e ∈ localClass g s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧ (n : ℝ) ≤ (analyticRank g e : ℝ))).filter
          (fun e => ¬ primitiveRootNumber g e = (-1 : ℂ) ^ j₁),
        averagingWeight (|(e : ℝ)| / X) ≤
      C * X * Real.exp (-(orderFraction * ((j₁ + 1 : ℕ) : ℝ))) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e _ _ => averagingWeight_nonneg _)) hb₂
    intro e he
    have he' := Finset.mem_filter.mp he
    have he'' := Finset.mem_filter.mp he'.1
    rw [Finset.mem_filter]
    refine ⟨hfam e he'.1, hrank (j₁ + 1) h2j₂ _ he''.2.2.2.2, ?_⟩
    rcases hsign e he''.2.1 with h | h
    · exact absurd h he'.2
    · exact h
  have he₁ : Real.exp (-(orderFraction * (j₁ : ℝ))) ≤
      Real.exp (-(orderFraction * (n : ℝ) / 3)) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ 3 * j₁ := by exact_mod_cast h3j₁
    nlinarith
  have he₂ : Real.exp (-(orderFraction * ((j₁ + 1 : ℕ) : ℝ))) ≤
      Real.exp (-(orderFraction * (n : ℝ) / 3)) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ 3 * j₁ := by exact_mod_cast h3j₁
    push_cast
    nlinarith
  have hCX : 0 ≤ C * X := by positivity
  have := mul_le_mul_of_nonneg_left he₁ hCX
  have := mul_le_mul_of_nonneg_left he₂ hCX
  nlinarith

/-- **The tail count in the logarithmic range.** There are an integer `J_f ≥ 256`, a real
`D₁(f) ≥ 3` and a constant `C_f > 0`, all chosen before `D` and `n`, such that every `D ≥ D₁(f)`
and every integer `n` with `4 J_f + 20 ≤ n ≤ ⌊log D / 128⌋` satisfy
`F_f(D,n) ≤ C_f D e^{-ϱ n / 3}`. -/
theorem exists_rankCountGE_le_of_le_log (hRP : RamanujanPetersson) (f : HolomorphicNewform) :
    ∃ J : ℕ, 256 ≤ J ∧ ∃ D₁ : ℝ, 3 ≤ D₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ D : ℝ, D₁ ≤ D → ∀ n : ℤ, 4 * (J : ℤ) + 20 ≤ n → n ≤ ⌊Real.log D / 128⌋ →
        (rankCountGE f D (n : ℝ) : ℝ) ≤ C * D * Real.exp (-(orderFraction * (n : ℝ) / 3)) := by
  classical
  -- the finite index of native components
  let A : ℤ → ℤ → Finset ℕ := fun δ s =>
    (Finset.range (classModulus (primitiveSeed f δ))).filter
      (fun a => Nat.Coprime a (classModulus (primitiveSeed f δ)) ∧ s * (a : ℤ) ≡ 1 [ZMOD 4])
  let V : ℤ → ℤ → ℕ → Prop := fun δ s a =>
    δ ∈ fixedDiscriminants f ∧ s ∈ ({-1, 1} : Finset ℤ) ∧ a ∈ A δ s
  have hcomp : ∀ δ s : ℤ, ∀ a : ℕ, ∃ J₀ : ℕ, ∃ C : ℝ, 0 < C ∧ (V δ s a → ∀ J : ℕ, J₀ ≤ J →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 4 * J + 20 ≤ n → (n : ℝ) ≤ Real.log X / 64 →
      ((((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter (fun e : ℤ =>
          e ∈ localClass (primitiveSeed f δ) s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧
            (n : ℝ) ≤ (analyticRank (primitiveSeed f δ) e : ℝ))).card : ℕ) : ℝ) ≤
        C * X * Real.exp (-(orderFraction * (n : ℝ) / 3))) := by
    intro δ s a
    by_cases hv : V δ s a
    · have hs : s = -1 ∨ s = 1 := by simpa using hv.2.1
      have ha := (Finset.mem_filter.mp hv.2.2).2
      obtain ⟨J₀, C, hC0, h⟩ := localClass_component_count hRP (primitiveSeed f δ) s a hs ha.1 ha.2
      exact ⟨J₀, C, hC0, fun _ => h⟩
    · exact ⟨0, 1, one_pos, fun h => absurd h hv⟩
  choose Jf Cf hCf hP using hcomp
  let J : ℕ := 256 + ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s, Jf δ s a
  have hJf : ∀ δ s a, V δ s a → Jf δ s a ≤ J := by
    intro δ s a hv
    have := le_sum_sum_sum_nat (fixedDiscriminants f) (fun _ => ({-1, 1} : Finset ℤ)) A Jf
      hv.1 hv.2.1 hv.2.2
    dsimp only [J]
    omega
  have hX : ∀ δ s : ℤ, ∀ a : ℕ, ∃ X₀ : ℝ, (V δ s a → ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ,
      4 * J + 20 ≤ n → (n : ℝ) ≤ Real.log X / 64 →
      ((((Finset.Icc (-⌊2 * X⌋) ⌊2 * X⌋).filter (fun e : ℤ =>
          e ∈ localClass (primitiveSeed f δ) s (a : ℤ) ∧
          X ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * X ∧
            (n : ℝ) ≤ (analyticRank (primitiveSeed f δ) e : ℝ))).card : ℕ) : ℝ) ≤
        Cf δ s a * X * Real.exp (-(orderFraction * (n : ℝ) / 3))) := by
    intro δ s a
    by_cases hv : V δ s a
    · obtain ⟨X₀, h⟩ := hP δ s a hv J (hJf δ s a hv)
      exact ⟨X₀, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Xf hXf using hX
  refine ⟨J, by omega, ?_⟩
  let D₁ : ℝ := 3 + ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
      |(δ : ℝ)| * |Xf δ s a| + ∑ δ ∈ fixedDiscriminants f, (δ : ℝ) ^ 2
  have hD₁sum : 0 ≤ ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
      |(δ : ℝ)| * |Xf δ s a| :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => by positivity)))
  have hD₁sq : 0 ≤ ∑ δ ∈ fixedDiscriminants f, (δ : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨D₁, by dsimp only [D₁]; linarith, ?_⟩
  let C : ℝ := 1 + ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
      Cf δ s a / |(δ : ℝ)|
  have hCsum : 0 ≤ ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
      Cf δ s a / |(δ : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => div_nonneg (hCf _ _ _).le (abs_nonneg _))))
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro D hD n hn hnL
  have hD3 : 3 ≤ D := by dsimp only [D₁] at hD; linarith
  have hDpos : 0 < D := by linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  have hm : 4 * J + 20 ≤ m := by omega
  have hmL : (m : ℝ) ≤ Real.log D / 128 := by
    have := Int.le_floor.mp hnL
    simpa using this
  rw [Int.cast_natCast]
  have hred := rankCountGE_le_sum_nativeClasses f D (m : ℝ) hD3
  have hred' : (rankCountGE f D (m : ℝ) : ℝ) ≤
      ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
        ((((Finset.Icc (-⌊2 * nativeScale D δ⌋) ⌊2 * nativeScale D δ⌋).filter (fun e : ℤ =>
          e ∈ localClass (primitiveSeed f δ) s (a : ℤ) ∧
          nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ ∧
            (m : ℝ) ≤ (analyticRank (primitiveSeed f δ) e : ℝ))).card : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hred
    push_cast at this
    exact this
  refine le_trans hred' ?_
  have hterm : ∀ δ ∈ fixedDiscriminants f, ∀ s ∈ ({-1, 1} : Finset ℤ), ∀ a ∈ A δ s,
      ((((Finset.Icc (-⌊2 * nativeScale D δ⌋) ⌊2 * nativeScale D δ⌋).filter (fun e : ℤ =>
          e ∈ localClass (primitiveSeed f δ) s (a : ℤ) ∧
          nativeScale D δ ≤ |(e : ℝ)| ∧ |(e : ℝ)| ≤ 2 * nativeScale D δ ∧
            (m : ℝ) ≤ (analyticRank (primitiveSeed f δ) e : ℝ))).card : ℕ) : ℝ) ≤
        Cf δ s a / |(δ : ℝ)| * D * Real.exp (-(orderFraction * (m : ℝ) / 3)) := by
    intro δ hδ s hs a ha
    have hv : V δ s a := ⟨hδ, hs, ha⟩
    have hδ0 : δ ≠ 0 := IsFundamental.ne_zero (isFundamental_mem_fixedDiscriminants hδ)
    have hδpos : 0 < |(δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hδ0)
    have hδ1 : 1 ≤ |(δ : ℝ)| := by
      have : 1 ≤ |δ| := Int.one_le_abs hδ0
      have h' : ((1 : ℤ) : ℝ) ≤ ((|δ| : ℤ) : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using h'
    -- the native scale is large
    have hXbig : Xf δ s a ≤ nativeScale D δ := by
      have h1 : |(δ : ℝ)| * |Xf δ s a| ≤ D := by
        have := le_sum_sum_sum_of_nonneg (fixedDiscriminants f) (fun _ => ({-1, 1} : Finset ℤ)) A
          (fun δ s a => |(δ : ℝ)| * |Xf δ s a|) (fun _ _ _ => by positivity) hδ hs ha
        dsimp only [D₁] at hD
        linarith
      unfold nativeScale
      rw [le_div_iff₀ hδpos]
      nlinarith [le_abs_self (Xf δ s a)]
    -- the logarithmic range of the native scale
    have hδsq : (δ : ℝ) ^ 2 ≤ D := by
      have := Finset.single_le_sum (f := fun δ : ℤ => (δ : ℝ) ^ 2) (fun _ _ => by positivity) hδ
      dsimp only [D₁] at hD
      linarith
    have hlogX : Real.log D / 2 ≤ Real.log (nativeScale D δ) := by
      unfold nativeScale
      rw [Real.log_div hDpos.ne' hδpos.ne']
      have h2 : Real.log (|(δ : ℝ)| ^ 2) ≤ Real.log D :=
        Real.log_le_log (by positivity) (by rw [sq_abs]; exact hδsq)
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    have hmX : (m : ℝ) ≤ Real.log (nativeScale D δ) / 64 := by linarith
    have hb := hXf δ s a hv (nativeScale D δ) hXbig m hm hmX
    refine le_trans hb (le_of_eq ?_)
    unfold nativeScale
    field_simp
  refine le_trans (Finset.sum_le_sum (fun δ hδ => Finset.sum_le_sum (fun s hs =>
    Finset.sum_le_sum (fun a ha => hterm δ hδ s hs a ha)))) ?_
  simp_rw [← Finset.sum_mul]
  have hE : 0 ≤ D * Real.exp (-(orderFraction * (m : ℝ) / 3)) := by positivity
  have hfin : ∑ δ ∈ fixedDiscriminants f, ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ a ∈ A δ s,
      Cf δ s a / |(δ : ℝ)| ≤ C := by dsimp only [C]; linarith
  nlinarith [mul_le_mul_of_nonneg_right hfin hE]

end AnalyticRankExpDecay

end
