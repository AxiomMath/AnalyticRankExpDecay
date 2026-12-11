module

public import AnalyticRankExpDecay.PrimeModel.Defs

import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.PrimeModel.SignedPrimeSum
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The small-prime degree and the drift lower bound

Since `√y = η L / (512 log (2 + L))`, the small-prime degree `n_y = ⌊η L / (2 log (2 + L))⌋`
equals `⌊256 √y⌋`; so `n_y ≥ 128 √y` once `y ≥ 5`, and `n_y log y ≤ η L` because `y ≤ L²`.
The drift lower bound `A₂(σ; y, z) ≥ -C_f` follows from `b_{2,p} = (1 - λ_f(p²)) / 2` at good
primes and the bounded signed prime sum of `λ_f(p²)`.

## Main results

* `smallPrimeDegree_ge_sqrt_cutoff`: `n_y ≥ 128 √y` for large `D`.
* `smallPrimeDegree_mul_log_le`: `n_y log y ≤ η L`.
* `quadraticLogCoeff_norm_le_one`: `|b_{2,p}| ≤ 1`.
* `exists_neg_le_quadraticDrift`: `A₂(σ; y, z) ≥ -C_f`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### The small-prime degree -/

private lemma smallPrimeDegree_eq_floor_sqrt (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) :
    smallPrimeDegree D J i = Nat.floor (256 * Real.sqrt (smallPrimeCutoff D J i)) := by
  rw [h.sqrt_smallPrimeCutoff]
  unfold smallPrimeDegree
  congr 1
  ring

private lemma smallPrimeDegree_ge_sqrt (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) :
    128 * Real.sqrt (smallPrimeCutoff D J i) ≤ (smallPrimeDegree D J i : ℝ) := by
  rw [smallPrimeDegree_eq_floor_sqrt D J j i h]
  have hs := Real.sq_sqrt h.smallPrimeCutoff_pos.le
  have hs0 := Real.sqrt_nonneg (smallPrimeCutoff D J i)
  have hf := Nat.lt_floor_add_one (256 * Real.sqrt (smallPrimeCutoff D J i))
  have h1 : 1 ≤ Real.sqrt (smallPrimeCutoff D J i) := by nlinarith
  linarith

private lemma small_length_budget (D : ℝ) (J j i : ℕ) (h : ModelBandData D J j i) :
    (smallPrimeDegree D J i : ℝ) * Real.log (smallPrimeCutoff D J i) ≤
      smallPrimeBudget D J i * logScale D := by
  have hp := h.smallPrimeBudget_pos
  have hL := h.logScale_pos
  have hl : 0 < Real.log (2 + logScale D) := Real.log_pos (by linarith)
  have hf := Nat.floor_le (show 0 ≤ smallPrimeBudget D J i * logScale D /
    (2 * Real.log (2 + logScale D)) by positivity)
  change (smallPrimeDegree D J i : ℝ) ≤
    smallPrimeBudget D J i * logScale D / (2 * Real.log (2 + logScale D)) at hf
  have hlog : Real.log (smallPrimeCutoff D J i) ≤ 2 * Real.log (2 + logScale D) := by
    have hh := Real.log_le_log hL (show logScale D ≤ 2 + logScale D by linarith)
    have hy := h.log_smallPrimeCutoff_le
    change Real.log (logScale D) ≤ _ at hh
    dsimp [logLogScale] at hy
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (smallPrimeDegree D J i))
  exact hmul.trans ((le_div_iff₀ (by positivity)).mp hf)

/-- Small cutoff degree domination: for fixed `J` and all sufficiently large `D` (one threshold
`D₀`, chosen before `j` and `i`), admissible band data satisfy `n_y ≥ 128 √y`. -/
theorem smallPrimeDegree_ge_sqrt_cutoff (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      128 * Real.sqrt (smallPrimeCutoff D J i) ≤ (smallPrimeDegree D J i : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := smallPrimeCutoff_ge_five_of_large J
  exact ⟨D₀, fun D hD j i h => smallPrimeDegree_ge_sqrt D J j i h (hD₀ D j i hD h)⟩

/-- Small cutoff length budget: for fixed `J` and all sufficiently large `D` (one threshold `D₀`,
chosen before `j` and `i`), admissible band data satisfy `n_y log y ≤ η L`. -/
theorem smallPrimeDegree_mul_log_le (J : ℕ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      (smallPrimeDegree D J i : ℝ) * Real.log (smallPrimeCutoff D J i) ≤
        smallPrimeBudget D J i * logScale D := by
  exact ⟨0, fun D hD j i h => small_length_budget D J j i h⟩

/-! ### The drift lower bound -/

/-- `b_{2,p} = (1 - λ_f(p²)) / 2` for good primes `p`. -/
private lemma quadraticLogCoeff_eq (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) (hpnd : ¬ p ∣ level f) :
    quadraticLogCoeff f p = (1 - (normalizedHeckeCoeff f (p ^ 2) : ℝ)) / 2 := by
  have hsq : normalizedHeckeCoeff f (p ^ 2) = normalizedHeckeCoeff f p ^ 2 - 1 := by
    simpa [hpnd] using normalizedHeckeCoeff_prime_sq f hp
  unfold quadraticLogCoeff
  nlinarith

/-- `|b_{2,p}| ≤ 1` for a prime `p`, from `|λ_f(p)| ≤ 2`. -/
lemma quadraticLogCoeff_norm_le_one (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) : |quadraticLogCoeff f p| ≤ 1 := by
  have hle := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
  have hx2 : (normalizedHeckeCoeff f p) ^ 2 ≤ 4 := by
    have hsq : (normalizedHeckeCoeff f p) ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hle)
    nlinarith
  unfold quadraticLogCoeff
  rw [abs_le]
  constructor <;> nlinarith

/-- Drift lower bound: for a fixed newform `f` and fixed finite prime set `S`, there is a constant
`C_f` with `A₂(σ; y, z) ≥ -C_f` for all `z ≥ y ≥ 5` and `σ ≥ 1/2`. -/
theorem exists_neg_le_quadraticDrift (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) : ∃ C : ℝ, ∀ σ y z : ℝ, 1 / 2 ≤ σ → 5 ≤ y → y ≤ z →
      -C ≤ quadraticDrift f S σ y z := by
  obtain ⟨C₀, hC₀⟩ := signed_prime_sum_bounded hRP f
  let B := (level f).primeFactors
  let C := max ((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) 0
  refine ⟨C, ?_⟩
  intro σ y z hσ hy hyz
  have hy2 : 2 ≤ y := by linarith
  have hω : 0 ≤ 2 * σ - 1 := by linarith
  have hrpow (p : ℕ) : (p : ℝ) ^ (-(2 * σ)) = (p : ℝ) ^ (-1 - (2 * σ - 1)) := by
    have hne : -(2 * σ) = -1 - (2 * σ - 1) := by ring
    rw [hne]
  have hwle (p : ℕ) (hp : 2 ≤ p) : (p : ℝ) ^ (-(2 * σ)) ≤ 1 := by
    have hbase : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hexp : -(2 * σ) ≤ 0 := by linarith
    have hh := Real.rpow_le_rpow_of_exponent_le hbase hexp
    simpa using hh
  by_cases hyz' : y < z
  · let U := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
    let HC := (Finset.range (Nat.floor z + 1)).filter
      (fun p => p.Prime ∧ p ∉ badPrimes f ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
    let X := HC.filter (fun p => p ∉ S)
    let Y := U.filter (fun p => p ∣ level f)
    let HB := HC.filter (fun p => p ∈ S)
    have hXprime (p : ℕ) (hp : p ∈ X) : p.Prime := by
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have hX2le (p : ℕ) (hp : p ∈ X) : 2 ≤ p := (hXprime p hp).two_le
    have hXnd (p : ℕ) (hp : p ∈ X) : ¬ p ∣ level f := by
      intro hd
      have hpHC := Finset.mem_filter.mp hp -- p ∈ HC ∧ p ∉ S
      have hpHC1 := Finset.mem_filter.mp hpHC.1 -- p ∈ range ∧ (P ∧ ¬bad ∧ y<p ∧ p≤z)
      have h2lv : (2 * level f) ≠ 0 := by
        have hlv : level f ≠ 0 := by
          intro h
          have : (0 : ℕ) < f.q := f.one_le_q
          have : f.q = 0 := by simpa [level] using h
          omega
        exact mul_ne_zero (by norm_num) hlv
      have hbad : p ∈ badPrimes f := by
        dsimp [badPrimes]
        exact Nat.mem_primeFactors.mpr ⟨hXprime p hp, ⟨hd.trans (dvd_mul_left (level f) 2), h2lv⟩⟩
      exact hpHC1.2.2.1 hbad
    have hXb2 : ∀ p ∈ X, quadraticLogCoeff f p =
        (1 - (normalizedHeckeCoeff f (p ^ 2) : ℝ)) / 2 := by
      intro p hp
      exact quadraticLogCoeff_eq f (hXprime p hp) (hXnd p hp)
    have hXY : X ∪ Y = U := by
      ext p
      constructor
      · intro hp
        simp only [Finset.mem_union] at hp
        rcases hp with hp | hp
        · -- p ∈ X = HC.filter (p∉S)
          have hpHC := Finset.mem_filter.mp hp -- p ∈ HC ∧ p ∉ S
          have hhc := Finset.mem_filter.mp hpHC.1 -- range ∧ (P ∧ ¬bad ∧ y<p ∧ p≤z)
          change p ∈ (Finset.range (Nat.floor z + 1)).filter
            (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ z)
          exact Finset.mem_filter.mpr ⟨hhc.1, ⟨hhc.2.1, hpHC.2, hhc.2.2.2.1, hhc.2.2.2.2⟩⟩
        · -- p ∈ Y = U.filter (p | level)
          exact (Finset.mem_filter.mp hp).1
      · intro hp
        simp only [Finset.mem_union]
        by_cases hd : p ∣ level f
        · right
          exact Finset.mem_filter.mpr ⟨hp, hd⟩
        · left
          have hpU := Finset.mem_filter.mp hp -- range ∧ (P ∧ p∉S ∧ y<p ∧ p≤z)
          have hpnotbad : p ∉ badPrimes f := by
            intro hb
            have hb' : p ∈ (2 * level f).primeFactors := hb
            have hpP' : p.Prime := (Nat.mem_primeFactors.mp hb').1
            have hpd2 : p ∣ 2 * level f := (Nat.mem_primeFactors.mp hb').2.1
            have hcases := (Nat.Prime.dvd_mul hpP').mp hpd2
            rcases hcases with h2 | hl
            · have hp2le : p ≤ 2 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) h2
              have hp5 : 5 < p := by
                have : (5 : ℝ) < (p : ℝ) := by linarith [hpU.2.2.2.1]
                exact_mod_cast this
              omega
            · exact hd hl
          exact Finset.mem_filter.mpr ⟨
            Finset.mem_filter.mpr ⟨hpU.1, ⟨hpU.2.1, hpnotbad, hpU.2.2.2.1, hpU.2.2.2.2⟩⟩,
              hpU.2.2.1⟩
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro p hx hy
      have hnd : ¬ p ∣ level f := hXnd p hx
      exact hnd (Finset.mem_filter.mp hy).2
    have hA2split : (∑ p ∈ U, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))) =
        (∑ p ∈ X, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))) +
          (∑ p ∈ Y, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))) := by
      rw [← hXY, Finset.sum_union hdisj]
    have hAXeq : (∑ p ∈ X, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))) =
        (1 / 2) * (∑ p ∈ X, (p : ℝ) ^ (-(2 * σ))) -
          (1 / 2) * (∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) := by
      have hterm (p : ℕ) (hp : p ∈ X) :
          quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) =
            (1 / 2) * ((p : ℝ) ^ (-(2 * σ)) -
              (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) := by
        rw [hXb2 p hp]
        ring
      calc
        (∑ p ∈ X, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))) =
            (∑ p ∈ X, (1 / 2) * ((p : ℝ) ^ (-(2 * σ)) -
              (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ)))) := by
          exact Finset.sum_congr rfl (fun p hp => hterm p hp)
        _ = (1 / 2) * (∑ p ∈ X, (p : ℝ) ^ (-(2 * σ))) -
              (1 / 2) * (∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hT : |∑ p ∈ HC, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| ≤ C₀ := by
      calc
        |∑ p ∈ HC, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| =
            |∑ p ∈ HC, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-1 - (2 * σ - 1))| := by
          congr 1
          apply Finset.sum_congr rfl
          intro p hp
          rw [hrpow p]
        _ ≤ C₀ := by
          simpa [HC] using (hC₀ y z (2 * σ - 1) hy2 hyz' hω)
    have hHCC : HC = X ∪ HB := by
      calc
        HC = HC.filter (fun p => p ∈ S) ∪ HC.filter (fun p => p ∉ S) := by
          symm
          exact Finset.filter_union_filter_not_eq (s := HC) (p := fun a => a ∈ S)
        _ = HB ∪ X := by rfl
        _ = X ∪ HB := by rw [Finset.union_comm]
    have hdisjXB : Disjoint X HB := by
      rw [Finset.disjoint_left]
      intro p hx hb
      have hns : p ∉ S := (Finset.mem_filter.mp hx).2
      exact hns (Finset.mem_filter.mp hb).2
    have hT' : |∑ p ∈ HB, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| ≤
        3 * (S.card : ℝ) := by
      have hsum : (∑ p ∈ HB, |(normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))|) ≤
          3 * (S.card : ℝ) := by
        calc
          (∑ p ∈ HB, |(normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))|) =
              (∑ p ∈ HB, |(normalizedHeckeCoeff f (p ^ 2) : ℝ)| * |(p : ℝ) ^ (-(2 * σ))|) := by
            simp_rw [← abs_mul]
          _ ≤ (∑ p ∈ HB, 3 * 1) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpHC : p ∈ HC := (Finset.mem_filter.mp hp).1
            have hpP : p.Prime := (Finset.mem_filter.mp hpHC).2.1
            have hlam := abs_normalizedHeckeCoeff_prime_pow_le hRP f p hpP 2
            have hw0 : 0 ≤ (p : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg (by positivity) _
            have hw : (p : ℝ) ^ (-(2 * σ)) ≤ 1 := hwle p hpP.two_le
            have ha1 : |(normalizedHeckeCoeff f (p ^ 2) : ℝ)| ≤ 3 := by
              norm_num at hlam ⊢
              exact hlam
            have : |(normalizedHeckeCoeff f (p ^ 2) : ℝ)| * |(p : ℝ) ^ (-(2 * σ))| ≤ 3 * 1 := by
              have hwabs : |(p : ℝ) ^ (-(2 * σ))| ≤ 1 := by
                rw [abs_of_nonneg hw0]
                exact hw
              exact mul_le_mul ha1 hwabs (abs_nonneg _) (by norm_num)
            simpa using this
          _ = 3 * (HB.card : ℝ) := by
            rw [Finset.sum_const]
            simp only [nsmul_eq_mul]
            ring
          _ ≤ 3 * (S.card : ℝ) := by
            have hc : HB.card ≤ S.card := Finset.card_le_card (by
              intro p hp
              exact (Finset.mem_filter.mp hp).2)
            have hcr : (HB.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
            linarith
      exact (Finset.abs_sum_le_sum_abs _ _).trans hsum
    have hS1 : |∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| ≤
        C₀ + 3 * (S.card : ℝ) := by
      have hsum : (∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) +
          (∑ p ∈ HB, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) =
          (∑ p ∈ HC, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) := by
        rw [hHCC, Finset.sum_union hdisjXB]
      have habs : |∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| ≤
          |(∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) +
            (∑ p ∈ HB, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ)))| +
          |∑ p ∈ HB, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))| := by
        let a : ℝ := ∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))
        let b : ℝ := ∑ p ∈ HB, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))
        change |a| ≤ |a + b| + |b|
        calc
          |a| = |(a + b) + -b| := by congr 1; ring
          _ ≤ |a + b| + |-b| := by
            exact abs_add_le (a + b) (-b)
          _ = |a + b| + |b| := by simp
      rw [hsum] at habs
      linarith [hT, hT', habs]
    have hAX : -(1 / 2) * (C₀ + 3 * (S.card : ℝ)) ≤
        ∑ p ∈ X, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) := by
      rw [hAXeq]
      have hP : 0 ≤ ∑ p ∈ X, (p : ℝ) ^ (-(2 * σ)) :=
        Finset.sum_nonneg (fun p hp => Real.rpow_nonneg (by positivity) _)
      have hpart : -(1 / 2) * (C₀ + 3 * (S.card : ℝ)) ≤
          (1 / 2) * (∑ p ∈ X, (p : ℝ) ^ (-(2 * σ))) -
            (1 / 2) * (∑ p ∈ X, (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ))) := by
        nlinarith [hP, hS1, le_abs_self (∑ p ∈ X,
          (normalizedHeckeCoeff f (p ^ 2) : ℝ) * (p : ℝ) ^ (-(2 * σ)))]
      simpa using hpart
    have hYabs : |∑ p ∈ Y, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))| ≤ (B.card : ℝ) := by
      have hsum : (∑ p ∈ Y, |quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))|) ≤ (B.card : ℝ) := by
        calc
          (∑ p ∈ Y, |quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))|) =
              (∑ p ∈ Y, |quadraticLogCoeff f p| * |(p : ℝ) ^ (-(2 * σ))|) := by
            simp_rw [← abs_mul]
          _ ≤ (∑ p ∈ Y, 1 * 1) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
            have hpP : p.Prime := (Finset.mem_filter.mp hpU).2.1
            have hle := quadraticLogCoeff_norm_le_one hRP f hpP
            have hw0 : 0 ≤ (p : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg (by positivity) _
            have hw : (p : ℝ) ^ (-(2 * σ)) ≤ 1 := hwle p hpP.two_le
            have : |quadraticLogCoeff f p| * |(p : ℝ) ^ (-(2 * σ))| ≤ 1 * 1 := by
              have hwabs : |(p : ℝ) ^ (-(2 * σ))| ≤ 1 := by
                rw [abs_of_nonneg hw0]
                exact hw
              exact mul_le_mul hle hwabs (abs_nonneg _) (by norm_num)
            simpa using this
          _ = (Y.card : ℝ) := by
            rw [Finset.sum_const]
            simp only [nsmul_eq_mul]
            ring
          _ ≤ (B.card : ℝ) := by
            have hc : Y.card ≤ B.card := Finset.card_le_card (by
              intro p hp
              have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
              have hpP : p.Prime := (Finset.mem_filter.mp hpU).2.1
              have hpd : p ∣ level f := (Finset.mem_filter.mp hp).2
              exact Nat.mem_primeFactors.mpr ⟨hpP, ⟨hpd, by
                have hq : 0 < f.q := lt_of_lt_of_le zero_lt_one f.one_le_q
                simpa [level] using (ne_of_gt hq)⟩⟩)
            have hcr : (Y.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc
            linarith
      exact (Finset.abs_sum_le_sum_abs _ _).trans hsum
    have hA2 : -((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) ≤
        ∑ p ∈ U, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) := by
      rw [hA2split]
      have hY : -((B.card : ℝ)) ≤ ∑ p ∈ Y, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ)) := by
        let s : ℝ := ∑ p ∈ Y, quadraticLogCoeff f p * (p : ℝ) ^ (-(2 * σ))
        change -((B.card : ℝ)) ≤ s
        change |s| ≤ (B.card : ℝ) at hYabs
        exact (abs_le.mp hYabs).1
      have hsum := add_le_add hAX hY
      nlinarith
    unfold C
    change -max ((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) 0 ≤ quadraticDrift f S σ y z
    have hle : -max ((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) 0 ≤
        -((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) :=
      neg_le_neg (le_max_left _ _)
    exact hle.trans (by simpa [quadraticDrift, U] using hA2)
  · -- y = z: the sum is empty
    have hz : z ≤ y := le_of_not_gt hyz'
    have hA2zero : quadraticDrift f S σ y z = 0 := by
      unfold quadraticDrift
      apply Finset.sum_eq_zero
      intro p hp
      exfalso
      have hpy : y < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2.1
      have hpl : (p : ℝ) ≤ z := (Finset.mem_filter.mp hp).2.2.2.2
      have hle : (p : ℝ) ≤ y := le_trans hpl hz
      exact (not_lt.mpr hle) hpy
    -- y = z: A₂ = 0; need to show -C ≤ 0: C is nonnegative by construction
    unfold C
    rw [hA2zero]
    change -max ((1 / 2) * (C₀ + 3 * (S.card : ℝ)) + (B.card : ℝ)) 0 ≤ 0
    exact neg_nonpos.mpr (le_max_right _ _)

end AnalyticRankExpDecay
