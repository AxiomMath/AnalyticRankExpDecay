module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.Deletion.LengthRemoval
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Induction.Contraction
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import Mathlib.Tactic.Lemma

/-!
# The weak bound for the Li moments

This file closes Li's induction on the length: for a newform `g`, uniformly over the orbit
`h ∈ ℋ_g`, `B_h(M, N, t) ≪_g (1 + |t|)² {M + N log(2 + N/M)}` for real `M ≥ 1`, `N > 0` and `t`.
The base cases are the short numerators `N ≤ 2`, where the Li polynomial has at most eight
bounded terms, and the initial range `M ≤ 2` (`liMoment_le_initial_range`). The induction then
runs over the integer parts of `M` and `N`: a large base constant `A` is chosen so that the
contraction `exists_liMoment_le_of_weakLiRange` reproduces the weak-range hypotheses at the next
step.

## Main results

* `uniformBound_liMoment`: `B_h(M, N, t) ≪_g (1 + |t|)² {M + N log(2 + N/M)}` uniformly over
  `h ∈ ℋ_g`, `M ≥ 1`, `N > 0` and `t`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Short-numerator estimate (inner base of the induction) -/

/-- `x^{-1/2} ≤ 1` for `x ≥ 1`. -/
private lemma rpow_neg_half_le_one {x : ℝ} (hx : 1 ≤ x) : x ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hle0 : Real.log x * (-(1 / 2 : ℝ)) ≤ 0 := by nlinarith
  simpa using (Real.exp_le_exp.mpr hle0)

/-- The modulus of `n^{-1/2 - it}` is `n^{-1/2} ≤ 1` for `n ≥ 1`. -/
private lemma norm_natCast_cpow_neg_half_sub_le_one (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hnz : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  calc
    ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖
        = (‖(n : ℂ)‖ : ℝ) ^ (-(1 / 2 : ℝ)) / Real.exp ((n : ℂ).arg * (-(t : ℝ))) := by
          rw [Complex.norm_cpow_of_ne_zero hnz]
          congr 1
          · congr 1
            simp
          · congr 2
            simp
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simp
    _ ≤ 1 := by
          simpa using (rpow_neg_half_le_one (x := (n : ℝ)) hn1)

/-- The divisor function `d₂(n)` counts the divisors of `n`, so `d₂(n) ≤ n` for `n ≥ 1`. -/
private lemma divisorFunction_two_le_self (n : ℕ) (hn : 1 ≤ n) : divisorFunction 2 n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  rw [divisorFunction, ite_eq_right hn0]
  let s : Finset (Fin 2 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 2 => Finset.Icc 1 n)).filter
      (fun a => ∏ i, a i = n)
  have hmap : Set.MapsTo (fun a : Fin 2 → ℕ => a 0) (↑s : Set (Fin 2 → ℕ))
      (↑(Finset.Icc 1 n) : Set ℕ) := by
    intro a ha
    have haf : a ∈ s := by simpa using ha
    have hap : a 0 * a 1 = n := by
      simpa [Fin.prod_univ_two] using (Finset.mem_filter.mp haf).2
    have ha0_ne : a 0 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hap
      omega
    have hn0pos : 0 < n := by omega
    have h1 : 1 ≤ a 0 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (n := a 0) ha0_ne)
    have hle : a 0 ≤ n := Nat.le_of_dvd hn0pos ⟨a 1, hap.symm⟩
    exact Finset.mem_Icc.mpr ⟨h1, hle⟩
  have hinj : Set.InjOn (fun a : Fin 2 → ℕ => a 0) (↑s : Set (Fin 2 → ℕ)) := by
    intro a ha b hb hab
    have haf : a ∈ s := by simpa using ha
    have hbf : b ∈ s := by simpa using hb
    have hap : a 0 * a 1 = n := by
      simpa [Fin.prod_univ_two] using (Finset.mem_filter.mp haf).2
    have hbp : b 0 * b 1 = n := by
      simpa [Fin.prod_univ_two] using (Finset.mem_filter.mp hbf).2
    have ha0pos : 0 < a 0 := by
      have hne : a 0 ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hap
        omega
      exact Nat.pos_of_ne_zero (n := a 0) hne
    have hb0pos : 0 < b 0 := by
      calc
        0 < a 0 := ha0pos
        _ = b 0 := hab
    have ha1 : a 1 = n / a 0 := by
      have hdiv : a 0 ∣ n := ⟨a 1, hap.symm⟩
      have hamul : a 0 * a 1 = a 0 * (n / a 0) := by
        calc a 0 * a 1 = n := hap
          _ = a 0 * (n / a 0) := (Nat.mul_div_cancel' hdiv).symm
      exact Nat.eq_of_mul_eq_mul_left ha0pos hamul
    have hb1 : b 1 = n / b 0 := by
      have hdiv : b 0 ∣ n := ⟨b 1, hbp.symm⟩
      have hbmul : b 0 * b 1 = b 0 * (n / b 0) := by
        calc b 0 * b 1 = n := hbp
          _ = b 0 * (n / b 0) := (Nat.mul_div_cancel' hdiv).symm
      exact Nat.eq_of_mul_eq_mul_left hb0pos hbmul
    ext i
    fin_cases i
    · simpa using hab
    · change a 1 = b 1
      rw [ha1]
      have hav : n / a 0 = n / b 0 := congr_arg (fun z : ℕ => n / z) hab
      exact hav.trans hb1.symm
  have hcard : (Finset.Icc 1 n).card ≤ n := by
    rw [Nat.card_Icc]
    omega
  exact le_trans (Finset.card_le_card_of_injOn (fun a : Fin 2 → ℕ => a 0) hmap hinj) hcard

/-- For `N ≤ 2` each value of the Li polynomial has modulus at most `64`. -/
private lemma norm_liPolynomialG_le_of_le_two (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (m : ℤ) {N : ℝ} (hNpos : 0 < N) (hN : N ≤ 2) (t : ℝ) :
    ‖liPolynomialG g h m N t‖ ≤ 64 := by
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊4 * N⌋₊,
      ‖(if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
            (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (liCutoff ((n : ℝ) / N) : ℂ)
        else 0)‖ ≤ (8 : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    have hn8 : (n : ℝ) ≤ 8 := by
      have hfl : (⌊4 * N⌋₊ : ℝ) ≤ 4 * N := Nat.floor_le (by linarith)
      have hnle : (n : ℝ) ≤ (⌊4 * N⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      nlinarith
    by_cases hc : Nat.Coprime n (badProduct g)
    · rw [ite_eq_left hc]
      have hld : ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ ≤ (divisorFunction 2 n : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_normalizedHeckeCoeff_le_divisorFunction hRP h n hn1
      have hq : ‖quadraticCharacter m (n : ℤ)‖ ≤ 1 := norm_quadraticCharacter_le_one _ _
      have hnrm : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ ≤ 1 :=
        norm_natCast_cpow_neg_half_sub_le_one n hnpos t
      have hl : ‖(liCutoff ((n : ℝ) / N) : ℂ)‖ ≤ 1 := by
        have hm : liCutoff ((n : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨liCutoff_nonneg _, liCutoff_le_one _⟩
        calc
          ‖(liCutoff ((n : ℝ) / N) : ℂ)‖ = |liCutoff ((n : ℝ) / N)| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          _ = liCutoff ((n : ℝ) / N) := abs_of_nonneg hm.1
          _ ≤ 1 := hm.2
      calc
        ‖((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
            (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (liCutoff ((n : ℝ) / N) : ℂ)‖
            = ‖((normalizedHeckeCoeff h n : ℝ) : ℂ)‖ * ‖quadraticCharacter m (n : ℤ)‖ *
                ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ *
                  ‖(liCutoff ((n : ℝ) / N) : ℂ)‖ := by
              rw [norm_mul, norm_mul, norm_mul]
        _ ≤ (divisorFunction 2 n : ℝ) * 1 * 1 * 1 := by
              gcongr
        _ = (divisorFunction 2 n : ℝ) := by norm_num
        _ ≤ (8 : ℝ) := by
              have hd : (divisorFunction 2 n : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast divisorFunction_two_le_self n hn1
              nlinarith
    · rw [ite_eq_right hc]; norm_num
  calc
    ‖liPolynomialG g h m N t‖
        = ‖∑ n ∈ Finset.Icc 1 ⌊4 * N⌋₊,
            (if Nat.Coprime n (badProduct g) then
                ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
                  (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (liCutoff ((n : ℝ) / N) : ℂ)
              else 0)‖ := by rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * N⌋₊, (8 : ℝ) := by
          exact le_trans (norm_sum_le _ _)
            (Finset.sum_le_sum (fun n hn => hterm n hn))
    _ ≤ 8 * 8 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hnn : (Finset.Icc 1 ⌊4 * N⌋₊).card ≤ (8 : ℕ) := by
            rw [Nat.card_Icc]
            have hfl : (⌊4 * N⌋₊ : ℝ) ≤ 4 * N := Nat.floor_le (by linarith)
            have hfloor_le : (⌊4 * N⌋₊ : ℝ) ≤ 8 := by
              have h4 : 4 * N ≤ 8 := by nlinarith
              exact le_trans hfl h4
            have hfln : (⌊4 * N⌋₊ : ℕ) ≤ 8 := by exact_mod_cast hfloor_le
            omega
          exact_mod_cast hnn
    _ = 64 := by norm_num

/-- The number of integers in the dyadic range `[M, 2M)` is bounded by `7M`. -/
private lemma card_liDyadicRange_le {M : ℝ} (hM : 1 ≤ M) :
    ((liDyadicRange M).card : ℝ) ≤ 7 * M := by
  let a : ℤ := ⌈2 * M⌉
  have ha0 : 0 ≤ a := by
    have h1 : (2 * M : ℝ) ≤ (a : ℝ) := by
      dsimp [a]
      exact Int.le_ceil (2 * M)
    have hpos : 0 < (a : ℝ) := by nlinarith [hM]
    have hzz : 0 < a := by exact_mod_cast hpos
    linarith
  have haM : (a : ℝ) ≤ 2 * M + 1 := by
    have h₁ : a ≤ ⌊2 * M⌋ + 1 := by
      dsimp [a]
      exact (Int.ceil_le).mpr (by
        have hlt : (2 * M : ℝ) < (⌊2 * M⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * M)
        have hcast : ((⌊2 * M⌋ : ℤ) + 1 : ℝ) = (⌊2 * M⌋ : ℝ) + 1 := by norm_num
        simpa [hcast] using hlt.le)
    have h₂ : (⌊2 * M⌋ : ℝ) + 1 ≤ 2 * M + 1 := by linarith [Int.floor_le (2 * M)]
    exact_mod_cast (le_trans (by exact_mod_cast h₁) h₂)
  have hcard : ((Finset.Icc (-a) a).card : ℝ) = 2 * (a : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hz : (a + 1 - (-a) : ℤ) = 2 * a + 1 := by ring
    rw [hz]
    have hnn : 0 ≤ 2 * a + 1 := by nlinarith
    exact_mod_cast (Int.toNat_of_nonneg hnn)
  have hc2 : ((Finset.Icc (-a) a).card : ℝ) ≤ 4 * M + 3 := by
    rw [hcard]
    nlinarith
  calc
    ((liDyadicRange M).card : ℝ) = (((Finset.Icc (-a) a).filter
        (fun m : ℤ => M ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * M)).card : ℝ) := by
          unfold liDyadicRange
          rfl
    _ ≤ ((Finset.Icc (-a) a).card : ℝ) := by
          have hsub : (Finset.Icc (-(a : ℤ)) (a : ℤ)).filter
              (fun m : ℤ => M ≤ |(m : ℝ)| ∧ |(m : ℝ)| < 2 * M) ⊆ Finset.Icc (-(a : ℤ)) (a : ℤ) := by
            intro m hm
            exact (Finset.mem_filter.mp hm).1
          exact_mod_cast (Finset.card_le_card hsub)
    _ ≤ 4 * M + 3 := hc2
    _ ≤ 7 * M := by nlinarith [hM]

/-- The Li moment is a sum of squares, hence nonnegative. -/
private lemma liMoment_nonneg (g h : HolomorphicNewform) (M N t : ℝ) :
    0 ≤ liMoment g h M N t := by
  unfold liMoment
  exact Finset.sum_nonneg (fun m hm => sq_nonneg _)

/-- Uniform short-numerator estimate: for `0 < N ≤ 2`, `B_h(M, N, t) ≤ C₁ M`. -/
private lemma liMoment_le_of_le_two (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h ∈ fixedTwistOrbit g, ∀ M : ℝ, 1 ≤ M → ∀ N : ℝ, 0 < N →
      N ≤ 2 → ∀ t : ℝ, liMoment g h M N t ≤ C₁ * M := by
  classical
  refine ⟨(7 * 64 * 64 : ℝ), by norm_num, ?_⟩
  intro h hh M hM N hN hN2 t
  have hsq : ∀ m : ℤ, ‖liPolynomialG g h m N t‖ ^ 2 ≤ 64 ^ 2 := by
    intro m
    have hb := norm_liPolynomialG_le_of_le_two hRP g h m hN hN2 t
    have hle : |‖liPolynomialG g h m N t‖| ≤ |(64 : ℝ)| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)]
      linarith
    exact sq_le_sq.mpr hle
  calc
    liMoment g h M N t
        = ∑ m ∈ (liDyadicRange M).filter (fun m => IsFundamental m),
            ‖liPolynomialG g h m N t‖ ^ 2 := rfl
    _ ≤ ∑ m ∈ liDyadicRange M, ‖liPolynomialG g h m N t‖ ^ 2 := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun m hm hnot => sq_nonneg _)
    _ ≤ ∑ m ∈ liDyadicRange M, (64 ^ 2 : ℝ) := by
          exact Finset.sum_le_sum (fun m hm => hsq m)
    _ ≤ (7 * 64 * 64 : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((liDyadicRange M).card : ℝ) ≤ 7 * M := card_liDyadicRange_le hM
          nlinarith [hc]

/-! ### Real-power bookkeeping for the base constant -/

/-- `(x^{3/2})^{2/3} = x` for `x ≥ 0`. -/
private lemma rpow_three_halves_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = x := by
  rw [← Real.rpow_mul hx]
  norm_num

/-- Negative powers are antitone on nonnegative bases. -/
private lemma rpow_neg_le_rpow_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : b ≤ a) {y : ℝ}
    (hy : 0 < y) : a ^ (-y) ≤ b ^ (-y) := by
  rw [Real.rpow_neg ha, Real.rpow_neg hb.le]
  have ha0 : 0 < a := lt_of_lt_of_le hb hab
  have hle : b ^ y ≤ a ^ y := Real.rpow_le_rpow hb.le hab hy.le
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos ha0 y) (Real.rpow_pos_of_pos hb y)).mpr hle

/-- A positive length expression `M + N log(2 + N/M)` for `M ≥ 1`, `N > 0`. -/
private lemma add_mul_log_two_add_div_pos {M N : ℝ} (hM : 1 ≤ M) (hN : 0 < N) :
    0 < M + N * Real.log (2 + N / M) := by
  have hdiv : 0 < N / M := div_pos hN (lt_of_lt_of_le (by norm_num) hM)
  have hlog : 0 < Real.log (2 + N / M) := Real.log_pos (by linarith)
  nlinarith

/-- **Closed weak induction over real parameter ranges.** For a newform `g`, uniformly over all
`h ∈ ℋ_g`, real `M ≥ 1`, real `N > 0` and real `t`,
`B_h(M,N,t) ≪_g (1+|t|)² {M + N log(2 + N/M)}`, with one constant for the whole orbit. -/
theorem uniformBound_liMoment (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    UniformBound
      {x : HolomorphicNewform × ℝ × ℝ × ℝ |
        x.1 ∈ fixedTwistOrbit g ∧ 1 ≤ x.2.1 ∧ 0 < x.2.2.1}
      (fun x : HolomorphicNewform × ℝ × ℝ × ℝ => liMoment g x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x : HolomorphicNewform × ℝ × ℝ × ℝ =>
        (1 + |x.2.2.2|) ^ 2 * (x.2.1 + x.2.2.1 * Real.log (2 + x.2.2.1 / x.2.1))) := by
  -- ingredients
  obtain ⟨Cg, hCg0, hCg⟩ := exists_liMoment_le_of_weakLiRange hRP g
  obtain ⟨C0, hC00, hC0⟩ := liMoment_le_initial_range hRP g 2 (by norm_num)
  obtain ⟨C1, hC10, hC1⟩ := liMoment_le_of_le_two hRP g
  -- choose the huge base constant
  let M₀ : ℝ := max (max C0 C1) 1
  let A : ℝ := max (M₀ ^ (3 / 2 : ℝ)) (max 100 ((2 * max Cg 1) ^ 15))
  let A0 : ℝ := A ^ (2 / 3 : ℝ)
  have hM₀pos : 1 ≤ M₀ := by dsimp [M₀]; exact le_max_right _ _
  have hM₀gt : 0 < M₀ := lt_of_lt_of_le (by norm_num) hM₀pos
  have hC0M : C0 ≤ M₀ :=
    le_trans (le_max_left C0 C1) (le_max_left (max C0 C1) 1)
  have hC1M : C1 ≤ M₀ :=
    le_trans (le_max_right C0 C1) (le_max_left (max C0 C1) 1)
  have hA100 : 100 ≤ A := by
    dsimp [A]
    exact le_trans (le_max_left 100 ((2 * max Cg 1) ^ 15))
      (le_max_right (M₀ ^ (3 / 2 : ℝ)) (max 100 ((2 * max Cg 1) ^ 15)))
  have hA₀ : M₀ ^ (3 / 2 : ℝ) ≤ A := by dsimp [A]; exact le_max_left _ _
  have hAge : (2 * max Cg 1) ^ 15 ≤ A := by
    dsimp [A]
    exact le_trans (le_max_right 100 ((2 * max Cg 1) ^ 15))
      (le_max_right (M₀ ^ (3 / 2 : ℝ)) (max 100 ((2 * max Cg 1) ^ 15)))
  have hA_nonneg : 0 ≤ A := by linarith
  have hA0M₀ : M₀ ≤ A0 := by
    dsimp [A0]
    calc
      M₀ ≤ (M₀ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [rpow_three_halves_rpow_two_thirds hM₀gt.le]
      _ ≤ A ^ (2 / 3 : ℝ) := by
        have hm0 : 0 ≤ M₀ := by linarith
        have hm0r : 0 ≤ M₀ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hm0 (3 / 2)
        exact Real.rpow_le_rpow hm0r hA₀ (by norm_num)
  have hC0A0 : C0 ≤ A0 := le_trans hC0M hA0M₀
  have hC1A0 : C1 ≤ A0 := le_trans hC1M hA0M₀
  have hA0_nonneg : 0 ≤ A0 := by dsimp [A0]; exact Real.rpow_nonneg (by linarith) _
  let Cg' : ℝ := max Cg 1
  have hCg_le : Cg ≤ Cg' := le_max_left _ _
  have hCg'pos : 0 < Cg' := by dsimp [Cg']; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hCgA : Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) ≤ 1 := by
    have h2gpos : 0 < 2 * Cg' := by nlinarith [hCg'pos]
    -- A^{-1/3} ≤ A^{-1/15} for A ≥ 1
    have hA15 : A ^ (-(1 / 15 : ℝ)) ≤ (2 * Cg')⁻¹ := by
      have hle := rpow_neg_le_rpow_neg hA_nonneg (pow_pos h2gpos 15) hAge
        (by norm_num : (0 : ℝ) < 1 / 15)
      have hB : ((2 * Cg') ^ 15) ^ (-(1 / 15 : ℝ)) = (2 * Cg')⁻¹ := by
        calc
          ((2 * Cg') ^ 15) ^ (-(1 / 15 : ℝ)) = ((2 * Cg') ^ ((15 : ℕ) : ℝ)) ^ (-(1 / 15 : ℝ)) := by
            congr 1
            rw [Real.rpow_natCast]
          _ = (2 * Cg') ^ (15 * (-(1 / 15 : ℝ))) :=
            (Real.rpow_mul (by nlinarith : 0 ≤ 2 * Cg') 15 (-(1 / 15 : ℝ))).symm
          _ = (2 * Cg') ^ (-(1 : ℝ)) := by norm_num
          _ = (2 * Cg')⁻¹ := by rw [Real.rpow_neg (by nlinarith : 0 ≤ 2 * Cg'), Real.rpow_one]
      have hleB : ((2 * Cg') ^ 15) ^ (-(1 / 15 : ℝ)) ≤ (2 * Cg')⁻¹ := by
        rw [hB]
      exact le_trans hle hleB
    have hA13' : A ^ (-(1 / 3 : ℝ)) ≤ A ^ (-(1 / 15 : ℝ)) := by
      have hA_ge_one : 1 ≤ A := by linarith
      exact Real.rpow_le_rpow_of_exponent_le hA_ge_one
          (by norm_num : (-(1 / 3 : ℝ) ≤ -(1 / 15 : ℝ)))
    have hsum_le : A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ)) ≤ 2 * (2 * Cg')⁻¹ := by
      have h1 : A ^ (-(1 / 15 : ℝ)) ≤ (2 * Cg')⁻¹ := hA15
      have h2 : A ^ (-(1 / 3 : ℝ)) ≤ (2 * Cg')⁻¹ := le_trans hA13' hA15
      have hsumm := add_le_add h1 h2
      simpa [two_mul] using hsumm
    have hCe : Cg * (2 * (2 * Cg')⁻¹) ≤ 1 := by
      have hpos_inv : 0 ≤ (2 * Cg')⁻¹ := by positivity
      have hm : Cg * 2 * (2 * Cg')⁻¹ ≤ Cg' * 2 * (2 * Cg')⁻¹ := by
        have hcc : Cg * 2 ≤ Cg' * 2 := by
          exact mul_le_mul_of_nonneg_right hCg_le (by norm_num)
        exact mul_le_mul_of_nonneg_right hcc hpos_inv
      have hcancel : Cg' * 2 * (2 * Cg')⁻¹ = 1 := by
        field_simp [ne_of_gt h2gpos]
      rw [hcancel] at hm
      simpa [mul_assoc] using hm
    have hstep : Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) ≤ Cg * (2 * (2 * Cg')⁻¹) := by
      exact mul_le_mul_of_nonneg_left hsum_le hCg0.le
    exact le_trans hstep hCe
  have hcontract : ∀ (j : ℕ), 2 ≤ j → ∀ M N t : ℝ, (j : ℝ) < M → M ≤ (j : ℝ) + 1 →
      ∀ l : ℕ, 2 ≤ l → (l : ℝ) < N → N ≤ (l : ℝ) + 1 → 1 ≤ M → 0 < N →
      WeakLiRange g A0 (j : ℝ) → WeakLiLengthRange g A0 M (l : ℝ) →
      ∀ h ∈ fixedTwistOrbit g,
        liMoment g h M N t ≤ A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
    intro j hj M N t hjlt hMj1 l hl hlN hNl1 hM1 hN hWj hVl h hh
    have hbk0 := hCg j l hj hl M N t A hjlt hMj1 hlN hNl1 hA100
      (by simpa [A0] using hWj) (by simpa [A0] using hVl) h hh
    have hbk : liMoment g h M N t
          ≤ Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) * A0 * (1 + |t|) ^ 2 *
              (M + N * Real.log (2 + N / M)) := by
      simpa [A0] using hbk0
    have hlat : (M + N * Real.log (2 + N / M)) ≥ 0 := (add_mul_log_two_add_div_pos hM1 hN).le
    have hlat' : 0 ≤ (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) :=
      mul_nonneg (sq_nonneg _) hlat
    calc
      liMoment g h M N t
          ≤ Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) * A0 * (1 + |t|) ^ 2 *
              (M + N * Real.log (2 + N / M)) := hbk
      _ ≤ 1 * A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
            have h1 : Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) ≤ 1 := hCgA
            have h1' : (Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ)))) * A0 ≤ 1 * A0 := by
              exact mul_le_mul_of_nonneg_right h1 hA0_nonneg
            have h1'' : (Cg * (A ^ (-(1 / 15 : ℝ)) + A ^ (-(1 / 3 : ℝ))) * A0) * (1 + |t|) ^ 2 ≤
                (1 * A0) * (1 + |t|) ^ 2 := by
              exact mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right h1'' hlat
      _ = A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by ring
  -- the outer induction
  have hW : ∀ j : ℕ, 2 ≤ j → WeakLiRange g A0 (j : ℝ) := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
        intro hj
        by_cases hj2 : 2 ≤ j
        · have ih' : WeakLiRange g A0 (j : ℝ) := ih hj2
          have hstep : WeakLiRange g A0 ((j + 1 : ℕ) : ℝ) := by
            intro h hh M hM1 hMj1 N hN t
            by_cases hMj : M ≤ (j : ℝ)
            · exact ih' h hh M hM1 hMj N hN t
            · have hjlt : (j : ℝ) < M := lt_of_not_ge hMj
              have hMc : M ≤ (j : ℝ) + 1 := by
                have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
                rwa [this] at hMj1
              -- define the inner bound directly for the fixed M
              have hV : ∀ l : ℕ, 2 ≤ l → WeakLiLengthRange g A0 M (l : ℝ) := by
                intro l hl
                induction l with
                | zero => omega
                | succ l ih_l =>
                    by_cases hl2 : 2 ≤ l
                    · have ih_l' : WeakLiLengthRange g A0 M (l : ℝ) := ih_l hl2
                      have hVstep : WeakLiLengthRange g A0 M ((l + 1 : ℕ) : ℝ) := by
                        intro h' hh' N' hN' hN'1 t'
                        by_cases hN'₀ : N' ≤ (l : ℝ)
                        · exact ih_l' h' hh' N' hN' hN'₀ t'
                        · have hlN' : (l : ℝ) < N' := lt_of_not_ge hN'₀
                          have hN'p : N' ≤ (l : ℝ) + 1 := by
                            have : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by norm_num
                            rwa [this] at hN'1
                          exact hcontract j hj2 M N' t' hjlt hMc l hl2 hlN' hN'p hM1 hN' ih'
                            (by simpa [A0] using ih_l') h' hh'
                      simpa using hVstep
                    · have hl1 : l = 1 := by omega
                      subst l
                      -- base: inner WeakLiLengthRange g A0 M 2
                      intro h' hh' N' hN' hN'2 t'
                      have hM1_nn : 0 ≤ M := by linarith
                      calc
                        liMoment g h' M N' t' ≤ C1 * M := hC1 h' hh' M hM1 N' hN' hN'2 t'
                        _ ≤ A0 * M := by
                              have hM1_nn : 0 ≤ M := by linarith
                              have hleM : C1 * M ≤ A0 * M := mul_le_mul_of_nonneg_right hC1A0 hM1_nn
                              exact hleM
                        _ ≤ A0 * (1 + |t'|) ^ 2 * (M + N' * Real.log (2 + N' / M)) := by
                              have hsq : 1 ≤ (1 + |t'|) ^ 2 := by
                                have : 1 ≤ 1 + |t'| := by linarith [abs_nonneg t']
                                nlinarith [sq_nonneg (1 + |t'|)]
                              have hmain : M ≤ M + N' * Real.log (2 + N' / M) := by
                                have hpos_len : 0 ≤ N' * Real.log (2 + N' / M) := by
                                  have hdiv : 0 < N' / M := div_pos hN'
                                      (lt_of_lt_of_le (by norm_num) hM1)
                                  have hlog : 0 < Real.log (2 + N' / M) := Real.log_pos
                                      (by linarith)
                                  nlinarith
                                nlinarith
                              have h1' : A0 * M ≤ A0 * (1 + |t'|) ^ 2 * M := by
                                have hmm : M ≤ (1 + |t'|) ^ 2 * M := by
                                  have hleM' : 1 * M ≤ (1 + |t'|) ^ 2 * M :=
                                    mul_le_mul_of_nonneg_right hsq hM1_nn
                                  rwa [one_mul] at hleM'
                                have hthis : A0 * M ≤ A0 * ((1 + |t'|) ^ 2 * M) :=
                                  mul_le_mul_of_nonneg_left hmm hA0_nonneg
                                simpa [mul_assoc] using hthis
                              exact le_trans h1'
                                (mul_le_mul_of_nonneg_left hmain
                                  (mul_nonneg hA0_nonneg (sq_nonneg (1 + |t'|))))
              -- continue for the fixed outer (h, M, N, t) using hV at the ceil of the length
              let l₀ : ℕ := max (Nat.ceil N) 2
              have hl₀ : 2 ≤ l₀ := by dsimp [l₀]; exact le_max_right _ _
              have hNl₀ : N ≤ (l₀ : ℝ) := by
                have h₁ : N ≤ (Nat.ceil N : ℝ) := (Nat.ceil_le.mp
                    (le_rfl : (Nat.ceil N : ℕ) ≤ Nat.ceil N))
                have h₂ : (Nat.ceil N : ℝ) ≤ (l₀ : ℝ) := by
                  dsimp [l₀]
                  exact_mod_cast (le_max_left _ _)
                exact le_trans h₁ h₂
              exact hV l₀ hl₀ h hh N hN hNl₀ t
          simpa using hstep
        · -- j = 0 or 1, so succ j = 1 or 2; only j = 1 needs the base
          have hj' : j = 1 := by omega
          subst j
          -- WeakLiRange g A0 2 (base): use the initial range estimate
          intro h hh M hM1 hM2 N hN t
          have hb := hC0 h hh M hM1 hM2 N hN t
          calc
            liMoment g h M N t ≤ C0 * (1 + |t|) ^ 2 := hb
            _ ≤ A0 * (1 + |t|) ^ 2 := by
                  exact mul_le_mul_of_nonneg_right hC0A0 (by positivity)
            _ ≤ A0 * (1 + |t|) ^ 2 * (M + N * Real.log (2 + N / M)) := by
                  have hmain : 1 ≤ M + N * Real.log (2 + N / M) := by
                    have hpos_len : 0 ≤ N * Real.log (2 + N / M) := by
                      have hdiv : 0 < N / M := div_pos hN (lt_of_lt_of_le (by norm_num) hM1)
                      have hlog : 0 < Real.log (2 + N / M) := Real.log_pos (by linarith)
                      nlinarith
                    nlinarith
                  have hc : A0 * (1 + |t|) ^ 2 ≤ A0 * (1 + |t|) ^ 2 *
                      (M + N * Real.log (2 + N / M)) := by
                    have ha : 0 ≤ A0 * (1 + |t|) ^ 2 := mul_nonneg hA0_nonneg (sq_nonneg (1 + |t|))
                    have hm := mul_le_mul_of_nonneg_left hmain ha
                    simpa using hm
                  exact hc
  -- final assembly
  refine ⟨A0, hA0_nonneg, ?_⟩
  intro x hx
  rcases x with ⟨h, ⟨M, ⟨N, t⟩⟩⟩
  have hh : h ∈ fixedTwistOrbit g := hx.1
  have hM1 : 1 ≤ M := hx.2.1
  have hN : 0 < N := hx.2.2
  let j₀ : ℕ := max (Nat.ceil M) 2
  have hj₀ : 2 ≤ j₀ := by dsimp [j₀]; exact le_max_right _ _
  have hMj₀ : M ≤ (j₀ : ℝ) := by
    have h₁ : M ≤ (Nat.ceil M : ℝ) := (Nat.ceil_le.mp (le_rfl : (Nat.ceil M : ℕ) ≤ Nat.ceil M))
    have h₂ : (Nat.ceil M : ℝ) ≤ (j₀ : ℝ) := by
      dsimp [j₀]
      exact_mod_cast (le_max_left _ _)
    exact le_trans h₁ h₂
  have hb := hW j₀ hj₀ h hh M hM1 hMj₀ N hN t
  -- |liMoment| = liMoment
  have hnonneg : 0 ≤ liMoment g h M N t := liMoment_nonneg g h M N t
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg, mul_assoc] using hb

end AnalyticRankExpDecay

end
