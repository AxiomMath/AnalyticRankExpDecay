module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.NumberTheory.Squarefree.ProgressionCount
import AnalyticRankExpDecay.SecondMoment.DeletedFE.DualSide
import AnalyticRankExpDecay.SecondMoment.DualKernelBound
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.GaussEuler.TripleSeries
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DyadicWeight
import AnalyticRankExpDecay.Twists.LocalClasses
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma

/-!
# Deletion: the dyadic sum and the long-length bound

Estimates for deleting the bad primes `S_g` from the second-moment argument. Deleting finitely many
Euler factors preserves the uniform bound for `1 / L(s, sym² g)` on `Re s ≥ 1/2`. Deligne's bound
gives the trivial bound `‖P_h^W(m; N, t)‖ ≤ 8 B N` for the Li polynomial and coefficient bounds
`4^{|S_g|}` for the deleted Euler numerator; with the dual kernel bound and the dyadic sum
`∑_j w(2^j / K) 2^j ≪ K`, the deleted functional equation bounds the Li polynomial at long lengths.

## Main results

* `deletedSymmetricSquareL_inv_uniformBound`: deletion preserves the reciprocal estimate.
* `norm_liPolynomial_le`: the trivial bound for the Li polynomial.
* `norm_deletedEulerNumerator_le`: the coefficients of the deleted Euler numerator are
  `≤ 4^{|S_g|}`.
* `norm_dualSum_le`: the dual `n`-sum is `≪_g 𝒦(a, b, h_δ, |e|, N, t)`.
* `norm_liPolynomialG_le_of_deletedFE`: `‖P_h(m; N, t)‖ ≪_g m² (1 + |t|)² / N`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-- The deleted symmetric-square reciprocal is the product of the symmetric-square reciprocal with
the finite correction `∏_{p ∈ S} L_p(s, sym² g)`. -/
private lemma deletedSymmetricSquareL_inv_eq (g : HolomorphicNewform) (S : Finset ℕ) (s : ℂ) :
    (deletedSymmetricSquareL g S s)⁻¹ =
      (symmetricSquareL g s)⁻¹ * ∏ p ∈ S, symmetricSquareLocalFactor g p s := by
  classical
  unfold deletedSymmetricSquareL
  rw [mul_inv_rev, ← Finset.prod_inv_distrib]
  simp [mul_comm]

/-- For a fixed prime `p`, the local symmetric-square factor `L_p(s, sym² g)` is bounded on the
half-plane `Re s ≥ 1/2`, by Deligne's bound on the local root parameters. -/
private lemma symmetricSquareLocalFactor_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖symmetricSquareLocalFactor g p s‖ ≤ c := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let poly : Polynomial ℂ :=
    (formParameter g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    exact Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (-(1 / 2 : ℝ))
  have hrlt1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    exact inv_lt_one_of_one_lt₀
      (Real.one_lt_rpow (by norm_num : 1 < (2 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ)))
  -- the closed disc `‖z‖ ≤ r` lies in the open unit disc, where the local polynomial has no zeros
  have hroots : ∀ z : ℂ, ‖z‖ ≤ r → poly.eval z ≠ 0 := by
    intro z hz
    exact hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero g p hp z (lt_of_le_of_lt hz hrlt1)
  let K : Set ℂ := {z : ℂ | ‖z‖ ≤ r}
  have hK : IsCompact K := by
    dsimp [K]
    simpa [Metric.closedBall, dist_eq_norm] using
      (isCompact_closedBall (x := (0 : ℂ)) (r := r))
  have hKne : K.Nonempty := ⟨0, by simpa [K] using hrnonneg⟩
  have hcont : ContinuousOn (fun z : ℂ => ‖poly.eval z‖) K := by
    exact (continuous_norm.comp (Polynomial.continuous poly)).continuousOn
  obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne hcont
  have hcpos : 0 < ‖poly.eval z₀‖ := norm_pos_iff.mpr (hroots z₀ hz₀K)
  refine ⟨‖poly.eval z₀‖⁻¹, inv_nonneg.mpr hcpos.le, ?_⟩
  intro s hs
  let z : ℂ := (p : ℂ) ^ (-s)
  have hzK : ‖z‖ ≤ r := by
    dsimp [z, r]
    calc
      ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) :=
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos) (-s)
      _ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_of_lt hp.pos))
          (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt (by exact_mod_cast hp.pos : 0 < (p : ℝ))),
          Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos (x := (p : ℝ)) (by exact_mod_cast hp.pos) (1 / 2))
            (Real.rpow_pos_of_pos (x := (2 : ℝ)) (by norm_num) (1 / 2))).mpr
          (Real.rpow_le_rpow (by norm_num : 0 ≤ (2 : ℝ))
            (by exact_mod_cast (Nat.Prime.two_le hp)) (by norm_num : 0 ≤ (1 / 2 : ℝ)))
  have hmain : ‖poly.eval z₀‖ ≤ ‖poly.eval z‖ := by
    exact (isMinOn_iff.mp hz₀min) z hzK
  have hzinv : ‖(poly.eval z)⁻¹‖ ≤ ‖poly.eval z₀‖⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hroots z hzK)) hcpos).mpr hmain
  unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
  rw [dite_eq_left hp]
  exact hzinv

/-- The finite deleted correction `∏_{p ∈ S} L_p(s, sym² g)` is bounded on the half-plane
`Re s ≥ 1/2`, uniformly in `s`. -/
private lemma deletedLocalProduct_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (S : Finset ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖∏ p ∈ S, symmetricSquareLocalFactor g p s‖ ≤ c := by
  classical
  refine Finset.induction_on S ?_ ?_
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs
    simp
  · intro p S hpS ih
    rcases ih with ⟨c, hc0, hc⟩
    by_cases hp : p.Prime
    · rcases symmetricSquareLocalFactor_norm_le hRP g hp with ⟨c₀, hc₀0, hc₀⟩
      refine ⟨c * c₀, mul_nonneg hc0 hc₀0, ?_⟩
      intro s hs
      rw [Finset.prod_insert hpS]
      calc
        ‖symmetricSquareLocalFactor g p s * ∏ x ∈ S, symmetricSquareLocalFactor g x s‖ ≤
            ‖symmetricSquareLocalFactor g p s‖ *
              ‖∏ x ∈ S, symmetricSquareLocalFactor g x s‖ := norm_mul_le _ _
        _ ≤ c₀ * c := mul_le_mul (hc₀ s hs) (hc s hs) (norm_nonneg _) hc₀0
        _ = c * c₀ := by ring
    · refine ⟨c, hc0, ?_⟩
      intro s hs
      have hf : symmetricSquareLocalFactor g p s = 1 := by
        unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
        simp [hp]
      rw [Finset.prod_insert hpS, hf]
      simpa using hc s hs

/-- Deletion preserves the reciprocal estimate. For the fixed newform `g` and the fixed finite set
of primes `S` there is `b = b_{g,S} > 0` such that
`|L^{(S)}(σ + it, sym² g)|⁻¹ ≪_{g,S} log²(3 + |t|)`
uniformly on the region `σ ≥ 1 - b / log (3 + |t|)`. -/
theorem deletedSymmetricSquareL_inv_uniformBound (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (S : Finset ℕ) :
    ∃ b : ℝ, 0 < b ∧
      UniformBound {s : ℂ | 1 - b / Real.log (3 + |s.im|) ≤ s.re}
        (fun s : ℂ => (deletedSymmetricSquareL g S s)⁻¹)
        (fun s : ℂ => Real.log (3 + |s.im|) ^ 2) := by
  rcases symmetric_reciprocal hRP g with ⟨b₀, hb₀, hUB₀⟩
  rcases hUB₀ with ⟨C₀, hC₀₀, hC₀⟩
  rcases deletedLocalProduct_norm_le hRP g S with ⟨Cp, hCp, hCp'⟩
  let b : ℝ := min b₀ ((1 / 2) * Real.log 3)
  have hb : 0 < b := by
    dsimp [b]
    exact lt_min hb₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  refine ⟨b, hb, C₀ * Cp, mul_nonneg hC₀₀ hCp, ?_⟩
  intro s hs
  let t : ℝ := s.im
  have hlogpos : 0 < Real.log (3 + |t|) := Real.log_pos (by linarith [abs_nonneg t])
  have hlogge : Real.log 3 ≤ Real.log (3 + |t|) :=
    Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (le_add_of_nonneg_right (abs_nonneg t))
  -- the new region lies inside the region of the undeleted reciprocal bound
  have hb₀le : b / Real.log (3 + |t|) ≤ b₀ / Real.log (3 + |t|) := by
    dsimp [b]
    exact div_le_div_of_nonneg_right (min_le_left b₀ ((1 / 2) * Real.log 3)) hlogpos.le
  have hs₀ : 1 - b₀ / Real.log (3 + |t|) ≤ s.re := by
    exact le_trans (sub_le_sub_left hb₀le 1) hs
  -- and it lies in the half-plane `Re s ≥ 1/2`, where the local factors are bounded
  have hbhalf : b / Real.log (3 + |t|) ≤ 1 / 2 := by
    have h₁ : b / Real.log (3 + |t|) ≤ ((1 / 2) * Real.log 3) / Real.log (3 + |t|) := by
      dsimp [b]
      exact div_le_div_of_nonneg_right (min_le_right b₀ ((1 / 2) * Real.log 3)) hlogpos.le
    have h₂ : ((1 / 2) * Real.log 3) / Real.log (3 + |t|) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogpos]
      exact mul_le_mul_of_nonneg_left hlogge (by norm_num : 0 ≤ (1 / 2 : ℝ))
    exact le_trans h₁ h₂
  have hs_half : 1 / 2 ≤ s.re := by
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2) (le_trans (sub_le_sub_left hbhalf 1) hs)
  calc
    ‖(deletedSymmetricSquareL g S s)⁻¹‖ ≤
        ‖(symmetricSquareL g s)⁻¹‖ * ‖∏ p ∈ S, symmetricSquareLocalFactor g p s‖ := by
      rw [deletedSymmetricSquareL_inv_eq]
      exact norm_mul_le _ _
    _ ≤ (C₀ * Real.log (3 + |t|) ^ 2) * Cp :=
      mul_le_mul (hC₀ s (by simpa [t] using hs₀)) (hCp' s hs_half) (norm_nonneg _)
        (mul_nonneg hC₀₀ (sq_nonneg _))
    _ = (C₀ * Cp) * Real.log (3 + |s.im|) ^ 2 := by
      dsimp [t]
      ring

/-! ### Elementary bounds for the Li polynomial -/

/-- `#divisors(n) ≤ 2 √n`, over the reals. -/
private lemma card_divisors_le_two_mul_real_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n :=
  calc (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        exact_mod_cast Squarefree.card_divisors_le_two_sqrt n
    _ ≤ 2 * Real.sqrt n := by gcongr; exact Real.nat_sqrt_le_real_sqrt

/-- Deligne in divisor form: `|λ_h(n)| ≤ 2 √n`. -/
private lemma abs_normalizedHeckeCoeff_le_two_mul_sqrt (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {n : ℕ}
    (hn : 1 ≤ n) : |normalizedHeckeCoeff h n| ≤ 2 * Real.sqrt n := by
  have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP h n hn
  rw [divisorFunction_two_eq_card_divisors n (by omega)] at h1
  exact h1.trans (card_divisors_le_two_mul_real_sqrt n)

/-- The trivial bound `‖P_h^W(m;N,t)‖ ≤ 8 B N` when `‖W‖ ≤ B`. -/
lemma norm_liPolynomial_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (W : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ x, ‖W x‖ ≤ B) (m : ℤ) {N : ℝ} (hN : 0 ≤ N)
    (t : ℝ) : ‖liPolynomial g h W m N t‖ ≤ 8 * B * N := by
  unfold liPolynomial
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊4 * N⌋₊,
      ‖(if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) *
            (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * W ((n : ℝ) / N)
        else 0)‖ ≤ 2 * B := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have hre : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2) := by simp
      rw [hre]
      have hsq : Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]; norm_num
      have h1 := abs_normalizedHeckeCoeff_le_two_mul_sqrt hRP h hn1
      have h2 := norm_quadraticCharacter_le_one m n
      have h3 := hW ((n : ℝ) / N)
      have h4 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnpos.le _
      calc |normalizedHeckeCoeff h n| * ‖quadraticCharacter m (n : ℤ)‖ *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖W ((n : ℝ) / N)‖
          ≤ (2 * Real.sqrt n) * 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * B := by gcongr
        _ = 2 * B := by rw [mul_one, mul_assoc 2, hsq]; ring
    · simp; linarith
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * N⌋₊, 2 * B := norm_sum_le_of_le _ hterm
    _ = (⌊4 * N⌋₊ : ℝ) * (2 * B) := by simp
    _ ≤ (4 * N) * (2 * B) := by
        gcongr; exact Nat.floor_le (by linarith)
    _ = 8 * B * N := by ring

/-! ### The dyadic sum, the weight integral and the deleted Euler numerator -/

/-- `∑_j w(2^j/K) 2^j ≪ K`, from the dyadic geometric estimate with `E = K`. -/
lemma summable_dualLengthEnvelope_two_pow_mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 0 < K →
    Summable (fun j : ℕ => dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j) ∧
    ∑' j : ℕ, dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j ≤ C * K := by
  obtain ⟨C0, hC0⟩ := exists_tsum_dualLengthEnvelope_dyadic_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨max C0 0 * (Real.log 3 / Real.log 2), by positivity, ?_⟩
  intro K hK
  obtain ⟨hsum, hle⟩ := hC0 K K hK hK
  have hKK : K / K = 1 := div_self hK.ne'
  rw [hKK, show (2 : ℝ) + 1 = 3 by norm_num] at hsum hle
  set F : ℕ → ℝ := fun j => dualLengthEnvelope ((2 : ℝ) ^ j / K) *
    (1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / K) / (K * Real.log 3)) with hF
  have hterm : ∀ j : ℕ, dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j ≤
      (K * (Real.log 3 / Real.log 2)) * F j := by
    intro j
    have hw := dualLengthEnvelope_nonneg ((2 : ℝ) ^ j / K)
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hlog : Real.log 2 ≤ Real.log (2 + (2 : ℝ) ^ j / K) :=
      Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity))
    have key : (2 : ℝ) ^ j ≤ (K * (Real.log 3 / Real.log 2)) *
        (1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / K) / (K * Real.log 3)) := by
      have e : (K * (Real.log 3 / Real.log 2)) *
          ((2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / K) / (K * Real.log 3)) =
          (2 : ℝ) ^ j * (Real.log (2 + (2 : ℝ) ^ j / K) / Real.log 2) := by
        field_simp
      have h1 : 1 ≤ Real.log (2 + (2 : ℝ) ^ j / K) / Real.log 2 := by
        rw [le_div_iff₀ hl2]; linarith
      have h3 : 0 ≤ K * (Real.log 3 / Real.log 2) := by positivity
      nlinarith
    calc dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j
        ≤ dualLengthEnvelope ((2 : ℝ) ^ j / K) * ((K * (Real.log 3 / Real.log 2)) *
          (1 + (2 : ℝ) ^ j * Real.log (2 + (2 : ℝ) ^ j / K) / (K * Real.log 3))) :=
          mul_le_mul_of_nonneg_left key hw
      _ = (K * (Real.log 3 / Real.log 2)) * F j := by rw [hF]; ring
  have hnn : ∀ j : ℕ, 0 ≤ dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j :=
    fun j => mul_nonneg (dualLengthEnvelope_nonneg _) (by positivity)
  have hS : Summable (fun j => (K * (Real.log 3 / Real.log 2)) * F j) := hsum.mul_left _
  refine ⟨Summable.of_nonneg_of_le hnn hterm hS, ?_⟩
  calc ∑' j : ℕ, dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j
      ≤ ∑' j : ℕ, (K * (Real.log 3 / Real.log 2)) * F j :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm hS) hS
    _ = (K * (Real.log 3 / Real.log 2)) * ∑' j, F j := tsum_mul_left
    _ ≤ (K * (Real.log 3 / Real.log 2)) * max C0 0 :=
        mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (by positivity)
    _ = max C0 0 * (Real.log 3 / Real.log 2) * K := by ring

lemma integrable_inv_one_add_abs_pow_eight :
    MeasureTheory.Integrable (fun u : ℝ => 1 / (1 + |u|) ^ 8) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := MeasureTheory.volume) (r := 8)
    (by simp)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), one_div]
  congr 1
  exact_mod_cast Real.rpow_natCast (1 + |u|) 8

/-- `∫ ‖f u‖ / (1+|u|)^8 du ≤ B ∫ (1+|u|)^{-8}` when `‖f‖ ≤ B`. -/
lemma integral_norm_div_one_add_abs_pow_eight_le (f : ℝ → ℂ) {B : ℝ} (hf : ∀ u, ‖f u‖ ≤ B) :
    ∫ u : ℝ, ‖f u‖ / (1 + |u|) ^ 8 ≤ B * ∫ u : ℝ, 1 / (1 + |u|) ^ 8 := by
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun u => by positivity
  · exact integrable_inv_one_add_abs_pow_eight.const_mul B
  · refine Filter.Eventually.of_forall fun u => ?_
    simp only
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hf u) (by positivity)

private lemma norm_coeff_single_mul_le {n : ℕ} (hn : n ≠ 0) (c : ℂ) (y : MonoidAlgebra ℂ ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ m, ‖y.coeff m‖ ≤ B) (m : ℕ) :
    ‖(MonoidAlgebra.single n c * y).coeff m‖ ≤ ‖c‖ * B := by
  by_cases hd : n ∣ m
  · rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m / n)]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _)
    · intro m' _
      constructor
      · intro h; rw [← h, Nat.mul_div_cancel_left m' (Nat.pos_of_ne_zero hn)]
      · intro h; rw [h, Nat.mul_div_cancel' hd]
  · obtain ⟨m₂, hm₂⟩ := Infinite.exists_notMem_finset y.coeff.support
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff m₂]
    · rw [Finsupp.notMem_support_iff.mp hm₂, mul_zero, norm_zero]; positivity
    · intro m' hm'
      constructor
      · intro h; exact absurd ⟨m', h.symm⟩ hd
      · intro h; rw [h] at hm'; exact absurd hm' hm₂

private lemma norm_coeff_polynomialSum_mul_le {p : ℕ} (hp : p.Prime) (Q : Polynomial ℂ)
    (y : MonoidAlgebra ℂ ℕ) {B : ℝ} (hB : 0 ≤ B) (hy : ∀ m, ‖y.coeff m‖ ≤ B) (m : ℕ) :
    ‖((Q.sum fun j c => MonoidAlgebra.single (p ^ j) c) * y).coeff m‖ ≤
      (∑ j ∈ Q.support, ‖Q.coeff j‖) * B := by
  rw [Polynomial.sum_def, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact norm_coeff_single_mul_le (pow_ne_zero j hp.ne_zero) _ y hB hy m

private lemma sum_norm_coeff_reciprocalLocalPolynomial_le (hRP : RamanujanPetersson)
    (k : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) :
    ∑ j ∈ (reciprocalLocalPolynomial k p).support,
      ‖(reciprocalLocalPolynomial k p).coeff j‖ ≤ 4 := by
  set Q := reciprocalLocalPolynomial k p
  have hL : |normalizedHeckeCoeff k p| ≤ 2 := by
    have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP k p hp.one_lt.le
    rw [divisorFunction_two_eq_card_divisors p hp.ne_zero, Nat.Prime.divisors hp,
      Finset.card_pair (Ne.symm hp.ne_one)] at h1
    exact_mod_cast h1
  have hco : ∀ j, ‖Q.coeff j‖ ≤
      if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 else 0 := by
    intro j
    by_cases hpd : p ∣ level k
    · rcases j with _ | _ | _ | j <;>
        simp [Q, reciprocalLocalPolynomial, hpd, Polynomial.coeff_one, Polynomial.coeff_X,
          hL]
    · rcases j with _ | _ | _ | j <;>
        simp [Q, reciprocalLocalPolynomial, hpd, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, hL]
  have hsub : Q.support ⊆ Finset.range 3 := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    simp only [Finset.mem_range]
    by_contra hc
    have := hco j
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at this
    exact hj (norm_le_zero_iff.mp this)
  calc ∑ j ∈ Q.support, ‖Q.coeff j‖ ≤ ∑ j ∈ Finset.range 3, ‖Q.coeff j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ j ∈ Finset.range 3, (if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 else 0) :=
        Finset.sum_le_sum fun j _ => hco j
    _ = 4 := by simp [Finset.sum_range_succ]; norm_num

/-- The deleted Euler numerator has coefficients bounded by `4^{|S_g|}`, uniformly in `e`. -/
lemma norm_deletedEulerNumerator_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (d e : ℤ) (a : ℕ) :
    ‖deletedEulerNumerator g h d e a‖ ≤ 4 ^ (badPrimes g).card := by
  classical
  unfold deletedEulerNumerator
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∀ m : ℕ,
      ‖(∏ p ∈ s, ((reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h d) e) p).sum
        (fun j c => MonoidAlgebra.single (p ^ j) c) : MonoidAlgebra ℂ ℕ)).coeff m‖ ≤
        4 ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ m
      rw [Finset.prod_empty, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs <;> simp
    | insert q s hq ih =>
      intro hs m
      rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ, mul_comm _ (4 : ℝ)]
      exact (norm_coeff_polynomialSum_mul_le (hs q (Finset.mem_insert_self q s)) _ _ (by positivity)
        (ih fun p hp => hs p (Finset.mem_insert_of_mem hp)) m).trans
        (mul_le_mul_of_nonneg_right (sum_norm_coeff_reciprocalLocalPolynomial_le hRP _
            (hs q (Finset.mem_insert_self q s)))
          (by positivity))
  exact key _ (fun p hp => Nat.prime_of_mem_primeFactors hp) a

/-- The `n`-sum of the dual side is `≪_g 𝒦(a,b,h_δ,|e|,N,t)` (dual kernel bound, trivial bound
on the dual polynomial, and the dyadic sum). -/
lemma norm_dualSum_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : HolomorphicNewform), h ∈ fixedTwistOrbit g →
      ∀ (δ : ℤ), δ ∈ fixedDiscriminants g →
      ∀ (e : ℤ), IsFundamental e → Odd e → Int.gcd e (badProduct g) = 1 → IsFundamental (δ * e) →
      ∀ (N t : ℝ), 0 < N →
      ∀ (a : ℕ), 1 ≤ a → a ∣ badProduct g ^ 2 →
      ∀ (b : ℕ), 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) →
        ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
            ((normalizedHeckeCoeff (primitiveTwist h δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
                (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
              liDualKernel (weight (primitiveTwist h δ)) t
                (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
                  ((a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2)) 2
          else 0‖ ≤
          C * dualNumeratorScale a b (primitiveTwist h δ) |(e : ℝ)| N t := by
  obtain ⟨CD, hCD0, hCD⟩ := exists_norm_sum_dualKernel_le hRP g
  obtain ⟨CS, hCS0, hCS⟩ := summable_dualLengthEnvelope_two_pow_mul
  set I8 : ℝ := ∫ u : ℝ, 1 / (1 + |u|) ^ 8
  have hI8 : 0 ≤ I8 := MeasureTheory.integral_nonneg fun u => by positivity
  refine ⟨CD * (24 * I8 * CS), by positivity, ?_⟩
  intro h hh δ hδ e he heo hgcd hδe N t hN a ha had b hb hbS
  have he0 : e ≠ 0 := by
    rcases he with ⟨h0, -⟩ | ⟨m, hm0, -, -, rfl⟩
    · exact h0
    · omega
  have hE : 0 < |(e : ℝ)| := abs_pos.mpr (by exact_mod_cast he0)
  set hδ' := primitiveTwist h δ
  set K := dualNumeratorScale a b hδ' |(e : ℝ)| N t
  have hK : 0 < K := by
    have hq : (1 : ℝ) ≤ (level hδ' : ℝ) := by exact_mod_cast hδ'.one_le_q
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    unfold K dualNumeratorScale
    have : 0 < 1 + |t| := by positivity
    positivity
  have h1 := hCD h hh δ hδ hδ' rfl e he heo hgcd hδe |(e : ℝ)| N t hE hN le_rfl
    (by linarith) a ha had b hb hbS 2 (by norm_num)
  refine h1.trans ?_
  obtain ⟨hsum, hle⟩ := hCS K hK
  set f : ℕ → ℝ := fun j => dualLengthEnvelope ((2 : ℝ) ^ j / K) *
    ∫ u : ℝ, ‖liPolynomial g hδ' (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
      (u - t)‖ / (1 + |u|) ^ 8
  have hV : ∀ x, ‖((liCompanionCutoff x : ℝ) : ℂ)‖ ≤ 3 := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, liCompanionCutoff]
    have := liCutoff_nonneg (2 * x); have := liCutoff_nonneg x
    have := liCutoff_nonneg (x / 2); have := liCutoff_le_one (2 * x)
    have := liCutoff_le_one x; have := liCutoff_le_one (x / 2)
    rw [abs_le]; constructor <;> linarith
  have hf : ∀ j, f j ≤ (24 * I8) * (dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j) := by
    intro j
    have hint := integral_norm_div_one_add_abs_pow_eight_le
      (fun u => liPolynomial g hδ' (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j) (u - t))
      (B := 8 * 3 * (2 : ℝ) ^ j)
      (fun u => norm_liPolynomial_le hRP g hδ' _ (by norm_num) hV e (by positivity) _)
    have hw := dualLengthEnvelope_nonneg ((2 : ℝ) ^ j / K)
    calc f j ≤ dualLengthEnvelope ((2 : ℝ) ^ j / K) * (8 * 3 * (2 : ℝ) ^ j * I8) :=
          mul_le_mul_of_nonneg_left hint hw
      _ = (24 * I8) * (dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j) := by ring
  have hf0 : ∀ j, 0 ≤ f j := fun j =>
    mul_nonneg (dualLengthEnvelope_nonneg _) (MeasureTheory.integral_nonneg fun u => by positivity)
  have hS : Summable (fun j => (24 * I8) * (dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j)) :=
    hsum.mul_left _
  have htsum : ∑' j, f j ≤ (24 * I8) * (CS * K) := by
    calc ∑' j, f j ≤ ∑' j, (24 * I8) * (dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j) :=
          Summable.tsum_le_tsum hf (Summable.of_nonneg_of_le hf0 hf hS) hS
      _ = (24 * I8) * ∑' j, dualLengthEnvelope ((2 : ℝ) ^ j / K) * (2 : ℝ) ^ j := tsum_mul_left
      _ ≤ (24 * I8) * (CS * K) := mul_le_mul_of_nonneg_left hle (by positivity)
  calc CD * ∑' j, f j ≤ CD * ((24 * I8) * (CS * K)) := mul_le_mul_of_nonneg_left htsum hCD0
    _ = CD * (24 * I8 * CS) * K := by ring

/-- The outer shape of the deleted functional equation. -/
lemma norm_mul_mul_sum_div_cpow_mul_le (ε X : ℂ) (hε : ‖ε‖ ≤ 1) (hX : ‖X‖ ≤ 1) (A : Finset ℕ)
    (E : ℕ → ℂ) {BE : ℝ} (hBE : 0 ≤ BE) (hE : ∀ a, ‖E a‖ ≤ BE) (hA : ∀ a ∈ A, 1 ≤ a)
    (F : ℕ → ℂ) (BF : ℕ → ℝ) (hF : ∀ a ∈ A, ‖F a‖ ≤ BF a) (t : ℝ) :
    ‖ε * X * ∑ a ∈ A, E a / (a : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * F a‖ ≤
      ∑ a ∈ A, BE * BF a := by
  rw [norm_mul, norm_mul]
  have hsum : ‖∑ a ∈ A, E a / (a : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * F a‖ ≤
      ∑ a ∈ A, BE * BF a := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    have ha1 := hA a ha
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    rw [norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    rw [hre]
    have h1 : 1 ≤ (a : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast ha1) (by norm_num)
    have h2 : ‖E a‖ / (a : ℝ) ^ (1 / 2 : ℝ) ≤ BE :=
      (div_le_self (norm_nonneg _) h1).trans (hE a)
    exact mul_le_mul h2 (hF a ha) (norm_nonneg _) hBE
  have h0 : 0 ≤ ∑ a ∈ A, BE * BF a := (norm_nonneg _).trans hsum
  calc ‖ε‖ * ‖X‖ * ‖∑ a ∈ A, E a / (a : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * F a‖
      ≤ 1 * 1 * ∑ a ∈ A, BE * BF a := by gcongr
    _ = _ := by ring

open Classical in
/-- The fixed-prime `b`-sum of the deleted functional equation costs the convergent smooth mass. -/
private lemma norm_fixedPrimeSum_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ Mass : ℝ, 0 ≤ Mass ∧ ∀ (k : HolomorphicNewform) (e : ℤ) (t : ℝ) (G : ℕ → ℂ) (BG : ℝ),
      0 ≤ BG → (∀ b : ℕ, 1 ≤ b → (∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g) → ‖G b‖ ≤ BG) →
      ‖∑' b : ℕ, (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
          ((normalizedHeckeCoeff k b : ℝ) : ℂ) * quadraticCharacter e (b : ℤ) /
            (b : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * G b
        else 0)‖ ≤ Mass * BG := by
  set P : ℕ → Prop := fun b => 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
  set wt : ℕ → ℝ := fun b => if P b then (divisorFunction 2 b : ℝ) * (b : ℝ) ^ (-(1 / 2 : ℝ))
    else 0
  have hsub := summable_divisorFunction_smooth (badPrimes g) (A := 0) le_rfl
  have hwt : Summable wt := by
    have h2 : Summable ({b : ℕ | P b}.indicator
        (fun b : ℕ => (divisorFunction 2 b : ℝ) * (1 + Real.log (b : ℝ)) ^ (0 : ℝ) *
          (b : ℝ) ^ (-(1 / 2 : ℝ)))) :=
      (summable_subtype_iff_indicator (s := {b : ℕ | P b})).mp hsub
    refine h2.congr fun b => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Real.rpow_zero, mul_one, wt]
  refine ⟨∑' b, wt b, tsum_nonneg fun b => by
    simp only [wt]; split_ifs <;> positivity, ?_⟩
  intro k e t G BG hBG hG
  have hbound : ∀ b : ℕ, ‖(if P b then
      ((normalizedHeckeCoeff k b : ℝ) : ℂ) * quadraticCharacter e (b : ℤ) /
        (b : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) * G b else 0)‖ ≤ BG * wt b := by
    intro b
    simp only [wt]
    split_ifs with hb
    · have hb1 : 1 ≤ b := hb.1
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hb.1]
      have hre : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = 1 / 2 := by simp
      rw [hre]
      have h1 := abs_normalizedHeckeCoeff_le_divisorFunction hRP k b hb1
      have h2 := norm_quadraticCharacter_le_one e b
      have h3 := hG b hb1 hb.2
      have hr : 0 < (b : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hbpos _
      have hrr : (b : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (b : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hbpos.le, one_div]
        norm_num
      rw [hrr]
      have hd : (0 : ℝ) ≤ divisorFunction 2 b := by positivity
      calc |normalizedHeckeCoeff k b| * ‖quadraticCharacter e (b : ℤ)‖ / (b : ℝ) ^ (1 / 2 : ℝ) *
            ‖G b‖ ≤ (divisorFunction 2 b : ℝ) * 1 / (b : ℝ) ^ (1 / 2 : ℝ) * BG := by gcongr
        _ = BG * ((divisorFunction 2 b : ℝ) * (1 / (b : ℝ) ^ (1 / 2 : ℝ))) := by ring
    · simp
  calc _ ≤ ∑' b, BG * wt b := tsum_of_norm_bounded (hwt.mul_left BG).hasSum hbound
    _ = (∑' b, wt b) * BG := by rw [tsum_mul_left]; ring

/-- The two normalisations of the dual kernel's argument agree. -/
private lemma dualKernel_arg_eq (q : ℕ) (hq : 1 ≤ q) (e : ℤ) (he : e ≠ 0) (a b n : ℕ)
    (ha : 1 ≤ a) (N : ℝ) :
    (b : ℝ) * (n : ℝ) * N / ((a : ℝ) * (Real.sqrt (q : ℝ) * |(e : ℝ)| / (2 * Real.pi)) ^ 2) =
      4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N / ((a : ℝ) * (q : ℝ) * (e : ℝ) ^ 2) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
  have hsq : (Real.sqrt (q : ℝ) * |(e : ℝ)| / (2 * Real.pi)) ^ 2 =
      (q : ℝ) * (e : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hq'.le, sq_abs]; ring
  rw [hsq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The `n`-sum of the deleted functional equation is the one of the dual kernel bound. -/
lemma dualSum_eq (g k : HolomorphicNewform) (e : ℤ) (he : e ≠ 0) (a b : ℕ)
    (ha : 1 ≤ a) (N t c : ℝ) :
    (∑' n : ℕ,
        if 0 < n ∧ Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff k n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
              (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
            liDualKernel (weight k) t
              ((b : ℝ) * (n : ℝ) * N /
                ((a : ℝ) * (Real.sqrt (level k : ℝ) * |(e : ℝ)| / (2 * Real.pi)) ^ 2)) c
        else 0) =
      ∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff k n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
              (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
            liDualKernel (weight k) t
              (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
                ((a : ℝ) * (level k : ℝ) * (e : ℝ) ^ 2)) c
        else 0 := by
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n ∧ Nat.Coprime n (badProduct g)
  · rw [ite_eq_left ⟨hn.1, hn.2⟩, ite_eq_left hn,
      dualKernel_arg_eq (level k) k.one_le_q e he a b n ha N]
  · rw [ite_eq_right (fun h => hn ⟨h.1, h.2⟩), ite_eq_right hn]

/-- **Long-length bound from the deleted functional equation.**
`‖P_h(m;N,t)‖ ≪_g m² (1+|t|)² / N` for fundamental `m`, all `N > 0` and `t`. -/
lemma norm_liPolynomialG_le_of_deletedFE (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ fixedTwistOrbit g, ∀ m : ℤ, IsFundamental m → ∀ N : ℝ, 0 < N →
      ∀ t : ℝ, ‖liPolynomialG g h m N t‖ ≤ C * ((m : ℝ) ^ 2 * (1 + |t|) ^ 2 / N) := by
  classical
  obtain ⟨CN, hCN0, hCN⟩ := norm_dualSum_le hRP g
  obtain ⟨Mass, hM0, hMass⟩ := norm_fixedPrimeSum_le hRP g
  obtain ⟨Qmax, hQmax⟩ : ∃ Q : ℕ, ∀ x ∈ (fixedTwistOrbit g) ×ˢ (fixedDiscriminants g),
      level (primitiveTwist x.1 x.2) ≤ Q :=
    ⟨_, fun x hx => Finset.le_sup
      (f := fun x : HolomorphicNewform × ℤ => level (primitiveTwist x.1 x.2)) hx⟩
  refine ⟨((badProduct g ^ 2 : ℕ) : ℝ) * (4 ^ (badPrimes g).card * (Mass * (CN *
    (((badProduct g ^ 2 : ℕ) : ℝ) * Qmax / (4 * Real.pi ^ 2))))), by positivity, ?_⟩
  intro h hh m hm N hN t
  obtain ⟨⟨δ, e⟩, ⟨hδ, he, heo, hcop, hsplit⟩, -⟩ := fundamental_bad_decomposition g hm
  simp only at hδ he heo hcop hsplit
  have he0 : e ≠ 0 := by
    rcases he with ⟨h0, -⟩ | ⟨m', hm0, -, -, rfl⟩
    · exact h0
    · omega
  have hdvdS : badProduct g ∣ 2 * level g := Nat.prod_primeFactors_dvd _
  have hgcdN : Nat.Coprime e.natAbs (badProduct g) := Nat.Coprime.coprime_dvd_right hdvdS hcop
  have hgcd : Int.gcd e (badProduct g : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hgcdN
  have hecop : IsCoprime e (badProduct g : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [liPolynomialG_eq_dual_sum hRP g h hh hN t hm hδ he hecop hsplit (c := 2) (by norm_num)]
  have hseed : primitiveSeed h δ = primitiveTwist h δ := rfl
  rw [hseed]
  have hq1 : 1 ≤ level (primitiveTwist h δ) := (primitiveTwist h δ).one_le_q
  have hqQ : level (primitiveTwist h δ) ≤ Qmax :=
    hQmax (h, δ) (Finset.mem_product.mpr ⟨hh, hδ⟩)
  have hε : ‖primitiveRootNumber (primitiveTwist h δ) e‖ ≤ 1 := by
    rcases primitiveRootNumber_eq_one_or_eq_neg_one (primitiveTwist h δ) e with h1 | h1 <;> simp
        [h1]
  have hX : ‖(((Real.sqrt (level (primitiveTwist h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) : ℝ)) : ℂ) ^
      (-(2 * (t : ℂ) * Complex.I))‖ ≤ 1 := by
    have hpos : 0 < Real.sqrt (level (primitiveTwist h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) := by
      have : 0 < Real.sqrt (level (primitiveTwist h δ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hq1)
      have : 0 < |(e : ℝ)| := abs_pos.mpr (by exact_mod_cast he0)
      positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hem : (e : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      rcases hm with ⟨h0, -⟩ | ⟨m', hm0, -, -, hm'⟩
      · exact h0 (by simp [hsplit])
      · rw [hsplit] at hm'; simp at hm'; omega
    have h1 : (1 : ℝ) ≤ (δ : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ δ ^ 2 := by nlinarith [Int.one_le_abs hδ0, sq_abs δ]
      exact_mod_cast this
    rw [hsplit]; push_cast
    nlinarith [sq_nonneg (e : ℝ)]
  refine (norm_mul_mul_sum_div_cpow_mul_le _ _ hε hX ((badProduct g ^ 2).divisors)
    (deletedEulerNumerator g h δ e) (by positivity)
    (fun a => norm_deletedEulerNumerator_le hRP g h δ e a)
    (fun a ha => Nat.pos_of_mem_divisors ha)
    _ (fun a => Mass * (CN * ((a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2 *
      (1 + |t|) ^ 2 / (4 * Real.pi ^ 2 * N)))) ?hF t).trans ?hsum
  case hsum =>
    have hKa : ∀ a ∈ (badProduct g ^ 2).divisors,
        (a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2 * (1 + |t|) ^ 2 /
          (4 * Real.pi ^ 2 * N) ≤
        ((badProduct g ^ 2 : ℕ) : ℝ) * Qmax * (m : ℝ) ^ 2 * (1 + |t|) ^ 2 /
          (4 * Real.pi ^ 2 * N) := by
      intro a ha
      have haS : (a : ℝ) ≤ ((badProduct g ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.divisor_le ha
      have hqQ' : (level (primitiveTwist h δ) : ℝ) ≤ Qmax := by exact_mod_cast hqQ
      gcongr
    calc ∑ a ∈ (badProduct g ^ 2).divisors, (4 : ℝ) ^ (badPrimes g).card *
          (Mass * (CN * ((a : ℝ) * (level (primitiveTwist h δ) : ℝ) * (e : ℝ) ^ 2 *
            (1 + |t|) ^ 2 / (4 * Real.pi ^ 2 * N))))
        ≤ ∑ a ∈ (badProduct g ^ 2).divisors, (4 : ℝ) ^ (badPrimes g).card * (Mass * (CN *
            (((badProduct g ^ 2 : ℕ) : ℝ) * Qmax * (m : ℝ) ^ 2 * (1 + |t|) ^ 2 /
              (4 * Real.pi ^ 2 * N)))) := by
          apply Finset.sum_le_sum; intro a ha; have := hKa a ha; gcongr
      _ = ((badProduct g ^ 2).divisors.card : ℝ) * ((4 : ℝ) ^ (badPrimes g).card * (Mass * (CN *
            (((badProduct g ^ 2 : ℕ) : ℝ) * Qmax * (m : ℝ) ^ 2 * (1 + |t|) ^ 2 /
              (4 * Real.pi ^ 2 * N))))) := by simp
      _ ≤ ((badProduct g ^ 2 : ℕ) : ℝ) * ((4 : ℝ) ^ (badPrimes g).card * (Mass * (CN *
            (((badProduct g ^ 2 : ℕ) : ℝ) * Qmax * (m : ℝ) ^ 2 * (1 + |t|) ^ 2 /
              (4 * Real.pi ^ 2 * N))))) := by
          gcongr; exact_mod_cast Nat.card_divisors_le_self _
      _ = _ := by ring
  case hF =>
    intro a ha
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have had : a ∣ badProduct g ^ 2 := Nat.dvd_of_mem_divisors ha
    refine hMass _ e t _ _ (by positivity) ?_
    intro b hb hbS
    rw [dualSum_eq g _ e he0 a b ha1 N t 2]
    refine (hCN h hh δ hδ e he heo hgcd (hsplit ▸ hm) N t hN a ha1 had b hb hbS).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCN0
    unfold dualNumeratorScale
    rw [sq_abs]
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 0 ≤ 4 * Real.pi ^ 2 * N := by positivity
    nlinarith

end AnalyticRankExpDecay

end
