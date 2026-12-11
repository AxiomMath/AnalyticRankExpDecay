module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery

import AnalyticRankExpDecay.Mollifier.FourierShell.Block
import AnalyticRankExpDecay.Mollifier.FourierShell.Preliminaries
import AnalyticRankExpDecay.Mollifier.PoissonSeminorm
import AnalyticRankExpDecay.Mollifier.ProductParametrization
import AnalyticRankExpDecay.Mollifier.QuadraticFourier
import AnalyticRankExpDecay.Mollifier.ShellMellinDecay
import AnalyticRankExpDecay.Mollifier.SquarepartMass
import AnalyticRankExpDecay.NumberTheory.Divisors.Bounds
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Nonzero frequencies for separated numerator weights

The nonzero frequencies `ℬ(D; w, H₁, H₂, F)` (`transferNonzero`) of the odd Poisson formula are
bounded by `K 𝒜(F) 𝓜₁₂(H₁) 𝓜₁₂(H₂) 𝓔(D, U, N, ε)`. The quadratic Poisson transform is
decomposed into the dyadic Fourier shells `F̃_R` and the numerator weights into dyadic blocks
`liCutoff`; each block is bounded by `norm_transferNonzeroBlock_le`, the sum over the mollifier
moduli `v` by the square-part mass bound `squarepartMass_le`, and the shells are reassembled by
dominated convergence (`tendsto_sum_transferNonzeroBlock`).

## Main results

* `norm_transferNonzero_le`: nonzero frequencies for separated numerator weights.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set MeasureTheory Filter Topology

private lemma sq_mul_norm_quadraticPoissonTransform_le (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y ^ 2 * ‖quadraticPoissonTransform F y‖ ≤ C := by
  let φ : SchwartzMap ℝ ℂ := hFc.toSchwartzMap hF
  let ψ : SchwartzMap ℝ ℂ := FourierTransform.fourier φ
  have hψ : ∀ y, ψ y = FourierTransform.fourier F y := by
    intro y
    simp only [ψ, SchwartzMap.fourier_coe]
    rfl
  obtain ⟨C, -, hC⟩ := ψ.decay 2 0
  have hC' : ∀ y, y ^ 2 * ‖FourierTransform.fourier F y‖ ≤ C := by
    intro y
    have := hC y
    rw [norm_iteratedFDeriv_zero, hψ, Real.norm_eq_abs, sq_abs] at this
    exact this
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC' 0)
  have hint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  refine ⟨2 * C, by positivity, fun y => ?_⟩
  rw [quadraticPoissonTransform_eq F hint y, arithmeticFourier_eq_fourier,
    arithmeticFourier_eq_fourier]
  have h1 : ‖(1 + Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    have : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    linarith
  have h2 : ‖(1 - Complex.I) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    have : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    linarith
  have ha := hC' y
  have hb := hC' (-y)
  rw [neg_sq] at hb
  calc y ^ 2 * ‖(1 + Complex.I) / 2 * FourierTransform.fourier F y +
        (1 - Complex.I) / 2 * FourierTransform.fourier F (-y)‖
      ≤ y ^ 2 * (‖FourierTransform.fourier F y‖ + ‖FourierTransform.fourier F (-y)‖) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h1
        · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h2
    _ ≤ 2 * C := by nlinarith

private lemma abs_arithmeticShellCutoff_le (x : ℝ) : |arithmeticShellCutoff x| ≤ 1 := by
  unfold arithmeticShellCutoff
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma sum_range_arithmeticFourierShell (F : ℝ → ℂ) (x : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), arithmeticFourierShell F ((2 : ℝ) ^ j) x) =
      ((arithmeticShellCutoff (x / (2 : ℝ) ^ J) : ℝ) : ℂ) * quadraticPoissonTransform F x := by
  induction J with
  | zero => simp [arithmeticFourierShell]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, arithmeticFourierShell, ite_eq_right]
    · have he : (2 : ℝ) * x / (2 : ℝ) ^ (J + 1) = x / (2 : ℝ) ^ J := by
        rw [pow_succ]
        field_simp
      rw [he]
      push_cast
      ring
    · have h : (1 : ℝ) < (2 : ℝ) ^ (J + 1) := one_lt_pow₀ (by norm_num) (by omega)
      exact ne_of_gt h

private lemma tendsto_sum_arithmeticFourierShell (F : ℝ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F)
    (a : ℤ → ℂ) (A : ℝ) (ha : ∀ k, ‖a k‖ ≤ A) (y : ℤ → ℝ) (c : ℝ) (hc : 0 < c)
    (hy : ∀ k : ℤ, c * |(k : ℝ)| ≤ |y k|) :
    Tendsto (fun M : ℕ => ∑ r ∈ Finset.range M, ∑' k : ℤ,
        (if k = 0 then 0 else a k * arithmeticFourierShell F ((2 : ℝ) ^ r) (y k)))
      atTop (𝓝 (∑' k : ℤ, if k = 0 then 0 else a k * quadraticPoissonTransform F (y k))) := by
  obtain ⟨C, hC0, hC⟩ := sq_mul_norm_quadraticPoissonTransform_le F hF hFc
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have hsum : ∀ r : ℕ, Summable (fun k : ℤ =>
      (if k = 0 then 0 else a k * arithmeticFourierShell F ((2 : ℝ) ^ r) (y k))) := by
    intro r
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * 2 ^ r / c)
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) ?_
    intro k hk
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hk' : (K : ℝ) < |(k : ℝ)| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with h | h
      · have : (k : ℝ) < -K := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (K : ℝ) < k := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    split_ifs with h0
    · rfl
    · rw [Mollifier.arithmeticFourierShell_eq_zero (one_le_pow₀ (by norm_num)) ?_, mul_zero]
      have := hy k
      have h2 : 2 * 2 ^ r < c * |(k : ℝ)| := by
        rw [div_lt_iff₀ hc] at hK; nlinarith
      linarith
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hrw : ∀ M : ℕ, (∑ r ∈ Finset.range (M + 1), ∑' k : ℤ,
        (if k = 0 then 0 else a k * arithmeticFourierShell F ((2 : ℝ) ^ r) (y k))) =
      ∑' k : ℤ, (if k = 0 then 0 else a k *
        (((arithmeticShellCutoff (y k / (2 : ℝ) ^ M) : ℝ) : ℂ) *
          quadraticPoissonTransform F (y k))) := by
    intro M
    rw [← Summable.tsum_finsetSum (fun r _ => hsum r)]
    congr 1; funext k
    split_ifs with h0
    · simp
    · rw [← Finset.mul_sum, sum_range_arithmeticFourierShell]
  simp_rw [hrw]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℤ => A * C / c ^ 2 * (1 / (k : ℝ) ^ 2)) ?_ ?_ ?_
  · exact (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  · intro k
    split_ifs with h0
    · exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt |y k| (by norm_num : (1 : ℝ) < 2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with M hM
      rw [Mollifier.arithmeticShellCutoff_eq_one, Complex.ofReal_one, one_mul]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ M), div_le_one (by positivity)]
      exact hN.le.trans (pow_le_pow_right₀ (by norm_num) hM)
  · refine Filter.Eventually.of_forall fun M k => ?_
    split_ifs with h0
    · simp [h0]
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h0
      have hk2 : 0 < c ^ 2 * (k : ℝ) ^ 2 := by positivity
      have hyk : c ^ 2 * (k : ℝ) ^ 2 ≤ (y k) ^ 2 := by
        have h1 := hy k
        have h2 : (c * |(k : ℝ)|) ^ 2 ≤ |y k| ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        rwa [mul_pow, sq_abs, sq_abs] at h2
      have hFk : ‖quadraticPoissonTransform F (y k)‖ ≤ C / (c ^ 2 * (k : ℝ) ^ 2) := by
        rw [le_div_iff₀ hk2]
        have := hC (y k)
        nlinarith [norm_nonneg (quadraticPoissonTransform F (y k))]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖a k‖ * (|arithmeticShellCutoff (y k / 2 ^ M)| * ‖quadraticPoissonTransform F (y k)‖)
          ≤ A * (1 * (C / (c ^ 2 * (k : ℝ) ^ 2))) := by
            gcongr
            · exact ha k
            · exact abs_arithmeticShellCutoff_le _
        _ = A * C / c ^ 2 * (1 / (k : ℝ) ^ 2) := by
            field_simp

private lemma exists_norm_oddPoissonCoeff_le (m : ℕ) : ∃ A : ℝ, ∀ k : ℤ,
    ‖(-1 : ℂ) ^ k * quadraticGauss k m / (m : ℂ)‖ ≤ A := by
  refine ⟨‖gaussNormalizer m‖ * (∑ b ∈ Finset.range m, ‖quadraticCharacter (b : ℤ) (m : ℤ)‖) /
    ‖(m : ℂ)‖, fun k => ?_⟩
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  gcongr
  unfold quadraticGauss
  rw [norm_mul]
  gcongr
  unfold quadraticGaussTau
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  have : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (k : ℂ) / (m : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [this, mul_one]

private lemma liCutoff_eq_zero_left {x : ℝ} (hx : x ≤ (3 : ℝ) / 4) : liCutoff x = 0 := by
  unfold liCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma sum_range_liCutoff_eq_one {x X : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) {J : ℕ}
    (hJ : 2 * X ≤ (2 : ℝ) ^ J) :
    ∑ j ∈ Finset.range J, liCutoff (x / 2 ^ j) = 1 := by
  have h := liCutoff_dyadic_hasSum hx
  have h' : HasSum (fun j : ℕ => liCutoff (x / 2 ^ j))
      (∑ j ∈ Finset.range J, liCutoff (x / 2 ^ j)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    apply liCutoff_eq_zero_left
    have h2 : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact h'.unique h

private lemma exists_eq_mul_of_mem_support_mollifierProductCoefficients (k₁ k₂ : ℕ →₀ ℂ) (v : ℕ)
    (hv : v ∈ (mollifierProductCoefficients k₁ k₂).support) :
    ∃ u₁ ∈ k₁.support, ∃ u₂ ∈ k₂.support, v = u₁ * u₂ := by
  by_contra hcon
  push Not at hcon
  apply Finsupp.mem_support_iff.mp hv
  unfold mollifierProductCoefficients
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u₁ hu₁ => ?_
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u₂ hu₂ => ?_
  split_ifs
  · rw [Finsupp.single_apply, ite_eq_right (hcon u₁ hu₁ u₂ hu₂).symm]
  · rfl

open scoped Classical in
private lemma tendsto_sum_transferNonzeroBlock (g : HolomorphicNewform) (D U N : ℝ) (hD : 0 < D)
    (hN : 0 ≤ N) (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) (J : ℕ)
    (hJ : 2 * (4 * U ^ 2 * N ^ 2) ≤ (2 : ℝ) ^ J) :
    Tendsto (fun M : ℕ => ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range J,
        transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w H1 H2 F)
      atTop (𝓝 (transferNonzero g D U N w H1 H2 F)) := by
  have hG : ∀ M : ℕ, (∑ r ∈ Finset.range M, ∑ j ∈ Finset.range J,
        transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w H1 H2 F) =
      ((D / 2 : ℝ) : ℂ) *
        ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, w v *
          ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
              (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
            (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
                H1 (n1 : ℝ) * (starRingEnd ℂ) (H2 (n2 : ℝ)) /
                (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
              ∑ j ∈ Finset.range J, ((liCutoff (((v * n1 * n2 : ℕ) : ℝ) / 2 ^ j) : ℝ) : ℂ) *
                ∑ r ∈ Finset.range M, ∑' k : ℤ, if k = 0 then 0 else
                  ((-1 : ℂ) ^ k * quadraticGauss k (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
                    arithmeticFourierShell F ((2 : ℝ) ^ r)
                      ((k : ℝ) * D / (2 * ((v * n1 * n2 : ℕ) : ℝ))) := by
    intro M
    simp only [transferNonzeroBlock, Finset.mul_sum]
    simp only [Finset.sum_comm (s := Finset.range M)]
    simp only [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun n1 _ =>
      Finset.sum_congr rfl fun n2 _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hG]
  have hT : transferNonzero g D U N w H1 H2 F =
      ((D / 2 : ℝ) : ℂ) *
        ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, w v *
          ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
              (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
            (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
                H1 (n1 : ℝ) * (starRingEnd ℂ) (H2 (n2 : ℝ)) /
                (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
              ∑ j ∈ Finset.range J, ((liCutoff (((v * n1 * n2 : ℕ) : ℝ) / 2 ^ j) : ℝ) : ℂ) *
                ∑' k : ℤ, if k = 0 then 0 else
                  ((-1 : ℂ) ^ k * quadraticGauss k (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
                    quadraticPoissonTransform F ((k : ℝ) * D / (2 * ((v * n1 * n2 : ℕ) : ℝ))) := by
    unfold transferNonzero
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    refine Finset.sum_congr rfl fun n1 hn1 => Finset.sum_congr rfl fun n2 hn2 => ?_
    rw [← Finset.sum_mul]
    have hv' := (Finset.mem_filter.mp hv).1
    have hn2' := (Finset.mem_filter.mp hn2).1
    simp only [Finset.mem_Icc] at hv' hn1 hn2'
    have hvU : (v : ℝ) ≤ U ^ 2 := (Nat.cast_le.mpr hv'.2).trans (Nat.floor_le (by positivity))
    have hn1N : (n1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn1.2).trans (Nat.floor_le (by positivity))
    have hn2N : (n2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn2'.2).trans (Nat.floor_le (by positivity))
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv'.1
    have hn11 : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1.1
    have hn21 : (1 : ℝ) ≤ n2 := by exact_mod_cast hn2'.1
    have hm1 : (1 : ℝ) ≤ ((v * n1 * n2 : ℕ) : ℝ) := by
      push_cast; nlinarith [mul_le_mul hv1 hn11 zero_le_one (by linarith)]
    have hmX : ((v * n1 * n2 : ℕ) : ℝ) ≤ 4 * U ^ 2 * N ^ 2 := by
      push_cast
      have h1 : (v : ℝ) * n1 ≤ U ^ 2 * (2 * N) :=
        mul_le_mul hvU hn1N (by linarith) (by positivity)
      calc (v : ℝ) * n1 * n2 ≤ U ^ 2 * (2 * N) * (2 * N) :=
            mul_le_mul h1 hn2N (by linarith) (by positivity)
        _ = 4 * U ^ 2 * N ^ 2 := by ring
    have hsum := sum_range_liCutoff_eq_one hm1 hmX hJ
    rw [show (∑ j ∈ Finset.range J, ((liCutoff (((v * n1 * n2 : ℕ) : ℝ) / 2 ^ j) : ℝ) : ℂ)) =
        ((∑ j ∈ Finset.range J, liCutoff (((v * n1 * n2 : ℕ) : ℝ) / 2 ^ j) : ℝ) : ℂ) by
      push_cast; rfl, hsum]
    simp
  rw [hT]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun v hv => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun n1 hn1 => tendsto_finsetSum _ fun n2 hn2 =>
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_)))
  have hv' := (Finset.mem_filter.mp hv).1
  have hn2' := (Finset.mem_filter.mp hn2).1
  simp only [Finset.mem_Icc] at hv' hn1 hn2'
  have hm0 : 0 < v * n1 * n2 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hmR : (0 : ℝ) < ((v * n1 * n2 : ℕ) : ℝ) := by exact_mod_cast hm0
  obtain ⟨A, hA⟩ := exists_norm_oddPoissonCoeff_le (v * n1 * n2)
  refine tendsto_sum_arithmeticFourierShell F hF hFc _ A hA _ (D / (2 * ((v * n1 * n2 : ℕ) : ℝ)))
      (by positivity) ?_
  intro k
  rw [mul_div_assoc, abs_mul, abs_of_pos (by positivity : 0 < D / (2 * ((v * n1 * n2 : ℕ) : ℝ))),
    mul_comm]

private lemma sum_mollifier_squarepartMass_le (C L Cs H U P : ℝ) (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u : ℕ, ‖k₁ u‖ ≤
      C * L * Real.log (2 + L) * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)))
    (hk₂ : ∀ u : ℕ, ‖k₂ u‖ ≤
      C * L * Real.log (2 + L) * (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ)))
    (hCs0 : 0 ≤ Cs) (hP : 0 ≤ P)
    (hsq : ∀ v : ℕ, Odd v →
      squarepartMass H v ≤ Cs * (v : ℝ) ^ (-(1 / 2 : ℝ)) * (divisorFunction 4096 v : ℝ) * P)
    (Q : ℝ) (hQ : ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        ((divisorFunction 49152 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * U * Q) :
    ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        ‖(Finsupp.filter Odd (mollifierProductCoefficients k₁ k₂)) v‖ * Real.sqrt (v : ℝ) *
          squarepartMass H v ≤
      C ^ 2 * L ^ 2 * Real.log (2 + L) ^ 2 * Cs * P * (2 * U * Q) := by
  have hmol := norm_mollifierProductCoefficients_le C L k₁ k₂ hk₁ hk₂
  set K0 := C ^ 2 * L ^ 2 * Real.log (2 + L) ^ 2 * Cs * P with hK0
  have hK0n : 0 ≤ K0 := by positivity
  have hterm : ∀ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
      ‖(Finsupp.filter Odd (mollifierProductCoefficients k₁ k₂)) v‖ * Real.sqrt (v : ℝ) *
          squarepartMass H v ≤
        K0 * ((divisorFunction 49152 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    by_cases hodd : Odd v
    · rw [Finsupp.filter_apply_pos _ _ hodd]
      have h1 := hmol v
      have h2 := hsq v hodd
      have hd : divisorFunction 12 v * divisorFunction 4096 v ≤ divisorFunction 49152 v := by
        have := divisorFunction_mul_le 12 4096 v
        rwa [show (12 : ℕ) * 4096 = 49152 from rfl] at this
      have hd' : (divisorFunction 12 v : ℝ) * (divisorFunction 4096 v : ℝ) ≤
          (divisorFunction 49152 v : ℝ) := by exact_mod_cast hd
      have hvpos : (0 : ℝ) < v := by exact_mod_cast hv1
      have hsqrt : Real.sqrt (v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hvpos]
        norm_num
      have hd4 : 0 ≤ (divisorFunction 4096 v : ℝ) := Nat.cast_nonneg _
      generalize (divisorFunction 12 v : ℝ) = d12 at h1 hd'
      generalize (divisorFunction 4096 v : ℝ) = d4 at h2 hd' hd4
      generalize (divisorFunction 49152 v : ℝ) = d49 at hd'
      have hb2 : 0 ≤ Cs * (v : ℝ) ^ (-(1 / 2 : ℝ)) * d4 * P := by positivity
      calc ‖(mollifierProductCoefficients k₁ k₂) v‖ * Real.sqrt (v : ℝ) * squarepartMass H v
          ≤ ‖(mollifierProductCoefficients k₁ k₂) v‖ * Real.sqrt (v : ℝ) *
              (Cs * (v : ℝ) ^ (-(1 / 2 : ℝ)) * d4 * P) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (C ^ 2 * L ^ 2 * Real.log (2 + L) ^ 2 * d12 *
              (v : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (v : ℝ) *
              (Cs * (v : ℝ) ^ (-(1 / 2 : ℝ)) * d4 * P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) hb2
        _ = K0 * ((d12 * d4) * (v : ℝ) ^ (-(1 / 2 : ℝ))) *
              (Real.sqrt (v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [hK0]; ring
        _ = K0 * ((d12 * d4) * (v : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hsqrt, mul_one]
        _ ≤ K0 * (d49 * (v : ℝ) ^ (-(1 / 2 : ℝ))) := by
            gcongr
    · rw [Finsupp.filter_apply_neg _ _ hodd, norm_zero, zero_mul, zero_mul]
      positivity
  calc _ ≤ ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        K0 * ((divisorFunction 49152 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) := Finset.sum_le_sum hterm
    _ = K0 * ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
        ((divisorFunction 49152 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ K0 * (2 * U * Q) := mul_le_mul_of_nonneg_left hQ hK0n

private lemma nonzeroFrequencies_constant_le (J L U N Cg C Cs Z E P Q l e A M1 M2 : ℝ)
    (hL : 16 ≤ L) (hU : 1 ≤ U) (hN : 1 ≤ N) (hJ : J ≤ 6 * L)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ 16 * (U * N) * E) (hE : 0 ≤ E)
    (hP0 : 0 ≤ P) (hP : P ≤ (3 * L) ^ 4096) (hQ0 : 0 ≤ Q) (hQ : Q ≤ (3 * L) ^ 49151)
    (hl0 : 0 ≤ l) (hl : l ≤ 2 * L) (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (he : 0 ≤ e) (hA : 0 ≤ A)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    2 * J * (Cg * e * A * M1 * M2 * L ^ 2 * Z * (C ^ 2 * L ^ 2 * l ^ 2 * Cs * P * (2 * U * Q))) ≤
      1536 * Cg * C ^ 2 * Cs * 3 ^ 4096 * 3 ^ 49151 * A * M1 * M2 *
        (e * L ^ 70000 * U ^ 2 * N * E) := by
  have hL0 : 0 ≤ L := by linarith
  set c0 := 2 * Cg * e * A * M1 * M2 * L ^ 2 * C ^ 2 * L ^ 2 * Cs * (2 * U) with hc0
  have hc0n : 0 ≤ c0 := by rw [hc0]; have : 0 ≤ U := by linarith
                           positivity
  have h1 : J * Z ≤ (6 * L) * (16 * (U * N) * E) :=
    mul_le_mul hJ hZ hZ0 (by linarith)
  have h2 : J * Z * l ^ 2 ≤ (6 * L) * (16 * (U * N) * E) * (2 * L) ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ hl0 hl 2) (by positivity)
      (by have : 0 ≤ U * N := by nlinarith
          positivity)
  have h3 : J * Z * l ^ 2 * P ≤ (6 * L) * (16 * (U * N) * E) * (2 * L) ^ 2 * (3 * L) ^ 4096 :=
    mul_le_mul h2 hP hP0
      (by have : 0 ≤ U * N := by nlinarith
          positivity)
  have h4 : J * Z * l ^ 2 * P * Q ≤
      (6 * L) * (16 * (U * N) * E) * (2 * L) ^ 2 * (3 * L) ^ 4096 * (3 * L) ^ 49151 :=
    mul_le_mul h3 hQ hQ0
      (by have : 0 ≤ U * N := by nlinarith
          positivity)
  have hL1 : L ^ 53254 ≤ L ^ 70000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc 2 * J * (Cg * e * A * M1 * M2 * L ^ 2 * Z * (C ^ 2 * L ^ 2 * l ^ 2 * Cs * P * (2 * U * Q)))
      = c0 * (J * Z * l ^ 2 * P * Q) := by rw [hc0]; ring
    _ ≤ c0 * ((6 * L) * (16 * (U * N) * E) * (2 * L) ^ 2 * (3 * L) ^ 4096 * (3 * L) ^ 49151) :=
        mul_le_mul_of_nonneg_left h4 hc0n
    _ = 1536 * Cg * C ^ 2 * Cs * 3 ^ 4096 * 3 ^ 49151 * A * M1 * M2 *
        (e * L ^ 53254 * U ^ 2 * N * E) := by rw [hc0]; ring
    _ ≤ 1536 * Cg * C ^ 2 * Cs * 3 ^ 4096 * 3 ^ 49151 * A * M1 * M2 *
        (e * L ^ 70000 * U ^ 2 * N * E) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ U ^ 2 * N * E := by have : 0 ≤ N := by linarith
                                       positivity
        have h5 : e * L ^ 53254 ≤ e * L ^ 70000 := mul_le_mul_of_nonneg_left hL1 he
        calc e * L ^ 53254 * U ^ 2 * N * E = (e * L ^ 53254) * (U ^ 2 * N * E) := by ring
          _ ≤ (e * L ^ 70000) * (U ^ 2 * N * E) := mul_le_mul_of_nonneg_right h5 this
          _ = e * L ^ 70000 * U ^ 2 * N * E := by ring

private lemma squarepartMass_nonneg (H : ℝ) (v : ℕ) : 0 ≤ squarepartMass H v := by
  unfold squarepartMass
  exact Finset.sum_nonneg fun x _ => by positivity

/-- **Nonzero frequencies for separated numerator weights.** Fix a newform `g` and `C > 0`.
There is a constant `K` (depending only on `g` and `C`) such that for `D ≥ e^16`,
`1 ≤ U, N ≤ D²`, `U N ≤ D`, `0 < ε ≤ 1/32`, `ε + 1/log D ≤ 1/8`, for finitely supported `k₁, k₂`
supported on positive `u ≤ U` coprime to `P_g` with
`|k_i(u)| ≤ C (log D) log(2 + log D) d₆(u) u^{-1/2}`, for `w = k₁ * conj k₂`, for smooth
`H₁, H₂ : ℝ → ℂ` supported in `[1/2, 2N]`, and for a smooth compactly supported `F : ℝ → ℂ`,
`|ℬ(D; w, H₁, H₂, F)| ≤ K · 𝒜(F) · 𝓜₁₂(H₁) · 𝓜₁₂(H₂) · 𝓔(D, U, N, ε)`. -/
theorem norm_transferNonzero_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ)
    (hC0 : 0 < C) :
    ∃ K : ℝ, ∀ D U N ε : ℝ, Real.exp 16 ≤ D → 1 ≤ U → 1 ≤ N → U ≤ D ^ 2 → N ≤ D ^ 2 →
      U * N ≤ D → 0 < ε → ε ≤ 1 / 32 → ε + 1 / Real.log D ≤ 1 / 8 →
      ∀ k₁ k₂ : ℕ →₀ ℂ,
        (∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g)) →
        (∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g)) →
        (∀ u : ℕ, ‖k₁ u‖ ≤ C * Real.log D * Real.log (2 + Real.log D) *
          (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ))) →
        (∀ u : ℕ, ‖k₂ u‖ ≤ C * Real.log D * Real.log (2 + Real.log D) *
          (divisorFunction 6 u : ℝ) * (u : ℝ) ^ (-(1 / 2 : ℝ))) →
      ∀ H₁ H₂ F : ℝ → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) H₁ → (∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) (2 * N) → H₁ x = 0) →
        ContDiff ℝ (⊤ : ℕ∞) H₂ → (∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) (2 * N) → H₂ x = 0) →
        ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
        ‖transferNonzero g D U N (mollifierProductCoefficients k₁ k₂) H₁ H₂ F‖ ≤
          K * poissonSeminorm F * numeratorSeminorm H₁ * numeratorSeminorm H₂ *
            transferError D U N ε := by
  obtain ⟨Cg, hCg0, hblock⟩ := norm_transferNonzeroBlock_le hRP g
  obtain ⟨Cs, hCs0, hsq⟩ := squarepartMass_le
  refine ⟨1536 * Cg * C ^ 2 * Cs * 3 ^ 4096 * 3 ^ 49151, ?_⟩
  intro D U N ε hD hU hN hUD hND hUN hε0 hε hεL k₁ k₂ hk₁s hk₂s hk₁ hk₂ H₁ H₂ F hH₁ hH₁s hH₂
    hH₂s hF hFc
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  have hL : 16 ≤ Real.log D := by rw [Real.le_log_iff_exp_le hD0]; exact hD
  have hUN1 : 1 ≤ U * N := by nlinarith
  have hlogUN : Real.log (U * N) ≤ Real.log D := Real.log_le_log (by linarith) hUN
  have hlogU : Real.log U ≤ Real.log D :=
    (Real.log_le_log (by linarith) (by nlinarith)).trans hlogUN
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  -- restrict the weight to odd moduli
  have hTw : transferNonzero g D U N (mollifierProductCoefficients k₁ k₂) H₁ H₂ F =
      transferNonzero g D U N (Finsupp.filter Odd (mollifierProductCoefficients k₁ k₂))
        H₁ H₂ F := by
    unfold transferNonzero
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hv).2]
  rw [hTw]
  set w' := Finsupp.filter Odd (mollifierProductCoefficients k₁ k₂) with hw'
  have hwsupp : ∀ v ∈ w'.support, 0 < v ∧ (v : ℝ) ≤ U ^ 2 ∧ Nat.Coprime v (badProduct g) := by
    intro v hv
    rw [hw', Finsupp.support_filter, Finset.mem_filter] at hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
      exists_eq_mul_of_mem_support_mollifierProductCoefficients k₁ k₂ v hv.1
    obtain ⟨h1, h1U, h1c⟩ := hk₁s u₁ hu₁
    obtain ⟨h2, h2U, h2c⟩ := hk₂s u₂ hu₂
    refine ⟨Nat.mul_pos h1 h2, ?_, Nat.coprime_mul_iff_left.mpr ⟨h1c, h2c⟩⟩
    push_cast
    rw [sq]
    exact mul_le_mul h1U h2U (Nat.cast_nonneg _) (by linarith)
  -- the dyadic range in `H₀`
  have hex : ∃ J : ℕ, 2 * (4 * U ^ 2 * N ^ 2) ≤ (2 : ℝ) ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * (4 * U ^ 2 * N ^ 2)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨J, hJ.le⟩
  classical
  set J := Nat.find hex with hJdef
  have hJ : 2 * (4 * U ^ 2 * N ^ 2) ≤ (2 : ℝ) ^ J := Nat.find_spec hex
  have hU2 : 1 ≤ U ^ 2 := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hJ0 : J ≠ 0 := by
    intro h
    have := hJ
    rw [h, pow_zero] at this
    nlinarith
  have hJlt : (2 : ℝ) ^ J < 16 * (U * N) ^ 2 := by
    have hmin := Nat.find_min hex (show J - 1 < J by omega)
    push Not at hmin
    have hJeq : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hJeq]
    nlinarith
  have hlogJ : Real.log ((2 : ℝ) ^ J) < 4 * Real.log 2 + 2 * Real.log D := by
    have h16 : Real.log (16 * (U * N) ^ 2) = 4 * Real.log 2 + 2 * Real.log (U * N) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    calc Real.log ((2 : ℝ) ^ J) < Real.log (16 * (U * N) ^ 2) :=
          Real.log_lt_log (by positivity) hJlt
      _ = 4 * Real.log 2 + 2 * Real.log (U * N) := h16
      _ ≤ 4 * Real.log 2 + 2 * Real.log D := by linarith
  have hJ6 : (J : ℝ) ≤ 6 * Real.log D := by
    rw [Real.log_pow] at hlogJ
    have h1 : 0.69 * Real.log D ≤ Real.log 2 * Real.log D :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (J : ℝ) * Real.log 2 ≤ (6 * Real.log D) * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hs0 : 0 ≤ (1 : ℝ) / 2 + ε := by positivity
  have hUN0 : 0 < U * N := by linarith
  have hZ : ((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε) ≤ 16 * (U * N) * (U * N) ^ (2 * ε) := by
    calc ((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε) ≤ (16 * (U * N) ^ 2) ^ ((1 : ℝ) / 2 + ε) :=
          Real.rpow_le_rpow (by positivity) hJlt.le hs0
      _ = (16 : ℝ) ^ ((1 : ℝ) / 2 + ε) * ((U * N) ^ 2) ^ ((1 : ℝ) / 2 + ε) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (16 : ℝ) ^ ((1 : ℝ) / 2 + ε) * ((U * N) * (U * N) ^ (2 * ε)) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hUN0.le,
            show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 + ε) = 1 + 2 * ε by push_cast; ring,
            Real.rpow_add hUN0, Real.rpow_one]
      _ ≤ 16 * ((U * N) * (U * N) ^ (2 * ε)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (16 : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 16 := Real.rpow_one 16
      _ = 16 * (U * N) * (U * N) ^ (2 * ε) := by ring
  have hU0 : 0 ≤ U := by linarith
  have hN0 : 0 ≤ N := by linarith
  have h2J : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ J := by
    have := one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2) (n := J)
    linarith
  have hPlo : 0 ≤ 1 + Real.log (2 * (2 : ℝ) ^ J) := by
    have := Real.log_nonneg h2J
    linarith
  have hPhi : 1 + Real.log (2 * (2 : ℝ) ^ J) ≤ 3 * Real.log D := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hPmono : ∀ j : ℕ, j ≤ J → 0 ≤ 1 + Real.log (2 * (2 : ℝ) ^ j) ∧
      1 + Real.log (2 * (2 : ℝ) ^ j) ≤ 1 + Real.log (2 * (2 : ℝ) ^ J) := by
    intro j hj
    have h1 : (1 : ℝ) ≤ 2 * 2 ^ j := by
      have := one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2) (n := j)
      linarith
    have : Real.log (2 * (2 : ℝ) ^ j) ≤ Real.log (2 * (2 : ℝ) ^ J) :=
      Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by norm_num))
    have := Real.log_nonneg h1
    constructor <;> linarith
  have hQlo : 0 ≤ 1 + Real.log (U ^ 2) := by
    have := Real.log_nonneg hU2
    linarith
  have hQhi : 1 + Real.log (U ^ 2) ≤ 3 * Real.log D := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hl0 : 0 ≤ Real.log (2 + Real.log D) := Real.log_nonneg (by linarith)
  have hl : Real.log (2 + Real.log D) ≤ 2 * Real.log D := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + Real.log D by linarith)
    linarith
  have hLD0 : 0 ≤ 3 * Real.log D := by linarith
  obtain ⟨PJ, hPJ⟩ : ∃ x : ℝ, x = (1 + Real.log (2 * (2 : ℝ) ^ J)) ^ 4096 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ x : ℝ, x = (1 + Real.log (U ^ 2)) ^ (49152 - 1) := ⟨_, rfl⟩
  have hPJ0 : 0 ≤ PJ := by rw [hPJ]; positivity
  have hP : PJ ≤ (3 * Real.log D) ^ 4096 := by
    rw [hPJ]
    exact pow_le_pow_left₀ hPlo hPhi 4096
  have hPJj : ∀ j : ℕ, j ≤ J → (1 + Real.log (2 * (2 : ℝ) ^ j)) ^ 4096 ≤ PJ := by
    intro j hj
    rw [hPJ]
    exact pow_le_pow_left₀ (hPmono j hj).1 (hPmono j hj).2 4096
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  have hQ : Q ≤ (3 * Real.log D) ^ 49151 := by
    rw [hQdef, show (49152 - 1 : ℕ) = 49151 from rfl]
    exact pow_le_pow_left₀ hQlo hQhi 49151
  have hsum : ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊,
      ((divisorFunction 49152 v : ℝ) * (v : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * U * Q := by
    rw [hQdef]
    have := divisorFunction_summatory_le (U ^ 2) 49152 hU2 (by norm_num)
    rwa [Real.sqrt_sq hU0] at this
  clear hPJ hQdef
  have hA0 := Mollifier.poissonSeminorm_nonneg F
  have hM10 := numeratorSeminorm_nonneg H₁
  have hM20 := numeratorSeminorm_nonneg H₂
  have he0 : 0 ≤ ε ^ (-(73 : ℤ)) := by positivity
  obtain ⟨B, hBdef⟩ : ∃ x : ℝ, x = Cg * ε ^ (-(73 : ℤ)) * poissonSeminorm F *
      numeratorSeminorm H₁ * numeratorSeminorm H₂ * Real.log D ^ 2 *
      ((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε) *
      (C ^ 2 * Real.log D ^ 2 * Real.log (2 + Real.log D) ^ 2 * Cs * PJ * (2 * U * Q)) :=
    ⟨_, rfl⟩
  have hblk : ∀ j ∈ Finset.range J, ∀ r : ℕ,
      ‖transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w' H₁ H₂ F‖ ≤
        B * (1 / 2) ^ r := by
    intro j hj r
    have hjJ : j < J := Finset.mem_range.mp hj
    have hb := hblock D U N ε hD hU hUD hN hND hUN hε0 hε hεL w' hwsupp H₁ H₂ F hH₁ hH₁s hH₂
      hH₂s hF hFc ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) ⟨j, rfl⟩ ⟨r, rfl⟩
    have hH0 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hsq' : ∀ v : ℕ, Odd v → squarepartMass ((2 : ℝ) ^ j) v ≤
        Cs * (v : ℝ) ^ (-(1 / 2 : ℝ)) * (divisorFunction 4096 v : ℝ) * PJ := by
      intro v hv
      refine (hsq ((2 : ℝ) ^ j) v hH0 hv).trans ?_
      exact mul_le_mul_of_nonneg_left (hPJj j hjJ.le) (by positivity)
    have hV := sum_mollifier_squarepartMass_le C (Real.log D) Cs
        ((2 : ℝ) ^ j) U PJ k₁ k₂ hk₁ hk₂ hCs0 hPJ0 hsq' Q hsum
    have hR : ((2 : ℝ) ^ r) ^ (-(3 : ℤ)) ≤ (1 / 2) ^ r := by
      rw [zpow_neg, zpow_ofNat, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num))
    have hZj : ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2 + ε) ≤ ((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hjJ.le) hs0
    have hV0 : 0 ≤ ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊, ‖w' v‖ * Real.sqrt (v : ℝ) *
        squarepartMass ((2 : ℝ) ^ j) v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (squarepartMass_nonneg _ _)
    have hV'0 : 0 ≤ C ^ 2 * Real.log D ^ 2 * Real.log (2 + Real.log D) ^ 2 * Cs * PJ *
        (2 * U * Q) := by
      positivity
    have hc : 0 ≤ Cg * ε ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H₁ *
        numeratorSeminorm H₂ * Real.log D ^ 2 := by positivity
    refine hb.trans ?_
    rw [hBdef]
    calc Cg * ε ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H₁ *
          numeratorSeminorm H₂ * Real.log D ^ 2 * ((2 : ℝ) ^ r) ^ (-(3 : ℤ)) *
          ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2 + ε) *
          ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊, ‖w' v‖ * Real.sqrt (v : ℝ) *
            squarepartMass ((2 : ℝ) ^ j) v
        = (Cg * ε ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H₁ *
            numeratorSeminorm H₂ * Real.log D ^ 2) * (((2 : ℝ) ^ r) ^ (-(3 : ℤ)) *
            (((2 : ℝ) ^ j) ^ ((1 : ℝ) / 2 + ε) *
              ∑ v ∈ Finset.Icc 1 ⌊U ^ 2⌋₊, ‖w' v‖ * Real.sqrt (v : ℝ) *
                squarepartMass ((2 : ℝ) ^ j) v)) := by ring
      _ ≤ (Cg * ε ^ (-(73 : ℤ)) * poissonSeminorm F * numeratorSeminorm H₁ *
            numeratorSeminorm H₂ * Real.log D ^ 2) * ((1 / 2) ^ r *
            (((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε) *
              (C ^ 2 * Real.log D ^ 2 * Real.log (2 + Real.log D) ^ 2 * Cs * PJ *
                (2 * U * Q)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hR (mul_le_mul hZj hV hV0 (by positivity))
            (mul_nonneg (by positivity) hV0) (by positivity)) hc
      _ = _ := by ring
  have hB0 : 0 ≤ B := by
    have h := hblk 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hJ0)) 0
    simp only [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hGM : ∀ M : ℕ, ‖∑ r ∈ Finset.range M, ∑ j ∈ Finset.range J,
      transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w' H₁ H₂ F‖ ≤ 2 * J * B := by
    intro M
    calc _ ≤ ∑ r ∈ Finset.range M, ‖∑ j ∈ Finset.range J,
          transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w' H₁ H₂ F‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range J,
          ‖transferNonzeroBlock g D U N ((2 : ℝ) ^ j) ((2 : ℝ) ^ r) w' H₁ H₂ F‖ :=
          Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range J, B * (1 / 2) ^ r :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j hj => hblk j hj r
      _ = J * B * ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ J * B * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le M) (by positivity)
      _ = 2 * J * B := by ring
  have hT := tendsto_sum_transferNonzeroBlock g D U N hD0 hN0 w' H₁ H₂ F hF hFc J hJ
  have hTN := le_of_tendsto' hT.norm hGM
  refine hTN.trans ?_
  rw [hBdef]
  unfold transferError
  exact nonzeroFrequencies_constant_le (J : ℝ) (Real.log D) U N Cg C Cs
      (((2 : ℝ) ^ J) ^ ((1 : ℝ) / 2 + ε))
    ((U * N) ^ (2 * ε)) PJ Q (Real.log (2 + Real.log D)) (ε ^ (-(73 : ℤ))) (poissonSeminorm F)
    (numeratorSeminorm H₁) (numeratorSeminorm H₂) hL hU hN hJ6 (by positivity) hZ (by positivity)
    hPJ0 hP hQ0 hQ hl0 hl hCg0.le hCs0 he0 hA0 hM10 hM20

end AnalyticRankExpDecay

end
