module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.ZetaBounds

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DyadicWeight
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ZeroFreeRegion

/-!
# The reciprocal of `L(s, sym² g)` and the dual series of Li's second moment

Two analytic estimates used in the functional equation for Li's second moment with the bad primes
deleted.

The first is a zero-free region with a bound for the reciprocal: there is `b_g > 0` such that
`|L(σ + it, sym² g)|⁻¹ ≪_g log²(3 + |t|)` for `σ ≥ 1 - b_g / log(3 + |t|)`. On `Re s ≥ 2` the
Euler product is bounded below factor by factor (`|L_p(s, sym² g)|⁻¹ ≤ e^{4 p^{-2}}`); for
bounded height the region is compact and free of zeros; for large height `L(s, sym² g)⁻¹` is
`ζ(s) (ζ(s) L(s, sym² g))⁻¹`, bounded by `|ζ(s)| ≪ log |t|` near `Re s = 1` (`ZetaUpperBnd`)
and the bound for the reciprocal of the Rankin–Selberg function `ζ(s) L(s, sym² g)`.

The second bounds the dual series `∑_n λ_f(n) χ_e(n) n^{-1/2+it} K_f(t; X n, c)` (over `n`
coprime to the bad primes, with `K_f = liDualKernel`) by a sum over dyadic blocks: the series is
split with the dyadic partition of unity of the Li cutoff, and each block is bounded with the
block estimate of the dual kernel, which brings in the Li polynomial with the companion cutoff.

## Main results

* `symmetric_reciprocal`: `|L(s, sym² g)|⁻¹ ≪_g log²(3 + |Im s|)` on
  `Re s ≥ 1 - b_g / log(3 + |Im s|)`.
* `norm_liDualSeries_le`: the dyadic bound for the dual series of one form `f`.
-/

@[expose] public section

open MeasureTheory Set

namespace AnalyticRankExpDecay

/-- `L(·, sym² g)` is entire and equals its Euler product on `Re s > 1`. -/
private theorem symmetricSquareL_spec (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    Differentiable ℂ (symmetricSquareL g) ∧
      ∀ s : ℂ, 1 < s.re → symmetricSquareL g s = symmetricSquareEulerProduct g s := by
  have h : ∃ f, IsSymmetricSquareContinuationOf formParameterSystem g f :=
    hRP.exists_isSymmetricSquareContinuation g
  unfold symmetricSquareL symmetricSquareLOf
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Lower bound for a symmetric-square local factor on `Re s ≥ 2`. -/
private theorem norm_symmetricSquareLocalFactor_ge (hRP : RamanujanPetersson)
    (g : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 2 ≤ s.re) :
    Real.exp (-(4 * ((p : ℝ) ^ 2)⁻¹)) ≤ ‖symmetricSquareLocalFactorOf formParameterSystem g p
        s‖ := by
  have : Fact p.Prime := ⟨hp⟩
  unfold symmetricSquareLocalFactorOf
  rw [dite_eq_left hp]
  set x : ℂ := (p : ℂ) ^ (-s) with hxdef
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hx : ‖x‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [hxdef, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = ((p : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg (by positivity)]; norm_cast
  have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  have hx1 : ‖x‖ < 1 := hx.trans_lt (by
    rw [inv_lt_one₀ (by positivity)]; linarith)
  have hroots := hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero g p hp
  have hne := hroots x hx1
  have hb := norm_eval_symSquareLocalPolynomial_le _ _ hroots x
  rw [norm_inv]
  have hpos : 0 <
      ‖((formParameterSystem g (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
      (geometricFrobeniusLift p)).eval x‖ := norm_pos_iff.mpr hne
  have he : (1 + ‖x‖) ^ 4 ≤ Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) := by
    calc (1 + ‖x‖) ^ 4 ≤ Real.exp ‖x‖ ^ 4 := by
          gcongr
          linarith [Real.add_one_le_exp ‖x‖]
      _ = Real.exp (4 * ‖x‖) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (4 * ((p : ℝ) ^ 2)⁻¹) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg]
  exact inv_anti₀ hpos (hb.trans he)

/-- `|L(s, sym² g)|⁻¹` is bounded on `Re s ≥ 2`. -/
private theorem symmetricSquareL_inv_bound_right (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖(symmetricSquareL g s)⁻¹‖ ≤ B := by
  let f : {p : ℕ // p.Prime} → ℝ := fun p => ((p.1 : ℝ) ^ 2)⁻¹
  have hf : Summable f :=
    (Real.summable_nat_pow_inv.2 one_lt_two).comp_injective Subtype.val_injective
  have hf0 : ∀ p, 0 ≤ f p := fun p => by positivity
  set S := ∑' p, f p with hS
  have hS0 : 0 ≤ S := tsum_nonneg hf0
  refine ⟨(Real.exp (-(4 * S)))⁻¹, by positivity, ?_⟩
  intro s hs
  rw [(symmetricSquareL_spec hRP g).2 s (by linarith), norm_inv]
  have hlow : Real.exp (-(4 * S)) ≤ ‖symmetricSquareEulerProduct g s‖ := by
    unfold symmetricSquareEulerProduct symmetricSquareEulerProductOf
    have hfin : ∀ F : Finset {p : ℕ // p.Prime}, Real.exp (-(4 * S)) ≤
        ‖∏ p ∈ F, symmetricSquareLocalFactorOf formParameterSystem g p.1 s‖ := by
      intro F
      rw [norm_prod]
      calc Real.exp (-(4 * S)) ≤ Real.exp (-(4 * ∑ p ∈ F, f p)) :=
            Real.exp_le_exp.mpr (by linarith [hf.sum_le_tsum F (fun p _ => hf0 p)])
        _ = ∏ p ∈ F, Real.exp (-(4 * f p)) := by
            rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ ∏ p ∈ F, ‖symmetricSquareLocalFactorOf formParameterSystem g p.1 s‖ :=
            Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
              (fun p _ => norm_symmetricSquareLocalFactor_ge hRP g p.2 hs)
    by_cases hm : Multipliable
        (fun p : {p : ℕ // p.Prime} => symmetricSquareLocalFactorOf formParameterSystem g p.1 s)
    · have ht : Filter.Tendsto
          (fun F : Finset {p : ℕ // p.Prime} =>
            ∏ p ∈ F, symmetricSquareLocalFactorOf formParameterSystem g p.1 s)
          Filter.atTop (nhds (∏' p : {p : ℕ // p.Prime},
            symmetricSquareLocalFactorOf formParameterSystem g p.1 s)) := hm.hasProd
      exact ge_of_tendsto ht.norm (Filter.Eventually.of_forall hfin)
    · rw [tprod_eq_one_of_not_multipliable hm, norm_one]
      exact Real.exp_le_one_iff.mpr (by linarith)
  exact inv_anti₀ (Real.exp_pos _) hlow


/-- **Reciprocal of the symmetric-square `L`-function near the line `Re s = 1`.** For a newform
`g` there is `b_g > 0` such that `|L(σ + it, sym² g)|⁻¹ ≪_g log²(3 + |t|)` throughout the region
`σ ≥ 1 - b_g / log (3 + |t|)`. -/
theorem symmetric_reciprocal (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ b : ℝ, 0 < b ∧
      UniformBound {s : ℂ | 1 - b / Real.log (3 + |s.im|) ≤ s.re}
        (fun s : ℂ => (symmetricSquareL g s)⁻¹) (fun s : ℂ => Real.log (3 + |s.im|) ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := symmetricSquareL_inv_bound_right hRP g
  obtain ⟨b1, hb1, hnz⟩ := symmetricSquareL_ne_zero_of_ge hRP g
  obtain ⟨A, hA, Cz, hCz, hzeta⟩ := ZetaUpperBnd
  obtain ⟨bR, hbR, hRnz, CR, hCR0, hCR⟩ := hRP.exists_rankinL_ne_zero_inv_uniformBound g
  have hA0 : 0 < A := hA.1
  set b := min (min (b1 / 2) A) bR with hbdef
  have hb : 0 < b := lt_min (lt_min (by linarith) hA0) hbR
  have hbb1 : b ≤ b1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hbA : b ≤ A := (min_le_left _ _).trans (min_le_right _ _)
  have hbR' : b ≤ bR := min_le_right _ _
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiff := (symmetricSquareL_spec hRP g).1
  -- the compact bounded-height part
  set K : Set ℂ := Set.Icc (1 - b / Real.log 3) 2 ×ℂ Set.Icc (-3) 3 with hKdef
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKnz : ∀ s ∈ K, symmetricSquareL g s ≠ 0 := by
    intro s hs
    rw [hKdef, Complex.mem_reProdIm] at hs
    obtain ⟨⟨hre1, _⟩, ⟨him1, him2⟩⟩ := hs
    have habs : |s.im| ≤ 3 := abs_le.2 ⟨him1, him2⟩
    have hl : Real.log (3 + |s.im|) ≤ 2 * Real.log 3 := by
      calc Real.log (3 + |s.im|) ≤ Real.log 9 :=
            Real.log_le_log (by positivity) (by linarith)
        _ = 2 * Real.log 3 := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlpos : 0 < Real.log (3 + |s.im|) :=
      Real.log_pos (by linarith [abs_nonneg s.im])
    have hdiv : b / Real.log 3 ≤ b1 / Real.log (3 + |s.im|) := by
      rw [div_le_div_iff₀ hlog3 hlpos]
      nlinarith
    have := hnz s.re s.im (by linarith)
    rwa [Complex.re_add_im] at this
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun s => (symmetricSquareL g s)⁻¹)
    (hdiff.continuous.continuousOn.inv₀ hKnz)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  refine ⟨b, hb, B / Real.log 3 ^ 2 + M' / Real.log 3 ^ 2 + Cz * CR, by positivity, ?_⟩
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  have hl3 : Real.log 3 ≤ Real.log (3 + |s.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlsq : Real.log 3 ^ 2 ≤ Real.log (3 + |s.im|) ^ 2 := pow_le_pow_left₀ hlog3.le hl3 2
  have hlsqpos : 0 < Real.log 3 ^ 2 := by positivity
  have h1 : 0 ≤ B / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 := by positivity
  have h2 : 0 ≤ M' / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 := by positivity
  have h3 : 0 ≤ Cz * CR * Real.log (3 + |s.im|) ^ 2 := by positivity
  have hsum : (B / Real.log 3 ^ 2 + M' / Real.log 3 ^ 2 + Cz * CR) * Real.log (3 + |s.im|) ^ 2 =
      B / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 +
        M' / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 + Cz * CR * Real.log (3 + |s.im|) ^ 2 := by
    ring
  rw [hsum]
  by_cases hσ : 2 ≤ s.re
  · have : B ≤ B / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlsqpos]
      exact mul_le_mul_of_nonneg_left hlsq hB0
    have := hB s hσ
    linarith
  push Not at hσ
  by_cases ht : |s.im| ≤ 3
  · have hsK : s ∈ K := by
      rw [hKdef, Complex.mem_reProdIm]
      refine ⟨⟨?_, hσ.le⟩, ⟨(abs_le.1 ht).1, (abs_le.1 ht).2⟩⟩
      have : b / Real.log (3 + |s.im|) ≤ b / Real.log 3 :=
        div_le_div_of_nonneg_left hb.le hlog3 hl3
      linarith
    have hMs := hM s hsK
    have : M' ≤ M' / Real.log 3 ^ 2 * Real.log (3 + |s.im|) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlsqpos]
      exact mul_le_mul_of_nonneg_left hlsq hM'0
    have : M ≤ M' := le_max_left _ _
    linarith
  push Not at ht
  have ht1 : 1 ≤ |s.im| := by linarith
  have hlpos : 0 < Real.log (3 + |s.im|) := by linarith
  have htl : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have htl' : Real.log |s.im| ≤ Real.log (3 + |s.im|) :=
    Real.log_le_log (by linarith) (by linarith)
  have hR : 1 - bR / Real.log (3 + |s.im|) ≤ s.re := by
    have : b / Real.log (3 + |s.im|) ≤ bR / Real.log (3 + |s.im|) :=
      div_le_div_of_nonneg_right hbR' hlpos.le
    linarith
  have hZ : s.re ∈ Set.Icc (1 - A / Real.log |s.im|) 2 := by
    refine ⟨?_, hσ.le⟩
    have h1 : b / Real.log (3 + |s.im|) ≤ A / Real.log (3 + |s.im|) :=
      div_le_div_of_nonneg_right hbA hlpos.le
    have h2 : A / Real.log (3 + |s.im|) ≤ A / Real.log |s.im| :=
      div_le_div_of_nonneg_left hA0.le htl htl'
    linarith
  have hLnz := hRnz s.re s.im ht1 hR
  have hRb := hCR (s.re, s.im) ⟨ht1, hR⟩
  have hzb := hzeta s.re s.im ht hZ
  simp only [Complex.re_add_im] at hLnz hRb hzb
  unfold rankinL at hLnz hRb
  have hζ : riemannZeta s ≠ 0 := left_ne_zero_of_mul hLnz
  have hL : symmetricSquareL g s ≠ 0 := right_ne_zero_of_mul hLnz
  have heq : (symmetricSquareL g s)⁻¹ = riemannZeta s * (riemannZeta s *
      symmetricSquareL g s)⁻¹ := by
    field_simp
  have : ‖(symmetricSquareL g s)⁻¹‖ ≤ Cz * CR * Real.log (3 + |s.im|) ^ 2 := by
    rw [heq, norm_mul]
    calc ‖riemannZeta s‖ * ‖(riemannZeta s * symmetricSquareL g s)⁻¹‖
        ≤ (Cz * Real.log |s.im|) * (CR * Real.log (3 + |s.im|)) :=
          mul_le_mul hzb hRb (norm_nonneg _) (by positivity)
      _ ≤ (Cz * Real.log (3 + |s.im|)) * (CR * Real.log (3 + |s.im|)) := by
          gcongr
      _ = Cz * CR * Real.log (3 + |s.im|) ^ 2 := by ring
  linarith

/-- Polynomial growth of the Hecke eigenvalues, from the absolute convergence of `L(2, f)`. -/
private theorem abs_normalizedHeckeCoeff_le_mul_sq (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, |normalizedHeckeCoeff f n| ≤ A * (n : ℝ) ^ 2 := by
  obtain ⟨hs, -⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP f 2 (by norm_num)
  refine ⟨∑' n : ℕ, ‖((normalizedHeckeCoeff f n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 : ℂ))‖,
    tsum_nonneg fun _ => norm_nonneg _, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedHeckeCoeff]
  have hle := hs.le_tsum n (fun _ _ => norm_nonneg _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm : ‖((normalizedHeckeCoeff f n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 : ℂ))‖ =
      |normalizedHeckeCoeff f n| * ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp only [Complex.neg_re, Complex.re_ofNat]
    rw [Real.rpow_neg hn0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hnorm] at hle
  have h2 : 0 < (n : ℝ) ^ 2 := by positivity
  calc |normalizedHeckeCoeff f n| = |normalizedHeckeCoeff f n| * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hle h2.le

private theorem norm_natCast_cpow_half_sub (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ = (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  congr 1
  simp

private theorem one_le_natCast_rpow_half (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- A bound `‖P^V_f(m; U, s)‖ ≤ 12 A (4U)^2 U` from `|λ_f(n)| ≤ A n²`. -/
private theorem norm_liPolynomial_companion_le (g f : HolomorphicNewform) (m : ℤ) {A : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ n : ℕ, |normalizedHeckeCoeff f n| ≤ A * (n : ℝ) ^ 2) {U : ℝ} (hU : 0 ≤ U) (s : ℝ) :
    ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) m U s‖ ≤ 192 * A * U ^ 3 := by
  unfold liPolynomial
  have hcard : ((Finset.Icc 1 ⌊4 * U⌋₊).card : ℝ) ≤ 4 * U := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * U⌋₊, 3 * A * (4 * U) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
        have hnU : (n : ℝ) ≤ 4 * U := (Nat.cast_le.2 hn2).trans (Nat.floor_le (by positivity))
        split_ifs
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCompanionCutoff_nonneg _)]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hc : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I)‖ ≤ 1 := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
            apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
            simp
          have hq := norm_quadraticCharacter_le_one m (n : ℤ)
          have hl := hA n
          have hV := liCompanionCutoff_le_three ((n : ℝ) / U)
          have hn2' : (n : ℝ) ^ 2 ≤ (4 * U) ^ 2 := pow_le_pow_left₀ hn0.le hnU 2
          calc |normalizedHeckeCoeff f n| * ‖quadraticCharacter m (n : ℤ)‖ *
                ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I)‖ * liCompanionCutoff ((n : ℝ) / U)
              ≤ (A * (4 * U) ^ 2) * 1 * 1 * 3 := by
                gcongr
                · exact liCompanionCutoff_nonneg _
                · exact hl.trans (mul_le_mul_of_nonneg_left hn2' hA0)
            _ = 3 * A * (4 * U) ^ 2 := by ring
        · rw [norm_zero]; positivity
    _ = ((Finset.Icc 1 ⌊4 * U⌋₊).card : ℝ) * (3 * A * (4 * U) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * U) * (3 * A * (4 * U) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 192 * A * U ^ 3 := by ring

/-- The estimate for one fixed form `f`, with the block constant `C` of its weight. -/
theorem norm_liDualSeries_le (hRP : RamanujanPetersson) (g f : HolomorphicNewform) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hb : ∀ (t X U c : ℝ), 0 < X → 0 < U → -1 < c →
      ∀ (S : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ S, 0 < n) →
        ‖∑ n ∈ S, a n * (liCutoff ((n : ℝ) / U) : ℂ) * liDualKernel (weight f) t (X * n) c‖ ≤
          C * dualLengthEnvelope (X * U / (1 + |t|) ^ 2) *
            ∫ u : ℝ, ‖∑ n ∈ S, a n * (liCompanionCutoff ((n : ℝ) / U) : ℂ) *
              (n : ℂ) ^ (-((u : ℂ) * Complex.I))‖ / (1 + |u|) ^ 8)
    (e : ℤ) (E N t : ℝ) (hE : 0 < E) (hN : 0 < N) (hEe : E ≤ |(e : ℝ)|) (heE : |(e : ℝ)| < 2 * E)
    (a : ℕ) (ha : 1 ≤ a) (b : ℕ) (hb1 : 1 ≤ b) (c : ℝ) (hc : 1 < c) :
    ‖∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
        ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
            (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
          liDualKernel (weight f) t
            (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
              ((a : ℝ) * (level f : ℝ) * (e : ℝ) ^ 2)) c
      else 0‖ ≤
      (256 * C) * ∑' j : ℕ, dualLengthEnvelope ((2 : ℝ) ^ j / dualNumeratorScale a b f E N t) *
        ∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
          (u - t)‖ / (1 + |u|) ^ 8 := by
  have hk : 2 ≤ weight f := f.two_le_k
  obtain ⟨A, hA0, hA⟩ := abs_normalizedHeckeCoeff_le_mul_sq hRP f
  obtain ⟨C₄, hC₄, hb4⟩ := exists_norm_liDualKernel_le (weight f) hk
  have he0 : (e : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hEe; linarith
  have hq : (0 : ℝ) < level f := by
    have := f.one_le_q
    unfold level
    exact_mod_cast this
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  set X : ℝ := 4 * Real.pi ^ 2 * (b : ℝ) * N / ((a : ℝ) * (level f : ℝ) * (e : ℝ) ^ 2) with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  set K : ℝ := dualNumeratorScale a b f E N t with hK
  have hK0 : 0 < K := by rw [hK]; unfold dualNumeratorScale; positivity
  set coef : ℕ → ℂ := fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) *
    quadraticCharacter e (n : ℤ) / (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) with hcoef
  set T : ℕ → ℂ := fun n => if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        liDualKernel (weight f) t
          (4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
            ((a : ℝ) * (level f : ℝ) * (e : ℝ) ^ 2)) c
    else 0 with hT
  have harg : ∀ n : ℕ, 4 * Real.pi ^ 2 * (b : ℝ) * (n : ℝ) * N /
      ((a : ℝ) * (level f : ℝ) * (e : ℝ) ^ 2) = X * n := fun n => by
    rw [hX]; field_simp
  have hTeq : ∀ n, T n = if 1 ≤ n ∧ Nat.Coprime n (badProduct g) then
      coef n * liDualKernel (weight f) t (X * n) c else 0 := fun n => by
    simp only [hT, hcoef, harg]
  have hcoefb : ∀ n, 1 ≤ n → ‖coef n‖ ≤ A * (n : ℝ) ^ 2 := fun n hn => by
    simp only [hcoef]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_natCast_cpow_half_sub n hn t]
    have h1 := one_le_natCast_rpow_half n hn
    have hq' := norm_quadraticCharacter_le_one e (n : ℤ)
    rw [div_le_iff₀ (by linarith)]
    calc |normalizedHeckeCoeff f n| * ‖quadraticCharacter e (n : ℤ)‖ ≤ A * (n : ℝ) ^ 2 * 1 :=
          mul_le_mul (hA n) hq' (norm_nonneg _) (by positivity)
      _ ≤ A * (n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  -- summability of the dual series
  have hT0 : T 0 = 0 := by simp [hT]
  have hTsum : Summable T := by
    refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left
      (A * C₄ * X ^ (-(4 : ℝ)) * (1 + |t|) ^ 8)) fun n => ?_
    rw [hTeq]
    split_ifs with h
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast h.1
      rw [norm_mul]
      have h1 := hcoefb n h.1
      have h2 := hb4 t (X * n) c (mul_pos hX0 hn0) (by linarith)
      rw [Real.mul_rpow hX0.le hn0.le, Real.rpow_neg hn0.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      calc ‖coef n‖ * ‖liDualKernel (weight f) t (X * n) c‖
          ≤ (A * (n : ℝ) ^ 2) * (C₄ * (X ^ (-((4 : ℕ) : ℝ)) * ((n : ℝ) ^ 4)⁻¹) * (1 + |t|) ^ 8) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = A * C₄ * X ^ (-(4 : ℝ)) * (1 + |t|) ^ 8 * ((n : ℝ) ^ 2)⁻¹ := by
            push_cast
            field_simp
    · rw [norm_zero]
      positivity
  rw [liCutoff_dyadic_tsum hTsum hT0]
  -- each dyadic block is a finite block
  set S : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊4 * (2 : ℝ) ^ j⌋₊).filter (fun n => Nat.Coprime n (badProduct g)) with hS
  have hSpos : ∀ j, ∀ n ∈ S j, 0 < n := fun j n hn => by
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  have hblock : ∀ j : ℕ, (∑' n : ℕ, T n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ)) =
      ∑ n ∈ S j, coef n * (liCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) *
        liDualKernel (weight f) t (X * n) c := by
    intro j
    rw [tsum_eq_sum (s := S j)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [hTeq, ite_eq_left ⟨hn.1.1, hn.2⟩]
      ring
    · intro n hn
      rw [hTeq]
      split_ifs with h
      · have hlarge : ⌊4 * (2 : ℝ) ^ j⌋₊ < n := by
          by_contra hle
          apply hn
          simp only [hS, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨h.1, by omega⟩, h.2⟩
        have hnr : 4 * (2 : ℝ) ^ j < n := (Nat.floor_lt (by positivity)).1 hlarge
        have hz : liCutoff ((n : ℝ) / (2 : ℝ) ^ j) = 0 :=
          liCutoff_eq_zero_of_ge ((le_div_iff₀ (by positivity)).2 (by linarith))
        rw [hz, Complex.ofReal_zero, mul_zero]
      · rw [zero_mul]
  -- the polynomial identification
  have hpoly : ∀ (j : ℕ) (u : ℝ), ∑ n ∈ S j, coef n *
      (liCompanionCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * (n : ℂ) ^ (-((u : ℂ) * Complex.I)) =
      liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j) (u - t) := by
    intro j u
    unfold liPolynomial
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with h
    · have hn1 := (Finset.mem_Icc.1 hn).1
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [hcoef]
      rw [div_eq_mul_inv, ← Complex.cpow_neg]
      have hexp : (n : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
          (n : ℂ) ^ (-((u : ℂ) * Complex.I)) =
          (n : ℂ) ^ (-(1 / 2 : ℂ) - ((u - t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ hn0]
        congr 1
        push_cast
        ring
      calc ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) *
            (n : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
            (liCompanionCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * (n : ℂ) ^ (-((u : ℂ) * Complex.I))
          = ((normalizedHeckeCoeff f n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) *
            ((n : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) *
              (n : ℂ) ^ (-((u : ℂ) * Complex.I))) *
            (liCompanionCutoff ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) := by ring
        _ = _ := by rw [hexp]
    · rfl
  -- the envelope comparison
  have henv : ∀ j : ℕ, dualLengthEnvelope (X * (2 : ℝ) ^ j / (1 + |t|) ^ 2) ≤
      256 * dualLengthEnvelope ((2 : ℝ) ^ j / K) := by
    intro j
    have hE2 : E ^ 2 ≤ (e : ℝ) ^ 2 := by
      rw [← sq_abs (e : ℝ)]
      exact pow_le_pow_left₀ hE.le hEe 2
    have he2 : (e : ℝ) ^ 2 < 4 * E ^ 2 := by
      rw [← sq_abs (e : ℝ)]
      nlinarith [abs_nonneg (e : ℝ)]
    have he2p : 0 < (e : ℝ) ^ 2 := by positivity
    have hl1 : 1 / 4 ≤ E ^ 2 / (e : ℝ) ^ 2 := by
      rw [le_div_iff₀ he2p]
      linarith
    have hl : E ^ 2 / (e : ℝ) ^ 2 ≤ 1 := (div_le_one he2p).2 hE2
    have heq : X * (2 : ℝ) ^ j / (1 + |t|) ^ 2 = E ^ 2 / (e : ℝ) ^ 2 * ((2 : ℝ) ^ j / K) := by
      rw [hX, hK]
      unfold dualNumeratorScale
      field_simp
    rw [heq]
    exact dualLengthEnvelope_mul_le (by positivity) hl1 hl
  -- integrability of the polynomial majorants and the final comparison
  set J8 : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 8)⁻¹ with hJ8
  have hI : ∀ j : ℕ, (∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e
      ((2 : ℝ) ^ j) (u - t)‖ / (1 + |u|) ^ 8) ≤ 192 * A * ((2 : ℝ) ^ j) ^ 3 * J8 := by
    intro j
    have hint : Integrable (fun u : ℝ => 192 * A * ((2 : ℝ) ^ j) ^ 3 * ((1 + |u|) ^ 8)⁻¹) :=
      (integrable_inv_one_add_abs_pow (n := 8) (by norm_num)).const_mul _
    have h := integral_mono_of_nonneg (f := fun u : ℝ => ‖liPolynomial g f
      (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j) (u - t)‖ / (1 + |u|) ^ 8)
      (Filter.Eventually.of_forall fun u => by positivity) hint
      (Filter.Eventually.of_forall fun u => by
        change ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j) (u - t)‖ /
          (1 + |u|) ^ 8 ≤ 192 * A * ((2 : ℝ) ^ j) ^ 3 * ((1 + |u|) ^ 8)⁻¹
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (norm_liPolynomial_companion_le g f e hA0 hA
            (by positivity) _)
          (by positivity))
    rwa [integral_const_mul] at h
  have hJ80 : 0 ≤ J8 := integral_nonneg fun u => by positivity
  have hRsum : Summable (fun j : ℕ => dualLengthEnvelope ((2 : ℝ) ^ j / K) *
      ∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
        (u - t)‖ / (1 + |u|) ^ 8) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (dualLengthEnvelope_nonneg _)
      (integral_nonneg fun u => by positivity)) (fun j => ?_)
      ((dualLengthEnvelope_dyadic_summable hK0).mul_left (192 * A * J8))
    calc _ ≤ dualLengthEnvelope ((2 : ℝ) ^ j / K) * (192 * A * ((2 : ℝ) ^ j) ^ 3 * J8) :=
          mul_le_mul_of_nonneg_left (hI j) (dualLengthEnvelope_nonneg _)
      _ = 192 * A * J8 * (dualLengthEnvelope ((2 : ℝ) ^ j / K) * ((2 : ℝ) ^ j) ^ 3) := by ring
  have hLsum := liCutoff_dyadic_norm_summable hTsum hT0
  refine (norm_tsum_le_tsum_norm hLsum).trans ?_
  rw [← tsum_mul_left]
  refine hLsum.tsum_le_tsum (fun j => ?_) (hRsum.mul_left _)
  rw [hblock j]
  refine (hb t X ((2 : ℝ) ^ j) c hX0 (by positivity) (by linarith) (S j) coef (hSpos j)).trans ?_
  simp only [hpoly]
  have hIn : 0 ≤ ∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e
      ((2 : ℝ) ^ j) (u - t)‖ / (1 + |u|) ^ 8 := integral_nonneg fun u => by positivity
  calc C * dualLengthEnvelope (X * (2 : ℝ) ^ j / (1 + |t|) ^ 2) *
        ∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
          (u - t)‖ / (1 + |u|) ^ 8
      ≤ C * (256 * dualLengthEnvelope ((2 : ℝ) ^ j / K)) *
        ∫ u : ℝ, ‖liPolynomial g f (fun x => (liCompanionCutoff x : ℂ)) e ((2 : ℝ) ^ j)
          (u - t)‖ / (1 + |u|) ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (henv j) hC0) hIn
    _ = _ := by ring




end AnalyticRankExpDecay
