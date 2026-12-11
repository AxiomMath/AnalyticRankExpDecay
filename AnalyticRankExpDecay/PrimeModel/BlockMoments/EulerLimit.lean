module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

import AnalyticRankExpDecay.PrimeModel.BlockMoments.EulerFactors
import AnalyticRankExpDecay.PrimeModel.BlockMoments.LocalRatio
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block moments: the Euler-product limit

At a fixed point `s` with `Re s > 1/2`, the finite Euler products `L_{ℋ(T)}(s, ξ)` over the prime
prefix `ℋ(T)` converge to the model `L`-function `L(s, f; ξ)` in every `L^r` of the prime
model. The `L²` and `L^r` distances of a finite Euler tail from `1` are bounded by the moments
of `EulerFactors`, so the prefix products are Cauchy in `L^r` (`prefixEuler_cauchy`). They converge
almost surely, by the martingale convergence theorem for the coordinate series of the logarithm,
and Fatou's lemma for `eLpNorm` turns the Cauchy bound into the `L^r` convergence.

## Main results

* `prefixEuler_tendsto_modelL`: `‖L_{ℋ(T)}(s, ξ) - L(s, f; ξ)‖_{L^r(ℙ_ν)} → 0` as `T → ∞`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Distance of finite Euler tails from `1` -/

/-- The `L²` distance of a finite Euler tail from `1`. -/
private lemma integral_norm_prod_sub_one_sq_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s : ℂ} (hs : 1 / 2 < s.re) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) :
    ∫ ω, ‖∏ p ∈ H, eulerFac f s p (decodePrimeState ω p) - 1‖ ^ (2 : ℝ)
        ∂(primeModelMeasure nu S eta hnu heta) ≤
      Real.exp (16 * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) +
        2 * Real.exp (112 * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) - 3 := by
  set μ := primeModelMeasure nu S eta hnu heta
  set X : (ℕ → Fin 3) → ℂ := fun ω => ∏ p ∈ H, eulerFac f s p (decodePrimeState ω p) with hX
  set τ := ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))
  have hXm : Measurable X := measurable_prod_eulerFac f s H
  have hXb : ∀ ω, ‖X ω‖ ≤ 16 ^ H.card :=
    norm_prod_eulerFac_le hRP f hs H (fun p hp => (hH p hp).1)
  have hXi : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable _
    (Filter.Eventually.of_forall hXb)
  have hpt : ∀ ω, ‖X ω - 1‖ ^ (2 : ℝ) = ‖X ω‖ ^ (2 : ℝ) - 2 * (X ω).re + 1 := by
    intro ω
    rw [Real.rpow_two, Real.rpow_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  have hsq_i : Integrable (fun ω => ‖X ω‖ ^ (2 : ℝ)) μ :=
    Integrable.of_bound (hXm.norm.pow_const _).aestronglyMeasurable ((16 ^ H.card) ^ (2 : ℝ))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hXb ω) (by norm_num))
  have hre_i : Integrable (fun ω => (X ω).re) μ := hXi.re
  calc ∫ ω, ‖X ω - 1‖ ^ (2 : ℝ) ∂μ
      = ∫ ω, (‖X ω‖ ^ (2 : ℝ) - 2 * (X ω).re + 1) ∂μ := by
        congr 1; funext ω; exact hpt ω
    _ = (∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) - 2 * (∫ ω, X ω ∂μ).re + 1 := by
        rw [integral_add (f := fun ω => ‖X ω‖ ^ (2 : ℝ) - 2 * (X ω).re) (g := fun _ => (1 : ℝ))
          (hsq_i.sub (hre_i.const_mul 2)) (integrable_const 1),
          integral_sub (f := fun ω => ‖X ω‖ ^ (2 : ℝ)) (g := fun ω => 2 * (X ω).re)
            hsq_i (hre_i.const_mul 2), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        have hre : ∫ ω, (X ω).re ∂μ = (∫ ω, X ω ∂μ).re := integral_re hXi
        rw [hre]
    _ ≤ Real.exp (16 * τ) + 2 * Real.exp (112 * τ) - 3 := by
        have h1 : ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ ≤ Real.exp (16 * τ) := by
          have := integral_prod_norm_rpow_le hRP f hs nu S eta hnu heta H hH (q := 2)
            (by norm_num)
          calc ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ ≤ Real.exp ((2 * 2 ^ 2 + 4 * 2) * τ) := this
            _ = Real.exp (16 * τ) := by norm_num
        have h2 := integral_prod_sub_one_le hRP f hs nu S eta hnu heta H hH
        have h3 : 1 - ‖(∫ ω, X ω ∂μ) - 1‖ ≤ (∫ ω, X ω ∂μ).re := by
          have := Complex.re_le_norm (1 - ∫ ω, X ω ∂μ)
          rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at this
          linarith
        linarith

/-- The `L^r` distance of a finite Euler tail from `1`, for `r ≥ 1`. -/
private lemma integral_norm_prod_sub_one_rpow_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s : ℂ} (hs : 1 / 2 < s.re) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) {r : ℝ} (hr : 1 ≤ r) {l : ℝ} (hl : 0 < l) :
    ∫ ω, ‖∏ p ∈ H, eulerFac f s p (decodePrimeState ω p) - 1‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta) ≤
      (l * (Real.exp (16 * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) +
          2 * Real.exp (112 * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) - 3) +
        2 ^ (2 * r - 2) * (Real.exp ((2 * (2 * r - 2) ^ 2 + 4 * (2 * r - 2)) *
          ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) + 1) / l) / 2 := by
  set μ := primeModelMeasure nu S eta hnu heta
  set X : (ℕ → Fin 3) → ℂ := fun ω => ∏ p ∈ H, eulerFac f s p (decodePrimeState ω p) with hX
  have hXm : Measurable X := measurable_prod_eulerFac f s H
  have hXb : ∀ ω, ‖X ω‖ ≤ 16 ^ H.card :=
    norm_prod_eulerFac_le hRP f hs H (fun p hp => (hH p hp).1)
  set B : ℝ := 16 ^ H.card + 1
  have hYb : ∀ ω, ‖X ω - 1‖ ≤ B := fun ω =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hXb ω])
  have hq : 0 ≤ 2 * r - 2 := by linarith
  have bdd_int : ∀ (g : (ℕ → Fin 3) → ℝ), Measurable g → (∀ ω, |g ω| ≤ B ^ r + B ^ (2 : ℝ) +
      B ^ (2 * r - 2) + (16 ^ H.card) ^ (2 * r - 2)) → Integrable g μ := by
    intro g hg hb
    exact Integrable.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω)
  have hB0 : 0 ≤ B := by positivity
  have hnn : ∀ ω (q : ℝ), 0 ≤ q → ‖X ω - 1‖ ^ q ≤ B ^ q := fun ω q hq =>
    Real.rpow_le_rpow (norm_nonneg _) (hYb ω) hq
  have hpos : ∀ ω (q : ℝ), 0 ≤ ‖X ω - 1‖ ^ q := fun ω q => Real.rpow_nonneg (norm_nonneg _) _
  have hmeas : ∀ q : ℝ, Measurable (fun ω => ‖X ω - 1‖ ^ q) := fun q =>
    ((hXm.sub measurable_const).norm.pow_const q)
  have hBr : 0 ≤ B ^ r := by positivity
  have hB2 : 0 ≤ B ^ (2 : ℝ) := by positivity
  have hBq : 0 ≤ B ^ (2 * r - 2) := by positivity
  have h16 : 0 ≤ ((16 : ℝ) ^ H.card) ^ (2 * r - 2) := by positivity
  have iR := bdd_int _ (hmeas r) fun ω => by
    rw [abs_of_nonneg (hpos ω r)]; linarith [hnn ω r (by linarith)]
  have i2 := bdd_int _ (hmeas 2) fun ω => by
    rw [abs_of_nonneg (hpos ω 2)]; linarith [hnn ω 2 (by norm_num)]
  have iQ := bdd_int _ (hmeas (2 * r - 2)) fun ω => by
    rw [abs_of_nonneg (hpos ω _)]; linarith [hnn ω (2 * r - 2) hq]
  have iXq : Integrable (fun ω => ‖X ω‖ ^ (2 * r - 2)) μ := bdd_int _ (hXm.norm.pow_const _)
    fun ω => by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have := Real.rpow_le_rpow (norm_nonneg _) (hXb ω) hq
      linarith
  -- pointwise AM-GM
  have hpt : ∀ ω, ‖X ω - 1‖ ^ r ≤
      (l * ‖X ω - 1‖ ^ (2 : ℝ) + ‖X ω - 1‖ ^ (2 * r - 2) / l) / 2 := by
    intro ω
    have := rpow_le_amgm (norm_nonneg (X ω - 1)) hr hl
    rwa [← Real.rpow_two] at this
  -- the high moment
  have hptq : ∀ ω, ‖X ω - 1‖ ^ (2 * r - 2) ≤ 2 ^ (2 * r - 2) * (‖X ω‖ ^ (2 * r - 2) + 1) := by
    intro ω
    have hm : ‖X ω - 1‖ ≤ 2 * max ‖X ω‖ 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [le_max_left ‖X ω‖ 1, le_max_right ‖X ω‖ 1]
    refine (Real.rpow_le_rpow (norm_nonneg _) hm hq).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total ‖X ω‖ 1 with h | h
    · rw [max_eq_right h, Real.one_rpow]
      linarith [Real.rpow_nonneg (norm_nonneg (X ω)) (2 * r - 2)]
    · rw [max_eq_left h]; linarith
  have hQ : ∫ ω, ‖X ω - 1‖ ^ (2 * r - 2) ∂μ ≤
      2 ^ (2 * r - 2) * (Real.exp ((2 * (2 * r - 2) ^ 2 + 4 * (2 * r - 2)) *
          ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) + 1) := by
    refine (integral_mono iQ (g := fun ω => 2 ^ (2 * r - 2) * (‖X ω‖ ^ (2 * r - 2) + 1))
      ((iXq.add (integrable_const 1)).const_mul _) hptq).trans ?_
    rw [integral_const_mul, integral_add (f := fun ω => ‖X ω‖ ^ (2 * r - 2))
      (g := fun _ => (1 : ℝ)) iXq (integrable_const 1), integral_const,
      probReal_univ, one_smul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := integral_prod_norm_rpow_le hRP f hs nu S eta hnu heta H hH hq
    linarith
  have h2 := integral_norm_prod_sub_one_sq_le hRP f hs nu S eta hnu heta H hH
  calc ∫ ω, ‖X ω - 1‖ ^ r ∂μ
      ≤ ∫ ω, (l * ‖X ω - 1‖ ^ (2 : ℝ) + ‖X ω - 1‖ ^ (2 * r - 2) / l) / 2 ∂μ :=
        integral_mono iR
          (g := fun ω => (l * ‖X ω - 1‖ ^ (2 : ℝ) + ‖X ω - 1‖ ^ (2 * r - 2) / l) / 2)
          (((i2.const_mul l).add (iQ.div_const l)).div_const 2) hpt
    _ = (l * ∫ ω, ‖X ω - 1‖ ^ (2 : ℝ) ∂μ + (∫ ω, ‖X ω - 1‖ ^ (2 * r - 2) ∂μ) / l) / 2 := by
        rw [integral_div, integral_add (f := fun ω => l * ‖X ω - 1‖ ^ (2 : ℝ))
          (g := fun ω => ‖X ω - 1‖ ^ (2 * r - 2) / l) (i2.const_mul l) (iQ.div_const l),
          integral_const_mul, integral_div]
    _ ≤ _ := by
        have hl' : 0 < 1 / l := by positivity
        have := mul_le_mul_of_nonneg_left h2 hl.le
        have := div_le_div_of_nonneg_right hQ hl.le
        linarith

private lemma mem_goodPrimePrefix_nat {S : Finset ℕ} {T p : ℕ} :
    p ∈ goodPrimePrefix S (T : ℝ) ↔ 2 ≤ p ∧ p ≤ T ∧ p.Prime ∧ p ∉ S := by
  simp [goodPrimePrefix, Nat.floor_natCast, and_assoc]

private lemma prefixEuler_eq_prod (f : HolomorphicNewform) (S : Finset ℕ) (eta xi : ℕ → ℂ)
    (T : ℕ) (s : ℂ) : prefixEuler f S eta xi (T : ℝ) s =
      fixedEulerFactor f S eta s * ∏ p ∈ goodPrimePrefix S (T : ℝ), eulerFac f s p (xi p) := rfl

/-- The sum of `p^{-2σ}` over a finite set of integers `> T` is at most the tail. -/
private lemma sum_le_tail {g : ℕ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) (T : ℕ)
    (D : Finset ℕ) (hD : ∀ p ∈ D, T < p) :
    ∑ p ∈ D, g p ≤ ∑' k, g (k + (T + 1)) := by
  have hinj : Set.InjOn (fun p => p - (T + 1)) D := by
    intro a ha b hb h
    have := hD a ha; have := hD b hb
    simp only at h
    omega
  have e : ∑ p ∈ D, g p = ∑ k ∈ D.image (fun p => p - (T + 1)), g (k + (T + 1)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := hD p hp
    congr 1; omega
  rw [e]
  exact ((summable_nat_add_iff (T + 1)).mpr hg).sum_le_tsum _ (fun k _ => hg0 _)

/-- Uniform Cauchy bound for the prefix Euler products in `L^r`. -/
private lemma prefixEuler_cauchy (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) {r : ℝ} (hr : 1 ≤ r) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ T T' : ℕ, T ≤ T' →
      ∫ ω, ‖prefixEuler f S eta (decodePrimeState ω) (T' : ℝ) s -
          prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta) ≤ δ T := by
  set μ := primeModelMeasure nu S eta hnu heta
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-(2 * s.re)) with hgdef
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hg0 : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set K := ∑' n, g n
  set tail : ℕ → ℝ := fun T => ∑' k, g (k + (T + 1))
  have htail0 : ∀ T, 0 ≤ tail T := fun T => tsum_nonneg fun k => hg0 _
  have htail : Tendsto tail atTop (𝓝 0) :=
    (tendsto_sum_nat_add g).comp (tendsto_add_atTop_nat 1)
  set cr := 2 * r ^ 2 + 4 * r
  set cq := 2 * (2 * r - 2) ^ 2 + 4 * (2 * r - 2)
  have hcq : 0 ≤ cq := by
    have : 0 ≤ 2 * r - 2 := by linarith
    positivity
  set B₀ := 2 ^ (2 * r - 2) * (Real.exp (cq * K) + 1)
  have hB₀ : 0 ≤ B₀ := by positivity
  set Lf := ‖fixedEulerFactor f S eta s‖
  set η : ℝ → ℝ := fun τ => Real.exp (16 * τ) + 2 * Real.exp (112 * τ) - 3
  have hη0 : ∀ τ, 0 ≤ τ → 0 ≤ η τ := by
    intro τ hτ
    have h1 := Real.one_le_exp (by positivity : 0 ≤ 16 * τ)
    have h2 := Real.one_le_exp (by positivity : 0 ≤ 112 * τ)
    simp only [η]; linarith
  have hηmono : ∀ a b, a ≤ b → η a ≤ η b := by
    intro a b hab
    simp only [η]
    have h1 := Real.exp_le_exp.mpr (by linarith : 16 * a ≤ 16 * b)
    have h2 := Real.exp_le_exp.mpr (by linarith : 112 * a ≤ 112 * b)
    linarith
  set ε : ℕ → ℝ := fun T => Real.sqrt (η (tail T) + 1 / ((T : ℝ) + 1))
  have hεpos : ∀ T, 0 < ε T := fun T => Real.sqrt_pos.mpr (by
    have := hη0 _ (htail0 T); positivity)
  refine ⟨fun T => Lf ^ r * Real.exp (cr * K) * ((1 + B₀) * ε T / 2), ?_, ?_⟩
  · -- the bound tends to zero
    have hηc : Continuous η := by simp only [η]; fun_prop
    have h1 : Tendsto (fun T => η (tail T)) atTop (𝓝 (η 0)) := (hηc.tendsto 0).comp htail
    have hη00 : η 0 = 0 := by simp only [η]; norm_num
    rw [hη00] at h1
    have h2 : Tendsto (fun T : ℕ => η (tail T) + 1 / ((T : ℝ) + 1)) atTop (𝓝 (0 + 0)) :=
      h1.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h2
    have h3 : Tendsto ε atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h2
      rwa [Real.sqrt_zero] at this
    have h4 := ((h3.const_mul (1 + B₀)).div_const 2).const_mul (Lf ^ r * Real.exp (cr * K))
    simpa using h4
  · intro T T' hTT'
    set P := goodPrimePrefix S (T : ℝ)
    set P' := goodPrimePrefix S (T' : ℝ)
    have hsub : P ⊆ P' := by
      intro p hp
      rw [mem_goodPrimePrefix_nat] at hp ⊢
      exact ⟨hp.1, hp.2.1.trans hTT', hp.2.2⟩
    set D := P' \ P
    have hDgt : ∀ p ∈ D, T < p := by
      intro p hp
      rw [Finset.mem_sdiff, mem_goodPrimePrefix_nat, mem_goodPrimePrefix_nat] at hp
      by_contra h
      exact hp.2 ⟨hp.1.1, by omega, hp.1.2.2⟩
    have hPgood : ∀ p ∈ P, Nat.Prime p ∧ p ∉ S := fun p hp =>
      (mem_goodPrimePrefix_nat.mp hp).2.2
    have hDgood : ∀ p ∈ D, Nat.Prime p ∧ p ∉ S := fun p hp =>
      (mem_goodPrimePrefix_nat.mp (Finset.mem_sdiff.mp hp).1).2.2
    set A : (ℕ → ℂ) → ℂ := fun ξ => fixedEulerFactor f S eta s * ∏ p ∈ P, eulerFac f s p (ξ p)
    set B : (ℕ → ℂ) → ℂ := fun ξ => ∏ p ∈ D, eulerFac f s p (ξ p) - 1
    have hAB : ∀ ξ, prefixEuler f S eta ξ (T' : ℝ) s - prefixEuler f S eta ξ (T : ℝ) s =
        (A * B) ξ := by
      intro ξ
      simp only [Pi.mul_apply, A, B, prefixEuler_eq_prod]
      rw [← Finset.prod_sdiff hsub]
      ring
    have hAm : Measurable (fun ω => A (decodePrimeState ω)) :=
      (measurable_prod_eulerFac f s P).const_mul _
    have hBm : Measurable (fun ω => B (decodePrimeState ω)) :=
      (measurable_prod_eulerFac f s D).sub_const _
    have hAdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ {p : ℕ | p ≤ T}, ξ p = ξ' p) → A ξ = A ξ' := by
      intro ξ ξ' h
      simp only [A]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [h p (mem_goodPrimePrefix_nat.mp hp).2.1]
    have hBdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∉ {p : ℕ | p ≤ T}, ξ p = ξ' p) → B ξ = B ξ' := by
      intro ξ ξ' h
      simp only [B]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [h p (by simp only [Set.mem_ofPred_eq, not_le]; exact hDgt p hp)]
    have hsplit := modelNorm_integral_mul_eq_of_dependsOn (nu := nu) (S := S) (eta := eta)
      (hnu := hnu) (heta := heta) {p : ℕ | p ≤ T} hAm hBm hAdep hBdep r
    have hfun : (fun ω => ‖prefixEuler f S eta (decodePrimeState ω) (T' : ℝ) s -
        prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s‖ ^ r) =
        fun ω => ‖(A * B) (decodePrimeState ω)‖ ^ r := by
      funext ω; rw [hAB]
    rw [hfun, hsplit]
    -- the initial product
    have hA : ∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂μ ≤ Lf ^ r * Real.exp (cr * K) := by
      have e : (fun ω => ‖A (decodePrimeState ω)‖ ^ r) = fun ω => Lf ^ r *
          ‖∏ p ∈ P, eulerFac f s p (decodePrimeState ω p)‖ ^ r := by
        funext ω
        simp only [A, norm_mul]
        exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      rw [e, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (integral_prod_norm_rpow_le hRP f hs nu S eta hnu heta P hPgood
        (by linarith)).trans (Real.exp_le_exp.mpr ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hg.sum_le_tsum _ (fun n _ => hg0 n)
    -- the tail
    have hτD : ∑ p ∈ D, (p : ℝ) ^ (-(2 * s.re)) ≤ tail T := sum_le_tail hg hg0 T D hDgt
    have hτK : ∑ p ∈ D, (p : ℝ) ^ (-(2 * s.re)) ≤ K := hg.sum_le_tsum _ (fun n _ => hg0 n)
    have hB : ∫ ω, ‖B (decodePrimeState ω)‖ ^ r ∂μ ≤ (1 + B₀) * ε T / 2 := by
      have hl : 0 < 1 / ε T := by have := hεpos T; positivity
      have h := integral_norm_prod_sub_one_rpow_le hRP f hs nu S eta hnu heta D hDgood hr hl
      refine h.trans ?_
      set τ := ∑ p ∈ D, (p : ℝ) ^ (-(2 * s.re))
      have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun p _ => hg0 p
      have hητ : η τ ≤ ε T ^ 2 := by
        rw [Real.sq_sqrt (by have := hη0 _ (htail0 T); positivity)]
        have := hηmono _ _ hτD
        have : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) := by positivity
        linarith
      have hB0τ : 2 ^ (2 * r - 2) * (Real.exp (cq * τ) + 1) ≤ B₀ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτK hcq)
        linarith
      have hε := hεpos T
      have e1 : 1 / ε T * η τ ≤ ε T := by
        rw [one_div, inv_mul_le_iff₀ hε]; nlinarith
      have e2 : 2 ^ (2 * r - 2) * (Real.exp (cq * τ) + 1) / (1 / ε T) ≤ B₀ * ε T := by
        rw [div_div_eq_mul_div, div_one]
        exact mul_le_mul_of_nonneg_right hB0τ hε.le
      change (1 / ε T * η τ + 2 ^ (2 * r - 2) * (Real.exp (cq * τ) + 1) / (1 / ε T)) / 2 ≤ _
      linarith
    have hBnn : 0 ≤ ∫ ω, ‖B (decodePrimeState ω)‖ ^ r ∂μ :=
      integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂μ) * ∫ ω, ‖B (decodePrimeState ω)‖ ^ r ∂μ
        ≤ (Lf ^ r * Real.exp (cr * K)) * ∫ ω, ‖B (decodePrimeState ω)‖ ^ r ∂μ :=
          mul_le_mul_of_nonneg_right hA hBnn
      _ ≤ (Lf ^ r * Real.exp (cr * K)) * ((1 + B₀) * ε T / 2) :=
          mul_le_mul_of_nonneg_left hB (by positivity)

/-- The coordinate σ-algebras of the product space. -/
private noncomputable abbrev coordSigma (j : ℕ) : MeasurableSpace (ℕ → Fin 3) :=
  MeasurableSpace.comap (fun ω : ℕ → Fin 3 => ω j) inferInstance

private lemma coordSigma_le (j : ℕ) : coordSigma j ≤ MeasurableSpace.pi :=
  (measurable_pi_apply j).comap_le

/-- The filtration generated by the coordinates `≤ N`. -/
private noncomputable def coordFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin 3)) where
  seq N := ⨆ j ∈ Set.Iic N, coordSigma j
  mono' _ _ h := biSup_mono fun _ hj => le_trans hj h
  le' _ := iSup₂_le fun j _ => coordSigma_le j

private lemma measurable_coord_le {j N : ℕ} (h : j ≤ N) (g : Fin 3 → ℝ) :
    Measurable[coordFiltration N] (fun ω : ℕ → Fin 3 => g (ω j)) := by
  have h1 : Measurable[coordSigma j] (fun ω : ℕ → Fin 3 => ω j) := comap_measurable _
  have h2 : coordSigma j ≤ coordFiltration N :=
    le_iSup₂ (f := fun j (_ : j ∈ Set.Iic N) => coordSigma j) j h
  exact (measurable_of_finite g).comp (h1.mono h2 le_rfl)

open ProbabilityTheory in
/-- Square-summable centred coordinate series converge almost surely. -/
private lemma ae_tendsto_coord_series (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (c : ℕ → ℝ)
    (hc : ∀ n, ¬ (n.Prime ∧ n ∉ S) → c n = 0) (hcs : Summable (fun n => c n ^ 2)) :
    ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta), ∃ l : ℝ,
      Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), c n * (((ω n : ℕ) : ℝ) - 1)) atTop (𝓝 l) := by
  classical
  set μ := primeModelMeasure nu S eta hnu heta
  have hprob := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  set Y : ℕ → (ℕ → Fin 3) → ℝ := fun n ω => c n * (((ω n : ℕ) : ℝ) - 1) with hY
  set F : ℕ → (ℕ → Fin 3) → ℝ := fun N ω => ∑ n ∈ Finset.range (N + 1), Y n ω with hF
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (measurable_of_finite (fun i : Fin 3 => c n * (((i : ℕ) : ℝ) - 1))).comp
      (measurable_pi_apply n)
  have hYb : ∀ n ω, |Y n ω| ≤ |c n| := by
    intro n ω
    simp only [hY, abs_mul]
    have : |(((ω n : ℕ) : ℝ) - 1)| ≤ 1 := by
      have h := (ω n).isLt
      generalize ω n = i at h ⊢
      fin_cases i <;> norm_num
    nlinarith [abs_nonneg (c n)]
  have hYi : ∀ n, Integrable (Y n) μ := fun n =>
    Integrable.of_bound (hYm n).aestronglyMeasurable |c n|
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hYb n ω)
  have hYmean : ∀ n, ∫ ω, Y n ω ∂μ = 0 := by
    intro n
    by_cases hn : n.Prime ∧ n ∉ S
    · have h := integral_single_coordinate nu S eta hnu heta hn.1 hn.2
        (fun i : Fin 3 => c n * (((i : ℕ) : ℝ) - 1))
      simp only [hY]
      rw [h]
      norm_num
    · simp [hY, hc n hn]
  have hFm : ∀ N, Measurable (F N) := fun N => Finset.measurable_sum _ fun n _ => hYm n
  have hFi : ∀ N, Integrable (F N) μ := fun N => integrable_finsetSum _ fun n _ => hYi n
  -- the martingale
  have hmart : Martingale F coordFiltration μ := by
    apply martingale_of_condExp_sub_eq_zero_nat
    · intro N
      refine (Finset.measurable_sum _ fun n hn => ?_).stronglyMeasurable
      exact measurable_coord_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        (fun i : Fin 3 => c n * (((i : ℕ) : ℝ) - 1))
    · exact hFi
    · intro N
      have hdiff : F (N + 1) - F N = Y (N + 1) := by
        funext ω
        simp only [hF, Pi.sub_apply, Finset.sum_range_succ _ (N + 1)]
        ring
      rw [hdiff]
      have hind : iIndep coordSigma μ := by
        have := iIndepFun_infinitePi (P := primeModelCoordinate nu S eta)
          (X := fun _ => (id : Fin 3 → Fin 3)) (fun _ => measurable_id)
        rw [iIndepFun_iff_iIndep] at this
        exact this
      have hI : Indep (⨆ j ∈ ({N + 1} : Set ℕ), coordSigma j)
          (⨆ j ∈ Set.Iic N, coordSigma j) μ :=
        indep_iSup_of_disjoint coordSigma_le hind (by
          rw [Set.disjoint_singleton_left]; simp)
      have hle1 : coordSigma (N + 1) ≤ ⨆ j ∈ ({N + 1} : Set ℕ), coordSigma j :=
        le_iSup₂ (f := fun j (_ : j ∈ ({N + 1} : Set ℕ)) => coordSigma j) (N + 1) rfl
      have hI' : Indep (coordSigma (N + 1)) (coordFiltration N) μ :=
        indep_of_indep_of_le_left hI hle1
      have hYs : StronglyMeasurable[coordSigma (N + 1)] (Y (N + 1)) := by
        have h1 : Measurable[coordSigma (N + 1)] (fun ω : ℕ → Fin 3 => ω (N + 1)) :=
          comap_measurable _
        exact ((measurable_of_finite (fun i : Fin 3 => c (N + 1) * (((i : ℕ) : ℝ) - 1))).comp
          h1).stronglyMeasurable
      have := condExp_indep_eq (coordSigma_le (N + 1)) (coordFiltration.le N) hYs hI'
      rw [hYmean] at this
      exact this
  -- the `L¹` bound
  set C := ∑' n, c n ^ 2
  have hC0 : 0 ≤ C := tsum_nonneg fun n => sq_nonneg _
  have hsq : ∀ N, ∫ ω, F N ω ^ 2 ∂μ ≤ C := by
    intro N
    have hexp : ∀ ω, F N ω ^ 2 = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        Y n ω * Y m ω := by
      intro ω
      simp only [hF, sq, Finset.sum_mul_sum]
    have hint : ∀ n m, Integrable (fun ω => Y n ω * Y m ω) μ := fun n m =>
      Integrable.of_bound ((hYm n).mul (hYm m)).aestronglyMeasurable (|c n| * |c m|)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hYb n ω) (hYb m ω) (abs_nonneg _) (abs_nonneg _))
    have hcross : ∀ n m, n ≠ m → ∫ ω, Y n ω * Y m ω ∂μ = 0 := by
      intro n m hnm
      have hiF := iIndepFun_infinitePi (P := primeModelCoordinate nu S eta)
        (X := fun i (j : Fin 3) => c i * (((j : ℕ) : ℝ) - 1)) (fun _ => measurable_of_finite _)
      have hnmI : IndepFun (Y n) (Y m) μ := hiF.indepFun hnm
      have := hnmI.integral_mul_eq_mul_integral (hYm n).aestronglyMeasurable
        (hYm m).aestronglyMeasurable
      change ∫ ω, (Y n * Y m) ω ∂μ = 0
      rw [this, hYmean n, zero_mul]
    have hdiag : ∀ n, ∫ ω, Y n ω * Y n ω ∂μ ≤ c n ^ 2 := by
      intro n
      calc ∫ ω, Y n ω * Y n ω ∂μ ≤ ∫ _ω, c n ^ 2 ∂μ := by
            apply integral_mono (hint n n) (integrable_const _)
            intro ω
            have := hYb n ω
            nlinarith [abs_nonneg (Y n ω), sq_abs (Y n ω), sq_abs (c n)]
        _ = c n ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    calc ∫ ω, F N ω ^ 2 ∂μ
        = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), ∫ ω, Y n ω * Y m ω ∂μ := by
          simp_rw [hexp]
          rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint n m]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_finsetSum _ fun m _ => hint n m]
      _ = ∑ n ∈ Finset.range (N + 1), ∫ ω, Y n ω * Y n ω ∂μ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_eq_single n (fun m _ hmn => hcross n m (Ne.symm hmn))
            (fun h => absurd hn h)]
      _ ≤ ∑ n ∈ Finset.range (N + 1), c n ^ 2 := Finset.sum_le_sum fun n _ => hdiag n
      _ ≤ C := hcs.sum_le_tsum _ fun n _ => sq_nonneg _
  have hL1 : ∀ N, eLpNorm (F N) 1 μ ≤ ENNReal.ofReal ((1 + C) / 2) := by
    intro N
    rw [eLpNorm_one_eq_lintegral_eNorm (hFm N).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hFi N)]
    apply ENNReal.ofReal_le_ofReal
    set BN := ∑ n ∈ Finset.range (N + 1), |c n|
    have hFb : ∀ ω, |F N ω| ≤ BN := fun ω =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hYb n ω)
    have hsqi : Integrable (fun ω => F N ω ^ 2) μ :=
      Integrable.of_bound ((hFm N).pow_const 2).aestronglyMeasurable (BN ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hFb ω) 2)
    calc ∫ ω, ‖F N ω‖ ∂μ ≤ ∫ ω, (1 + F N ω ^ 2) / 2 ∂μ := by
          apply integral_mono (hFi N).norm (g := fun ω => (1 + F N ω ^ 2) / 2)
            (((integrable_const 1).add hsqi).div_const 2)
          intro ω
          simp only [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|F N ω| - 1), sq_abs (F N ω)]
      _ = (1 + ∫ ω, F N ω ^ 2 ∂μ) / 2 := by
          rw [integral_div, integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => F N ω ^ 2)
            (integrable_const 1) hsqi, integral_const,
            probReal_univ, one_smul]
      _ ≤ (1 + C) / 2 := by linarith [hsq N]
  have hbdd : ⨆ N, eLpNorm (F N) 1 μ < ⊤ :=
    lt_of_le_of_lt (iSup_le hL1) ENNReal.ofReal_lt_top
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω hω
  exact hω

private lemma range_filter_good_eq (S : Finset ℕ) (T : ℕ) :
    (Finset.range (T + 1)).filter (fun n => n.Prime ∧ n ∉ S) = goodPrimePrefix S (T : ℝ) := by
  ext n
  rw [Finset.mem_filter, Finset.mem_range, mem_goodPrimePrefix_nat]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.1.two_le, by omega, h2⟩
  · rintro ⟨_, h2, h3⟩; exact ⟨by omega, h3⟩

/-- Almost-sure convergence of the prefix Euler products. -/
private lemma ae_exists_tendsto_prefixEuler (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s : ℂ} (hs : 1 / 2 < s.re) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta), ∃ l : ℂ,
      Tendsto (fun T : ℕ => prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s) atTop (𝓝 l) := by
  classical
  set good : ℕ → Prop := fun n => n.Prime ∧ n ∉ S
  set z : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  set Lam : ℕ → ℝ := fun n => normalizedHeckeCoeff f n
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-(2 * s.re))
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hg0 : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hzg : ∀ n, good n → ‖z n‖ ≤ 3 / 4 ∧ ‖z n‖ ^ 2 = g n := fun n hn =>
    norm_prime_cpow_le s hs hn.1
  set cRe : ℕ → ℝ := fun n => if good n then Lam n * (z n).re else 0
  set cIm : ℕ → ℝ := fun n => if good n then Lam n * (z n).im else 0
  have hcsq : ∀ (c : ℕ → ℝ), (∀ n, c n ^ 2 ≤ 4 * g n) → Summable (fun n => c n ^ 2) := by
    intro c hc
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg _) hc (hg.mul_left 4)
  have hLam : ∀ n, good n → Lam n ^ 2 ≤ 4 := by
    intro n hn
    have := abs_normalizedHeckeCoeff_prime_le_two hRP f hn.1
    nlinarith [abs_nonneg (Lam n), sq_abs (Lam n)]
  have hRe := ae_tendsto_coord_series nu S eta hnu heta cRe
    (fun n hn => by simp only [cRe]; rw [ite_eq_right hn])
    (hcsq cRe fun n => by
      simp only [cRe]
      split_ifs with hn
      · have h1 := hLam n hn
        have h2 : (z n).re ^ 2 ≤ ‖z n‖ ^ 2 := by
          have := Complex.abs_re_le_norm (z n)
          nlinarith [abs_nonneg (z n).re, sq_abs (z n).re, norm_nonneg (z n)]
        rw [(hzg n hn).2] at h2
        rw [mul_pow]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      · simp [hg0 n])
  have hIm := ae_tendsto_coord_series nu S eta hnu heta cIm
    (fun n hn => by simp only [cIm]; rw [ite_eq_right hn])
    (hcsq cIm fun n => by
      simp only [cIm]
      split_ifs with hn
      · have h1 := hLam n hn
        have h2 : (z n).im ^ 2 ≤ ‖z n‖ ^ 2 := by
          have := Complex.abs_im_le_norm (z n)
          nlinarith [abs_nonneg (z n).im, sq_abs (z n).im, norm_nonneg (z n)]
        rw [(hzg n hn).2] at h2
        rw [mul_pow]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      · simp [hg0 n])
  filter_upwards [hRe, hIm] with ω ⟨lRe, hlRe⟩ ⟨lIm, hlIm⟩
  -- the states
  set xr : ℕ → ℝ := fun n => ((ω n : ℕ) : ℝ) - 1
  have hx : ∀ n, decodePrimeState ω n = ((xr n : ℝ) : ℂ) := by
    intro n; simp [decodePrimeState, xr]
  have hxn : ∀ n, ‖((xr n : ℝ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [xr]
    have h := (ω n).isLt
    generalize ω n = i at h ⊢
    fin_cases i <;> norm_num
  have hw : ∀ n, good n → ‖((xr n : ℝ) : ℂ) * z n‖ ≤ 3 / 4 := by
    intro n hn
    rw [norm_mul]
    calc _ ≤ 1 * (3 / 4) := mul_le_mul (hxn n) (hzg n hn).1 (norm_nonneg _) zero_le_one
      _ = 3 / 4 := one_mul _
  -- the remainders
  set b : ℕ → ℂ := fun n => if good n then
    localEulerLog f n (((xr n : ℝ) : ℂ) * z n) - ((Lam n : ℝ) : ℂ) * (((xr n : ℝ) : ℂ) * z n)
    else 0
  have hb : ∀ n, ‖b n‖ ≤ 4 * g n := by
    intro n
    simp only [b]
    split_ifs with hn
    · refine (localEulerLog_sub_linear hRP f hn.1 (hw n hn)).trans ?_
      have : ‖((xr n : ℝ) : ℂ) * z n‖ ^ 2 ≤ ‖z n‖ ^ 2 := by
        rw [norm_mul]
        have h0 := norm_nonneg (z n)
        have h := mul_le_of_le_one_left h0 (hxn n)
        exact pow_le_pow_left₀ (by positivity) h 2
      rw [(hzg n hn).2] at this
      linarith
    · simp [hg0 n]
  have hbs : Summable b := Summable.of_norm_bounded (hg.mul_left 4) hb
  have hbt : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), b n) atTop (𝓝 (∑' n, b n)) :=
    hbs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  -- the logarithms
  set u : ℕ → ℂ := fun n => if good n then localEulerLog f n (((xr n : ℝ) : ℂ) * z n) else 0
  have hu : ∀ n, u n = ((cRe n * xr n : ℝ) : ℂ) + ((cIm n * xr n : ℝ) : ℂ) * Complex.I + b n := by
    intro n
    simp only [u, b, cRe, cIm]
    split_ifs with hn
    · have hz : ((Lam n : ℝ) : ℂ) * (((xr n : ℝ) : ℂ) * z n) =
          ((Lam n * (z n).re * xr n : ℝ) : ℂ) + ((Lam n * (z n).im * xr n : ℝ) : ℂ) * Complex.I :=
              by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      rw [← hz]
      ring
    · simp
  have hut : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), u n) atTop
      (𝓝 (((lRe : ℝ) : ℂ) + ((lIm : ℝ) : ℂ) * Complex.I + ∑' n, b n)) := by
    have e : (fun N => ∑ n ∈ Finset.range (N + 1), u n) = fun N =>
        ((∑ n ∈ Finset.range (N + 1), cRe n * xr n : ℝ) : ℂ) +
          ((∑ n ∈ Finset.range (N + 1), cIm n * xr n : ℝ) : ℂ) * Complex.I +
          ∑ n ∈ Finset.range (N + 1), b n := by
      funext N
      simp_rw [hu]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      push_cast
      rfl
    rw [e]
    refine ((?_ : Tendsto _ _ _).add ((?_ : Tendsto _ _ _).mul_const Complex.I)).add hbt
    · exact (Complex.continuous_ofReal.tendsto _).comp hlRe
    · exact (Complex.continuous_ofReal.tendsto _).comp hlIm
  refine ⟨fixedEulerFactor f S eta s *
    Complex.exp (((lRe : ℝ) : ℂ) + ((lIm : ℝ) : ℂ) * Complex.I + ∑' n, b n), ?_⟩
  have hP : ∀ T : ℕ, prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s =
      fixedEulerFactor f S eta s * Complex.exp (∑ n ∈ Finset.range (T + 1), u n) := by
    intro T
    rw [prefixEuler_eq_prod, ← range_filter_good_eq S T, Complex.exp_sum]
    congr 1
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [u]
    split_ifs with hn
    · rw [exp_localEulerLog hRP f hn.1 (hw n hn), hx n]
      rfl
    · simp
  simp_rw [hP]
  exact ((Complex.continuous_exp.tendsto _).comp hut).const_mul _

/-- Euler-product convergence at a positive shift. For fixed `s` with `Re s > 1/2` and fixed
`r ≥ 1`, the finite products `L_{ℋ(T)}(s, ξ)` (`prefixEuler`, `T → ∞` through the integers)
converge to `L(s, f; ξ)` (`modelL`) in `L^r(ℙ_ν)`, i.e. the `L^r` norm of the difference tends to
`0`, under either law (`S = S_f`, arbitrary prescribed fixed-prime states `η`). -/
theorem prefixEuler_tendsto_modelL (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) {r : ℝ} (hr : 1 ≤ r) (nu : ℕ → ℝ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) :
    Tendsto (fun T : ℕ =>
        eLpNorm (fun ω => prefixEuler f (badPrimes f) eta (decodePrimeState ω) (T : ℝ) s -
            modelL f (badPrimes f) eta (decodePrimeState ω) s)
          (ENNReal.ofReal r) (primeModelMeasure nu (badPrimes f) eta hnu heta))
      atTop (𝓝 0) := by
  set S := badPrimes f
  set μ := primeModelMeasure nu S eta hnu heta
  set P : ℕ → (ℕ → Fin 3) → ℂ := fun T ω => prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s
    with hPdef
  set Lim : (ℕ → Fin 3) → ℂ := fun ω => modelL f S eta (decodePrimeState ω) s with hLim
  have hr0 : 0 < r := by linarith
  -- measurability and boundedness of the prefixes
  have hPm : ∀ T, Measurable (P T) := fun T =>
    (measurable_prod_eulerFac f s (goodPrimePrefix S (T : ℝ))).const_mul _
  have hPb : ∀ T ω, ‖P T ω‖ ≤ ‖fixedEulerFactor f S eta s‖ *
      16 ^ (goodPrimePrefix S (T : ℝ)).card := by
    intro T ω
    simp only [hPdef, prefixEuler_eq_prod, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_prod_eulerFac_le hRP f hs _
      (fun p hp => (mem_goodPrimePrefix_nat.mp hp).2.2.1) ω) (norm_nonneg _)
  -- almost-sure convergence to `modelL`
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun T => P T ω) atTop (𝓝 (Lim ω)) := by
    filter_upwards [ae_exists_tendsto_prefixEuler hRP f hs nu S eta hnu heta] with ω ⟨l, hl⟩
    have hex : ∃ l : ℂ, Tendsto (fun T : ℕ => prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s)
        atTop (𝓝 l) := ⟨l, hl⟩
    simp only [hLim, modelL, ite_eq_left hex]
    rw [hl.limUnder_eq]
    exact hl
  have hLimm : AEStronglyMeasurable Lim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun T => (hPm T).aestronglyMeasurable) hae
  -- the Cauchy bound
  obtain ⟨δ, hδ, hδb⟩ := prefixEuler_cauchy hRP f hs hr nu S eta hnu heta
  have hδ0 : ∀ T, 0 ≤ δ T := fun T =>
    (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _).trans (hδb T T le_rfl)
  have hr' : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hne0 : ENNReal.ofReal r ≠ 0 := by simp [hr0]
  have hstep : ∀ T T', T ≤ T' → eLpNorm (fun ω => P T ω - P T' ω) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (δ T ^ (1 / r)) := by
    intro T T' hTT'
    have hmem : MemLp (fun ω => P T ω - P T' ω) (ENNReal.ofReal r) μ :=
      MemLp.of_bound ((hPm T).sub (hPm T')).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun ω => (norm_sub_le _ _).trans
          (add_le_add (hPb T ω) (hPb T' ω)))
    rw [hmem.eLpNorm_eq_integral_rpow_norm hne0 ENNReal.ofReal_ne_top, hr']
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div]
    apply Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) _
      (by positivity)
    have := hδb T T' hTT'
    have e : (fun ω => ‖P T ω - P T' ω‖ ^ r) = fun ω =>
        ‖prefixEuler f S eta (decodePrimeState ω) (T' : ℝ) s -
          prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s‖ ^ r := by
      funext ω; rw [norm_sub_rev]
    rw [e]
    exact this
  have hlim : ∀ T, eLpNorm (fun ω => P T ω - Lim ω) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (δ T ^ (1 / r)) := by
    intro T
    have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal r)
      (f := fun n ω => P T ω - P n ω)
      (fun n => ((hPm T).sub (hPm n)).aestronglyMeasurable) (fun ω => P T ω - Lim ω)
      ((hPm T).aestronglyMeasurable.sub hLimm)
      (by filter_upwards [hae] with ω hω using tendsto_const_nhds.sub hω)
    refine hfat.trans ?_
    apply Filter.liminf_le_of_frequently_le'
    exact (Filter.eventually_ge_atTop T).frequently.mono fun n hn => hstep T n hn
  have hδr : Tendsto (fun T => ENNReal.ofReal (δ T ^ (1 / r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T => δ T ^ (1 / r)) atTop (𝓝 ((0 : ℝ) ^ (1 / r))) :=
      ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r)).tendsto 0).comp hδ
    rw [Real.zero_rpow (by positivity)] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδr
    (fun T => bot_le) hlim

end AnalyticRankExpDecay
