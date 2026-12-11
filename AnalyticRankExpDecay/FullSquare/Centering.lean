module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.CutoffFlatness
import AnalyticRankExpDecay.FullSquare.MixedHalfNorm
import AnalyticRankExpDecay.FullSquare.SecondMoment
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.HalfRatioNorm
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Centering of the full square, its mixed norm, and the cap

Three consequences of the shifted contour identity and of the second moment of the full square
`M_full = P_X(σ)²` (`fullSquare`).

*Finite half-product centering.* For `σ = 1/2 + δ`, `δ = j / log D`, the shifted finite contour
identity (`shifted_finite_contour_identity`) writes `P_X(σ) L_H(σ)_E^{1/2} - 1` as an integral of
the cutoff kernel on the line `Re w = -δ/2` against the half ratio
`L_H(σ)^{1/2} / L_H(σ - δ/2 + it)^{1/2}`. On that line the decay of the cutoff transform bounds the
kernel by `e^{-δ log X / 4} = e^{-j/1024}` times an integrable weight in `t`
(`norm_cutoffKernel_shift_le`), and the half ratio has bounded fourth moment, so the weighted
Hölder inequality gives `‖P_X(σ) L_H(σ)_E^{1/2} - 1‖_{4,ν} ≪ e^{-j/1024}`.

*Mixed norm.* On the line `Re s = 1/2 + δ/2`, `M_full · L(s, f; ξ)` is the limit of
`M_full · L_{≤T}(s, f; ξ)` over the Euler prefixes; Fatou's lemma and the finite mixed half-product
bound (`finite_half_mixed_norm`) for every large prefix give
`‖M_full L(1/2 + δ/2 + it, f; ξ)‖_{2,ν} ≪ (1 + |t|/δ)³⁶`.

*Cap.* By Chebyshev's inequality, the second moment of the actual full square
(`full_actual_second_moment`) bounds the weighted number of discriminants where
`M_full(χ_Δ) > (log D)³ e^{j/100}` by `D e^{-j/50}`.

## Main results

* `finite_half_center_le`: `‖P_X(σ) L_H(σ)_E^{1/2} - 1‖_{4,ν} ≤ C e^{-j/1024}`.
* `full_square_mixed_le`: `‖M_full L(1/2 + δ/2 + it, f; ξ)‖_{2,ν} ≤ C (1 + |t|/δ)³⁶`.
* `full_square_cap_le`: `∑_{Δ ∈ ℰ_F} Φ(|Δ|/D) ≤ C D e^{-j/50}` for the cap set `ℰ_F`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### Squares of half powers, and measurability of polynomial evaluations -/

private lemma exp_localEulerLogSeries_of_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    Complex.exp (localEulerLogSeries f p z s) =
      ((reciprocalLocalPolynomial f p).eval (z * (p : ℂ) ^ (-s)))⁻¹ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hcp : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp only [Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hw : ‖z * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hcp
  have key : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖u * (z * (p : ℂ) ^ (-s))‖ < 1 := by
    intro u hu
    rw [norm_mul]
    calc ‖u‖ * ‖z * (p : ℂ) ^ (-s)‖ ≤ 1 * ‖z * (p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hw
  exact exp_localEulerLogSeries f p (key _ hα) (key _ hβ)

private lemma sq_exp_half (x : ℂ) : Complex.exp ((1 / 2 : ℂ) * x) ^ 2 = Complex.exp x := by
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

private lemma sq_finiteEulerHalf (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {S H : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hH : ∀ p ∈ H, p.Prime) {eta : ℕ → ℂ} (hη : ∀ p ∈ S, ‖eta p‖ ≤ 1)
    {ξ : ℕ → ℂ} (hξ : ∀ p ∈ H, ‖ξ p‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    finiteEulerHalf f S H eta ξ s ^ 2 = finiteEuler f S H eta ξ s := by
  rw [finiteEulerHalf, mul_pow, fixedEulerHalf, eulerHalfPower, sq_exp_half, sq_exp_half,
    finiteEuler, fixedEulerFactor, finiteGoodEuler, goodEulerLog, Complex.exp_sum,
    Complex.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl fun p hp =>
      exp_localEulerLogSeries_of_norm_le hRP f (hS p hp) (hη p hp) hs
  · exact Finset.prod_congr rfl fun p hp =>
      exp_localEulerLogSeries_of_norm_le hRP f (hH p hp) (hξ p hp) hs

private lemma measurable_finitePolynomialEval_decode (a : ℕ →₀ ℂ) :
    Measurable (fun ω : ℕ → Fin 3 =>
      finitePolynomialEval a (multiplicativeState (decodePrimeState ω))) := by
  unfold finitePolynomialEval
  exact Finset.measurable_sum _ (fun n _ => (measurable_multiplicativeState_decode n).const_mul _)

/-! ### The cutoff kernel on the line `Re w = -δ/2` -/

private lemma norm_cutoffKernel_shift_le {CF : ℝ}
    (hCF : ∀ z : ℂ, ‖cutoffTransform z‖ ≤
      CF * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-((20 : ℕ) : ℤ)))
    {X δ : ℝ} (hX : 1 < X) (hδℓ : 1 ≤ δ * Real.log X) (t : ℝ) :
    ‖cutoffKernel X (-((δ : ℂ) / 2) + (t : ℂ) * Complex.I)‖ ≤
      2 * CF * Real.exp (-(δ * Real.log X) / 4) * Real.log X *
        (1 + ‖(-((δ : ℂ) / 2) + (t : ℂ) * Complex.I) * (Real.log X : ℂ)‖) ^ (-(20 : ℝ)) := by
  rw [cutoffKernel]
  set ℓ := Real.log X with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos hX
  set w : ℂ := -((δ : ℂ) / 2) + (t : ℂ) * Complex.I with hw
  set z : ℂ := w * (ℓ : ℂ) with hz
  have hzre : z.re = -(δ * ℓ) / 2 := by
    simp [hz, hw, Complex.mul_re]
    ring
  have hz1 : 1 / 2 ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z
    rw [hzre, abs_of_nonpos (by linarith)] at this
    linarith
  have hwz : ‖w‖ = ‖z‖ / ℓ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
    field_simp
  have hw0 : 0 < ‖w‖ := by rw [hwz]; exact div_pos (by linarith) hℓ
  have hF := hCF z
  have hmax : max (z.re / 2) z.re = -(δ * ℓ) / 4 := by
    rw [hzre, max_eq_left (by linarith)]
    ring
  rw [hmax] at hF
  have hpow : (1 + ‖z‖) ^ (-((20 : ℕ) : ℤ)) = (1 + ‖z‖) ^ (-(20 : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; ring_nf
  rw [hpow] at hF
  have hFn : 0 ≤ ‖cutoffTransform z‖ := norm_nonneg _
  rw [norm_div, div_le_iff₀ hw0, hwz]
  have hpos : 0 ≤ CF * Real.exp (-(δ * ℓ) / 4) * (1 + ‖z‖) ^ (-(20 : ℝ)) := le_trans hFn hF
  calc ‖cutoffTransform z‖ ≤ CF * Real.exp (-(δ * ℓ) / 4) * (1 + ‖z‖) ^ (-(20 : ℝ)) := hF
    _ ≤ CF * Real.exp (-(δ * ℓ) / 4) * (1 + ‖z‖) ^ (-(20 : ℝ)) * (2 * ‖z‖) :=
        le_mul_of_one_le_right hpos (by linarith)
    _ = 2 * CF * Real.exp (-(δ * ℓ) / 4) * ℓ * (1 + ‖z‖) ^ (-(20 : ℝ)) * (‖z‖ / ℓ) := by
        field_simp

/-- **Finite half-product centering.** Fix a newform `f`, a class `(s₀, a)` (so `S = S_f` and
`η = η_{f,s₀,a}`) and `J ≥ 256`. There is a constant `C` such that for every `D > 0` and every
`J ≤ j ≤ log D / 64`, every finite set `H` of good primes (primes outside `S`) containing every good
prime through `X = D^{1/256}`, and either law `ν ∈ {ν^int, ν^sf}`,
`‖P_X(σ) L_H(σ)_E^{1/2} - 1‖_{4,ν} ≤ C e^{-j/1024}`, where `σ = 1/2 + j / log D`. -/
theorem finite_half_center_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ) (J : ℕ)
    (hJ : 256 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∀ H : Finset ℕ, (∀ p ∈ H, Nat.Prime p ∧ p ∉ badPrimes f) →
        goodPrimePrefix (badPrimes f) (fullLength D) ⊆ H →
        ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
          ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
            (heta : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)),
          modelNorm nu (badPrimes f) (fixedClassState f s0 a) hnu heta 4
              (fun xi =>
                finitePolynomialEval
                    (halfReciprocalPolynomial f (badPrimes f) (fixedClassState f s0 a)
                      (modelSigma D j) (fullLength D)) (multiplicativeState xi) *
                  finiteEulerHalf f (badPrimes f) H (fixedClassState f s0 a) xi
                    ((modelSigma D j : ℝ) : ℂ) - 1) ≤
            C * Real.exp (-(j : ℝ) / 1024) := by
  classical
  have hSprime : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hη : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)
  swap
  · exact ⟨1, one_pos, fun D _ j _ _ H _ _ nu _ hnu heta => absurd heta hη⟩
  have hηn : ∀ p ∈ badPrimes f, ‖fixedClassState f s0 a p‖ ≤ 1 := by
    intro p hp
    have h := hη p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> rw [h] <;> norm_num
  obtain ⟨Cr, hCr0, hCr⟩ :=
    finiteEulerHalf_ratio_modelNorm_le hRP f (fixedClassState f s0 a) hη 4 (by norm_num)
  obtain ⟨CF, hCF⟩ := cutoffTransform_decay 20
  have hCF0 : 0 ≤ CF := by
    have h0 := hCF 0
    have hpos : 0 < Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) *
        (1 + ‖(0 : ℂ)‖) ^ (-((20 : ℕ) : ℤ)) := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have : CF * Real.exp (max ((0 : ℂ).re / 2) (0 : ℂ).re) *
        (1 + ‖(0 : ℂ)‖) ^ (-((20 : ℕ) : ℤ)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hpos
    linarith [norm_nonneg (cutoffTransform 0)]
  set M : ℝ := Real.exp (∑ p ∈ badPrimes f, seriesBound p + ∑ p ∈ badPrimes f, seriesBound p)
    with hMdef
  have hM0 : 0 < M := Real.exp_pos _
  set c : ℝ := 1 / (2 * Real.pi) * (2 * CF) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set A : ℝ := M * Cr * (2 : ℝ) ^ (18 : ℝ) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 ≤ c * kernelVolume * A := by
    have := kernelVolume_nonneg
    positivity
  refine ⟨c * kernelVolume * A + 1, by linarith, ?_⟩
  intro D hD j hJj hjL H hH hXH nu hnulaw hnu heta
  have hj256 : (256 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hJj
  have hL : 0 < logScale D := by linarith
  have hD1 : 1 < D := by
    by_contra h
    rw [not_lt] at h
    have : logScale D ≤ 0 := Real.log_nonpos hD.le h
    linarith
  have hδ : 0 < modelShift D j := div_pos (by linarith) hL
  have hδ4 : modelShift D j / 2 ≤ 1 / 4 := by
    unfold modelShift
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hL]
    linarith
  have hX : 1 < fullLength D := Real.one_lt_rpow hD1 (by norm_num)
  have hℓeq : Real.log (fullLength D) = logScale D / 256 := by
    unfold fullLength logScale
    rw [Real.rpow_eq_pow, Real.log_rpow (by linarith)]
    ring
  have hℓ : 0 < Real.log (fullLength D) := Real.log_pos hX
  have hδℓeq : modelShift D j * Real.log (fullLength D) = (j : ℝ) / 256 := by
    rw [hℓeq]
    unfold modelShift
    field_simp
  have hδℓ : 1 ≤ modelShift D j * Real.log (fullLength D) := by
    rw [hδℓeq, le_div_iff₀ (by norm_num)]
    linarith
  set S := badPrimes f with hSdef
  set η := fixedClassState f s0 a with hηdef
  set X := fullLength D with hXdef
  set ℓ := Real.log X with hℓdef
  set σ := modelSigma D j with hσdef
  set δ := modelShift D j with hδdef
  have hσδ : σ = 1 / 2 + δ := rfl
  have hHX' : ∀ p : ℕ, Nat.Prime p → p ∉ S → (p : ℝ) ≤ X → p ∈ H := by
    intro p hp hpS hpX
    apply hXH
    simp only [goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, Nat.le_floor hpX⟩, hp, hpS⟩
  have hHprime : ∀ p ∈ H, p.Prime := fun p hp => (hH p hp).1
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  -- the second contour point
  let s₂ : ℝ → ℂ := fun t => (σ : ℂ) - (δ : ℂ) / 2 + (t : ℂ) * Complex.I
  have hs₁re : 1 / 2 ≤ ((σ : ℂ)).re := by simp only [Complex.ofReal_re]; linarith
  have hs₂re : ∀ t : ℝ, 1 / 2 + δ / 2 ≤ (s₂ t).re := by
    intro t
    simp only [s₂, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_mul,
      add_zero, Complex.div_re, Complex.normSq_ofNat]
    norm_num
    linarith
  have hs₂re' : ∀ t : ℝ, 1 / 2 ≤ (s₂ t).re :=
    fun t => le_trans (by linarith) (hs₂re t)
  have hs₂c : Continuous s₂ := by
    simp only [s₂]
    fun_prop
  let Rf : ℝ → (ℕ → ℂ) → ℂ := fun t ξ =>
    eulerHalfPower f H ξ (σ : ℂ) / eulerHalfPower f H ξ (s₂ t)
  let Qf : ℝ → (ℕ → ℂ) → ℂ := fun t ξ =>
    finiteEulerHalf f S H η ξ (σ : ℂ) / finiteEulerHalf f S H η ξ (s₂ t)
  let wpt : ℝ → ℂ := fun t => -((δ : ℂ) / 2) + (t : ℂ) * Complex.I
  -- the exact shifted contour identity, state by state
  have hpt : ∀ ω : ℕ → Fin 3,
      finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ω)) *
        finiteEulerHalf f S H η (decodePrimeState ω) (σ : ℂ) - 1 =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, cutoffKernel X (wpt t) * Rf t (decodePrimeState ω) := by
    intro ω
    exact shifted_finite_contour_identity hRP f s0 a δ X hδ hX H hH hHX' (decodePrimeState ω)
      (fun p _ => decodePrimeState_mem ω p)
  -- the weight in the contour variable
  let E : ℝ → ℝ := fun t => 1 + ‖wpt t * (ℓ : ℂ)‖
  have hE1 : ∀ t, 1 ≤ E t := fun t => by
    have := norm_nonneg (wpt t * (ℓ : ℂ))
    simp only [E]
    linarith
  have hE0 : ∀ t, 0 < E t := fun t => lt_of_lt_of_le one_pos (hE1 t)
  have hEc : Continuous E := by
    simp only [E, wpt]
    fun_prop
  have hEt : ∀ t, 1 + ‖ℓ * t‖ ≤ E t := by
    intro t
    simp only [E]
    have : ‖ℓ * t‖ ≤ ‖wpt t * (ℓ : ℂ)‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      simp [wpt, Complex.mul_im, Real.norm_eq_abs, mul_comm]
    linarith
  let ρ : ℝ → ENNReal := fun t => ENNReal.ofReal (ℓ * E t ^ (-(2 : ℝ)))
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_const.mul (hEc.rpow_const (fun t => Or.inl (hE0 t).ne'))
  let ν : Measure ℝ := volume.withDensity ρ
  -- measurability
  have hRm : Measurable (fun q : (ℕ → Fin 3) × ℝ => Rf q.2 (decodePrimeState q.1)) := by
    have h1 : Measurable (fun q : (ℕ → Fin 3) × ℝ =>
        goodEulerLog f H (decodePrimeState q.1) (σ : ℂ)) :=
      (measurable_goodEulerLog_decode_fixed hRP f hHprime hs₁re).comp measurable_fst
    have h2 := measurable_goodEulerLog_decode hRP f hHprime hs₂c hs₂re'
    simp only [Rf, eulerHalfPower]
    exact (Complex.measurable_exp.comp (h1.const_mul _)).div
      (Complex.measurable_exp.comp (h2.const_mul _))
  let h : (ℕ → Fin 3) → ℝ → ENNReal := fun ω t =>
    ‖Rf t (decodePrimeState ω)‖ₑ * ENNReal.ofReal (E t ^ (-(18 : ℝ)))
  have hhm : Measurable (Function.uncurry h) := by
    have hEm : Measurable (fun q : (ℕ → Fin 3) × ℝ => ENNReal.ofReal (E q.2 ^ (-(18 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        ((hEc.rpow_const (fun t => Or.inl (hE0 t).ne')).measurable.comp measurable_snd)
    exact hRm.eNorm.mul hEm
  set e : ℝ := Real.exp (-(δ * ℓ) / 4) with hedef
  have he0 : 0 < e := Real.exp_pos _
  -- the kernel bound gives the pointwise domination by `ρ · h`
  have hG : ∀ ω : ℕ → Fin 3,
      ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
          (multiplicativeState (decodePrimeState ω)) *
        finiteEulerHalf f S H η (decodePrimeState ω) (σ : ℂ) - 1‖ₑ ≤
      ENNReal.ofReal (c * e) * (∫⁻ t, h ω t ∂ν) := by
    intro ω
    have hcn : ‖(1 / (2 * (Real.pi : ℂ)))‖ₑ = ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [← ofReal_norm]
      congr 1
      have : (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hpt ω, eNorm_mul, hcn]
    have hsec : Measurable (h ω) := by
      have h2 : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
      have heq : h ω = Function.uncurry h ∘ (fun t : ℝ => (ω, t)) := by funext t; rfl
      rw [heq]
      exact hhm.comp h2
    rw [show (∫⁻ t, h ω t ∂ν) = ∫⁻ t,
        (ρ * h ω) t from lintegral_withDensity_eq_lintegral_mul _ hρm hsec]
    calc ENNReal.ofReal (1 / (2 * Real.pi)) *
          ‖∫ t : ℝ, cutoffKernel X (wpt t) * Rf t (decodePrimeState ω)‖ₑ
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ t, ‖cutoffKernel X (wpt t) * Rf t (decodePrimeState ω)‖ₑ := by
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
            ∫⁻ t, ENNReal.ofReal (2 * CF * e) * (ρ * h ω) t := by
          gcongr with t
          rw [eNorm_mul]
          have hK := norm_cutoffKernel_shift_le hCF hX hδℓ t
          have hsplitE : E t ^ (-(20 : ℝ)) = E t ^ (-(2 : ℝ)) * E t ^ (-(18 : ℝ)) := by
            rw [← Real.rpow_add (hE0 t)]; norm_num
          calc ‖cutoffKernel X (wpt t)‖ₑ * ‖Rf t (decodePrimeState ω)‖ₑ
              ≤ ENNReal.ofReal (2 * CF * e * ℓ * E t ^ (-(20 : ℝ))) *
                  ‖Rf t (decodePrimeState ω)‖ₑ := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal hK
            _ = ENNReal.ofReal (2 * CF * e) * (ρ * h ω) t := by
                simp only [Pi.mul_apply, ρ, h]
                rw [hsplitE, show 2 * CF * e * ℓ * (E t ^ (-(2 : ℝ)) * E t ^ (-(18 : ℝ))) =
                  (2 * CF * e) * ((ℓ * E t ^ (-(2 : ℝ))) * E t ^ (-(18 : ℝ))) by ring]
                have h2 : 0 ≤ ℓ * E t ^ (-(2 : ℝ)) :=
                  mul_nonneg hℓ.le (Real.rpow_pos_of_pos (hE0 t) _).le
                have hCFe : 0 ≤ 2 * CF * e := mul_nonneg (mul_nonneg (by norm_num) hCF0) he0.le
                rw [ENNReal.ofReal_mul hCFe, ENNReal.ofReal_mul h2]
                ring
      _ = ENNReal.ofReal (1 / (2 * Real.pi)) *
            (ENNReal.ofReal (2 * CF * e) * ∫⁻ t, (ρ * h ω) t) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (c * e) * ∫⁻ t, (ρ * h ω) t := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hcdef]
          ring
  -- the total mass of the weight
  have hν : ν Set.univ ≤ ENNReal.ofReal kernelVolume := by
    simp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_weight_le hℓ hEt
  -- the half ratio
  have hQnorm : ∀ (t : ℝ) (ω : ℕ → Fin 3), ‖Qf t (decodePrimeState ω)‖ ≤
      Real.exp ((∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p) +
        (∑ p ∈ S, seriesBound p + ∑ p ∈ H, seriesBound p)) := by
    intro t ω
    simp only [Qf, finiteEulerHalf, fixedEulerHalf, eulerHalfPower, goodEulerLog]
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine (norm_exp_div_exp_le _ _).trans (Real.exp_le_exp.mpr ?_)
    have a1 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn hs₁re
    have a2 := norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn (hs₂re' t)
    have b1 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ω p) hs₁re
    have b2 := norm_half_sum_localEulerLogSeries_le hRP f hHprime
        (fun p _ => norm_decodePrimeState_le_one ω p)
      (hs₂re' t)
    have c1 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p) (σ : ℂ))
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ω p) (σ : ℂ))
    have c2 := norm_add_le ((1 / 2 : ℂ) * ∑ p ∈ S, localEulerLogSeries f p (η p) (s₂ t))
      ((1 / 2 : ℂ) * ∑ p ∈ H, localEulerLogSeries f p (decodePrimeState ω p) (s₂ t))
    linarith
  have hQm : ∀ t : ℝ, Measurable (fun ω : ℕ → Fin 3 => Qf t (decodePrimeState ω)) := by
    intro t
    have h1 := measurable_goodEulerLog_decode_fixed hRP f hHprime hs₁re
    have h2 := measurable_goodEulerLog_decode_fixed hRP f hHprime (hs₂re' t)
    simp only [Qf, finiteEulerHalf, eulerHalfPower]
    exact ((Complex.measurable_exp.comp (h1.const_mul _)).const_mul _).div
      ((Complex.measurable_exp.comp (h2.const_mul _)).const_mul _)
  have hRQ : ∀ (t : ℝ) (ξ : ℕ → ℂ), ‖Rf t ξ‖ ≤ M * ‖Qf t ξ‖ := by
    intro t ξ
    have hid : Rf t ξ = Qf t ξ * (fixedEulerHalf f S η (s₂ t) / fixedEulerHalf f S η (σ : ℂ)) := by
      simp only [Rf, Qf, finiteEulerHalf]
      have := fixedEulerHalf_ne_zero f S η (σ : ℂ)
      have := fixedEulerHalf_ne_zero f S η (s₂ t)
      have := eulerHalfPower_ne_zero f H ξ (s₂ t)
      field_simp
    rw [hid, norm_mul, mul_comm M]
    gcongr
    exact norm_fixedEulerHalf_div_le hRP f hSprime hηn hs₁re (hs₂re' t)
  have hQb : ∀ t : ℝ, modelNorm nu S η hnu heta 4 (Qf t) ≤
      Cr * (1 + ‖(σ : ℂ) - s₂ t‖ / (δ / 2)) ^ (2 + 4 * (4 : ℝ)) := by
    intro t
    refine hCr H hH (δ / 2) (σ : ℂ) (s₂ t) (by positivity) hδ4 ?_ (hs₂re t) nu hnulaw hnu
    rw [Complex.ofReal_re, hσδ]
    linarith
  have hhA : ∀ t : ℝ, ∫⁻ ω, h ω t ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (A ^ (4 : ℝ)) := by
    intro t
    set u : ℝ := 1 + ‖(σ : ℂ) - s₂ t‖ / (δ / 2) with hu
    have hu0 : 0 ≤ u := by positivity
    have huE : u ≤ 2 * E t := by
      simp only [hu, E]
      have hn : ‖(σ : ℂ) - s₂ t‖ = ‖wpt t * (ℓ : ℂ)‖ / ℓ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ,
          mul_div_cancel_right₀ _ hℓ.ne', ← norm_neg]
        congr 1
        simp only [s₂, wpt]
        ring
      rw [hn]
      have hz := norm_nonneg (wpt t * (ℓ : ℂ))
      have : ‖wpt t * (ℓ : ℂ)‖ / ℓ / (δ / 2) ≤ 2 * ‖wpt t * (ℓ : ℂ)‖ := by
        rw [div_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_comm ℓ δ]
      linarith
    have hQint : ∫⁻ ω, ‖Qf t (decodePrimeState ω)‖ₑ ^ (4 : ℝ) ∂μ ≤
        ENNReal.ofReal ((Cr * u ^ (2 + 4 * (4 : ℝ))) ^ (4 : ℝ)) :=
      lintegral_enorm_rpow_le_of_norm_le μ _ (hQm t) _ (hQnorm t) (by norm_num) (hQb t)
    have hEm : 0 ≤ M * E t ^ (-(18 : ℝ)) := by have := hE0 t; positivity
    calc ∫⁻ ω, h ω t ^ (4 : ℝ) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal ((M * E t ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ‖Qf t (decodePrimeState ω)‖ₑ ^ (4 : ℝ) ∂μ := by
          refine lintegral_mono (fun ω => ?_)
          simp only [h]
          rw [← ENNReal.ofReal_rpow_of_nonneg hEm (by norm_num),
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hEm]
          apply ENNReal.ofReal_le_ofReal
          have := hRQ t (decodePrimeState ω)
          have hE18 : 0 ≤ E t ^ (-(18 : ℝ)) := by have := hE0 t; positivity
          calc ‖Rf t (decodePrimeState ω)‖ * E t ^ (-(18 : ℝ))
              ≤ M * ‖Qf t (decodePrimeState ω)‖ * E t ^ (-(18 : ℝ)) := by gcongr
            _ = M * E t ^ (-(18 : ℝ)) * ‖Qf t (decodePrimeState ω)‖ := by ring
      _ = ENNReal.ofReal ((M * E t ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ∫⁻ ω, ‖Qf t (decodePrimeState ω)‖ₑ ^ (4 : ℝ) ∂μ :=
          lintegral_const_mul _ ((hQm t).eNorm.pow_const _)
      _ ≤ ENNReal.ofReal ((M * E t ^ (-(18 : ℝ))) ^ (4 : ℝ)) *
            ENNReal.ofReal ((Cr * u ^ (2 + 4 * (4 : ℝ))) ^ (4 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((M * E t ^ (-(18 : ℝ)) * (Cr * u ^ (2 + 4 * (4 : ℝ)))) ^ (4 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hEm (by positivity)]
      _ ≤ ENNReal.ofReal (A ^ (4 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have hu18 : u ^ (2 + 4 * (4 : ℝ)) ≤ (2 : ℝ) ^ (18 : ℝ) * E t ^ (18 : ℝ) := by
            rw [show (2 + 4 * (4 : ℝ)) = 18 by norm_num, ← Real.mul_rpow (by norm_num) (hE0 t).le]
            exact Real.rpow_le_rpow hu0 huE (by norm_num)
          have hEE : E t ^ (-(18 : ℝ)) * E t ^ (18 : ℝ) = 1 := by
            rw [← Real.rpow_add (hE0 t)]; norm_num
          calc M * E t ^ (-(18 : ℝ)) * (Cr * u ^ (2 + 4 * (4 : ℝ)))
              ≤ M * E t ^ (-(18 : ℝ)) * (Cr * ((2 : ℝ) ^ (18 : ℝ) * E t ^ (18 : ℝ))) := by
                gcongr
            _ = M * Cr * (2 : ℝ) ^ (18 : ℝ) * (E t ^ (-(18 : ℝ)) * E t ^ (18 : ℝ)) := by ring
            _ = A := by rw [hEE, mul_one]
  -- assembly
  have hmain := lintegral_rpow_four_le_of_le_lintegral μ ν
    (fun ω => ‖finitePolynomialEval (halfReciprocalPolynomial f S η σ X)
        (multiplicativeState (decodePrimeState ω)) *
      finiteEulerHalf f S H η (decodePrimeState ω) (σ : ℂ) - 1‖ₑ)
    h hhm (by positivity : 0 ≤ c * e) kernelVolume_nonneg hA0 hG hν hhA
  have hej : e = Real.exp (-(j : ℝ) / 1024) := by
    rw [hedef, hδℓeq]
    congr 1
    ring
  have hcVA : 0 ≤ c * e * kernelVolume * A := by
    have := kernelVolume_nonneg
    have := mul_nonneg (mul_nonneg (mul_nonneg hc0 he0.le) this) hA0
    exact this
  unfold modelNorm
  refine le_trans (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_norm_rpow_le_toReal_lintegral μ _ (by norm_num)).trans
      (ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hcVA _) hmain)) (by norm_num)) ?_
  rw [← Real.rpow_mul hcVA]
  norm_num
  rw [← hej]
  nlinarith

/-- **Full mixed model norm.** Fix a newform `f`, a class `(s₀, a)` and `J ≥ 256`. There is a
constant `C` such that for every `D > 0`, every `J ≤ j ≤ log D / 64`, every real `t` and either law
`ν ∈ {ν^int, ν^sf}`,
`‖M_full L(1/2 + δ/2 + it, f; ξ)‖_{2,ν} ≤ C (1 + |t|/δ)³⁶`, where `δ = j / log D`. -/
theorem full_square_mixed_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ) (J : ℕ)
    (hJ : 256 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∀ t : ℝ, ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
          (heta : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s0 a) hnu heta 2
            (fun xi =>
              finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s0 a) D j)
                  (multiplicativeState xi) *
                modelL f (badPrimes f) (fixedClassState f s0 a) xi
                  (((1 / 2 + modelShift D j / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤
          C * (1 + |t| / modelShift D j) ^ 36 := by
  classical
  have hSprime : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨C0, hC0⟩ := finite_half_mixed_norm hRP f s0 a
  refine ⟨C0 ^ 2 + 1, by positivity, ?_⟩
  intro D hD j hJj hjL t nu hnulaw hnu heta
  have hj256 : (256 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hJj
  have hL : 0 < logScale D := by linarith
  have hD1 : 1 < D := by
    by_contra h
    rw [not_lt] at h
    have : logScale D ≤ 0 := Real.log_nonpos hD.le h
    linarith
  have hδ : 0 < modelShift D j := div_pos (by linarith) hL
  have hηn : ∀ p ∈ badPrimes f, ‖fixedClassState f s0 a p‖ ≤ 1 := by
    intro p hp
    have h := heta p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> rw [h] <;> norm_num
  set S := badPrimes f with hSdef
  set η := fixedClassState f s0 a with hηdef
  set X := fullLength D with hXdef
  set δ := modelShift D j with hδdef
  set P := halfReciprocalPolynomial f S η (modelSigma D j) X with hPdef
  set s : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : 0 < s.re := by
    simp only [hsdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    positivity
  have hsre' : 1 / 2 ≤ s.re := by
    simp only [hsdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  set x : ℝ := 1 + |t| / δ with hxdef
  set b : ℝ := C0 * x ^ 18 with hbdef
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  -- the prefix sets and the finite half products
  let HT : ℕ → Finset ℕ := fun T => goodPrimePrefix S (T : ℝ)
  have hHT : ∀ T, ∀ p ∈ HT T, p.Prime ∧ p ∉ S := by
    intro T p hp
    simp only [HT, goodPrimePrefix, Finset.mem_filter] at hp
    exact hp.2
  have hHTp : ∀ T, ∀ p ∈ HT T, p.Prime := fun T p hp => (hHT T p hp).1
  let B : ℕ → (ℕ → ℂ) → ℂ := fun T ξ =>
    finitePolynomialEval P (multiplicativeState ξ) * finiteEulerHalf f S (HT T) η ξ s
  let A : ℕ → (ℕ → ℂ) → ℂ := fun T ξ =>
    finitePolynomialEval (fullSquare f S η D j) (multiplicativeState ξ) *
      prefixEuler f S η ξ (T : ℝ) s
  have hP0 : P 0 = 0 := by
    by_contra h
    exact (lt_irrefl 0 (halfReciprocalPolynomial_support_lt f S η _ _ 0
      (Finsupp.mem_support_iff.mpr h)).1)
  have hAB : ∀ T (ω : ℕ → Fin 3), A T (decodePrimeState ω) = B T (decodePrimeState ω) ^ 2 := by
    intro T ω
    have hmul : ∀ m n, m ≠ 0 → n ≠ 0 →
        multiplicativeState (decodePrimeState ω) (m * n) =
          multiplicativeState (decodePrimeState ω) m *
            multiplicativeState (decodePrimeState ω) n :=
      fun m n hm hn => multiplicativeState_mul _ hm hn
    have he : finitePolynomialEval (fullSquare f S η D j)
        (multiplicativeState (decodePrimeState ω)) =
        finitePolynomialEval P (multiplicativeState (decodePrimeState ω)) *
          finitePolynomialEval P (multiplicativeState (decodePrimeState ω)) :=
      finitePolynomialEval_dirichletConvolution P P hP0 hP0 _ hmul
    simp only [A, B]
    rw [he, mul_pow, sq_finiteEulerHalf hRP f hSprime (hHTp T) hηn
      (fun p _ => norm_decodePrimeState_le_one ω p) hsre, prefixEuler]
    ring
  -- measurability and boundedness of the finite half products
  have hBm : ∀ T, Measurable (fun ω : ℕ → Fin 3 => B T (decodePrimeState ω)) := by
    intro T
    have h1 := measurable_goodEulerLog_decode_fixed hRP f (hHTp T) hsre'
    simp only [B, finiteEulerHalf, eulerHalfPower]
    exact (measurable_finitePolynomialEval_decode P).mul
      ((Complex.measurable_exp.comp (h1.const_mul _)).const_mul _)
  have hBnorm : ∀ T (ω : ℕ → Fin 3), ‖B T (decodePrimeState ω)‖ ≤
      (∑ n ∈ P.support, ‖P n‖) *
        (Real.exp (∑ p ∈ S, seriesBound p) * Real.exp (∑ p ∈ HT T, seriesBound p)) := by
    intro T ω
    simp only [B, finiteEulerHalf, fixedEulerHalf, eulerHalfPower, goodEulerLog]
    rw [norm_mul, norm_mul]
    refine mul_le_mul (norm_finitePolynomialEval_le_sum P (norm_decodePrimeState_le_one ω)) ?_
      (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
    · rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (norm_half_sum_localEulerLogSeries_le hRP f hSprime hηn hsre'))
    · rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (norm_half_sum_localEulerLogSeries_le hRP f (hHTp T)
            (fun p _ => norm_decodePrimeState_le_one ω p) hsre'))
  -- the finite mixed half-product bound, for every large prefix
  have hX1 : 1 < X := Real.one_lt_rpow hD1 (by norm_num)
  have hBb : ∀ T : ℕ, ⌈X⌉₊ ≤ T → modelNorm nu S η hnu heta 4 (B T) ≤ b := by
    intro T hT
    refine hC0 D hD1 J j hJ hJj hjL t (HT T) (hHT T) ?_ nu hnulaw hnu heta
    intro p hp hpS hpX
    simp only [HT, goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.two_le, ?_⟩, hp, hpS⟩
    rw [Nat.floor_natCast]
    have hpT : (p : ℝ) ≤ T := hpX.trans ((Nat.le_ceil X).trans (by exact_mod_cast hT))
    exact_mod_cast hpT
  have hb0 : 0 ≤ b := le_trans (modelNorm_nonneg _ _) (hBb _ le_rfl)
  have hAlint : ∀ T : ℕ, ⌈X⌉₊ ≤ T →
      ∫⁻ ω, ‖A T (decodePrimeState ω)‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (b ^ (4 : ℝ)) := by
    intro T hT
    have h4 := lintegral_enorm_rpow_le_of_norm_le μ _ (hBm T) _ (hBnorm T) (by norm_num)
      (hBb T hT)
    refine le_trans (le_of_eq ?_) h4
    refine lintegral_congr fun ω => ?_
    rw [hAB, eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hAm : ∀ T, Measurable (fun ω : ℕ → Fin 3 => ‖A T (decodePrimeState ω)‖ₑ ^ (2 : ℝ)) := by
    intro T
    have : (fun ω : ℕ → Fin 3 => A T (decodePrimeState ω)) =
        fun ω => B T (decodePrimeState ω) ^ 2 := funext (hAB T)
    rw [show (fun ω : ℕ → Fin 3 => ‖A T (decodePrimeState ω)‖ₑ ^ (2 : ℝ)) =
      fun ω => ‖(fun ω : ℕ → Fin 3 => A T (decodePrimeState ω)) ω‖ₑ ^ (2 : ℝ) from rfl, this]
    exact ((hBm T).pow_const 2).eNorm.pow_const _
  -- the limit function
  let F : (ℕ → ℂ) → ℂ := fun ξ =>
    finitePolynomialEval (fullSquare f S η D j) (multiplicativeState ξ) * modelL f S η ξ s
  have hFlim : ∀ ξ : ℕ → ℂ, ‖F ξ‖ₑ ^ (2 : ℝ) ≤
      Filter.liminf (fun T : ℕ => ‖A T ξ‖ₑ ^ (2 : ℝ)) Filter.atTop := by
    intro ξ
    by_cases hlim : ∃ l : ℂ, Filter.Tendsto (fun T : ℕ => prefixEuler f S η ξ (T : ℝ) s)
        Filter.atTop (nhds l)
    · have ht := tendsto_nhds_limUnder hlim
      have hmL : modelL f S η ξ s =
          Filter.limUnder Filter.atTop (fun T : ℕ => prefixEuler f S η ξ (T : ℝ) s) := by
        rw [modelL, ite_eq_left hlim]
      have hT : Filter.Tendsto (fun T : ℕ => ‖A T ξ‖ₑ ^ (2 : ℝ)) Filter.atTop
          (nhds (‖F ξ‖ₑ ^ (2 : ℝ))) := by
        simp only [A, F, hmL]
        exact ((ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_eNorm.tendsto _).comp (ht.const_mul _)))
      exact hT.liminf_eq.ge
    · have hmL : modelL f S η ξ s = 0 := by rw [modelL, ite_eq_right hlim]
      simp only [F, hmL, mul_zero, eNorm_zero]
      rw [ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
  have hFint : ∫⁻ ω, ‖F (decodePrimeState ω)‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (b ^ (4 : ℝ)) := by
    calc ∫⁻ ω, ‖F (decodePrimeState ω)‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ ω, Filter.liminf (fun T : ℕ => ‖A T (decodePrimeState ω)‖ₑ ^ (2 : ℝ))
            Filter.atTop ∂μ := lintegral_mono fun ω => hFlim _
      _ ≤ Filter.liminf (fun T : ℕ => ∫⁻ ω, ‖A T (decodePrimeState ω)‖ₑ ^ (2 : ℝ) ∂μ)
            Filter.atTop := lintegral_liminf_le hAm
      _ ≤ ENNReal.ofReal (b ^ (4 : ℝ)) := by
          refine Filter.liminf_le_of_frequently_le' ?_
          exact (Filter.eventually_atTop.mpr ⟨⌈X⌉₊, fun T hT => hAlint T hT⟩).frequently
  -- conclusion
  have hb4 : 0 ≤ b ^ (4 : ℝ) := Real.rpow_nonneg hb0 _
  change (∫ ω, ‖F (decodePrimeState ω)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ _
  refine le_trans (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_norm_rpow_le_toReal_lintegral μ _ (by norm_num)).trans
      (ENNReal.toReal_le_of_le_ofReal hb4 hFint)) (by norm_num)) ?_
  rw [← Real.rpow_mul hb0]
  norm_num
  rw [hbdef]
  have hx0 : 0 ≤ x ^ 36 := by positivity
  nlinarith [sq_nonneg C0]

/-- **Actual full-square cap.** Fix a newform `f`, an admissible class `(s₀, a)` (`s₀ = ±1`,
`(a, Q_f) = 1`, `s₀ a ≡ 1 mod 4`), `c > 0`, a nonnegative smooth weight `Φ` compactly supported in
`(0, c)`, and `J ≥ 256`. There are a constant `C` and a threshold `D₀` such that for every
`D ≥ D₀` and every `J ≤ j ≤ log D / 64`,
`∑_{Δ ∈ ℰ_F} Φ(|Δ|/D) ≤ C D e^{-j/50}`, where `ℰ_F` is the set of `Δ ∈ ℐ_{f,s₀,a}(D,c)` with
`M_full(χ_Δ) > (log D)³ e^{j/100}`. -/
theorem full_square_cap_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ)
    (hs0 : s0 = 1 ∨ s0 = -1) (ha : Int.gcd a (classModulus f : ℤ) = 1)
    (hsa : s0 * a ≡ 1 [ZMOD 4]) (c : ℝ) (Φ : ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦs : HasCompactSupport Φ)
    (hΦc : tsupport Φ ⊆ Set.Ioo 0 c) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ j : ℕ, J ≤ j →
      (j : ℝ) ≤ logScale D / 64 →
        ∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
            Φ (|(Delta : ℝ)| / D) ≤
          C * D * Real.exp (-(j : ℝ) / 50) := by
  classical
  -- the actual full-square second moment, which needs the admissible class hypotheses
  obtain ⟨C0, D0', h2nd⟩ := full_actual_second_moment hRP f s0 a hs0 ha hsa c Φ
    hΦ0 (by simpa using hΦ) hΦs (by
      intro x hx
      exact (Set.mem_Ioo.mp (hΦc hx)).1)
  let C : ℝ := max 1 C0
  let D0 : ℝ := max D0' (Real.exp 1)
  refine ⟨C, by positivity, D0, ?_⟩
  intro D hD j hj hjh
  have hD0 : D0' ≤ D := le_trans (le_max_left _ _) hD
  have hDexp : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 < D := by
    exact lt_of_lt_of_le (by simp) hDexp
  have hL : 0 < logScale D := by
    exact Real.log_pos hD1
  have h2 := h2nd D hD0 j hjh
  have hsubset : fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j ⊆
      fixedWeightedClass f s0 a D c := by
    intro Delta hDelta
    exact (Finset.mem_filter.mp hDelta).1
  have hfac (Delta : ℤ)
      (hDelta : Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j) :
      Φ (|(Delta : ℝ)| / D) * ((logScale D) ^ 6 * Real.exp ((j : ℝ) / 50)) ≤
        Φ (|(Delta : ℝ)| / D) *
          (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2 := by
    have hcap : (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) <
        fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta :=
      (Finset.mem_filter.mp hDelta).2
    have hM : (logScale D) ^ 6 * Real.exp ((j : ℝ) / 50) ≤
        (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2 := by
      have hposM : 0 < fullSquareCharacterValue f (badPrimes f)
          (fixedClassState f s0 a) D j Delta := by
        exact lt_trans (by positivity) hcap
      have hbase : 0 ≤ (logScale D) ^ 3 * Real.exp ((j : ℝ) / 100) := by
        exact mul_nonneg (pow_nonneg (le_of_lt hL) 3) (le_of_lt (Real.exp_pos _))
      have hsq : ((logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)) ^ 2 <
          (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2 := by
        exact pow_lt_pow_left₀ hcap hbase (n := 2) (by norm_num : (2 : ℕ) ≠ 0)
      have hL6 : ((logScale D) ^ 3 * Real.exp ((j : ℝ) / 100)) ^ 2 =
          (logScale D) ^ 6 * Real.exp ((j : ℝ) / 50) := by
        rw [mul_pow]
        have he2 : Real.exp ((j : ℝ) / 100) ^ 2 = Real.exp ((j : ℝ) / 50) := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [he2]
        ring
      rw [← hL6]
      exact le_of_lt hsq
    exact mul_le_mul_of_nonneg_left hM (hΦ0 (|(Delta : ℝ)| / D))
  have hsumle : (logScale D) ^ 6 * Real.exp ((j : ℝ) / 50) *
        (∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
          Φ (|(Delta : ℝ)| / D)) ≤
      ∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
        Φ (|(Delta : ℝ)| / D) *
          (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Delta hDelta
    simpa [mul_comm, mul_left_comm, mul_assoc] using hfac Delta hDelta
  have hsumle2 : (∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
        Φ (|(Delta : ℝ)| / D) *
          (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2) ≤
      ∑ Delta ∈ fixedWeightedClass f s0 a D c,
        Φ (|(Delta : ℝ)| / D) *
          (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s0 a) D j Delta) ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun x hx hx' => mul_nonneg (hΦ0 _) (sq_nonneg _))
  have htotal : (logScale D) ^ 6 * Real.exp ((j : ℝ) / 50) *
        (∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
          Φ (|(Delta : ℝ)| / D)) ≤
      C0 * D * (logScale D) ^ 6 := by
    exact le_trans (le_trans hsumle hsumle2) h2
  have hL6pos : 0 < (logScale D) ^ 6 := by positivity
  have hEpos : 0 < Real.exp ((j : ℝ) / 50) := Real.exp_pos _
  have hdiv : (∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
      Φ (|(Delta : ℝ)| / D)) ≤
      (C0 * D * (logScale D) ^ 6) / ((logScale D) ^ 6 * Real.exp ((j : ℝ) / 50)) := by
    rw [le_div_iff₀ (mul_pos hL6pos hEpos)]
    simpa [mul_assoc, mul_comm, mul_left_comm] using htotal
  have hsimp : (C0 * D * (logScale D) ^ 6) / ((logScale D) ^ 6 * Real.exp ((j : ℝ) / 50)) =
      C0 * D * Real.exp (-(j : ℝ) / 50) := by
    field_simp [hL6pos.ne', hEpos.ne']
    have hcancel : Real.exp ((j : ℝ) / 50) * Real.exp (-((j : ℝ) / 50)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [mul_assoc, hcancel]
    ring
  calc
    (∑ Delta ∈ fullCapSet f (badPrimes f) (fixedClassState f s0 a) s0 a D c j,
        Φ (|(Delta : ℝ)| / D))
        ≤ C0 * D * Real.exp (-(j : ℝ) / 50) := by
          exact le_trans hdiv (le_of_eq hsimp)
    _ ≤ C * D * Real.exp (-(j : ℝ) / 50) := by
          have hC0le : C0 ≤ C := le_max_right _ _
          have hDnn : 0 ≤ D := by linarith [hD1]
          have hEnn : 0 ≤ Real.exp (-(j : ℝ) / 50) := (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0le hDnn) hEnn

end AnalyticRankExpDecay

end
