module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block moments: the local ratio moment

The moment of one local Euler ratio `Q_{f,p}(ξ_p z₂) / Q_{f,p}(ξ_p z₁)` under the law of one
prime-model coordinate. The logarithm of `|Q_{f,p}(ξ z)|` is expanded to second order in `z`
(`log_norm_localPolynomial_expansion`), with Ramanujan–Petersson controlling the Satake
parameters; averaging over the three states `ξ_p ∈ {-1, 0, 1}` cancels the linear term up to
`|z₁² - z₂²|` and leaves a quadratic term and an `O(p^{-3/2})` remainder.

## Main results

* `integral_single_coordinate`: the expectation of a function of one unfixed coordinate.
* `localRatio_log_moment_le`: `log 𝔼_ν |Q_{f,p}(ξ_p z₂) / Q_{f,p}(ξ_p z₁)|^r ≤
  r |z₁² - z₂²| + 2 r² |z₁ - z₂|² + C p^{-3/2}` for primes `p ≥ 5` outside `S_f`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Second-order expansion of the local factor -/

/-- Expectation of a function of the single coordinate `p ∉ S` under the prime model. -/
lemma integral_single_coordinate (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (g : Fin 3 → ℝ) :
    ∫ ω, g (ω p) ∂(primeModelMeasure nu S eta hnu heta) =
      (1 - nu p) / 2 * g 0 + nu p * g 1 + (1 - nu p) / 2 * g 2 := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  have hmp := measurePreserving_eval_infinitePi (primeModelCoordinate nu S eta) p
  have hν := hnu p hp hpS
  change ∫ ω, g (ω p) ∂(Measure.infinitePi (primeModelCoordinate nu S eta)) = _
  rw [← integral_map hmp.measurable.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable, hmp.map_eq]
  have hcoord : primeModelCoordinate nu S eta p = primeStateMeasure nu p := by
    simp [primeModelCoordinate, hpS, hp]
  rw [hcoord]
  have := isProbabilityMeasure_primeStateMeasure nu p hν
  rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_three]
  have hsing : ∀ j : Fin 3, (primeStateMeasure nu p).real {j} = primeStateLaw nu p j := by
    intro j
    rw [Measure.real]
    have : primeStateMeasure nu p {j} = ENNReal.ofReal (primeStateLaw nu p j) := by
      fin_cases j <;> simp [primeStateMeasure, Fin.sum_univ_three, Measure.dirac_apply']
    rw [this, ENNReal.toReal_ofReal]
    fin_cases j <;> simp [primeStateLaw] <;> linarith [hν.1, hν.2]
  rw [hsing, hsing, hsing]
  simp [primeStateLaw, smul_eq_mul]

/-- Third-order expansion of `log |1 - γ w|` for `|γ| ≤ 1`, `|w| ≤ 1/2`. -/
private lemma log_norm_one_sub_expansion {γ w : ℂ} (hγ : ‖γ‖ ≤ 1) (hw : ‖w‖ ≤ 1 / 2) :
    ∃ E : ℂ, ‖E‖ ≤ ‖w‖ ^ 3 ∧
      Real.log ‖1 - γ * w‖ = (-(γ * w) - (γ * w) ^ 2 / 2 + E).re := by
  set x : ℂ := -(γ * w) with hx
  have hxn : ‖x‖ ≤ ‖w‖ := by
    rw [hx, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hγ
  have hx1 : ‖x‖ < 1 := by linarith
  refine ⟨Complex.log (1 + x) - Complex.logTaylor 3 x, ?_, ?_⟩
  · have h := Complex.norm_log_sub_logTaylor_le 2 hx1
    have hinv : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hx3 : ‖x‖ ^ 3 ≤ ‖w‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hxn 3
    calc _ ≤ ‖x‖ ^ (2 + 1) * (1 - ‖x‖)⁻¹ / ((2 : ℕ) + 1) := h
      _ ≤ ‖x‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg x) 3]
  · have hT : Complex.logTaylor 3 x = x - x ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
      ring
    have h1 : (1 : ℂ) - γ * w = 1 + x := by rw [hx]; ring
    rw [h1, ← Complex.log_re, hT]
    congr 1
    rw [hx]
    ring

/-- Expansion of `log |Q_{f,p}(w)|` to third order. -/
private lemma log_norm_localPolynomial_expansion (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ∃ E : ℂ, ‖E‖ ≤ 2 * ‖w‖ ^ 3 ∧
      Real.log ‖(reciprocalLocalPolynomial f p).eval w‖ =
        (-((normalizedHeckeCoeff f p : ℝ) : ℂ) * w -
          (satakeAlpha f p ^ 2 + satakeBeta f p ^ 2) * w ^ 2 / 2 + E).re := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  obtain ⟨Eα, hEα, hlα⟩ := log_norm_one_sub_expansion hα hw
  obtain ⟨Eβ, hEβ, hlβ⟩ := log_norm_one_sub_expansion hβ hw
  have hne : ∀ γ : ℂ, ‖γ‖ ≤ 1 → ‖1 - γ * w‖ ≠ 0 := by
    intro γ hγ h
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - γ * w‖ + ‖γ * w‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 - γ * w) + γ * w‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [h, norm_mul, norm_one] at h1
    nlinarith [norm_nonneg γ, norm_nonneg w]
  refine ⟨Eα + Eβ, (norm_add_le _ _).trans (by linarith), ?_⟩
  rw [reciprocalLocalPolynomial_eval_eq f p, norm_mul, Real.log_mul (hne _ hα) (hne _ hβ),
    hlα, hlβ, ← Complex.add_re, ← satakeAlpha_add_satakeBeta_eq]
  congr 1
  ring

/-- `Q_{f,p}(w) ≠ 0` for `|w| ≤ 1/2`. -/
private lemma localPolynomial_norm_pos (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    0 < ‖(reciprocalLocalPolynomial f p).eval w‖ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hpos : ∀ γ : ℂ, ‖γ‖ ≤ 1 → 0 < ‖1 - γ * w‖ := by
    intro γ hγ
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - γ * w‖ + ‖γ * w‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 - γ * w) + γ * w‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg γ, norm_nonneg w]
  rw [reciprocalLocalPolynomial_eval_eq f p, norm_mul]
  exact mul_pos (hpos _ hα) (hpos _ hβ)

/-- The log-ratio at a sign `ξ = ±1`: linear term plus pointwise-bounded quadratic and cubic
parts. -/
private lemma log_ratio_sign_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {z₁ z₂ ξ : ℂ} (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ)
    (hξ : ξ = 1 ∨ ξ = -1) :
    Real.log ‖(reciprocalLocalPolynomial f p).eval (ξ * z₂)‖ -
        Real.log ‖(reciprocalLocalPolynomial f p).eval (ξ * z₁)‖ ≤
      ξ.re * normalizedHeckeCoeff f p * (z₁ - z₂).re + ‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3 := by
  have hξn : ‖ξ‖ = 1 := by rcases hξ with rfl | rfl <;> simp
  have hξ2 : ξ ^ 2 = 1 := by rcases hξ with rfl | rfl <;> norm_num
  have hw₁ : ‖ξ * z₁‖ ≤ 1 / 2 := by rw [norm_mul, hξn, one_mul]; linarith
  have hw₂ : ‖ξ * z₂‖ ≤ 1 / 2 := by rw [norm_mul, hξn, one_mul]; linarith
  obtain ⟨E₁, hE₁, h₁⟩ := log_norm_localPolynomial_expansion hRP f hp hw₁
  obtain ⟨E₂, hE₂, h₂⟩ := log_norm_localPolynomial_expansion hRP f hp hw₂
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  set c := satakeAlpha f p ^ 2 + satakeBeta f p ^ 2 with hc
  have hcn : ‖c‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [norm_nonneg (satakeAlpha f p), norm_nonneg (satakeBeta f p)]
  set L := normalizedHeckeCoeff f p
  rw [h₁, h₂, ← Complex.sub_re]
  have hexp : (-(L : ℂ) * (ξ * z₂) - c * (ξ * z₂) ^ 2 / 2 + E₂) -
      (-(L : ℂ) * (ξ * z₁) - c * (ξ * z₁) ^ 2 / 2 + E₁) =
      (L : ℂ) * (ξ * (z₁ - z₂)) + c * (z₁ ^ 2 - z₂ ^ 2) / 2 + (E₂ - E₁) := by
    have : (ξ * z₂) ^ 2 = z₂ ^ 2 := by rw [mul_pow, hξ2, one_mul]
    have h' : (ξ * z₁) ^ 2 = z₁ ^ 2 := by rw [mul_pow, hξ2, one_mul]
    rw [this, h']
    ring
  rw [hexp, Complex.add_re, Complex.add_re]
  have hlin : ((L : ℂ) * (ξ * (z₁ - z₂))).re = ξ.re * L * (z₁ - z₂).re := by
    have hξim : ξ.im = 0 := by rcases hξ with rfl | rfl <;> simp
    simp [Complex.mul_re, hξim]
    ring
  have hq : (c * (z₁ ^ 2 - z₂ ^ 2) / 2).re ≤ ‖z₁ ^ 2 - z₂ ^ 2‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    nlinarith [norm_nonneg (z₁ ^ 2 - z₂ ^ 2)]
  have he : (E₂ - E₁).re ≤ 4 * ρ ^ 3 := by
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h1 : ‖ξ * z₁‖ ^ 3 ≤ ρ ^ 3 := by
      rw [norm_mul, hξn, one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hz₁ 3
    have h2 : ‖ξ * z₂‖ ^ 3 ≤ ρ ^ 3 := by
      rw [norm_mul, hξn, one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hz₂ 3
    linarith
  rw [hlin]
  linarith

/-- Local ratio moment. For a fixed newform `f` (with `S = S_f`) and fixed `r ≥ 1` there is `C`
such that for every prime `p ≥ 5` outside `S`, all `s₁, s₂` with `Re s₁, Re s₂ ≥ 1/2`,
`z_a = p^{-s_a}`, and either law,
`log 𝔼_ν |Q_{f,p}(ξ_p z₂) / Q_{f,p}(ξ_p z₁)|^r ≤ r |z₁² - z₂²| + 2 r² |z₁ - z₂|² + C p^{-3/2}`. -/
theorem localRatio_log_moment_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {r : ℝ}
    (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (nu : ℕ → ℝ), (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
      ∀ (eta : ℕ → ℂ)
        (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
        (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
        (p : ℕ), Nat.Prime p → 5 ≤ p → p ∉ badPrimes f →
        ∀ s₁ s₂ z₁ z₂ : ℂ, 1 / 2 ≤ s₁.re → 1 / 2 ≤ s₂.re →
        z₁ = (p : ℂ) ^ (-s₁) → z₂ = (p : ℂ) ^ (-s₂) →
          Real.log (∫ ω, ‖(reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * z₂) /
                (reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * z₁)‖ ^ r
              ∂(primeModelMeasure nu (badPrimes f) eta hnu heta)) ≤
            r * ‖z₁ ^ 2 - z₂ ^ 2‖ + 2 * r ^ 2 * ‖z₁ - z₂‖ ^ 2 + C * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  refine ⟨4 * r + 1, by positivity, ?_⟩
  intro nu _ eta hnu heta p hp hp5 hpS s₁ s₂ z₁ z₂ hs₁ hs₂ hz₁ hz₂
  set Q := reciprocalLocalPolynomial f p with hQ
  set g : Fin 3 → ℝ := fun i =>
    ‖Q.eval ((((i : ℕ) : ℂ) - 1) * z₂) / Q.eval ((((i : ℕ) : ℂ) - 1) * z₁)‖ ^ r with hg
  have hint := integral_single_coordinate nu (badPrimes f) eta hnu heta hp hpS g
  have hint' : ∫ ω, ‖Q.eval (decodePrimeState ω p * z₂) / Q.eval (decodePrimeState ω p * z₁)‖ ^ r
      ∂(primeModelMeasure nu (badPrimes f) eta hnu heta) =
      (1 - nu p) / 2 * g 0 + nu p * g 1 + (1 - nu p) / 2 * g 2 := hint
  rw [hint']
  clear hint hint'
  obtain ⟨hν0, hν1⟩ := hnu p hp hpS
  -- size of `z_a`
  set ρ : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) with hρdef
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  have hρ : ρ ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h4]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have hzn : ∀ (s z : ℂ), 1 / 2 ≤ s.re → z = (p : ℂ) ^ (-s) → ‖z‖ ≤ ρ := by
    intro s z hs hz
    rw [hz, Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
  have hz₁n := hzn s₁ z₁ hs₁ hz₁
  have hz₂n := hzn s₂ z₂ hs₂ hz₂
  have hρ3 : ρ ^ 3 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  -- the three values
  have hg1 : g 1 = 1 := by
    simp only [hg, hQ, reciprocalLocalPolynomial]
    split_ifs <;> simp
  have hgξ : ∀ ξ : ℂ, (ξ = 1 ∨ ξ = -1) →
      ‖Q.eval (ξ * z₂) / Q.eval (ξ * z₁)‖ ^ r ≤
        Real.exp (r * (ξ.re * normalizedHeckeCoeff f p * (z₁ - z₂).re)) *
          Real.exp (r * (‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3)) := by
    intro ξ hξ
    have hξn : ‖ξ‖ = 1 := by rcases hξ with rfl | rfl <;> simp
    have hA := localPolynomial_norm_pos hRP f hp (w := ξ * z₂)
      (by rw [norm_mul, hξn, one_mul]; linarith)
    have hB := localPolynomial_norm_pos hRP f hp (w := ξ * z₁)
      (by rw [norm_mul, hξn, one_mul]; linarith)
    have hl := log_ratio_sign_le hRP f hp hρ hz₁n hz₂n hξ
    rw [norm_div, Real.rpow_def_of_pos (div_pos hA hB), Real.log_div hA.ne' hB.ne',
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hg0 : g 0 ≤ Real.exp (r * (-1 * normalizedHeckeCoeff f p * (z₁ - z₂).re)) *
      Real.exp (r * (‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3)) := by
    have e : g 0 = ‖Q.eval (-1 * z₂) / Q.eval (-1 * z₁)‖ ^ r := by
      simp only [hg]; norm_num
    rw [e]
    simpa using hgξ (-1) (Or.inr rfl)
  have hg2 : g 2 ≤ Real.exp (r * (1 * normalizedHeckeCoeff f p * (z₁ - z₂).re)) *
      Real.exp (r * (‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3)) := by
    have e : g 2 = ‖Q.eval (1 * z₂) / Q.eval (1 * z₁)‖ ^ r := by
      simp only [hg]; norm_num
    rw [e]
    simpa using hgξ 1 (Or.inl rfl)
  -- cosh bound for the linear term
  set x := r * normalizedHeckeCoeff f p * (z₁ - z₂).re with hx
  have hL : |normalizedHeckeCoeff f p| ≤ 2 := by
    obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
    have h := satakeAlpha_add_satakeBeta_eq f p
    have : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ ≤ 2 := by
      rw [← h]; exact (norm_add_le _ _).trans (by linarith)
    simpa using this
  have hcosh : (Real.exp (-x) + Real.exp x) / 2 ≤ Real.exp (2 * r ^ 2 * ‖z₁ - z₂‖ ^ 2) := by
    have hc := Real.cosh_le_exp_half_sq x
    rw [Real.cosh_eq] at hc
    refine (by linarith : (Real.exp (-x) + Real.exp x) / 2 ≤ Real.exp (x ^ 2 / 2)).trans ?_
    apply Real.exp_le_exp.mpr
    have hu : |(z₁ - z₂).re| ≤ ‖z₁ - z₂‖ := Complex.abs_re_le_norm _
    have hL2 : (normalizedHeckeCoeff f p) ^ 2 ≤ 4 := by
      nlinarith [abs_nonneg (normalizedHeckeCoeff f p), sq_abs (normalizedHeckeCoeff f p)]
    have hu2 : ((z₁ - z₂).re) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      nlinarith [abs_nonneg ((z₁ - z₂).re), sq_abs ((z₁ - z₂).re), norm_nonneg (z₁ - z₂)]
    rw [hx]
    have : (r * normalizedHeckeCoeff f p * (z₁ - z₂).re) ^ 2 =
        r ^ 2 * (normalizedHeckeCoeff f p) ^ 2 * ((z₁ - z₂).re) ^ 2 := by ring
    rw [this]
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith [mul_le_mul hL2 hu2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
  set M := Real.exp (r * (‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3)) with hM
  have hsum : (g 0 + g 2) / 2 ≤ Real.exp (2 * r ^ 2 * ‖z₁ - z₂‖ ^ 2) * M := by
    have e0 : r * (-1 * normalizedHeckeCoeff f p * (z₁ - z₂).re) = -x := by rw [hx]; ring
    have e2 : r * (1 * normalizedHeckeCoeff f p * (z₁ - z₂).re) = x := by rw [hx]; ring
    rw [e0] at hg0
    rw [e2] at hg2
    have hM0 : 0 ≤ M := (Real.exp_pos _).le
    nlinarith
  set T := r * ‖z₁ ^ 2 - z₂ ^ 2‖ + 2 * r ^ 2 * ‖z₁ - z₂‖ ^ 2 +
    (4 * r + 1) * (p : ℝ) ^ (-(3 / 2 : ℝ)) with hT
  have hp32 : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hT0 : 0 ≤ T := by positivity
  have hsumT : (g 0 + g 2) / 2 ≤ Real.exp T := by
    refine hsum.trans ?_
    rw [hM, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hT, ← hρ3]
    have h3 := pow_nonneg hρ0 3
    have h : (4 * r + 1) * ρ ^ 3 = 4 * r * ρ ^ 3 + ρ ^ 3 := by ring
    have h' : r * (‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * ρ ^ 3) = r * ‖z₁ ^ 2 - z₂ ^ 2‖ + 4 * r * ρ ^ 3 := by
      ring
    rw [h, h']
    linarith
  have hgpos : ∀ i, 0 < g i := by
    intro i
    have hd : ‖(((i : ℕ) : ℂ) - 1)‖ ≤ 1 := by
      fin_cases i
      · simp
      · simp
      · norm_num
    have hw : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖(((i : ℕ) : ℂ) - 1) * z‖ ≤ 1 / 2 := by
      intro z hz
      rw [norm_mul]
      calc ‖(((i : ℕ) : ℂ) - 1)‖ * ‖z‖ ≤ 1 * ρ :=
            mul_le_mul hd hz (norm_nonneg _) zero_le_one
        _ ≤ 1 / 2 := by linarith
    have hA := localPolynomial_norm_pos hRP f hp (hw z₂ hz₂n)
    have hB := localPolynomial_norm_pos hRP f hp (hw z₁ hz₁n)
    change 0 < ‖Q.eval ((((i : ℕ) : ℂ) - 1) * z₂) / Q.eval ((((i : ℕ) : ℂ) - 1) * z₁)‖ ^ r
    rw [norm_div]
    exact Real.rpow_pos_of_pos (div_pos hA hB) r
  have hE : 0 < (1 - nu p) / 2 * g 0 + nu p * g 1 + (1 - nu p) / 2 * g 2 := by
    rw [hg1]
    have h0 := hgpos 0
    have h2 := hgpos 2
    set m := min 1 ((g 0 + g 2) / 2) with hm
    have hm0 : 0 < m := lt_min one_pos (by linarith)
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ (g 0 + g 2) / 2 := min_le_right _ _
    have k1 := mul_nonneg hν0 (by linarith : (0 : ℝ) ≤ 1 - m)
    have k2 := mul_nonneg (by linarith [hν1] : (0 : ℝ) ≤ 1 - nu p)
      (by linarith : (0 : ℝ) ≤ (g 0 + g 2) / 2 - m)
    have he : (1 - nu p) / 2 * g 0 + nu p * 1 + (1 - nu p) / 2 * g 2 - m =
        nu p * (1 - m) + (1 - nu p) * ((g 0 + g 2) / 2 - m) := by ring
    linarith
  rw [Real.log_le_iff_le_exp hE]
  rw [hg1]
  have h1T : 1 ≤ Real.exp T := Real.one_le_exp hT0
  have hA := mul_le_mul_of_nonneg_left hsumT (by linarith [hν1] : (0 : ℝ) ≤ 1 - nu p)
  have hB := mul_le_mul_of_nonneg_left h1T hν0
  have he : (1 - nu p) / 2 * g 0 + nu p * 1 + (1 - nu p) / 2 * g 2 =
      (1 - nu p) * ((g 0 + g 2) / 2) + nu p * 1 := by ring
  rw [he]
  linarith

end AnalyticRankExpDecay
