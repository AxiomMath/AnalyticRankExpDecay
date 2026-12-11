module

public import AnalyticRankExpDecay.PrimeModel.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi

import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block moments: moments of finite Euler products

Bounds for finite products `∏_{p ∈ H} L_p(s, ξ_p)` of inverse local factors over unfixed primes,
for `Re s > 1/2`, under either law of the prime model. The local Euler logarithm
`ℓ(w) = -(log(1 - αw) + log(1 - βw))` is linear in `w` up to `O(|w|²)`; since the coordinates
are independent with mean `ν_p`, the `r`-th moment and the mean of the product factor over the
primes and are controlled by `∑_p p^{-2 Re s}`.

## Main results

* `localEulerLog`, `exp_localEulerLog`, `localEulerLog_sub_linear`: the local Euler logarithm and
  its linear approximation.
* `abs_normalizedHeckeCoeff_prime_le_two`: `|λ_f(p)| ≤ 2` at every prime.
* `eulerFac`: the inverse local factor at a state.
* `integral_prod_norm_rpow_le`: moments of finite Euler products.
* `integral_prod_sub_one_le`: the mean of a finite Euler product is close to `1`.
* `norm_prod_eulerFac_le`, `measurable_prod_eulerFac`: pointwise bound and measurability.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### The local Euler logarithm -/

/-- `‖1 - γ w‖ ≥ 1/4` for `‖γ‖ ≤ 1`, `‖w‖ ≤ 3/4`. -/
private lemma norm_one_sub_ge_quarter {γ w : ℂ} (hγ : ‖γ‖ ≤ 1) (hw : ‖w‖ ≤ 3 / 4) :
    1 / 4 ≤ ‖1 - γ * w‖ := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - γ * w‖ + ‖γ * w‖ := by
    calc ‖(1 : ℂ)‖ = ‖(1 - γ * w) + γ * w‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_mul, norm_one] at h1
  nlinarith [norm_nonneg γ, norm_nonneg w]

/-- The local Euler logarithm `ℓ(w) = -(log(1-αw) + log(1-βw))`. -/
noncomputable def localEulerLog (f : HolomorphicNewform) (p : ℕ) (w : ℂ) : ℂ :=
  -(Complex.log (1 - satakeAlpha f p * w) + Complex.log (1 - satakeBeta f p * w))

lemma exp_localEulerLog (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    Complex.exp (localEulerLog f p w) = ((reciprocalLocalPolynomial f p).eval w)⁻¹ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have h1 : 1 - satakeAlpha f p * w ≠ 0 := by
    intro h; have := norm_one_sub_ge_quarter hα hw; rw [h, norm_zero] at this; linarith
  have h2 : 1 - satakeBeta f p * w ≠ 0 := by
    intro h; have := norm_one_sub_ge_quarter hβ hw; rw [h, norm_zero] at this; linarith
  rw [localEulerLog, Complex.exp_neg, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2,
    reciprocalLocalPolynomial_eval_eq f p]

lemma localEulerLog_sub_linear (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    ‖localEulerLog f p w - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * w‖ ≤ 4 * ‖w‖ ^ 2 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have key : ∀ γ : ℂ, ‖γ‖ ≤ 1 → ‖Complex.log (1 - γ * w) + γ * w‖ ≤ 2 * ‖w‖ ^ 2 := by
    intro γ hγ
    set x : ℂ := -(γ * w) with hx
    have hxn : ‖x‖ ≤ ‖w‖ := by
      rw [hx, norm_neg, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hγ
    have hx1 : ‖x‖ < 1 := by linarith
    have h := Complex.norm_log_sub_logTaylor_le 1 hx1
    have hT : Complex.logTaylor (1 + 1) x = x := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
    rw [hT] at h
    have hinv : (1 - ‖x‖)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have e : Complex.log (1 - γ * w) + γ * w = Complex.log (1 + x) - x := by
      rw [hx]; ring_nf
    rw [e]
    have hx2 : ‖x‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
    calc _ ≤ ‖x‖ ^ (1 + 1) * (1 - ‖x‖)⁻¹ / ((1 : ℕ) + 1) := h
      _ ≤ ‖x‖ ^ 2 * 4 / 2 := by
          norm_num
          gcongr
      _ ≤ 2 * ‖w‖ ^ 2 := by nlinarith
  have e : localEulerLog f p w - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * w =
      -((Complex.log (1 - satakeAlpha f p * w) + satakeAlpha f p * w) +
        (Complex.log (1 - satakeBeta f p * w) + satakeBeta f p * w)) := by
    rw [localEulerLog, ← satakeAlpha_add_satakeBeta_eq]; ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith [key _ hα, key _ hβ]

private lemma localPolynomial_norm_ge (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    1 / 16 ≤ ‖(reciprocalLocalPolynomial f p).eval w‖ := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  rw [reciprocalLocalPolynomial_eval_eq f p, norm_mul]
  have h1 := norm_one_sub_ge_quarter hα hw
  have h2 := norm_one_sub_ge_quarter hβ hw
  nlinarith

/-- Second-order remainder of the inverse local factor: `|Q(w)⁻¹ - 1 - λ w| ≤ 112 |w|²`. -/
private lemma inv_localPolynomial_sub_linear (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    ‖((reciprocalLocalPolynomial f p).eval w)⁻¹ - 1 -
        ((normalizedHeckeCoeff f p : ℝ) : ℂ) * w‖ ≤ 112 * ‖w‖ ^ 2 := by
  set Q := (reciprocalLocalPolynomial f p).eval w with hQ
  set L : ℂ := ((normalizedHeckeCoeff f p : ℝ) : ℂ) with hL
  set e : ℂ := if p ∣ level f then 0 else 1 with he
  have hQn : 1 / 16 ≤ ‖Q‖ := localPolynomial_norm_ge hRP f hp hw
  have hQ0 : Q ≠ 0 := by intro h; rw [h, norm_zero] at hQn; linarith
  have hQe : Q = 1 - L * w + e * w ^ 2 := reciprocalLocalPolynomial_eval_eq_quadratic f p w
  have hen : ‖e‖ ≤ 1 := by rw [he]; split_ifs <;> simp
  have hLn : ‖L‖ ≤ 2 := by
    rw [hL, Complex.norm_real,
        Real.norm_eq_abs]; exact abs_normalizedHeckeCoeff_prime_le_two hRP f hp
  have hid : Q⁻¹ - 1 - L * w = ((L ^ 2 - e) * w ^ 2 - e * L * w ^ 3) / Q := by
    field_simp
    rw [hQe]
    ring
  rw [hid, norm_div]
  have hnum : ‖(L ^ 2 - e) * w ^ 2 - e * L * w ^ 3‖ ≤ 7 * ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖L ^ 2 - e‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow]; nlinarith [norm_nonneg L]
    have hw0 := norm_nonneg w
    have h3 : ‖w‖ ^ 3 ≤ 3 / 4 * ‖w‖ ^ 2 := by
      have : ‖w‖ ^ 3 = ‖w‖ * ‖w‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hw (by positivity)
    have h4 : ‖e‖ * ‖L‖ ≤ 2 := by nlinarith [norm_nonneg e, norm_nonneg L]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖),
      mul_le_mul_of_nonneg_right h4 (pow_nonneg hw0 3), pow_nonneg hw0 3]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg ‖w‖]

/-- The coordinate laws are probability-like weights. -/
private lemma primeStateLaw_nonneg {nu : ℕ → ℝ} {p : ℕ} (h : nu p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) : 0 ≤ primeStateLaw nu p i := by
  fin_cases i <;> simp [primeStateLaw] <;> linarith [h.1, h.2]

/-- Expectation of a product of single-coordinate functions over a finite set of unfixed
primes. -/
private lemma integral_prod_primeStateLaw {𝕜 : Type*} [RCLike 𝕜] (nu : ℕ → ℝ) (S : Finset ℕ)
    (eta : ℕ → ℂ) (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) (φ : ℕ → Fin 3 → 𝕜) :
    ∫ ω, ∏ p ∈ H, φ p (ω p) ∂(primeModelMeasure nu S eta hnu heta) =
      ∏ p ∈ H, ∑ i : Fin 3, ((primeStateLaw nu p i : ℝ) : 𝕜) * φ p i := by
  classical
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  have hfun : (fun ω : ℕ → Fin 3 => ∏ p ∈ H, φ p (ω p)) =
      fun ω => (fun ξ : ↥H → Fin 3 => ∏ p : ↥H, φ p (ξ p)) (H.restrict ω) := by
    funext ω
    simp only [Finset.restrict]
    exact (Finset.prod_coe_sort H (fun p => φ p (ω p))).symm
  rw [hfun]
  change (∫ ω, _ ∂Measure.infinitePi (primeModelCoordinate nu S eta)) = _
  rw [integral_restrict_infinitePi (primeModelCoordinate nu S eta)
    (f := fun ξ : ↥H → Fin 3 => ∏ p : ↥H, φ p (ξ p)) (Measurable.of_discrete).aestronglyMeasurable,
    integral_fintype_prod_eq_prod (f := fun (p : ↥H) (i : Fin 3) => φ p i)]
  rw [← Finset.prod_coe_sort H]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hH p p.property
  have hν := hnu p hp.1 hp.2
  have hcoord : primeModelCoordinate nu S eta p = primeStateMeasure nu p := by
    simp [primeModelCoordinate, hp.2, hp.1]
  rw [hcoord]
  have := isProbabilityMeasure_primeStateMeasure nu p hν
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.real]
  have : primeStateMeasure nu p {j} = ENNReal.ofReal (primeStateLaw nu p j) := by
    fin_cases j <;> simp [primeStateMeasure, Fin.sum_univ_three, Measure.dirac_apply']
  rw [this, ENNReal.toReal_ofReal (primeStateLaw_nonneg hν j), RCLike.real_smul_eq_coe_mul]

private lemma sum_primeStateLaw_real (nu : ℕ → ℝ) (p : ℕ) (φ : Fin 3 → ℝ) :
    ∑ i : Fin 3, primeStateLaw nu p i * φ i =
      (1 - nu p) / 2 * φ 0 + nu p * φ 1 + (1 - nu p) / 2 * φ 2 := by
  simp [Fin.sum_univ_three, primeStateLaw]

private lemma sum_primeStateLaw_complex (nu : ℕ → ℝ) (p : ℕ) (φ : Fin 3 → ℂ) :
    ∑ i : Fin 3, ((primeStateLaw nu p i : ℝ) : ℂ) * φ i =
      (((1 - nu p) / 2 : ℝ) : ℂ) * φ 0 + ((nu p : ℝ) : ℂ) * φ 1 +
        (((1 - nu p) / 2 : ℝ) : ℂ) * φ 2 := by
  simp [Fin.sum_univ_three, primeStateLaw]

/-- One-coordinate moment bound: `𝔼 |Q(ξ z)|^{-q} ≤ exp((2q² + 4q)|z|²)`. -/
private lemma coord_moment_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {nu : ℕ → ℝ} (hν : nu p ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    {q : ℝ} (hq : 0 ≤ q) :
    ∑ i : Fin 3, ((primeStateLaw nu p i : ℝ) : ℝ) *
        ‖((reciprocalLocalPolynomial f p).eval ((((i : ℕ) : ℂ) - 1) * z))⁻¹‖ ^ q ≤
      Real.exp ((2 * q ^ 2 + 4 * q) * ‖z‖ ^ 2) := by
  set L := normalizedHeckeCoeff f p with hL
  set u := z.re with hu
  have hsign : ∀ x : ℂ, (x = 1 ∨ x = -1) →
      ‖((reciprocalLocalPolynomial f p).eval (x * z))⁻¹‖ ^ q ≤
        Real.exp (q * (x.re * L * u) + 4 * q * ‖z‖ ^ 2) := by
    intro x hx
    have hxn : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp
    have hw : ‖x * z‖ ≤ 3 / 4 := by rw [norm_mul, hxn, one_mul]; exact hz
    rw [← exp_localEulerLog hRP f hp hw, Complex.norm_exp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    apply Real.exp_le_exp.mpr
    have h := localEulerLog_sub_linear hRP f hp hw
    have hre : (localEulerLog f p (x * z)).re ≤ x.re * L * u + 4 * ‖z‖ ^ 2 := by
      have h1 := Complex.re_le_norm (localEulerLog f p (x * z) - ((L : ℝ) : ℂ) * (x * z))
      rw [Complex.sub_re] at h1
      have hxim : x.im = 0 := by rcases hx with rfl | rfl <;> simp
      have h2 : (((L : ℝ) : ℂ) * (x * z)).re = x.re * L * u := by
        simp [Complex.mul_re, hxim, hu]; ring
      rw [h2] at h1
      rw [norm_mul, hxn, one_mul] at h
      linarith
    nlinarith
  have h0 : ‖((reciprocalLocalPolynomial f p).eval (((((0 : Fin 3) : ℕ) : ℂ) - 1) * z))⁻¹‖ ^ q
      ≤ Real.exp (q * (-1 * L * u) + 4 * q * ‖z‖ ^ 2) := by
    have := hsign (-1) (Or.inr rfl); simpa using this
  have h2 : ‖((reciprocalLocalPolynomial f p).eval (((((2 : Fin 3) : ℕ) : ℂ) - 1) * z))⁻¹‖ ^ q
      ≤ Real.exp (q * (1 * L * u) + 4 * q * ‖z‖ ^ 2) := by
    have e : (((2 : Fin 3) : ℕ) : ℂ) - 1 = 1 := by norm_num
    rw [e]; have := hsign 1 (Or.inl rfl); simpa using this
  have h1 : ‖((reciprocalLocalPolynomial f p).eval (((((1 : Fin 3) : ℕ) : ℂ) - 1) * z))⁻¹‖ ^ q
      = 1 := by
    have e : (((1 : Fin 3) : ℕ) : ℂ) - 1 = 0 := by norm_num
    rw [e, zero_mul]
    simp only [reciprocalLocalPolynomial]
    split_ifs <;> simp
  rw [sum_primeStateLaw_real nu p (fun i =>
    ‖((reciprocalLocalPolynomial f p).eval ((((i : ℕ) : ℂ) - 1) * z))⁻¹‖ ^ q)]
  rw [h1]
  set M := Real.exp (4 * q * ‖z‖ ^ 2) with hM
  set c := Real.cosh (q * L * u) with hc
  have ec : (Real.exp (q * (-1 * L * u) + 4 * q * ‖z‖ ^ 2) +
      Real.exp (q * (1 * L * u) + 4 * q * ‖z‖ ^ 2)) / 2 = c * M := by
    rw [hc, hM, Real.cosh_eq, Real.exp_add, Real.exp_add]
    ring_nf
  have hc1 : 1 ≤ c := Real.one_le_cosh _
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hcb : c ≤ Real.exp (2 * q ^ 2 * ‖z‖ ^ 2) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
    have hL2 : L ^ 2 ≤ 4 := by
      have := abs_normalizedHeckeCoeff_prime_le_two hRP f hp
      nlinarith [abs_nonneg L, sq_abs L]
    have hu2 : u ^ 2 ≤ ‖z‖ ^ 2 := by
      have := Complex.abs_re_le_norm z
      nlinarith [abs_nonneg u, sq_abs u, norm_nonneg z]
    have : (q * L * u) ^ 2 = q ^ 2 * (L ^ 2 * u ^ 2) := by ring
    rw [this]
    nlinarith [mul_le_mul hL2 hu2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4), sq_nonneg q]
  have hfin : Real.exp ((2 * q ^ 2 + 4 * q) * ‖z‖ ^ 2) = Real.exp (2 * q ^ 2 * ‖z‖ ^ 2) * M := by
    rw [hM, ← Real.exp_add]; ring_nf
  rw [hfin]
  have hA := mul_le_mul_of_nonneg_left h0 (by linarith [hν.2] : (0 : ℝ) ≤ (1 - nu p) / 2)
  have hB := mul_le_mul_of_nonneg_left h2 (by linarith [hν.2] : (0 : ℝ) ≤ (1 - nu p) / 2)
  have hcM : c * M ≤ Real.exp (2 * q ^ 2 * ‖z‖ ^ 2) * M :=
    mul_le_mul_of_nonneg_right hcb (by linarith)
  have key : (1 - nu p) / 2 * Real.exp (q * (-1 * L * u) + 4 * q * ‖z‖ ^ 2) +
      (1 - nu p) / 2 * Real.exp (q * (1 * L * u) + 4 * q * ‖z‖ ^ 2) = (1 - nu p) * (c * M) := by
    rw [← ec]; ring
  have hcM1 : 1 ≤ c * M := by nlinarith
  nlinarith [hν.1, hν.2]

/-- One-coordinate mean: `|𝔼 Q(ξ z)⁻¹ - 1| ≤ 112 |z|²`. -/
private lemma coord_mean_sub_one_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {nu : ℕ → ℝ} (hν : nu p ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    ‖∑ i : Fin 3, ((primeStateLaw nu p i : ℝ) : ℂ) *
        ((reciprocalLocalPolynomial f p).eval ((((i : ℕ) : ℂ) - 1) * z))⁻¹ - 1‖ ≤
      112 * ‖z‖ ^ 2 := by
  set L : ℂ := ((normalizedHeckeCoeff f p : ℝ) : ℂ)
  set g : ℂ → ℂ := fun w => ((reciprocalLocalPolynomial f p).eval w)⁻¹ - 1 - L * w with hg
  have hgz : ‖g z‖ ≤ 112 * ‖z‖ ^ 2 := inv_localPolynomial_sub_linear hRP f hp hz
  have hgmz : ‖g (-z)‖ ≤ 112 * ‖z‖ ^ 2 := by
    have := inv_localPolynomial_sub_linear hRP f hp (w := -z) (by rw [norm_neg]; exact hz)
    rwa [norm_neg] at this
  rw [sum_primeStateLaw_complex nu p (fun i =>
    ((reciprocalLocalPolynomial f p).eval ((((i : ℕ) : ℂ) - 1) * z))⁻¹)]
  have e0 : (((0 : Fin 3) : ℕ) : ℂ) - 1 = -1 := by norm_num
  have e1 : (((1 : Fin 3) : ℕ) : ℂ) - 1 = 0 := by norm_num
  have e2 : (((2 : Fin 3) : ℕ) : ℂ) - 1 = 1 := by norm_num
  rw [e0, e1, e2, zero_mul, neg_one_mul, one_mul]
  have hQ0 : ((reciprocalLocalPolynomial f p).eval 0)⁻¹ = 1 := by
    simp only [reciprocalLocalPolynomial]
    split_ifs <;> simp
  rw [hQ0]
  have hF : ∀ w, ((reciprocalLocalPolynomial f p).eval w)⁻¹ = 1 + L * w + g w := by
    intro w; simp only [hg]; ring
  rw [hF z, hF (-z)]
  have e : (((1 - nu p) / 2 : ℝ) : ℂ) * (1 + L * -z + g (-z)) + ((nu p : ℝ) : ℂ) * 1 +
      (((1 - nu p) / 2 : ℝ) : ℂ) * (1 + L * z + g z) - 1 =
      (((1 - nu p) / 2 : ℝ) : ℂ) * (g (-z) + g z) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hν.2] : (0 : ℝ) ≤ (1 - nu p) / 2)]
  have hs : ‖g (-z) + g z‖ ≤ 224 * ‖z‖ ^ 2 := (norm_add_le _ _).trans (by linarith)
  have hk : (1 - nu p) / 2 ≤ 1 / 2 := by linarith [hν.1]
  nlinarith [norm_nonneg (g (-z) + g z), sq_nonneg ‖z‖, hν.1, hν.2]

/-- The inverse local factor at a state `x`. -/
noncomputable def eulerFac (f : HolomorphicNewform) (s : ℂ) (p : ℕ) (x : ℂ) : ℂ :=
  ((reciprocalLocalPolynomial f p).eval (x * (p : ℂ) ^ (-s)))⁻¹

lemma norm_prime_cpow_le (s : ℂ) (hs : 1 / 2 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 4 ∧ ‖(p : ℂ) ^ (-s)‖ ^ 2 = (p : ℝ) ^ (-(2 * s.re)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp only [Complex.neg_re]
  constructor
  · have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have h2 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring

/-- `|∏ m_p - 1| ≤ exp(∑ |m_p - 1|) - 1`. -/
private lemma norm_prod_sub_one_le (H : Finset ℕ) (m : ℕ → ℂ) :
    ‖∏ p ∈ H, m p - 1‖ ≤ Real.exp (∑ p ∈ H, ‖m p - 1‖) - 1 := by
  classical
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    set P := ∏ p ∈ H, m p
    set E := Real.exp (∑ p ∈ H, ‖m p - 1‖)
    have hP : ‖P‖ ≤ E := by
      have : ‖P‖ ≤ ‖P - 1‖ + 1 := by
        calc ‖P‖ = ‖(P - 1) + 1‖ := by ring_nf
          _ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = _ := by simp
      linarith
    have e : m a * P - 1 = (m a - 1) * P + (P - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := Real.add_one_le_exp ‖m a - 1‖
    have hE : 0 ≤ E := (Real.exp_pos _).le
    nlinarith [norm_nonneg (m a - 1), norm_nonneg P]

/-- Moments of finite Euler products over unfixed primes. -/
lemma integral_prod_norm_rpow_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, ‖∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)‖ ^ q
        ∂(primeModelMeasure nu S eta hnu heta) ≤
      Real.exp ((2 * q ^ 2 + 4 * q) * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) := by
  have hfun : (fun ω : ℕ → Fin 3 => ‖∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)‖ ^ q) =
      fun ω => ∏ p ∈ H,
        (fun (p : ℕ) (i : Fin 3) => ‖eulerFac f s p (((i : ℕ) : ℂ) - 1)‖ ^ q) p (ω p) := by
    funext ω
    rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
    rfl
  rw [hfun, integral_prod_primeStateLaw (𝕜 := ℝ) nu S eta hnu heta H hH
    (fun (p : ℕ) (i : Fin 3) => ‖eulerFac f s p (((i : ℕ) : ℂ) - 1)‖ ^ q), Finset.mul_sum,
    Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (by simpa using primeStateLaw_nonneg (hnu p (hH p hp).1 (hH p hp).2) i)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · intro p hp
    have hz := norm_prime_cpow_le s hs (hH p hp).1
    have h := coord_moment_le hRP f (hH p hp).1 (hnu p (hH p hp).1 (hH p hp).2) hz.1 hq
    rw [hz.2] at h
    simpa [eulerFac] using h

/-- Means of finite Euler products over unfixed primes. -/
lemma integral_prod_sub_one_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (H : Finset ℕ)
    (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ S) :
    ‖∫ ω, ∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)
        ∂(primeModelMeasure nu S eta hnu heta) - 1‖ ≤
      Real.exp (112 * ∑ p ∈ H, (p : ℝ) ^ (-(2 * s.re))) - 1 := by
  have hfun : (fun ω : ℕ → Fin 3 => ∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)) =
      fun ω => ∏ p ∈ H,
        (fun (p : ℕ) (i : Fin 3) => eulerFac f s p (((i : ℕ) : ℂ) - 1)) p (ω p) := rfl
  rw [hfun, integral_prod_primeStateLaw (𝕜 := ℂ) nu S eta hnu heta H hH
    (fun (p : ℕ) (i : Fin 3) => eulerFac f s p (((i : ℕ) : ℂ) - 1))]
  refine (norm_prod_sub_one_le H _).trans ?_
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hz := norm_prime_cpow_le s hs (hH p hp).1
  have h := coord_mean_sub_one_le hRP f (hH p hp).1 (hnu p (hH p hp).1 (hH p hp).2) hz.1
  rw [hz.2] at h
  exact h

private lemma eulerFac_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) {p : ℕ} (hp : p.Prime) (i : Fin 3) :
    ‖eulerFac f s p (((i : ℕ) : ℂ) - 1)‖ ≤ 16 := by
  have hz := (norm_prime_cpow_le s hs hp).1
  have hx : ‖(((i : ℕ) : ℂ) - 1)‖ ≤ 1 := by
    fin_cases i
    · simp
    · simp
    · norm_num
  have hw : ‖(((i : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
    rw [norm_mul]
    calc _ ≤ 1 * (3 / 4) := mul_le_mul hx hz (norm_nonneg _) zero_le_one
      _ = 3 / 4 := one_mul _
  have h := localPolynomial_norm_ge hRP f hp hw
  rw [eulerFac, norm_inv]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

lemma measurable_prod_eulerFac (f : HolomorphicNewform) (s : ℂ) (H : Finset ℕ) :
    Measurable (fun ω : ℕ → Fin 3 => ∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)) := by
  apply Finset.measurable_prod
  intro p _
  exact (measurable_of_finite (fun i : Fin 3 => eulerFac f s p (((i : ℕ) : ℂ) - 1))).comp
    (measurable_pi_apply p)

lemma norm_prod_eulerFac_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {s : ℂ}
    (hs : 1 / 2 < s.re) (H : Finset ℕ) (hH : ∀ p ∈ H, Nat.Prime p) (ω : ℕ → Fin 3) :
    ‖∏ p ∈ H, eulerFac f s p (decodePrimeState ω p)‖ ≤ 16 ^ H.card := by
  rw [norm_prod]
  calc ∏ p ∈ H, ‖eulerFac f s p (decodePrimeState ω p)‖ ≤ ∏ _p ∈ H, (16 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun p hp => eulerFac_norm_le hRP f hs (hH p hp) (ω p))
    _ = 16 ^ H.card := by rw [Finset.prod_const]

/-- AM-GM: `t^r ≤ (λ t² + t^{2r-2}/λ)/2`. -/
lemma rpow_le_amgm {t r l : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) (hl : 0 < l) :
    t ^ r ≤ (l * t ^ 2 + t ^ (2 * r - 2) / l) / 2 := by
  have h1 : t ^ r = t * t ^ (r - 1) := by
    rw [← Real.rpow_one_add' ht (by linarith)]; ring_nf
  have h2 : t ^ (2 * r - 2) = (t ^ (r - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; ring_nf
  rw [h1, h2]
  set b := t ^ (r - 1)
  have hsq : 0 ≤ (l * t - b) ^ 2 := sq_nonneg _
  have e : (l * t ^ 2 + b ^ 2 / l) / 2 - t * b = (l * t - b) ^ 2 / (2 * l) := by
    field_simp; ring
  have : 0 ≤ (l * t - b) ^ 2 / (2 * l) := by positivity
  linarith

end AnalyticRankExpDecay
