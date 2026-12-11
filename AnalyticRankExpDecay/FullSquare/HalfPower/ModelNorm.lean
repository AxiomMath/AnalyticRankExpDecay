module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.FullSquare.HalfPower.ContourIdentity
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.PrimeSums

/-!
# The fourth norm of the reciprocal half power in the prime model

Under the squarefree law `ν^sf` (`squarefreeZeroMass`), the cutoff polynomial `P_X(σ)`
(`halfReciprocalPolynomial`) has fourth norm `‖P_X(σ)‖_{4,sf} ≪_f (log X)^{3/2}` uniformly in
`σ ≥ 1/2`.

The proof writes `P_X(σ)(ξ)` as the cutoff integral of the reciprocal half power over the good
primes `H ⊇ [2, X]` on the line `Re w = σ + 1/log X` (`halfPolynomial_eval_eq_integral`), applies
a weighted Hölder inequality to the fourth power of this integral, and takes the expectation over
the prime model: each prime contributes at most `e^{6/p}` (the local fourth moment), so the
expectation is at most `exp(6 ∑_{p ≤ X} 1/p) ≪ (log X)^6` by Mertens' theorem, while the kernel
integral `∫ |𝒦_X(1/log X + it)| dt` is bounded independently of `X` after rescaling.

## Main results

* `norm_reciprocalLocalPolynomial_eval_le`: `‖Q_{f,p}(z)‖ ≤ 4` for `‖z‖ ≤ 1`.
* `sqrt_fixedReciprocal_le`: `E_S(σ)^{1/2} ≤ (4^{|S|})^{1/2}` for `σ ≥ 0`.
* `halfReciprocalPolynomial_modelNorm_le`: `‖P_X(σ)‖_{4,sf} ≤ C_f (log X)^{3/2}` for `X ≥ 3`,
  `σ ≥ 1/2`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-! ### The local fourth moment -/

private theorem one_add_six_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + 6 * x + x ^ 2 ≤ Real.exp (6 * x) := by
  have h := Real.add_one_le_exp (3 * x)
  have h2 : Real.exp (6 * x) = Real.exp (3 * x) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h3 : 0 ≤ 3 * x + 1 := by linarith
  nlinarith [pow_le_pow_left₀ h3 h 2]

private theorem norm_cpow_sq_le {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖(p : ℂ) ^ (-w)‖ ^ 2 ≤ 1 / p := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p)]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  calc (p : ℝ) ^ (-w.re * ((2 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hp1
        push_cast
        linarith
    _ = 1 / p := by rw [Real.rpow_neg_one, one_div]

/-- `E |Q_{f,p}(ξ_p z)|^2 ≤ e^{6/p}` under the squarefree law, for `|z| ≤ p^{-1/2}`. -/
private theorem local_fourth_moment (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ∑ j : Fin 3, primeStateLaw squarefreeZeroMass p j *
      ‖(1 - satakeAlpha f p * ((((j : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-w))) *
        (1 - satakeBeta f p * ((((j : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-w)))‖ ^ 2 ≤
      Real.exp (6 / p) := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  set α := satakeAlpha f p
  set β := satakeBeta f p
  set z : ℂ := (p : ℂ) ^ (-w)
  set ν := squarefreeZeroMass p with hν
  have hν0 : 0 ≤ ν := by rw [hν, squarefreeZeroMass]; positivity
  have hν1 : ν ≤ 1 := by
    rw [hν, squarefreeZeroMass]
    apply inv_le_one_of_one_le₀
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr2 : r ^ 2 ≤ 1 / p := norm_cpow_sq_le hp hw
  set X : ℂ := 1 + α * β * z ^ 2
  set Y : ℂ := (α + β) * z
  have hplus : (1 - α * ((((2 : Fin 3) : ℕ) : ℂ) - 1) * z) *
      (1 - β * ((((2 : Fin 3) : ℕ) : ℂ) - 1) * z) = X - Y := by
    simp [X, Y]; ring
  have hminus : (1 - α * ((((0 : Fin 3) : ℕ) : ℂ) - 1) * z) *
      (1 - β * ((((0 : Fin 3) : ℕ) : ℂ) - 1) * z) = X + Y := by
    simp [X, Y]; ring
  have hX : ‖X‖ ≤ 1 + r ^ 2 := by
    calc ‖X‖ ≤ ‖(1 : ℂ)‖ + ‖α * β * z ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖α‖ * ‖β‖ * r ^ 2 := by rw [norm_one, norm_mul, norm_mul, norm_pow]
      _ ≤ 1 + 1 * 1 * r ^ 2 := by gcongr
      _ = 1 + r ^ 2 := by ring
  have hY : ‖Y‖ ≤ 2 * r := by
    calc ‖Y‖ = ‖α + β‖ * r := norm_mul _ _
      _ ≤ (‖α‖ + ‖β‖) * r := by gcongr; exact norm_add_le _ _
      _ ≤ (1 + 1) * r := by gcongr
      _ = 2 * r := by ring
  have hpar := parallelogram_law_with_norm ℝ X Y
  have hsum : ‖X + Y‖ ^ 2 + ‖X - Y‖ ^ 2 ≤ 2 * (1 + 6 * r ^ 2 + (r ^ 2) ^ 2) := by
    have h1 : ‖X‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    have h2 : ‖Y‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
    nlinarith
  rw [Fin.sum_univ_three]
  simp only [mul_assoc] at hplus hminus
  rw [hminus, hplus]
  have hmid : (((1 : Fin 3) : ℕ) : ℂ) - 1 = 0 := by simp
  rw [hmid]
  simp only [zero_mul, mul_zero, sub_zero, mul_one, norm_one, one_pow]
  have hl0 : primeStateLaw squarefreeZeroMass p 0 = (1 - ν) / 2 := by simp [primeStateLaw, ν]
  have hl1 : primeStateLaw squarefreeZeroMass p 1 = ν := by simp [primeStateLaw, ν]
  have hl2 : primeStateLaw squarefreeZeroMass p 2 = (1 - ν) / 2 := by simp [primeStateLaw, ν]
  rw [hl0, hl1, hl2]
  have hq : 0 ≤ 6 * r ^ 2 + (r ^ 2) ^ 2 := by positivity
  have hb : 1 + 6 * r ^ 2 + (r ^ 2) ^ 2 ≤ Real.exp (6 / p) := by
    calc 1 + 6 * r ^ 2 + (r ^ 2) ^ 2 ≤ Real.exp (6 * r ^ 2) := one_add_six_le_exp (by positivity)
      _ ≤ Real.exp (6 / p) := by
        apply Real.exp_le_exp.mpr
        have : 6 * r ^ 2 ≤ 6 * (1 / p) := by linarith
        linarith [show 6 * (1 / (p : ℝ)) = 6 / p by ring]
  nlinarith

/-! ### Norms of the reciprocal half power -/

/-- `|Q_{f,p}(z p^{-w})|`, written through the local roots. -/
private noncomputable def localNormFactor (f : HolomorphicNewform) (p : ℕ) (z w : ℂ) : ℝ :=
  ‖(1 - satakeAlpha f p * (z * (p : ℂ) ^ (-w))) * (1 - satakeBeta f p * (z * (p : ℂ) ^ (-w)))‖

private theorem norm_exp_neg_half_localEulerLogSeries (hRP : RamanujanPetersson)
    (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : 0 < w.re) :
    ‖Complex.exp (-(1 / 2 : ℂ) * localEulerLogSeries f p z w)‖ =
      Real.sqrt (localNormFactor f p z w) := by
  obtain ⟨hα, hβ⟩ := norm_satake_mul_lt_one hRP f hp hz hw
  rw [localNormFactor, ← exp_neg_localEulerLogSeries f p z w hα hβ, Complex.norm_exp,
      Complex.norm_exp]
  have h : (-localEulerLogSeries f p z w).re = 2 *
      (-(1 / 2 : ℂ) * localEulerLogSeries f p z w).re := by
    simp [Complex.mul_re]
  set x := (-(1 / 2 : ℂ) * localEulerLogSeries f p z w).re
  have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [h, h2, Real.sqrt_sq (Real.exp_pos _).le]

private theorem norm_exp_neg_half_goodEulerLog (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {H : Finset ℕ} (hH : ∀ p ∈ H, p.Prime) (xi : ℕ → ℂ) (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) {w : ℂ}
    (hw : 0 < w.re) :
    ‖Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi w)‖ =
      ∏ p ∈ H, Real.sqrt (localNormFactor f p (xi p) w) := by
  rw [goodEulerLog, Finset.mul_sum, Complex.exp_sum, norm_prod]
  exact Finset.prod_congr rfl fun p hp =>
    norm_exp_neg_half_localEulerLogSeries hRP f (hH p hp) (hxi p hp) hw

private theorem localNormFactor_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : 0 ≤ w.re) : localNormFactor f p z w ≤ 4 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hpw : ‖(p : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
  have hu : ‖z * (p : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg ((p : ℂ) ^ (-w))]
  have h1 : ∀ γ : ℂ, ‖γ‖ ≤ 1 → ‖1 - γ * (z * (p : ℂ) ^ (-w))‖ ≤ 2 := by
    intro γ hγ
    calc ‖1 - γ * (z * (p : ℂ) ^ (-w))‖ ≤ ‖(1 : ℂ)‖ + ‖γ * (z * (p : ℂ) ^ (-w))‖ := norm_sub_le _ _
      _ = 1 + ‖γ‖ * ‖z * (p : ℂ) ^ (-w)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  rw [localNormFactor, norm_mul]
  have := h1 _ hα
  have := h1 _ hβ
  nlinarith [norm_nonneg (1 - satakeAlpha f p * (z * (p : ℂ) ^ (-w))),
    norm_nonneg (1 - satakeBeta f p * (z * (p : ℂ) ^ (-w)))]

private theorem localNormFactor_continuous (f : HolomorphicNewform) {p : ℕ} (hp : p ≠ 0) (z : ℂ)
    {w : ℝ → ℂ} (hw : Continuous w) : Continuous fun t => localNormFactor f p z (w t) := by
  unfold localNormFactor
  have hc : Continuous fun t => (p : ℂ) ^ (-(w t)) :=
    Continuous.const_cpow hw.neg (Or.inl (by exact_mod_cast hp))
  fun_prop

/-! ### A weighted Hölder inequality -/

private theorem weighted_cauchy_schwarz {k G : ℝ → ℝ} (hk0 : ∀ t, 0 ≤ k t) (hk : Integrable k)
    (h1 : Integrable fun t => k t * G t) (h2 : Integrable fun t => k t * G t ^ 2) :
    (∫ t, k t * G t) ^ 2 ≤ (∫ t, k t) * ∫ t, k t * G t ^ 2 := by
  have hq : ∀ x : ℝ, 0 ≤ (∫ t, k t) * (x * x) + (-2 * ∫ t, k t * G t) * x +
      ∫ t, k t * G t ^ 2 := by
    intro x
    have hfun : (fun t => k t * (x - G t) ^ 2) =
        fun t => (x * x) * k t + (-2 * x) * (k t * G t) + k t * G t ^ 2 := by
      funext t; ring
    have hint : ∫ t, k t * (x - G t) ^ 2 = (∫ t, k t) * (x * x) + (-2 * ∫ t, k t * G t) * x +
        ∫ t, k t * G t ^ 2 := by
      have ia : Integrable fun t => x * x * k t := hk.const_mul _
      have ib : Integrable fun t => -2 * x * (k t * G t) := h1.const_mul _
      rw [hfun, integral_add (f := fun t => x * x * k t + -2 * x * (k t * G t))
        (g := fun t => k t * G t ^ 2) (ia.add ib) h2,
        integral_add (f := fun t => x * x * k t) (g := fun t => -2 * x * (k t * G t)) ia ib,
        integral_const_mul, integral_const_mul]
      ring
    rw [← hint]
    exact integral_nonneg fun t => mul_nonneg (hk0 t) (sq_nonneg _)
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

private theorem integrable_mul_pow {k G : ℝ → ℝ} (hk0 : ∀ t, 0 ≤ k t) (hk : Integrable k)
    (hGm : AEStronglyMeasurable G) (hG0 : ∀ t, 0 ≤ G t) {B : ℝ} (hGB : ∀ t, G t ≤ B) (n : ℕ) :
    Integrable fun t => k t * G t ^ n := by
  refine Integrable.mono' (hk.mul_const (B ^ n)) (hk.aestronglyMeasurable.mul (hGm.pow n))
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 t) (pow_nonneg (hG0 t) n))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 t) (hGB t) n) (hk0 t)

private theorem weighted_holder_four {k G : ℝ → ℝ} (hk0 : ∀ t, 0 ≤ k t) (hk : Integrable k)
    (hGm : AEStronglyMeasurable G) (hG0 : ∀ t, 0 ≤ G t) {B : ℝ} (hGB : ∀ t, G t ≤ B) :
    (∫ t, k t * G t) ^ 4 ≤ (∫ t, k t) ^ 3 * ∫ t, k t * G t ^ 4 := by
  have i1 := integrable_mul_pow hk0 hk hGm hG0 hGB 1
  have i2 := integrable_mul_pow hk0 hk hGm hG0 hGB 2
  have i4 := integrable_mul_pow hk0 hk hGm hG0 hGB 4
  simp only [pow_one] at i1
  have c1 := weighted_cauchy_schwarz hk0 hk i1 i2
  have hG2m : AEStronglyMeasurable fun t => G t ^ 2 := hGm.pow 2
  have j1 : Integrable fun t => k t * G t ^ 2 := i2
  have j2 : Integrable fun t => k t * (G t ^ 2) ^ 2 := by
    simpa [← pow_mul] using i4
  have c2 := weighted_cauchy_schwarz (G := fun t => G t ^ 2) hk0 hk j1 j2
  simp only [← pow_mul] at c2
  have hK0 : 0 ≤ ∫ t, k t := integral_nonneg hk0
  have h3 : ((∫ t, k t * G t) ^ 2) ^ 2 ≤ ((∫ t, k t) * ∫ t, k t * G t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) c1 2
  calc (∫ t, k t * G t) ^ 4 = ((∫ t, k t * G t) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ t, k t) * ∫ t, k t * G t ^ 2) ^ 2 := h3
    _ = (∫ t, k t) ^ 2 * (∫ t, k t * G t ^ 2) ^ 2 := by ring
    _ ≤ (∫ t, k t) ^ 2 * ((∫ t, k t) * ∫ t, k t * G t ^ 4) :=
        mul_le_mul_of_nonneg_left c2 (sq_nonneg _)
    _ = (∫ t, k t) ^ 3 * ∫ t, k t * G t ^ 4 := by ring

/-- The pointwise fourth-power bound behind `halfReciprocalPolynomial_modelNorm_le`: Hölder in
the contour variable. -/
private theorem fourth_pointwise (hRP : RamanujanPetersson) (f : HolomorphicNewform) (eta : ℕ → ℂ)
    (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime ∧ p ∉ badPrimes f)
    (X a : ℝ) (hX : 1 < X) (ha : 0 < a)
    (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H)
    (σ : ℝ) (hσ : 0 < σ) (xi : ℕ → ℂ) (hxi : ∀ p ∈ H, ‖xi p‖ ≤ 1) :
    ‖finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState xi)‖ ^ 4 ≤
      (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi)) ^ 4 *
        (∫ t : ℝ, ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖) ^ 3 *
        ∫ t : ℝ, ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ∏ p ∈ H, localNormFactor f p (xi p) ((σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I) ^ 2 := by
  rw [halfPolynomial_eval_eq_integral hRP f eta H hH X a hX ha hXH σ hσ xi hxi]
  set w : ℝ → ℂ := fun t => (σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I with hw
  have hwc : Continuous w := by fun_prop
  have hwre : ∀ t, 0 < (w t).re := fun t => by simp [w]; linarith
  set k : ℝ → ℝ := fun t => ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖ with hk
  set G : ℝ → ℝ := fun t => ∏ p ∈ H, Real.sqrt (localNormFactor f p (xi p) (w t)) with hG
  have hHp : ∀ p ∈ H, p.Prime := fun p hp => (hH p hp).1
  have hnormg : ∀ t, ‖Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t))‖ = G t := fun t =>
    norm_exp_neg_half_goodEulerLog hRP f hHp xi hxi (hwre t)
  have hk0 : ∀ t, 0 ≤ k t := fun t => norm_nonneg _
  have hkint : Integrable k := (cutoffKernel_line_integrable hX ha).norm
  have hG0 : ∀ t, 0 ≤ G t := fun t => Finset.prod_nonneg fun p _ => Real.sqrt_nonneg _
  have hGB : ∀ t, G t ≤ 2 ^ H.card := by
    intro t
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun p _ => Real.sqrt_nonneg _)
    intro p hp
    calc Real.sqrt (localNormFactor f p (xi p) (w t)) ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (localNormFactor_le hRP f (hHp p hp) (hxi p hp) (hwre t).le)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hGc : Continuous G := by
    apply continuous_finsetProd
    intro p hp
    exact Real.continuous_sqrt.comp
      (localNormFactor_continuous f (hHp p hp).ne_zero (xi p) hwc)
  have hG4 : ∀ t, G t ^ 4 = ∏ p ∈ H, localNormFactor f p (xi p) (w t) ^ 2 := by
    intro t
    rw [hG, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have h0 : 0 ≤ localNormFactor f p (xi p) (w t) := norm_nonneg _
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt h0]
  have hholder := weighted_holder_four hk0 hkint hGc.aestronglyMeasurable hG0 hGB
  simp_rw [hG4] at hholder
  have hE0 : 0 ≤ Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) := Real.sqrt_nonneg _
  have hnorm : ‖((Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) : ℝ) : ℂ) *
      ((((1 / (2 * Real.pi) : ℝ)) : ℂ) *
        ∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t)))‖ ≤
      Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi) * ∫ t, k t * G t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hE0, abs_of_pos (by positivity)]
    have hi : ‖∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t))‖ ≤ ∫ t, k t * G t := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1
      funext t
      rw [norm_mul, hnormg]
    calc Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) * (1 / (2 * Real.pi) *
          ‖∫ t : ℝ, cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (w t))‖)
        ≤ Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) * (1 / (2 * Real.pi) *
          ∫ t, k t * G t) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi) *
      ∫ t, k t * G t := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg fun t => mul_nonneg (hk0 t) (hG0 t)
  calc _ ≤ (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi) *
        ∫ t, k t * G t) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
    _ = (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi)) ^ 4 *
        (∫ t, k t * G t) ^ 4 := by ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hholder (by positivity)

/-! ### Uniform constants -/

/-- `‖Q_{f,p}(z)‖ ≤ 4` on the closed unit disc. -/
theorem norm_reciprocalLocalPolynomial_eval_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(reciprocalLocalPolynomial f p).eval z‖ ≤ 4 := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hlam : ((normalizedHeckeCoeff f p : ℝ) : ℂ) = satakeAlpha f p + satakeBeta f p := by
    unfold satakeAlpha satakeBeta; ring
  have hl : ‖((normalizedHeckeCoeff f p : ℝ) : ℂ)‖ ≤ 2 := by
    rw [hlam]
    calc ‖satakeAlpha f p + satakeBeta f p‖ ≤ ‖satakeAlpha f p‖ + ‖satakeBeta f p‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hα hβ
      _ = 2 := by norm_num
  have hc : ‖(if p ∣ level f then (0 : ℂ) else 1)‖ ≤ 1 := by split_ifs <;> simp
  have hev : (reciprocalLocalPolynomial f p).eval z =
      1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * z +
          (if p ∣ level f then (0 : ℂ) else 1) * z ^ 2 := by
    unfold reciprocalLocalPolynomial
    split_ifs <;> simp
  rw [hev]
  have hz2 : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  calc ‖1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * z + (if p ∣ level f then (0 : ℂ) else 1) * z ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖((normalizedHeckeCoeff f p : ℝ) : ℂ) * z‖ +
          ‖(if p ∣ level f then (0 : ℂ) else 1) * z ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1 + 2 * 1 + 1 * 1 := by
        rw [norm_one, norm_mul, norm_mul]
        gcongr
    _ = 4 := by norm_num

/-- The fixed factor is bounded by the bad primes alone: `E_S(σ)^{1/2} ≤ (4^{|S|})^{1/2}` for
`σ ≥ 0` and a class state with values in `{-1, 0, 1}` on `S = badPrimes f`. -/
theorem sqrt_fixedReciprocal_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) ≤ Real.sqrt (4 ^ (badPrimes f).card) := by
  apply Real.sqrt_le_sqrt
  unfold fixedReciprocal fixedEulerFactor
  rw [Finset.prod_inv_distrib, inv_inv]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_prod, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
  intro p hp
  have hpp := f.prime_of_mem_badPrimes hp
  apply norm_reciprocalLocalPolynomial_eval_le hRP f hpp
  rw [norm_mul]
  have h1 : ‖eta p‖ ≤ 1 := norm_le_one_of_mem_states (heta p hp)
  have h2 : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpp.one_lt.le) (by simp [hσ])
  nlinarith [norm_nonneg (eta p), norm_nonneg ((p : ℂ) ^ (-(σ : ℂ)))]

/-- The rescaled kernel integral `∫ |𝒦_X(1/log X + it)| dt = ∫ |F(1+iv)/(1+iv)| dv`. -/
private theorem integral_norm_cutoffKernel_rescaled {X : ℝ} (hX : 1 < X) :
    ∫ t : ℝ, ‖cutoffKernel X (((1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
      ∫ v : ℝ, ‖cutoffTransform (1 + (v : ℂ) * Complex.I)‖ / ‖1 + (v : ℂ) * Complex.I‖ := by
  have hL : 0 < Real.log X := Real.log_pos hX
  set L := Real.log X
  have hpt : ∀ t : ℝ, ‖cutoffKernel X (((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
      L * (‖cutoffTransform (1 + ((L * t : ℝ) : ℂ) * Complex.I)‖ /
        ‖1 + ((L * t : ℝ) : ℂ) * Complex.I‖) := by
    intro t
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have h1 : (((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (L : ℂ) =
        1 + ((L * t : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp
    have h2 : ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I =
        (1 + ((L * t : ℝ) : ℂ) * Complex.I) / (L : ℂ) := by
      rw [← h1]; field_simp
    unfold cutoffKernel
    rw [h1, h2, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have : ‖1 + ((L * t : ℝ) : ℂ) * Complex.I‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun v : ℝ => ‖cutoffTransform (1 + (v : ℂ) * Complex.I)‖ / ‖1 + (v : ℂ) * Complex.I‖) L,
    abs_of_pos (inv_pos.mpr hL), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-! ### The expectation over the prime model -/

private theorem halfPolynomial_eval_congr (f : HolomorphicNewform) (eta : ℕ → ℂ) (σ X : ℝ)
    {H : Finset ℕ} (hXH : ∀ p ∈ goodPrimePrefix (badPrimes f) X, p ∈ H) (xi xi' : ℕ → ℂ)
    (h : ∀ p ∈ H, xi p = xi' p) :
    finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState xi) =
      finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState xi') := by
  have hr : restrictState H xi = restrictState H xi' := by
    funext p
    unfold restrictState
    split_ifs with hp
    · exact h p hp
    · rfl
  rw [finitePolynomialEval_halfReciprocalPolynomial, finitePolynomialEval_halfReciprocalPolynomial]
  apply Finset.sum_congr rfl
  intro n hn
  have hnX : (n : ℝ) < X := (Finset.mem_filter.mp hn).2
  have e1 := halfReciprocalCoeff_mul_multiplicativeState_eq f hXH xi hnX
  have e2 := halfReciprocalCoeff_mul_multiplicativeState_eq f hXH xi' hnX
  have e3 : contourCoeff f (badPrimes f) H xi n = contourCoeff f (badPrimes f) H xi' n := by
    unfold contourCoeff; rw [hr]
  calc _ = ((Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) : ℝ) : ℂ) *
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) *
        (halfReciprocalCoeff f (badPrimes f) n * multiplicativeState xi n) := by ring
    _ = ((Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) : ℝ) : ℂ) *
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) *
        (halfReciprocalCoeff f (badPrimes f) n * multiplicativeState xi' n) := by
          rw [e1, e2, e3]
    _ = _ := by ring

private theorem primeStateLaw_squarefree_nonneg (p : ℕ) (j : Fin 3) :
    0 ≤ primeStateLaw squarefreeZeroMass p j := by
  have h0 : 0 ≤ squarefreeZeroMass p := by unfold squarefreeZeroMass; positivity
  have h1 : squarefreeZeroMass p ≤ 1 := by
    unfold squarefreeZeroMass
    apply inv_le_one_of_one_le₀
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  fin_cases j <;> simp [primeStateLaw] <;> linarith

private theorem norm_fin3_sub_one_le (j : Fin 3) : ‖(((j : ℕ) : ℂ) - 1)‖ ≤ 1 := by
  fin_cases j <;> norm_num

/-- Independence over the finite set of coordinates: the state sum of a product factorizes. -/
private theorem state_sum_prod {P : Finset ℕ} (g : ℕ → Fin 3 → ℝ) :
    ∑ s : ↥P → Fin 3, ∏ p : ↥P, g p (s p) = ∏ p : ↥P, ∑ j : Fin 3, g p j := by
  classical
  have h := Finset.prod_univ_sum (ι := ↥P) (fun _ => (Finset.univ : Finset (Fin 3)))
    (fun (p : ↥P) (j : Fin 3) => g p j)
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private theorem expectation_fourth_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → squarefreeZeroMass p ∈ Set.Icc (0 : ℝ) 1)
    (X σ : ℝ) (hX : 1 < X) (hσ : 1 / 2 ≤ σ) :
    ∫ ω, ‖finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState (decodePrimeState ω))‖ ^ 4
        ∂(primeModelMeasure squarefreeZeroMass (badPrimes f) eta hnu heta) ≤
      (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi)) ^ 4 *
        (∫ t : ℝ, ‖cutoffKernel X (((1 / Real.log X : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ^ 4 *
        Real.exp (6 * ∑ p ∈ goodPrimePrefix (badPrimes f) X, (1 : ℝ) / p) := by
  set S := badPrimes f with hSdef
  set H := goodPrimePrefix S X with hHdef
  set A : (ℕ → ℂ) → ℂ := fun xi =>
    finitePolynomialEval (halfReciprocalPolynomial f S eta σ X) (multiplicativeState xi) with hAdef
  have hL : 0 < Real.log X := Real.log_pos hX
  set a : ℝ := 1 / Real.log X with hadef
  have ha : 0 < a := by positivity
  have hσ0 : 0 < σ := by linarith
  have hH : ∀ p ∈ H, p.Prime ∧ p ∉ S := fun p hp => (Finset.mem_filter.mp hp).2
  have hXH : ∀ p ∈ goodPrimePrefix S X, p ∈ H := fun p hp => hp
  have hHS : H \ S = H := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_left.mpr fun p hp hpS => (hH p hp).2 hpS)
  set k : ℝ → ℝ := fun t => ‖cutoffKernel X ((a : ℂ) + (t : ℂ) * Complex.I)‖ with hk
  set w : ℝ → ℂ := fun t => (σ : ℂ) + (a : ℂ) + (t : ℂ) * Complex.I with hw
  have hwc : Continuous w := by fun_prop
  have hwre : ∀ t, 1 / 2 ≤ (w t).re := fun t => by simp [w]; linarith
  set E := Real.sqrt (fixedReciprocal f S eta σ) / (2 * Real.pi) with hE
  set κ := ∫ t, k t with hκ
  have hk0 : ∀ t, 0 ≤ k t := fun t => norm_nonneg _
  have hkint : Integrable k := (cutoffKernel_line_integrable hX ha).norm
  have hκ0 : 0 ≤ κ := integral_nonneg hk0
  have hE0 : 0 ≤ E := by positivity
  -- the expectation as a finite sum over the states on `H`
  have hAH : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ H, ξ p = ξ' p) →
      (fun ξ => ((‖A ξ‖ ^ 4 : ℝ) : ℂ)) ξ = (fun ξ => ((‖A ξ‖ ^ 4 : ℝ) : ℂ)) ξ' := by
    intro ξ ξ' h
    simp only [A]
    rw [halfPolynomial_eval_congr f eta σ X hXH ξ ξ' h]
  have h1 := integral_primeModelMeasure_eq_finitePrimeExpectation squarefreeZeroMass S eta hnu
    heta H (fun p hp => (hH p hp).1) _ hAH
  set W : (↥(H \ S) → Fin 3) → ℝ :=
    fun s => ∏ p : ↥(H \ S), primeStateLaw squarefreeZeroMass p (s p) with hWdef
  have h2 : ∫ ω, ‖A (decodePrimeState ω)‖ ^ 4
      ∂(primeModelMeasure squarefreeZeroMass S eta hnu heta) =
      ∑ s : ↥(H \ S) → Fin 3, ‖A (finitePrimeExtension S eta H s)‖ ^ 4 * W s := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    rw [h1, finitePrimeExpectation]
    simp only [W]
    push_cast
    rfl
  have hmem : ∀ p ∈ H, p ∈ H \ S := fun p hp => by rw [hHS]; exact hp
  have hxs : ∀ s : ↥(H \ S) → Fin 3, ∀ p ∈ H, ‖finitePrimeExtension S eta H s p‖ ≤ 1 := by
    intro s p hp
    unfold finitePrimeExtension
    rw [dite_eq_left (hmem p hp)]
    exact norm_fin3_sub_one_le _
  set Φ : (↥(H \ S) → Fin 3) → ℝ → ℝ := fun s t =>
    ∏ p ∈ H, localNormFactor f p (finitePrimeExtension S eta H s p) (w t) ^ 2 with hΦdef
  have hpt : ∀ s, ‖A (finitePrimeExtension S eta H s)‖ ^ 4 ≤ E ^ 4 * κ ^ 3 * ∫ t, k t * Φ s t :=
    fun s => fourth_pointwise hRP f eta H hH X a hX ha hXH σ hσ0 _ (hxs s)
  have hΦc : ∀ s, Continuous (Φ s) := fun s => by
    apply continuous_finsetProd
    intro p hp
    exact (localNormFactor_continuous f (hH p hp).1.ne_zero _ hwc).pow 2
  have hΦ0 : ∀ s t, 0 ≤ Φ s t := fun s t =>
    Finset.prod_nonneg fun p _ => sq_nonneg _
  have hΦB : ∀ s t, Φ s t ≤ 16 ^ H.card := by
    intro s t
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun p _ => sq_nonneg _)
    intro p hp
    have h4 := localNormFactor_le hRP f (hH p hp).1 (hxs s p hp)
      (show 0 ≤ (w t).re by linarith [hwre t])
    have h0 : 0 ≤ localNormFactor f p (finitePrimeExtension S eta H s p) (w t) := norm_nonneg _
    nlinarith
  have hkΦ : ∀ s, Integrable (fun t => k t * Φ s t) := by
    intro s
    have := integrable_mul_pow hk0 hkint (hΦc s).aestronglyMeasurable (hΦ0 s) (hΦB s) 1
    simpa using this
  have hW0 : ∀ s, 0 ≤ W s := fun s =>
    Finset.prod_nonneg fun p _ => primeStateLaw_squarefree_nonneg _ _
  -- the inner state sum factorizes
  have hinner : ∀ t, ∑ s, W s * Φ s t ≤ Real.exp (6 * ∑ p ∈ H, (1 : ℝ) / p) := by
    intro t
    have hfac : ∀ s, W s * Φ s t = ∏ p : ↥(H \ S), (primeStateLaw squarefreeZeroMass p (s p) *
        localNormFactor f p ((((s p : Fin 3) : ℕ) : ℂ) - 1) (w t) ^ 2) := by
      intro s
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [Φ]
      rw [← Finset.prod_congr hHS (fun _ _ => rfl), ← Finset.prod_coe_sort (H \ S)]
      apply Finset.prod_congr rfl
      intro p _
      rw [finitePrimeExtension, dite_eq_left p.2]
    simp_rw [hfac]
    rw [state_sum_prod (P := H \ S) (fun p j => primeStateLaw squarefreeZeroMass p j *
      localNormFactor f p (((j : ℕ) : ℂ) - 1) (w t) ^ 2)]
    calc ∏ p : ↥(H \ S), ∑ j : Fin 3, primeStateLaw squarefreeZeroMass p j *
          localNormFactor f p (((j : ℕ) : ℂ) - 1) (w t) ^ 2
        ≤ ∏ p : ↥(H \ S), Real.exp (6 / (p : ℕ)) := by
          apply Finset.prod_le_prod₀
          · intro p _
            exact Finset.sum_nonneg fun j _ =>
              mul_nonneg (primeStateLaw_squarefree_nonneg _ _) (sq_nonneg _)
          · intro p _
            have hpH : (p : ℕ) ∈ H := (Finset.mem_sdiff.mp p.2).1
            exact local_fourth_moment hRP f (hH p hpH).1 (hwre t)
      _ = Real.exp (6 * ∑ p ∈ H, (1 : ℝ) / p) := by
          rw [← Real.exp_sum, Finset.sum_coe_sort (H \ S)
              (fun p : ℕ => 6 / (p : ℝ)), hHS, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro p _
          ring
  set M := Real.exp (6 * ∑ p ∈ H, (1 : ℝ) / p) with hM
  have hsum_int : ∑ s : ↥(H \ S) → Fin 3, (E ^ 4 * κ ^ 3 * ∫ t, k t * Φ s t) * W s =
      E ^ 4 * κ ^ 3 * ∫ t, k t * ∑ s, W s * Φ s t := by
    have hi : ∀ s ∈ (Finset.univ : Finset (↥(H \ S) → Fin 3)),
        Integrable (fun t => W s * (k t * Φ s t)) := fun s _ => (hkΦ s).const_mul _
    have hswap := integral_finsetSum (Finset.univ : Finset (↥(H \ S) → Fin 3)) hi
    have hpoint : (fun t => ∑ s : ↥(H \ S) → Fin 3, W s * (k t * Φ s t)) =
        fun t => k t * ∑ s, W s * Φ s t := by
      funext t
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hpoint] at hswap
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [integral_const_mul]
    ring
  have hmono : ∫ t, k t * ∑ s, W s * Φ s t ≤ ∫ t, k t * M := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun t => mul_nonneg (hk0 t)
        (Finset.sum_nonneg fun s _ => mul_nonneg (hW0 s) (hΦ0 s t))
    · exact hkint.mul_const M
    · exact ae_of_all _ fun t => mul_le_mul_of_nonneg_left (hinner t) (hk0 t)
  calc ∫ ω, ‖A (decodePrimeState ω)‖ ^ 4 ∂(primeModelMeasure squarefreeZeroMass S eta hnu heta)
      = ∑ s : ↥(H \ S) → Fin 3, ‖A (finitePrimeExtension S eta H s)‖ ^ 4 * W s := h2
    _ ≤ ∑ s : ↥(H \ S) → Fin 3, (E ^ 4 * κ ^ 3 * ∫ t, k t * Φ s t) * W s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hpt s) (hW0 s)
    _ = E ^ 4 * κ ^ 3 * ∫ t, k t * ∑ s, W s * Φ s t := hsum_int
    _ ≤ E ^ 4 * κ ^ 3 * ∫ t, k t * M := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = E ^ 4 * κ ^ 4 * M := by rw [integral_mul_const]; ring

/-- Fourth norm of the cutoff polynomial: for fixed `f` and class state `eta` there is `C = C_f`
such that for `X ≥ 3` and `σ ≥ 1/2`, `‖P_X(σ)‖_{4,sf} ≤ C (log X)^{3/2}`, the norm being taken
under the squarefree law `ν^sf` (`squarefreeZeroMass`). -/
theorem halfReciprocalPolynomial_modelNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → squarefreeZeroMass p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X σ : ℝ, 3 ≤ X → 1 / 2 ≤ σ →
      modelNorm squarefreeZeroMass (badPrimes f) eta hnu heta 4
          (fun xi : ℕ → ℂ =>
            finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
              (multiplicativeState xi)) ≤
        C * Real.log X ^ (3 / 2 : ℝ) := by
  obtain ⟨CM, _, hCM⟩ := mertens_prime_harmonic
  set B := Real.sqrt (4 ^ (badPrimes f).card) with hB
  set κ₀ := ∫ v : ℝ, ‖cutoffTransform (1 + (v : ℂ) * Complex.I)‖ / ‖1 + (v : ℂ) * Complex.I‖
    with hκ₀def
  have hκ₀ : 0 ≤ κ₀ := integral_nonneg fun v => div_nonneg (norm_nonneg _) (norm_nonneg _)
  set C0 := B / (2 * Real.pi) * κ₀ * Real.exp (3 / 2 * CM) with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro X σ hX hσ
  have hX1 : 1 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hexp := expectation_fourth_le hRP f eta heta hnu X σ hX1 hσ
  rw [integral_norm_cutoffKernel_rescaled hX1] at hexp
  have hsum : ∑ p ∈ goodPrimePrefix (badPrimes f) X, (1 : ℝ) / p ≤
      Real.log (Real.log X) + CM := by
    have h := hCM X (by linarith)
    have hsub : goodPrimePrefix (badPrimes f) X ⊆ (Finset.Iic ⌊X⌋₊).filter Nat.Prime := by
      intro p hp
      unfold goodPrimePrefix at hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨hp.1.2, hp.2.1⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p) hsub
      (fun p _ _ => by positivity)
    linarith [(abs_le.mp h).2]
  have hM : Real.exp (6 * ∑ p ∈ goodPrimePrefix (badPrimes f) X, (1 : ℝ) / p) ≤
      Real.exp (3 / 2 * CM) ^ 4 * Real.log X ^ 6 := by
    calc Real.exp (6 * ∑ p ∈ goodPrimePrefix (badPrimes f) X, (1 : ℝ) / p)
        ≤ Real.exp (6 * (Real.log (Real.log X) + CM)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 / 2 * CM) ^ 4 * Real.exp (Real.log (Real.log X)) ^ 6 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ = Real.exp (3 / 2 * CM) ^ 4 * Real.log X ^ 6 := by rw [Real.exp_log hlogX]
  have hsE : Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) ≤ B :=
    sqrt_fixedReciprocal_le hRP f eta heta (by linarith)
  have hL32 : (Real.log X ^ (3 / 2 : ℝ)) ^ 4 = Real.log X ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX.le]
    norm_num
  have hint_le : ∫ ω, ‖finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState (decodePrimeState ω))‖ ^ 4
        ∂(primeModelMeasure squarefreeZeroMass (badPrimes f) eta hnu heta) ≤
      (C0 * Real.log X ^ (3 / 2 : ℝ)) ^ 4 := by
    refine hexp.trans ?_
    rw [mul_pow, hL32, hC0def]
    have h1 : (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi)) ^ 4 ≤
        (B / (2 * Real.pi)) ^ 4 := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right hsE (by positivity)
    calc (Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) / (2 * Real.pi)) ^ 4 * κ₀ ^ 4 *
          Real.exp (6 * ∑ p ∈ goodPrimePrefix (badPrimes f) X, (1 : ℝ) / p)
        ≤ (B / (2 * Real.pi)) ^ 4 * κ₀ ^ 4 *
          (Real.exp (3 / 2 * CM) ^ 4 * Real.log X ^ 6) := by
          gcongr
      _ = (B / (2 * Real.pi) * κ₀ * Real.exp (3 / 2 * CM)) ^ 4 * Real.log X ^ 6 := by ring
  have h4 : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ (4 : ℕ) := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  unfold modelNorm
  simp only [h4]
  have hnn : 0 ≤ ∫ ω, ‖finitePolynomialEval (halfReciprocalPolynomial f (badPrimes f) eta σ X)
        (multiplicativeState (decodePrimeState ω))‖ ^ 4
        ∂(primeModelMeasure squarefreeZeroMass (badPrimes f) eta hnu heta) :=
    integral_nonneg fun ω => by positivity
  have hpos : 0 ≤ C0 * Real.log X ^ (3 / 2 : ℝ) := by positivity
  calc _ ≤ ((C0 * Real.log X ^ (3 / 2 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hnn hint_le (by norm_num)
    _ = C0 * Real.log X ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
        norm_num
    _ ≤ (C0 + 1) * Real.log X ^ (3 / 2 : ℝ) := by
        gcongr
        linarith


end AnalyticRankExpDecay

end
