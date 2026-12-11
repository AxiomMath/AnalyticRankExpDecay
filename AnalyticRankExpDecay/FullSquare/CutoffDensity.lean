module

public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.RingTheory.Binomial

import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState

/-!
# The logarithmic cutoff, its density, and the full square

Basic properties of the objects of `FullSquare.Defs`. The logarithmic cutoff `ψ_log` is the
normalised integral of the smooth bump `u ↦ exp(-1/((u - 1/2)(1 - u)))` on `(1/2, 1)`, so it is
`1` on `(-∞, 1/2]`, `0` on `[1, ∞)`, takes values in `[0, 1]`, and its density
`ρ₀ = -ψ_log'` is `C^∞` and supported in `[1/2, 1]`.

For the half-reciprocal polynomial `P_X(σ)` and the full square `M_full = P_X(σ) * P_X(σ)` we
prove the support bounds `supp P_X(σ) ⊆ [1, X)`, `supp M_full ⊆ [1, D^{1/128}]`, the bound
`|μ_f-coefficient| ≤ 1` for the coefficients of the reciprocal half power (from the binomial
coefficients of `(1 - x)^{1/2}` and the Ramanujan–Petersson bound), multiplicativity of the
evaluation of a Dirichlet convolution at a multiplicative state, and the positivity of
`M_full` at real completely multiplicative states (its coefficients are real, so its value is
the square of a real number).

## Main results

* `logCutoff_hasDerivAt`, `cutoffDensity_contDiff`: `ψ_log' = -ρ₀`, and `ρ₀` is smooth.
* `logCutoff_nonneg`, `logCutoff_le_one`, `logCutoff_eq_zero_of_one_le`,
  `logCutoff_eq_one_of_le_half`: the values of the cutoff.
* `cutoffDensity_eq_zero_of_le_half`, `cutoffDensity_eq_zero_of_one_le`: the support of `ρ₀`.
* `halfReciprocalPolynomial_support_lt`, `fullSquare_support_subset`: supports.
* `halfReciprocalCoeff_norm_le_one`: the coefficients of the reciprocal half power are
  bounded by `1`.
* `finitePolynomialEval_dirichletConvolution`: evaluation at a multiplicative state turns a
  Dirichlet convolution into a product.
* `fullSquare_eval_nonneg`: `M_full(ξ)` is real and nonnegative at real states `ξ`.
-/

@[expose] public section

open MeasureTheory Set

open scoped ContDiff BigOperators

namespace AnalyticRankExpDecay

/-! ### Smoothness of the cutoff density -/

/-- The smooth exponential bump `u ↦ exp(-1/((u-1/2)(1-u)))` on `(1/2,1)` agrees with the
Mathlib smooth glue `expNegInvGlue` at the quadratic argument. -/
theorem logCutoffBump_eq_glue (u : ℝ) :
    logCutoffBump u = expNegInvGlue ((u - 1 / 2) * (1 - u)) := by
  have hp : 0 < (u - 1 / 2) * (1 - u) ↔ 1 / 2 < u ∧ u < 1 := by
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨h₁, h₂⟩
      exact mul_pos (by linarith) (by linarith)
  unfold logCutoffBump expNegInvGlue
  by_cases h : 1 / 2 < u ∧ u < 1
  · simp only [ite_eq_left h, ite_eq_right (not_le.mpr (hp.mpr h))]
    congr 1
    ring
  · simp only [ite_eq_right h, ite_eq_left (le_of_not_gt (mt hp.mp h))]

/-- The cutoff bump is `C^∞`. -/
theorem logCutoffBump_contDiff {n : ℕ∞} : ContDiff ℝ n logCutoffBump := by
  have he : logCutoffBump = fun u => expNegInvGlue ((u - 1 / 2) * (1 - u)) :=
    funext logCutoffBump_eq_glue
  rw [he]
  exact expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

/-- The cutoff bump is continuous. -/
theorem logCutoffBump_continuous : Continuous logCutoffBump :=
  (logCutoffBump_contDiff (n := 0)).continuous

/-- The cutoff bump is nonnegative. -/
theorem logCutoffBump_nonneg (u : ℝ) : 0 ≤ logCutoffBump u := by
  rw [logCutoffBump_eq_glue]
  exact expNegInvGlue.nonneg _

/-- The cutoff bump is positive on `(1/2,1)`. -/
theorem logCutoffBump_pos {u : ℝ} (hu : 1 / 2 < u ∧ u < 1) : 0 < logCutoffBump u := by
  dsimp [logCutoffBump]
  rw [ite_eq_left hu]
  exact Real.exp_pos _

/-- The cutoff bump vanishes on `(-∞,1/2]`. -/
theorem logCutoffBump_zero_left {u : ℝ} (hu : u ≤ 1 / 2) : logCutoffBump u = 0 := by
  dsimp [logCutoffBump]
  rw [ite_eq_right (by rintro ⟨h, _⟩; linarith)]

/-- The cutoff bump vanishes on `[1,∞)`. -/
theorem logCutoffBump_zero_right {u : ℝ} (hu : 1 ≤ u) : logCutoffBump u = 0 := by
  dsimp [logCutoffBump]
  rw [ite_eq_right (by rintro ⟨_, h⟩; linarith)]

/-- The total mass of the cutoff bump over `(1/2,1)` is positive. -/
theorem logCutoffBump_integral_pos : 0 < ∫ u in (1 / 2 : ℝ)..1, logCutoffBump u := by
  apply intervalIntegral.integral_pos (by norm_num) logCutoffBump_continuous.continuousOn
    (fun u _ => logCutoffBump_nonneg u)
  exact ⟨3 / 4, by norm_num, logCutoffBump_pos (by norm_num)⟩

/-- The cutoff bump integrates to zero on any interval ending at `1/2`. -/
theorem logCutoffBump_integral_zero_left {x : ℝ} (hx : x ≤ 1 / 2) :
    (∫ u in x..(1 / 2 : ℝ), logCutoffBump u) = 0 := by
  calc
    _ = ∫ u in x..(1 / 2 : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hx] at hu
      exact logCutoffBump_zero_left hu.2
    _ = 0 := by simp

/-- The cutoff bump integrates to zero on any interval starting at `1`. -/
theorem logCutoffBump_integral_zero_right {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in x..1, logCutoffBump u) = 0 := by
  calc
    _ = ∫ u in x..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_ge hx] at hu
      exact logCutoffBump_zero_right hu.1
    _ = 0 := by simp

/-- The logarithmic cutoff is the normalised integral of the bump over `[x,1]`. -/
theorem logCutoff_eq_integral (x : ℝ) :
    logCutoff x = (∫ u in x..1, logCutoffBump u) / ∫ u in (1 / 2 : ℝ)..1, logCutoffBump u := by
  unfold logCutoff
  by_cases hx : x < 1
  · rw [ite_eq_left hx]
    by_cases hx' : x ≤ 1 / 2
    · rw [max_eq_right hx']
      have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (logCutoffBump_continuous.intervalIntegrable x (1 / 2))
        (logCutoffBump_continuous.intervalIntegrable (1 / 2) 1)
      rw [logCutoffBump_integral_zero_left hx', zero_add] at he
      rw [he]
    · rw [max_eq_left (le_of_not_ge hx')]
  · rw [ite_eq_right hx, logCutoffBump_integral_zero_right (le_of_not_gt hx), zero_div]

/-- The logarithmic cutoff has continuous derivative `-bump / total mass`. -/
theorem logCutoff_hasDerivAt (x : ℝ) :
    HasDerivAt logCutoff
      (-logCutoffBump x / ∫ u in (1 / 2 : ℝ)..1, logCutoffBump u) x := by
  have he : logCutoff = fun x =>
      (∫ u in x..1, logCutoffBump u) / ∫ u in (1 / 2 : ℝ)..1, logCutoffBump u :=
    funext logCutoff_eq_integral
  rw [he]
  apply HasDerivAt.div_const
  exact intervalIntegral.integral_hasDerivAt_left
    (logCutoffBump_continuous.intervalIntegrable x 1)
    logCutoffBump_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    logCutoffBump_continuous.continuousAt

/-- The cutoff density is the normalised bump. -/
theorem cutoffDensity_eq_bump (u : ℝ) :
    cutoffDensity u = logCutoffBump u / ∫ v in (1 / 2 : ℝ)..1, logCutoffBump v := by
  rw [cutoffDensity, (logCutoff_hasDerivAt u).deriv, neg_div, neg_neg]

/-- The cutoff density is `C^∞` to arbitrary order. -/
theorem cutoffDensity_contDiff_any {n : ℕ∞} : ContDiff ℝ n cutoffDensity := by
  have he : cutoffDensity = fun u =>
      logCutoffBump u / ∫ v in (1 / 2 : ℝ)..1, logCutoffBump v :=
    funext cutoffDensity_eq_bump
  rw [he]
  exact logCutoffBump_contDiff.div_const _

/-- The cutoff density `ρ₀ = -ψ_log'` is `C^∞` on `ℝ`. -/
theorem cutoffDensity_contDiff : ContDiff ℝ ∞ cutoffDensity := by
  simpa using (cutoffDensity_contDiff_any (n := ⊤))

/-! ### Values and continuity of the logarithmic cutoff -/

/-- The logarithmic cutoff is continuous. -/
theorem logCutoff_continuous : Continuous logCutoff :=
  continuous_iff_continuousAt.mpr (fun u => (logCutoff_hasDerivAt u).continuousAt)

/-- The logarithmic cutoff vanishes on `[1, ∞)`. -/
theorem logCutoff_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : logCutoff x = 0 := by
  simp [logCutoff, not_lt.mpr hx]

/-- The logarithmic cutoff equals `1` on `(-∞, 1/2]`. -/
theorem logCutoff_eq_one_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : logCutoff x = 1 := by
  rw [logCutoff, ite_eq_left (by linarith), max_eq_right hx,
    div_self (ne_of_gt logCutoffBump_integral_pos)]

/-- The logarithmic cutoff is nonnegative. -/
theorem logCutoff_nonneg (x : ℝ) : 0 ≤ logCutoff x := by
  by_cases hx : 1 ≤ x
  · rw [logCutoff_eq_zero_of_one_le hx]
  · rw [logCutoff_eq_integral]
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hx)
      logCutoffBump_nonneg) logCutoffBump_integral_pos.le

/-- The logarithmic cutoff is at most `1`. -/
theorem logCutoff_le_one (x : ℝ) : logCutoff x ≤ 1 := by
  by_cases hx : 1 ≤ x
  · rw [logCutoff_eq_zero_of_one_le hx]; norm_num
  by_cases hx' : x ≤ 1 / 2
  · rw [logCutoff_eq_one_of_le_half hx']
  rw [logCutoff_eq_integral, div_le_one logCutoffBump_integral_pos]
  exact intervalIntegral.integral_mono_interval (le_of_not_ge hx') (le_of_not_ge hx)
    le_rfl (Filter.Eventually.of_forall logCutoffBump_nonneg)
    (logCutoffBump_continuous.intervalIntegrable _ _)

/-- The cutoff density vanishes on `(-∞, 1/2]`. -/
theorem cutoffDensity_eq_zero_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : cutoffDensity u = 0 := by
  rw [cutoffDensity_eq_bump, logCutoffBump_zero_left hu]
  simp

/-- The cutoff density vanishes on `[1, ∞)`. -/
theorem cutoffDensity_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : cutoffDensity u = 0 := by
  rw [cutoffDensity_eq_bump, logCutoffBump_zero_right hu]
  simp

/-! ### Support of the full mollifier square -/

/-- The Dirichlet convolution evaluated at index zero vanishes. -/
theorem dirichletConvolution_zero (a b : ℕ →₀ ℂ) : dirichletConvolution a b 0 = 0 := by
  classical
  dsimp [dirichletConvolution]
  simp

/-- A nonzero coefficient of the Dirichlet convolution comes from nonzero
coefficients of the two factors at a factorisation `k = m * n` with `m, n > 0`. -/
theorem dirichletConvolution_mem_support {a b : ℕ →₀ ℂ} {k : ℕ}
    (hk : k ∈ (dirichletConvolution a b).support) :
    ∃ m ∈ a.support, ∃ n ∈ b.support, 0 < m ∧ 0 < n ∧ m * n = k := by
  classical
  have hk0 : k ≠ 0 := by
    have h := Finsupp.mem_support_iff.mp hk
    intro hz
    subst k
    simp [dirichletConvolution] at h
  unfold dirichletConvolution at hk
  obtain ⟨m, hm, n, hn, hmn⟩ := Finset.mem_image₂.mp (Finsupp.support_onFinset_subset hk)
  refine ⟨m, hm, n, hn, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (by intro hz; subst m; simp at hmn; exact hk0 hmn.symm)
  · exact Nat.pos_of_ne_zero (by intro hz; subst n; simp [mul_zero] at hmn; exact hk0 hmn.symm)
  · exact hmn

/-- If the coefficients of `a` and `b` are supported on `n ≤ U` and `n ≤ V`, those of their
Dirichlet convolution are supported on `n ≤ U V`. -/
theorem dirichletConvolution_support_le (a b : ℕ →₀ ℂ) {U V : ℝ}
    (hU : 0 ≤ U) (ha : ∀ m ∈ a.support, (m : ℝ) ≤ U)
    (hb : ∀ n ∈ b.support, (n : ℝ) ≤ V) :
    ∀ k ∈ (dirichletConvolution a b).support, (k : ℝ) ≤ U * V := by
  intro k hk
  obtain ⟨m, hm, n, hn, _, _, hmn⟩ := dirichletConvolution_mem_support hk
  rw [← hmn, Nat.cast_mul]
  exact mul_le_mul (ha m hm) (hb n hn) (Nat.cast_nonneg n) hU

/-- Coefficients of the half-reciprocal polynomial are supported on `0 < n` with `n < X`. -/
theorem halfReciprocalPolynomial_support_lt (f : HolomorphicNewform) (S : Finset ℕ)
    (η : ℕ → ℂ) (σ X : ℝ) :
    ∀ n ∈ (halfReciprocalPolynomial f S η σ X).support, 0 < n ∧ (n : ℝ) < X := by
  classical
  intro n hn
  let s : Finset ℕ := (Finset.Ico 1 (Nat.ceil X)).filter (fun n : ℕ => (n : ℝ) < X)
  let c : ℕ → ℂ := fun m =>
    ((Real.sqrt (fixedReciprocal f S η σ : ℝ) : ℝ) : ℂ) * halfReciprocalCoeff f S m *
      (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * ((logCutoff (Real.log m / Real.log X) : ℝ) : ℂ)
  have hcoef0 : (halfReciprocalPolynomial f S η σ X) n ≠ 0 := Finsupp.mem_support_iff.mp hn
  dsimp [halfReciprocalPolynomial] at hcoef0
  have hext : (∑ j ∈ s, Finsupp.single j (c j)) n = if n ∈ s then c n else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hnS : n ∈ s := by
    by_contra h
    rw [hext] at hcoef0
    simp [h] at hcoef0
  have hnf := Finset.mem_filter.mp hnS
  exact ⟨(Finset.mem_Ico.mp hnf.1).1, hnf.2⟩

/-- The full mollifier square `M_full = P_X * P_X` is supported on `1 ≤ n ≤ D^{1/128}` for
`D > 1`. -/
theorem fullSquare_support_subset (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (j : ℕ) (hD : 1 < D) :
    ∀ n ∈ (fullSquare f S eta D j).support, 1 ≤ n ∧ (n : ℝ) ≤ D ^ (1 / 128 : ℝ) := by
  intro n hn
  have hne : n ≠ 0 := by
    rcases dirichletConvolution_mem_support hn with ⟨m, _, n', _, hposm, hposn', hmmul⟩
    have hmnz : m * n' ≠ 0 := mul_ne_zero (Nat.ne_of_gt hposm) (Nat.ne_of_gt hposn')
    intro hz
    exact hmnz (by rwa [hz] at hmmul)
  refine ⟨by omega, ?_⟩
  have hb := dirichletConvolution_support_le
    (halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D))
    (halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D))
    (Real.rpow_nonneg (by linarith) (1 / 256))
    (fun m hm => (halfReciprocalPolynomial_support_lt f S eta (modelSigma D j) (fullLength D) m
        hm).2.le)
    (fun m hm => (halfReciprocalPolynomial_support_lt f S eta (modelSigma D j) (fullLength D) m
        hm).2.le) n hn
  change (n : ℝ) ≤ fullLength D * fullLength D at hb
  have he : fullLength D * fullLength D = D ^ (1 / 128 : ℝ) := by
    unfold fullLength
    change D ^ (1 / 256 : ℝ) * D ^ (1 / 256 : ℝ) = D ^ (1 / 128 : ℝ)
    rw [← Real.rpow_add (show 0 < D from by linarith)]
    congr 1
    norm_num
  rwa [he] at hb

/-! ### The half-reciprocal coefficient bound -/

private theorem choose_real_eq_prod (r : ℝ) (n : ℕ) :
    Ring.choose r n = (∏ k ∈ Finset.range n, (r - k)) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval]
  rw [div_eq_inv_mul]
  congr 1
  rw [← descPochhammer_eval_eq_prod_range, ← descPochhammer_map (algebraMap ℤ ℝ),
    Polynomial.eval_map_algebraMap]

/-- The coefficients of `(1 - z)^{-1/2}`. -/
private noncomputable def halfMajorant (i : ℕ) : ℝ :=
  (∏ k ∈ Finset.range i, ((k : ℝ) + 1 / 2)) / (i.factorial : ℝ)

private theorem choose_neg_half (i : ℕ) :
    Ring.choose (-1 / 2 : ℝ) i = (-1) ^ i * halfMajorant i := by
  rw [choose_real_eq_prod, halfMajorant, mul_div_assoc']
  congr 1
  rw [← Finset.card_range i, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => by ring

private theorem choose_neg_one (n : ℕ) : Ring.choose (-1 : ℝ) n = (-1) ^ n := by
  rw [choose_real_eq_prod]
  have : ∏ k ∈ Finset.range n, ((-1 : ℝ) - k) = (-1) ^ n * (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  rw [this, mul_div_assoc, div_self (by exact_mod_cast n.factorial_ne_zero), mul_one]

private theorem halfMajorant_conv (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, halfMajorant ij.1 * halfMajorant ij.2 = 1 := by
  have h := Ring.add_choose_eq (r := (-1 / 2 : ℝ)) (s := -1 / 2) n (Commute.all _ _)
  rw [show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, choose_neg_one] at h
  have h2 : ∑ ij ∈ Finset.antidiagonal n, Ring.choose (-1 / 2 : ℝ) ij.1 * Ring.choose (-1 / 2 :
      ℝ) ij.2
      = (-1) ^ n * ∑ ij ∈ Finset.antidiagonal n, halfMajorant ij.1 * halfMajorant ij.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [choose_neg_half, choose_neg_half, ← hij, pow_add]; ring
  rw [h2] at h
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))

private theorem halfBinomial_norm_le (i : ℕ) : ‖halfBinomial i‖ ≤ halfMajorant i := by
  rw [halfBinomial, halfMajorant, norm_div, norm_prod, Complex.norm_natCast]
  gcongr with k hk
  rw [show (1 / 2 : ℂ) - k = (((1 / 2 : ℝ) - k : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem halfReciprocalLocalCoeff_norm_le_one (hRP : RamanujanPetersson)
    (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (h : ℕ) : ‖halfReciprocalLocalCoeff f p h‖ ≤ 1 := by
  obtain ⟨ha, hb⟩ := hRP.norm_satake_le_one f p hp
  rw [halfReciprocalLocalCoeff, ← halfMajorant_conv h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg]
  have h1 := halfBinomial_norm_le ij.1
  have h2 := halfBinomial_norm_le ij.2
  have hp1 : ‖satakeAlpha f p‖ ^ ij.1 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  have hp2 : ‖satakeBeta f p‖ ^ ij.2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  have hm1 : 0 ≤ halfMajorant ij.1 := (norm_nonneg _).trans h1
  calc ‖halfBinomial ij.1‖ * ‖satakeAlpha f p‖ ^ ij.1 * (‖halfBinomial ij.2‖ * ‖satakeBeta f p‖ ^
      ij.2)
      ≤ (halfMajorant ij.1 * 1) * (halfMajorant ij.2 * 1) := by
        exact mul_le_mul (mul_le_mul h1 hp1 (by positivity) hm1)
          (mul_le_mul h2 hp2 (by positivity) ((norm_nonneg _).trans h2)) (by positivity)
          (mul_nonneg hm1 zero_le_one)
    _ = halfMajorant ij.1 * halfMajorant ij.2 := by ring

/-- For every positive integer `n`, `|μ_{f,1/2}^{(S)}(n)| ≤ 1`. (Uses the Ramanujan-type bound
`max{|α_f(p)|, |β_f(p)|} ≤ 1` at every prime.) -/
theorem halfReciprocalCoeff_norm_le_one (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (n : ℕ) :
    ‖halfReciprocalCoeff f S n‖ ≤ 1 := by
  rw [halfReciprocalCoeff]
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp =>
        halfReciprocalLocalCoeff_norm_le_one hRP f (Nat.prime_of_mem_primeFactors hp) _
  · simp

open scoped ComplexConjugate

/-! ### Evaluation of a convolution at a multiplicative state -/

/-- For coefficients vanishing at `0`, the Dirichlet convolution is the sum of the products
`a(m) b(n)` placed at `m n`. -/
private theorem dirichletConvolution_eq_sum (A B : ℕ →₀ ℂ) (hA : A 0 = 0) (hB : B 0 = 0) :
    dirichletConvolution A B =
      A.sum fun m a => B.sum fun n b => Finsupp.single (m * n) (a * b) := by
  classical
  ext k
  have hAs : ∀ m ∈ A.support, m ≠ 0 := fun m hm h => by
    subst h; exact (Finsupp.mem_support_iff.mp hm) hA
  have hBs : ∀ m ∈ B.support, m ≠ 0 := fun m hm h => by
    subst h; exact (Finsupp.mem_support_iff.mp hm) hB
  change (∑ u ∈ (Finset.Icc 1 k).filter (· ∣ k), A u * B (k / u)) = _
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [show ¬ (1 ≤ 0) from by omega, Finset.Icc_eq_empty,
      not_false_eq_true, Finset.filter_empty, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    rw [ite_eq_right (mul_ne_zero (hAs m hm) (hBs n hn))]
  · have hinner : ∀ m ∈ A.support, (∑ n ∈ B.support, if m * n = k then A m * B n else 0) =
        if m ∣ k then A m * B (k / m) else 0 := by
      intro m hm
      have hm0 := Nat.pos_of_ne_zero (hAs m hm)
      have hiff : ∀ n, (m * n = k) ↔ (m ∣ k ∧ k / m = n) := by
        intro n
        constructor
        · rintro rfl; exact ⟨dvd_mul_right m n, Nat.mul_div_cancel_left n hm0⟩
        · rintro ⟨hd, rfl⟩; exact Nat.mul_div_cancel' hd
      simp_rw [hiff]
      by_cases hd : m ∣ k
      · simp only [hd, true_and, Finset.sum_ite_eq]
        split_ifs with h
        · rfl
        · rw [Finsupp.notMem_support_iff.mp h, mul_zero]
      · simp [hd]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hAs m hm.1), Nat.le_of_dvd hk hm.2⟩, hm.2⟩
    · intro m hm hm'
      rw [Finset.mem_filter] at hm hm'
      have : m ∉ A.support := fun h => hm' ⟨h, hm.2⟩
      rw [Finsupp.notMem_support_iff.mp this, zero_mul]

/-- Evaluation at a multiplicative state turns a Dirichlet convolution into a product. -/
theorem finitePolynomialEval_dirichletConvolution (A B : ℕ →₀ ℂ) (hA : A 0 = 0) (hB : B 0 = 0)
    (xi : ℕ → ℂ) (hxi : ∀ m n, m ≠ 0 → n ≠ 0 → xi (m * n) = xi m * xi n) :
    finitePolynomialEval (dirichletConvolution A B) xi =
      finitePolynomialEval A xi * finitePolynomialEval B xi := by
  classical
  have hAs : ∀ m ∈ A.support, m ≠ 0 := fun m hm h => by
    subst h; exact (Finsupp.mem_support_iff.mp hm) hA
  have hBs : ∀ m ∈ B.support, m ≠ 0 := fun m hm h => by
    subst h; exact (Finsupp.mem_support_iff.mp hm) hB
  have hev : ∀ a : ℕ →₀ ℂ, finitePolynomialEval a xi = a.sum fun n c => c * xi n := fun a => rfl
  rw [hev, hev, hev, dirichletConvolution_eq_sum A B hA hB,
    Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun m hm => ?_
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun n hn => ?_
  rw [Finsupp.sum_single_index (zero_mul _), hxi m n (hAs m hm) (hBs n hn)]
  ring

/-! ### Reality of the coefficients and positivity of the full square -/

private theorem halfBinomial_conj (i : ℕ) : conj (halfBinomial i) = halfBinomial i := by
  simp [halfBinomial, map_div₀, map_prod, map_ofNat]

/-- The local coefficient as a function of the two roots. -/
private noncomputable def localSum (h : ℕ) (a b : ℂ) : ℂ :=
  ∑ ij ∈ Finset.antidiagonal h,
    (halfBinomial ij.1 * (-a) ^ ij.1) * (halfBinomial ij.2 * (-b) ^ ij.2)

private theorem localSum_comm (h : ℕ) (a b : ℂ) : localSum h a b = localSum h b a := by
  rw [localSum, localSum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

private theorem localSum_conj (h : ℕ) (a b : ℂ) :
    conj (localSum h a b) = localSum h (conj a) (conj b) := by
  simp [localSum, map_sum, map_mul, map_pow, map_neg, halfBinomial_conj]

private theorem sq_real_cases {s d : ℂ} (hs : s ^ 2 = d) (hd : d.im = 0) :
    conj s = s ∨ conj s = -s := by
  have him : (s ^ 2).im = 2 * s.re * s.im := by
    rw [pow_two, Complex.mul_im]; ring
  rw [hs, hd] at him
  rcases mul_eq_zero.mp (show s.re * s.im = 0 by linarith) with h | h
  · right; apply Complex.ext <;> simp [h]
  · left; exact Complex.conj_eq_iff_im.mpr h

private theorem satake_conj (f : HolomorphicNewform) (p : ℕ) :
    (conj (satakeAlpha f p) = satakeAlpha f p ∧ conj (satakeBeta f p) = satakeBeta f p) ∨
      (conj (satakeAlpha f p) = satakeBeta f p ∧ conj (satakeBeta f p) = satakeAlpha f p) := by
  set l : ℂ := ((normalizedHeckeCoeff f p : ℝ) : ℂ) with hl
  set d : ℂ := l ^ 2 - 4 * (if p ∣ level f then 0 else 1) with hd
  set s : ℂ := d ^ (1 / 2 : ℂ) with hs
  have ha : satakeAlpha f p = (l + s) / 2 := rfl
  have hb : satakeBeta f p = (l - s) / 2 := rfl
  have hs2 : s ^ 2 = d := by
    rw [hs, one_div]
    exact Complex.cpow_ofNat_inv_pow d 2
  have hdim : d.im = 0 := by
    rw [hd]; split_ifs <;> simp [hl, pow_two]
  have hlc : conj l = l := Complex.conj_ofReal _
  rw [ha, hb]
  rcases sq_real_cases hs2 hdim with h | h
  · left; constructor <;> simp [map_div₀, h, hlc, map_ofNat]
  · right; constructor <;> simp [map_div₀, h, hlc, sub_eq_add_neg, map_ofNat]

private theorem halfReciprocalLocalCoeff_conj (f : HolomorphicNewform) (p h : ℕ) :
    conj (halfReciprocalLocalCoeff f p h) = halfReciprocalLocalCoeff f p h := by
  have he : halfReciprocalLocalCoeff f p h = localSum h (satakeAlpha f p) (satakeBeta f p) := rfl
  rw [he, localSum_conj]
  rcases satake_conj f p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, localSum_comm]

private theorem halfReciprocalCoeff_conj (f : HolomorphicNewform) (S : Finset ℕ) (n : ℕ) :
    conj (halfReciprocalCoeff f S n) = halfReciprocalCoeff f S n := by
  rw [halfReciprocalCoeff]
  split_ifs
  · rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => halfReciprocalLocalCoeff_conj f p _
  · simp

private theorem halfReciprocalPolynomial_conj (f : HolomorphicNewform) (S : Finset ℕ)
    (η : ℕ → ℂ) (σ X : ℝ) (n : ℕ) :
    conj (halfReciprocalPolynomial f S η σ X n) = halfReciprocalPolynomial f S η σ X n := by
  classical
  rw [halfReciprocalPolynomial]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, halfReciprocalCoeff_conj]
  · simp

private theorem multiplicativeState_conj (xi : ℕ → ℂ) (hxi : ∀ p, (xi p).im = 0) (n : ℕ) :
    conj (multiplicativeState xi n) = multiplicativeState xi n := by
  change conj (n.factorization.prod fun p k => xi p ^ k) = n.factorization.prod fun p k => xi p ^ k
  simp only [Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun p _ => by rw [map_pow, Complex.conj_eq_iff_im.mpr (hxi p)]

/-- `M_full(ξ) ≥ 0` for every real state `ξ`: the value of the full square
`M_full = P_X(σ) * P_X(σ)` at the completely multiplicative state `ξ` (i.e. the finite polynomial
evaluation `∑_n M_full(n) ξ(n)`, `ξ(n) = ∏_{p ∣ n} ξ_p^{v_p(n)}`) is a nonnegative real number.
Here a real state is any `ξ : ℕ → ℂ` with `Im ξ_p = 0` for all `p` (this includes every
`{-1, 0, 1}`-valued state). -/
theorem fullSquare_eval_nonneg (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (D : ℝ) (j : ℕ) (xi : ℕ → ℂ) (hxi : ∀ p, (xi p).im = 0) :
    (finitePolynomialEval (fullSquare f S eta D j) (multiplicativeState xi)).im = 0 ∧
      0 ≤ (finitePolynomialEval (fullSquare f S eta D j) (multiplicativeState xi)).re := by
  set P := halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D) with hP
  have hP0 : P 0 = 0 := by
    by_contra h
    exact (lt_irrefl 0 (halfReciprocalPolynomial_support_lt f S eta _ _ 0
      (Finsupp.mem_support_iff.mpr h)).1)
  have hmul : ∀ m n, m ≠ 0 → n ≠ 0 →
      multiplicativeState xi (m * n) = multiplicativeState xi m * multiplicativeState xi n :=
    fun m n hm hn => multiplicativeState_mul xi hm hn
  have he : finitePolynomialEval (fullSquare f S eta D j) (multiplicativeState xi) =
      finitePolynomialEval P (multiplicativeState xi) * finitePolynomialEval P (multiplicativeState
          xi) :=
    finitePolynomialEval_dirichletConvolution P P hP0 hP0 _ hmul
  have hreal : conj (finitePolynomialEval P (multiplicativeState xi)) =
      finitePolynomialEval P (multiplicativeState xi) := by
    rw [finitePolynomialEval, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, halfReciprocalPolynomial_conj, multiplicativeState_conj xi hxi]
  have him := Complex.conj_eq_iff_im.mp hreal
  rw [he, Complex.mul_im, Complex.mul_re, him]
  constructor
  · ring
  · nlinarith [sq_nonneg (finitePolynomialEval P (multiplicativeState xi)).re]


end AnalyticRankExpDecay

end
