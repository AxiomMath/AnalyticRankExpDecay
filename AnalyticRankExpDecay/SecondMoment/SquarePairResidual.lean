module

public import AnalyticRankExpDecay.SymmetricSquare.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.NumberTheory.SumPrimeReciprocals

import AnalyticRankExpDecay.Analysis.Complex.Elementary
import AnalyticRankExpDecay.Analysis.Complex.InfiniteProduct
import AnalyticRankExpDecay.Analysis.Complex.OsgoodProd
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import AnalyticRankExpDecay.SymmetricSquare.GoodPrime
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Lemma

/-!
# Holomorphy of the square-pair residual

The square-pair residual `𝒥_h(u, v) = squarePairResidual g h u v` is the Euler product over the
primes of the local factors `squarePairLocalFactor g h p u v`. At a good prime `p`, with
`x = p^{-(1/2 + u)}`, `y = p^{-(1/2 + v)}` and `λ = λ_h(p)`, the local factor is written as
`1 + c (W - 1) + (1 - c) (T - 1)` with `c = 1 - 1/p`, where
`T = (1 - xy) P(x²) P(xy) P(y²)` and `W` are polynomials in `x, y, λ` and
`P(t) = (1 - t)(1 - (λ² - 2) t + t²)` is the reciprocal symmetric-square factor. Since
`|λ| ≤ 2` (Ramanujan–Petersson), this gives `‖𝒥_{h,p} - 1‖ ≪ p^{-1-4ε}` uniformly on
`Re u, Re v > -1/4 + ε`, so the product converges locally uniformly there; each factor is
holomorphic, and Osgood's lemma gives joint holomorphy in `(u, v)`.

## Main results

* `squarePairResidual_differentiableOn`: `𝒥_h` is holomorphic on `Re u, Re v > -1/4`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology

/-! ### The local factors at good primes -/

/-- `P(t) = (1 - t)(1 - (λ² - 2) t + t²)`, the reciprocal symmetric-square factor at a good
    prime. -/
private noncomputable def symP (lam t : ℂ) : ℂ := (1 - t) * (1 - (lam ^ 2 - 2) * t + t ^ 2)

/-- `T = (1 - xy) P(x²) P(xy) P(y²)`. -/
private noncomputable def pairT (lam x y : ℂ) : ℂ :=
  (1 - x * y) * symP lam (x ^ 2) * symP lam (x * y) * symP lam (y ^ 2)

/-- `W = E · T`, a polynomial. -/
private noncomputable def pairW (lam x y : ℂ) : ℂ :=
  ((1 + x ^ 2) * (1 + y ^ 2) + lam ^ 2 * (x * y)) * (1 - x * y) * (1 - x ^ 2) * (1 - y ^ 2) *
    symP lam (x * y)

/-- The algebraic identity for the good local factor. -/
private lemma pair_local_identity (lam x y c : ℂ)
    (hx : (1 - lam * x + x ^ 2) * (1 - lam * (-x) + (-x) ^ 2) ≠ 0)
    (hy : (1 - lam * y + y ^ 2) * (1 - lam * (-y) + (-y) ^ 2) ≠ 0) :
    (1 + c * ((((1 - lam * x + x ^ 2) * (1 - lam * y + y ^ 2))⁻¹ +
        ((1 - lam * (-x) + (-x) ^ 2) * (1 - lam * (-y) + (-y) ^ 2))⁻¹) / 2 - 1)) *
        pairT lam x y =
      1 + (c * (pairW lam x y - 1) + (1 - c) * (pairT lam x y - 1)) := by
  set a := 1 - lam * x + x ^ 2 with ha
  set a' := 1 - lam * (-x) + (-x) ^ 2 with ha'
  set b := 1 - lam * y + y ^ 2 with hb
  set b' := 1 - lam * (-y) + (-y) ^ 2 with hb'
  set K := (1 - x * y) * (1 - x ^ 2) * (1 - y ^ 2) * symP lam (x * y) with hK
  have hT : pairT lam x y = K * (a * a' * (b * b')) := by
    rw [hK, ha, ha', hb, hb']; unfold pairT symP; ring
  have hW : pairW lam x y = (a * b + a' * b') / 2 * K := by
    rw [hK, ha, ha', hb, hb']; unfold pairW; ring
  have hx1 : a ≠ 0 := left_ne_zero_of_mul hx
  have hx2 : a' ≠ 0 := right_ne_zero_of_mul hx
  have hy1 : b ≠ 0 := left_ne_zero_of_mul hy
  have hy2 : b' ≠ 0 := right_ne_zero_of_mul hy
  have hinv : ((a * b)⁻¹ + (a' * b')⁻¹) * (a * a' * (b * b')) = a * b + a' * b' := by
    clear_value a a' b b'
    field_simp
    ring
  have hE : (((a * b)⁻¹ + (a' * b')⁻¹) / 2) * pairT lam x y = pairW lam x y := by
    rw [hT, hW]
    linear_combination (K / 2) * hinv
  linear_combination c * hE

private lemma norm_symP_sub_one_le {lam t : ℂ} {ρ : ℝ} (hlam : ‖lam‖ ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (ht : ‖t‖ ≤ ρ) : ‖symP lam t - 1‖ ≤ 15 * ρ := by
  have hc : ‖lam ^ 2 - 2‖ ≤ 6 := by
    calc ‖lam ^ 2 - 2‖ ≤ ‖lam ^ 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 + 2 := by
        rw [norm_pow]
        gcongr
        · nlinarith [norm_nonneg lam]
        · simp
      _ = 6 := by norm_num
  have hb : ‖-(lam ^ 2 - 2) * t + t ^ 2‖ ≤ 7 * ρ := by
    calc ‖-(lam ^ 2 - 2) * t + t ^ 2‖ ≤ ‖-(lam ^ 2 - 2) * t‖ + ‖t ^ 2‖ := norm_add_le _ _
      _ ≤ 6 * ρ + ρ ^ 2 := by
        gcongr
        · rw [norm_mul, norm_neg]
          exact mul_le_mul hc ht (norm_nonneg _) (by norm_num)
        · exact norm_sq_le_sq_of_norm_le ht
      _ ≤ 6 * ρ + ρ := by nlinarith
      _ = 7 * ρ := by ring
  have h1 : ‖(1 - t) - 1‖ ≤ 1 * ρ := by simpa using ht
  have := norm_mul_one_add_sub_one_le (w := 1 - t) (a := -(lam ^ 2 - 2) * t + t ^ 2) (A := 1)
      (B := 7)
    (by norm_num) (by norm_num) hρ0 hρ1 h1 hb
  have e : symP lam t = (1 - t) * (1 + (-(lam ^ 2 - 2) * t + t ^ 2)) := by unfold symP; ring
  rw [e]
  linarith

private lemma norm_pairT_sub_one_le {lam x y : ℂ} {ρ : ℝ} (hlam : ‖lam‖ ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hX : ‖x ^ 2‖ ≤ ρ) (hY : ‖y ^ 2‖ ≤ ρ) (hZ : ‖x * y‖ ≤ ρ) :
    ‖pairT lam x y - 1‖ ≤ 8191 * ρ := by
  have h0 : ‖(1 - x * y) - 1‖ ≤ 1 * ρ := by simpa using hZ
  have h1 := norm_mul_one_add_sub_one_le (by norm_num) (by norm_num) hρ0 hρ1 h0
    (show ‖symP lam (x ^ 2) - 1‖ ≤ 15 * ρ from norm_symP_sub_one_le hlam hρ0 hρ1 hX)
  have h2 := norm_mul_one_add_sub_one_le (by norm_num) (by norm_num) hρ0 hρ1 h1
    (show ‖symP lam (x * y) - 1‖ ≤ 15 * ρ from norm_symP_sub_one_le hlam hρ0 hρ1 hZ)
  have h3 := norm_mul_one_add_sub_one_le (by norm_num) (by norm_num) hρ0 hρ1 h2
    (show ‖symP lam (y ^ 2) - 1‖ ≤ 15 * ρ from norm_symP_sub_one_le hlam hρ0 hρ1 hY)
  have e : pairT lam x y = (1 - x * y) * (1 + (symP lam (x ^ 2) - 1)) *
      (1 + (symP lam (x * y) - 1)) *
      (1 + (symP lam (y ^ 2) - 1)) := by unfold pairT; ring
  rw [← e] at h3
  norm_num at h3
  linarith

private lemma norm_pairW_sub_one_le {lam x y : ℂ} {ρ : ℝ} (hlam : ‖lam‖ ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hX : ‖x ^ 2‖ ≤ ρ) (hY : ‖y ^ 2‖ ≤ ρ) (hZ : ‖x * y‖ ≤ ρ) :
    ‖pairW lam x y - 1‖ ≤ 100000 * ρ ^ 2 := by
  set X := x ^ 2
  set Y := y ^ 2
  set Z := x * y
  set M := (1 - Z) * symP lam Z with hM
  have hl2 : ‖lam ^ 2‖ ≤ 4 := by rw [norm_pow]; nlinarith [norm_nonneg lam]
  -- `M - 1 + λ² Z = (2λ² - 2) Z² - λ² Z³ + Z⁴`
  have hR2 : ‖M - 1 + lam ^ 2 * Z‖ ≤ 15 * ρ ^ 2 := by
    have e : M - 1 + lam ^ 2 * Z = (2 * lam ^ 2 - 2) * Z ^ 2 - lam ^ 2 * Z ^ 3 + Z ^ 4 := by
      rw [hM]; unfold symP; ring
    rw [e]
    have hZ2 : ‖Z ^ 2‖ ≤ ρ ^ 2 := norm_sq_le_sq_of_norm_le hZ
    have hZ3 : ‖Z ^ 3‖ ≤ ρ ^ 2 := by
      rw [norm_pow]
      calc ‖Z‖ ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hZ 3
        _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
    have hZ4 : ‖Z ^ 4‖ ≤ ρ ^ 2 := by
      rw [norm_pow]
      calc ‖Z‖ ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hZ 4
        _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
    have hc : ‖2 * lam ^ 2 - 2‖ ≤ 10 := by
      calc ‖2 * lam ^ 2 - 2‖ ≤ ‖2 * lam ^ 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 8 + 2 := by
          rw [norm_mul]
          gcongr
          · simp; nlinarith [norm_nonneg lam]
          · simp
        _ = 10 := by norm_num
    calc ‖(2 * lam ^ 2 - 2) * Z ^ 2 - lam ^ 2 * Z ^ 3 + Z ^ 4‖
        ≤ ‖(2 * lam ^ 2 - 2) * Z ^ 2‖ + ‖lam ^ 2 * Z ^ 3‖ + ‖Z ^ 4‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ 10 * ρ ^ 2 + 4 * ρ ^ 2 + ρ ^ 2 := by
          gcongr
          · rw [norm_mul]; exact mul_le_mul hc hZ2 (norm_nonneg _) (by norm_num)
          · rw [norm_mul]; exact mul_le_mul hl2 hZ3 (norm_nonneg _) (by norm_num)
      _ = 15 * ρ ^ 2 := by ring
  -- `‖M - 1‖ ≤ 31 ρ`
  have hM1 : ‖M - 1‖ ≤ 31 * ρ := by
    have h0 : ‖(1 - Z) - 1‖ ≤ 1 * ρ := by simpa using hZ
    have := norm_mul_one_add_sub_one_le (by norm_num) (by norm_num) hρ0 hρ1 h0
      (show ‖symP lam Z - 1‖ ≤ 15 * ρ from norm_symP_sub_one_le hlam hρ0 hρ1 hZ)
    have e : M = (1 - Z) * (1 + (symP lam Z - 1)) := by rw [hM]; ring
    rw [e]
    linarith
  have hMn : ‖M‖ ≤ 32 := by
    calc ‖M‖ = ‖(M - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 31 * ρ + 1 := by simp only [norm_one]; linarith
      _ ≤ 32 := by linarith
  -- `‖(1 - X)(1 - Y) M - 1‖ ≤ K ρ`
  have hXYM : ‖(1 - X) * (1 - Y) * M - 1‖ ≤ 1087 * ρ := by
    have h0 : ‖(1 - X) - 1‖ ≤ 1 * ρ := by simpa using hX
    have h1 := norm_mul_one_add_sub_one_le (a := -Y) (by norm_num) (by norm_num) hρ0 hρ1 h0
      (by simpa using hY : ‖-Y‖ ≤ 1 * ρ)
    have h2 := norm_mul_one_add_sub_one_le (a := M - 1) (by norm_num) (by norm_num) hρ0 hρ1 h1 hM1
    have e : (1 - X) * (1 - Y) * M = (1 - X) * (1 + -Y) * (1 + (M - 1)) := by ring
    rw [← e] at h2
    norm_num at h2
    linarith
  -- `‖(1 - X²)(1 - Y²) - 1‖ ≤ 3 ρ²`
  have hXY2 : ‖(1 - X ^ 2) * (1 - Y ^ 2) - 1‖ ≤ 3 * ρ ^ 2 := by
    have e : (1 - X ^ 2) * (1 - Y ^ 2) - 1 = -X ^ 2 - Y ^ 2 + X ^ 2 * Y ^ 2 := by ring
    rw [e]
    have hX2 := norm_sq_le_sq_of_norm_le hX
    have hY2 := norm_sq_le_sq_of_norm_le hY
    have hXY : ‖X ^ 2 * Y ^ 2‖ ≤ ρ ^ 2 := by
      rw [norm_mul]
      calc ‖X ^ 2‖ * ‖Y ^ 2‖ ≤ ρ ^ 2 * ρ ^ 2 := mul_le_mul hX2 hY2 (norm_nonneg _) (by positivity)
        _ ≤ ρ ^ 2 * 1 := by gcongr; exact pow_le_one₀ hρ0 hρ1
        _ = ρ ^ 2 := by ring
    calc ‖-X ^ 2 - Y ^ 2 + X ^ 2 * Y ^ 2‖ ≤ ‖-X ^ 2 - Y ^ 2‖ + ‖X ^ 2 * Y ^ 2‖ := norm_add_le _ _
      _ ≤ (‖X ^ 2‖ + ‖Y ^ 2‖) + ‖X ^ 2 * Y ^ 2‖ := by
          gcongr
          calc ‖-X ^ 2 - Y ^ 2‖ ≤ ‖-X ^ 2‖ + ‖Y ^ 2‖ := norm_sub_le _ _
            _ = ‖X ^ 2‖ + ‖Y ^ 2‖ := by rw [norm_neg]
      _ ≤ (ρ ^ 2 + ρ ^ 2) + ρ ^ 2 := by gcongr
      _ = 3 * ρ ^ 2 := by ring
  -- the decomposition of `W - 1`
  have e : pairW lam x y - 1 = ((1 - X ^ 2) * (1 - Y ^ 2) - 1) * M + (M - 1 + lam ^ 2 * Z) +
      lam ^ 2 * Z * ((1 - X) * (1 - Y) * M - 1) := by
    unfold pairW
    rw [hM]
    simp only [X, Y, Z]
    ring
  rw [e]
  have hlZ : ‖lam ^ 2 * Z‖ ≤ 4 * ρ := by
    rw [norm_mul]; exact mul_le_mul hl2 hZ (norm_nonneg _) (by norm_num)
  calc ‖((1 - X ^ 2) * (1 - Y ^ 2) - 1) * M + (M - 1 + lam ^ 2 * Z) +
        lam ^ 2 * Z * ((1 - X) * (1 - Y) * M - 1)‖
      ≤ ‖((1 - X ^ 2) * (1 - Y ^ 2) - 1) * M‖ + ‖M - 1 + lam ^ 2 * Z‖ +
        ‖lam ^ 2 * Z * ((1 - X) * (1 - Y) * M - 1)‖ := norm_add₃_le
    _ ≤ 3 * ρ ^ 2 * 32 + 15 * ρ ^ 2 + 4 * ρ * (1087 * ρ) := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul hXY2 hMn (norm_nonneg _) (by positivity)
        · rw [norm_mul]; exact mul_le_mul hlZ hXYM (norm_nonneg _) (by positivity)
    _ ≤ 100000 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]

/-- The bound for `c (W - 1) + (1 - c)(T - 1)`. -/
private lemma norm_pairRemainder_le {lam x y c : ℂ} {ρ : ℝ} (hlam : ‖lam‖ ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hX : ‖x ^ 2‖ ≤ ρ) (hY : ‖y ^ 2‖ ≤ ρ) (hZ : ‖x * y‖ ≤ ρ) (hc : ‖c‖ ≤ 2)
    (hc1 : ‖1 - c‖ ≤ ρ) :
    ‖c * (pairW lam x y - 1) + (1 - c) * (pairT lam x y - 1)‖ ≤ 300000 * ρ ^ 2 := by
  have hW := norm_pairW_sub_one_le hlam hρ0 hρ1 hX hY hZ
  have hT := norm_pairT_sub_one_le hlam hρ0 hρ1 hX hY hZ
  calc ‖c * (pairW lam x y - 1) + (1 - c) * (pairT lam x y - 1)‖
      ≤ ‖c * (pairW lam x y - 1)‖ + ‖(1 - c) * (pairT lam x y - 1)‖ := norm_add_le _ _
    _ ≤ 2 * (100000 * ρ ^ 2) + ρ * (8191 * ρ) := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul hc hW (norm_nonneg _) (by norm_num)
        · rw [norm_mul]; exact mul_le_mul hc1 hT (norm_nonneg _) hρ0
    _ ≤ 300000 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]

/-- `x_p(u) = p^{-(1/2 + u)}`. -/
private noncomputable def xPow (p : ℕ) (u : ℂ) : ℂ := (p : ℂ) ^ (-((1 / 2 : ℂ) + u))

private lemma norm_xPow {p : ℕ} (hp : p.Prime) (u : ℂ) :
    ‖xPow p u‖ = (p : ℝ) ^ (-(1 / 2 + u.re)) := by
  unfold xPow
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  congr 1
  simp

private lemma norm_xPow_lt_one {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : -1 / 2 < u.re) :
    ‖xPow p u‖ < 1 := by
  rw [norm_xPow hp]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma xPow_mul {p : ℕ} (hp : p.Prime) (u v : ℂ) :
    xPow p u * xPow p v = (p : ℂ) ^ (-(1 + u + v)) := by
  unfold xPow
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hp.ne_zero)]
  congr 1
  ring

private lemma xPow_sq {p : ℕ} (hp : p.Prime) (u : ℂ) :
    xPow p u ^ 2 = (p : ℂ) ^ (-(1 + 2 * u)) := by
  rw [sq, xPow_mul hp]
  congr 1
  ring

private lemma differentiable_inv_symmetricSquareLocalFactor {h : HolomorphicNewform} {p : ℕ}
    (hp : p.Prime) :
    Differentiable ℂ (fun z => (symmetricSquareLocalFactor h p z)⁻¹) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
  simp only [dite_eq_left hp, inv_inv]
  exact (Polynomial.differentiable _).comp (differentiable_neg.const_cpow (Or.inl hp0))

/-- `Q_{h,p}(X) ≠ 0` for `|X| < 1` (Deligne's bound and the Satake factorization). -/
theorem reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) {X : ℂ} (hX : ‖X‖ < 1) :
    (reciprocalLocalPolynomial h p).eval X ≠ 0 := by
  rw [reciprocalLocalPolynomial_eval_eq h p X]
  obtain ⟨ha, hb⟩ := hRP.norm_satake_le_one h p hp
  have aux : ∀ c : ℂ, ‖c‖ ≤ 1 → 1 - c * X ≠ 0 := by
    intro c hc h0
    have h1 : c * X = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    nlinarith [norm_nonneg c, norm_nonneg X]
  exact mul_ne_zero (aux _ ha) (aux _ hb)

/-- The good local factor of `𝒥_h` in terms of `W` and `T`. -/
private lemma squarePairLocalFactor_eq_pair (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime)
    (hpg : p ∉ badPrimes g) (hph : ¬ p ∣ level h) {u v : ℂ} (hu : -1 / 2 < u.re)
    (hv : -1 / 2 < v.re) :
    squarePairLocalFactor g h p u v =
      1 + ((1 - 1 / (p : ℂ)) * (pairW ((normalizedHeckeCoeff h p : ℝ) : ℂ) (xPow p u)
          (xPow p v) - 1) +
        (1 - (1 - 1 / (p : ℂ))) *
          (pairT ((normalizedHeckeCoeff h p : ℝ) : ℂ) (xPow p u) (xPow p v) - 1)) := by
  set lam : ℂ := ((normalizedHeckeCoeff h p : ℝ) : ℂ) with hlam
  have hQ : ∀ t, (reciprocalLocalPolynomial h p).eval t = 1 - lam * t + t ^ 2 := by
    intro t
    rw [reciprocalLocalPolynomial_eval_expand, ite_eq_right hph]
    ring
  have hprod : satakeAlpha h p * satakeBeta h p = 1 := by
    rw [satakeAlpha_mul_satakeBeta_eq, ite_eq_right hph]
  have hsum : satakeAlpha h p + satakeBeta h p = lam := satakeAlpha_add_satakeBeta_eq h p
  have hP : ∀ X : ℂ, (1 - satakeAlpha h p ^ 2 * X) * (1 - X) * (1 - satakeBeta h p ^ 2 * X) =
      symP lam X := by
    intro X
    unfold symP
    rw [← hsum]
    linear_combination (1 - X) * (2 * X + (satakeAlpha h p * satakeBeta h p + 1) * X ^ 2) * hprod
  have hS : ∀ z, (symmetricSquareLocalFactor h p z)⁻¹ = symP lam ((p : ℂ) ^ (-z)) := by
    intro z
    rw [symmetricSquareLocalFactor_of_not_dvd h hp hph, inv_inv, hP]
  have hxn := norm_xPow_lt_one hp hu
  have hyn := norm_xPow_lt_one hp hv
  have hxne : (1 - lam * xPow p u + xPow p u ^ 2) *
      (1 - lam * (-xPow p u) + (-xPow p u) ^ 2) ≠ 0 := by
    rw [← hQ, ← hQ]
    exact mul_ne_zero (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp hxn)
        (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp (by rwa [norm_neg]))
  have hyne : (1 - lam * xPow p v + xPow p v ^ 2) *
      (1 - lam * (-xPow p v) + (-xPow p v) ^ 2) ≠ 0 := by
    rw [← hQ, ← hQ]
    exact mul_ne_zero (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp hyn)
        (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp (by rwa [norm_neg]))
  have key := pair_local_identity lam (xPow p u) (xPow p v) (1 - 1 / (p : ℂ)) hxne hyne
  rw [← key]
  unfold squarePairLocalFactor
  rw [ite_eq_right hpg]
  unfold squarePairLocalSeries localPairGenerating
  simp only [hQ, hS, mul_one, mul_neg_one]
  rw [show (p : ℂ) ^ (-((1 / 2 : ℂ) + u)) = xPow p u from rfl,
    show (p : ℂ) ^ (-((1 / 2 : ℂ) + v)) = xPow p v from rfl, ← xPow_sq hp u, ← xPow_sq hp v,
    ← xPow_mul hp u v]
  unfold pairT
  ring

/-- Each local factor of `𝒥_h` is holomorphic for `Re u, Re v > -1/2`. -/
private lemma squarePairLocalFactor_differentiableAt (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {uv : ℂ × ℂ} (hu : -1 / 2 < uv.1.re) (hv : -1 / 2 < uv.2.re) :
    DifferentiableAt ℂ (fun uv : ℂ × ℂ => squarePairLocalFactor g h p uv.1 uv.2) uv := by
  by_cases hpg : p ∈ badPrimes g
  · simp only [squarePairLocalFactor, ite_eq_left hpg]
    exact differentiableAt_const _
  · simp only [squarePairLocalFactor, ite_eq_right hpg, squarePairLocalSeries, localPairGenerating]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hx : DifferentiableAt ℂ (fun w : ℂ × ℂ => (p : ℂ) ^ (-((1 / 2 : ℂ) + w.1))) uv :=
      ((differentiableAt_fst.const_add _).neg).const_cpow (Or.inl hp0)
    have hy : DifferentiableAt ℂ (fun w : ℂ × ℂ => (p : ℂ) ^ (-((1 / 2 : ℂ) + w.2))) uv :=
      ((differentiableAt_snd.const_add _).neg).const_cpow (Or.inl hp0)
    have hxn : ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + uv.1))‖ < 1 := norm_xPow_lt_one hp hu
    have hyn : ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + uv.2))‖ < 1 := norm_xPow_lt_one hp hv
    have hG : ∀ t : ℂ, ‖t‖ = 1 → DifferentiableAt ℂ (fun w : ℂ × ℂ =>
        ((reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.1)) * t) *
          (reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.2)) * t))⁻¹) uv := by
      intro t ht
      refine (((Polynomial.differentiableAt _).comp uv (hx.mul_const t)).mul
        ((Polynomial.differentiableAt _).comp uv (hy.mul_const t))).inv ?_
      exact mul_ne_zero (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp
          (by rw [norm_mul, ht, mul_one]; exact hxn))
        (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp
          (by rw [norm_mul, ht, mul_one]; exact hyn))
    have hA := differentiable_inv_symmetricSquareLocalFactor (h := h) hp
    have hS : DifferentiableAt ℂ (fun w : ℂ × ℂ => 1 + (1 - 1 / (p : ℂ)) *
        ((((reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.1)) * 1) *
          (reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.2)) * 1))⁻¹ +
         ((reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.1)) * -1) *
          (reciprocalLocalPolynomial h p).eval ((p : ℂ) ^ (-((1 / 2 : ℂ) + w.2)) * -1))⁻¹) / 2 -
          1)) uv :=
      by
        have hS0 := ((hG 1 (by simp)).add (hG (-1) (by simp))).mul_const ((2 : ℂ)⁻¹)
        simp only [div_eq_mul_inv]
        exact (differentiableAt_const _).add ((differentiableAt_const _).mul
          (hS0.sub (differentiableAt_const _)))
    have h1 : DifferentiableAt ℂ (fun w : ℂ × ℂ => 1 - (p : ℂ) ^ (-(1 + w.1 + w.2))) uv :=
      (differentiableAt_const _).sub
        ((((differentiableAt_fst.const_add _).add differentiableAt_snd).neg).const_cpow
            (Or.inl hp0))
    have h2 : DifferentiableAt ℂ (fun w : ℂ × ℂ => (symmetricSquareLocalFactor h p (1 + 2 * w.1))⁻¹)
        uv := (hA _).comp uv ((differentiableAt_fst.const_mul _).const_add _)
    have h3 : DifferentiableAt ℂ
        (fun w : ℂ × ℂ => (symmetricSquareLocalFactor h p (1 + w.1 + w.2))⁻¹) uv :=
      (hA _).comp uv ((differentiableAt_fst.const_add _).add differentiableAt_snd)
    have h4 : DifferentiableAt ℂ (fun w : ℂ × ℂ => (symmetricSquareLocalFactor h p (1 + 2 * w.2))⁻¹)
        uv := (hA _).comp uv ((differentiableAt_snd.const_mul _).const_add _)
    exact (((hS.mul h1).mul h2).mul h3).mul h4

/-- The uniform bound `‖𝒥_{h,p} - 1‖ ≪ p^{-1-4ε}` for `Re u, Re v > -1/4 + ε`. -/
lemma norm_squarePairLocalFactor_sub_one_le (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {ε : ℝ} (hε1 : ε ≤ 1 / 4)
    {p : ℕ} (hp : p.Prime) (hpg : p ∉ badPrimes g) (hph : ¬ p ∣ level h) {u v : ℂ}
    (hu : -1 / 4 + ε < u.re) (hv : -1 / 4 + ε < v.re) (hε0 : 0 < ε) :
    ‖squarePairLocalFactor g h p u v - 1‖ ≤ 300000 * (p : ℝ) ^ (-(1 + 4 * ε)) := by
  rw [squarePairLocalFactor_eq_pair hRP g h hp hpg hph (by linarith) (by linarith),
      add_sub_cancel_left]
  set ρ : ℝ := (p : ℝ) ^ (-(1 / 2 + 2 * ε)) with hρdef
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hρ2 : ρ ^ 2 = (p : ℝ) ^ (-(1 + 4 * ε)) := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    push_cast
    ring
  have hX : ‖xPow p u ^ 2‖ ≤ ρ := by
    rw [xPow_sq hp, Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    simp
    linarith
  have hY : ‖xPow p v ^ 2‖ ≤ ρ := by
    rw [xPow_sq hp, Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    simp
    linarith
  have hZ : ‖xPow p u * xPow p v‖ ≤ ρ := by
    rw [xPow_mul hp, Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    simp
    linarith
  have hlam : ‖((normalizedHeckeCoeff h p : ℝ) : ℂ)‖ ≤ 2 := by
    rw [← satakeAlpha_add_satakeBeta_eq]
    obtain ⟨h1, h2⟩ := hRP.norm_satake_le_one h p hp
    linarith [norm_add_le (satakeAlpha h p) (satakeBeta h p)]
  have hinv : ‖1 / (p : ℂ)‖ = (p : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, norm_div, norm_one, Complex.norm_natCast, one_div]
  have hc : ‖1 - 1 / (p : ℂ)‖ ≤ 2 := by
    have : (p : ℝ) ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    calc ‖1 - 1 / (p : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (p : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one, hinv]; linarith
  have hc1 : ‖1 - (1 - 1 / (p : ℂ))‖ ≤ ρ := by
    rw [sub_sub_cancel, hinv]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  calc _ ≤ 300000 * ρ ^ 2 := norm_pairRemainder_le hlam hρ0 hρ1 hX hY hZ hc hc1
    _ = _ := by rw [hρ2]

/-- `𝒥_h` is holomorphic on `Re u, Re v > -1/4 + ε`, for `0 < ε ≤ 1/4`. -/
private lemma squarePairResidual_differentiableOn_of_pos (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    DifferentiableOn ℂ (fun uv : ℂ × ℂ => squarePairResidual g h uv.1 uv.2)
      ({u : ℂ | -1 / 4 + ε < u.re} ×ˢ {u : ℂ | -1 / 4 + ε < u.re}) := by
  set U : Set ℂ := {u : ℂ | -1 / 4 + ε < u.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hmemU : ∀ u ∈ U, -1 / 2 < u.re := fun u hu => by
    simp only [hUdef, Set.mem_ofPred_eq] at hu
    linarith
  have hdiff : ∀ p : {p : ℕ // p.Prime}, ∀ uv ∈ U ×ˢ U,
      DifferentiableAt ℂ (fun uv : ℂ × ℂ => squarePairLocalFactor g h p.1 uv.1 uv.2) uv :=
    fun p uv huv => squarePairLocalFactor_differentiableAt hRP g h p.2 (hmemU _ huv.1)
        (hmemU _ huv.2)
  have hsum : Summable fun p : {p : ℕ // p.Prime} => 300000 * ((p : ℕ) : ℝ) ^ (-(1 + 4 * ε)) :=
    (Nat.Primes.summable_rpow.2 (by linarith)).mul_left _
  have hfin : ∀ᶠ p : {p : ℕ // p.Prime} in cofinite, p.1 ∉ badPrimes g ∧ ¬ p.1 ∣ level h := by
    rw [Filter.eventually_cofinite]
    apply ((badPrimes g ∪ (level h).primeFactors).finite_toSet.preimage
      Subtype.val_injective.injOn).subset
    intro p hp
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hp
    simp only [Set.mem_preimage, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (Nat.mem_primeFactors.2 ⟨p.2, hp, by have := h.one_le_q; unfold level; omega⟩)
  have hbound : ∀ᶠ p : {p : ℕ // p.Prime} in cofinite, ∀ uv ∈ U ×ˢ U,
      ‖squarePairLocalFactor g h p.1 uv.1 uv.2 - 1‖ ≤ 300000 * ((p : ℕ) : ℝ) ^ (-(1 + 4 * ε)) :=
    hfin.mono fun p hp uv huv => norm_squarePairLocalFactor_sub_one_le hRP g h hε1 p.2 hp.1 hp.2
        huv.1 huv.2 hε0
  have hcont : ∀ p : {p : ℕ // p.Prime},
      ContinuousOn (fun uv : ℂ × ℂ => squarePairLocalFactor g h p.1 uv.1 uv.2 - 1) (U ×ˢ U) :=
    fun p uv huv =>
    ((hdiff p uv huv).continuousAt.sub continuousAt_const).continuousWithinAt
  have hprod0 := Summable.hasProdLocallyUniformlyOn_one_add (hU.prod hU) hsum hbound hcont
  simp only [add_sub_cancel] at hprod0
  have hprod : HasProdLocallyUniformlyOn
      (fun (p : {p : ℕ // p.Prime}) (uv : ℂ × ℂ) => squarePairLocalFactor g h p.1 uv.1 uv.2)
      (fun uv : ℂ × ℂ => squarePairResidual g h uv.1 uv.2)
      (U ×ˢ U) := hprod0
  have htend := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hprod
  have hcontF : ContinuousOn (fun uv : ℂ × ℂ => squarePairResidual g h uv.1 uv.2) (U ×ˢ U) :=
    htend.continuousOn (Frequently.of_forall fun s => continuousOn_finsetProd s
      fun p _ uv huv => (hdiff p uv huv).continuousAt.continuousWithinAt)
  have hz : ∀ x ∈ U, DifferentiableOn ℂ (fun z => squarePairResidual g h z x) U := by
    intro x hx
    have h1 := hprod.comp (fun z : ℂ => (z, x)) (fun z hz => ⟨hz, hx⟩)
      (Continuous.continuousOn (by fun_prop))
    have h2 := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 h1
    refine h2.differentiableOn (Eventually.of_forall fun s => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun p _ z hz =>
      (DifferentiableAt.comp (g := fun uv : ℂ × ℂ => squarePairLocalFactor g h p.1 uv.1 uv.2)
        z (hdiff p (z, x) ⟨hz, hx⟩) (by fun_prop)).differentiableWithinAt
  have hx : ∀ z ∈ U, DifferentiableOn ℂ (fun x => squarePairResidual g h z x) U := by
    intro z hz
    have h1 := hprod.comp (fun x : ℂ => (z, x)) (fun x hx => ⟨hz, hx⟩)
      (Continuous.continuousOn (by fun_prop))
    have h2 := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 h1
    refine h2.differentiableOn (Eventually.of_forall fun s => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun p _ x hx =>
      (DifferentiableAt.comp (g := fun uv : ℂ × ℂ => squarePairLocalFactor g h p.1 uv.1 uv.2)
        x (hdiff p (z, x) ⟨hz, hx⟩) (by fun_prop)).differentiableWithinAt
  exact Osgood.differentiableOn_of_separately hU hU
      (fun uv : ℂ × ℂ => squarePairResidual g h uv.1 uv.2)
    hcontF hz hx

/-- `𝒥_h` is holomorphic for `Re u, Re v > -1/4`: as a function of the two complex variables
`(u, v)`, it is complex-differentiable on the open set `{Re u > -1/4, Re v > -1/4}` of `ℂ × ℂ`. -/
theorem squarePairResidual_differentiableOn (hRP : RamanujanPetersson) (g h : HolomorphicNewform) :
    DifferentiableOn ℂ (fun uv : ℂ × ℂ => squarePairResidual g h uv.1 uv.2)
      {uv : ℂ × ℂ | -1 / 4 < uv.1.re ∧ -1 / 4 < uv.2.re} := by
  rintro uv ⟨h1, h2⟩
  set ε : ℝ := min (1 / 4) (min (uv.1.re + 1 / 4) (uv.2.re + 1 / 4) / 2) with hε
  have hm1 : min (uv.1.re + 1 / 4) (uv.2.re + 1 / 4) ≤ uv.1.re + 1 / 4 := min_le_left _ _
  have hm2 : min (uv.1.re + 1 / 4) (uv.2.re + 1 / 4) ≤ uv.2.re + 1 / 4 := min_le_right _ _
  have hm0 : 0 < min (uv.1.re + 1 / 4) (uv.2.re + 1 / 4) := lt_min (by linarith) (by linarith)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ min (uv.1.re + 1 / 4) (uv.2.re + 1 / 4) / 2 := min_le_right _ _
  have hU : IsOpen {u : ℂ | -1 / 4 + ε < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : uv ∈ {u : ℂ | -1 / 4 + ε < u.re} ×ˢ {u : ℂ | -1 / 4 + ε < u.re} :=
    ⟨show -1 / 4 + ε < uv.1.re by linarith, show -1 / 4 + ε < uv.2.re by linarith⟩
  exact ((squarePairResidual_differentiableOn_of_pos hRP g h hε0 hε1).differentiableAt
    ((hU.prod hU).mem_nhds hmem)).differentiableWithinAt


end AnalyticRankExpDecay
