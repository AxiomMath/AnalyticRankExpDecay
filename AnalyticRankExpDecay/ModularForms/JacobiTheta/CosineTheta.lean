/-
This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0): `PaperLib/NumberTheory/ModularForms/JacobiTheta/RealTheta.lean`,
`PaperLib/NumberTheory/ModularForms/JacobiTheta/CosineTheta.lean` and
`PaperLib/NumberTheory/ModularForms/JacobiTheta/HigherDerivatives.lean`.
-/

module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic.Lemma

/-!
# Real theta functions: `ϑ₃`, Riemann's `ψ` and the cosine theta function

This file develops the real Jacobi theta function `ϑ₃(x) = ∑_{n ∈ ℤ} e^{-π n² x}`, Riemann's
theta tail `ψ(x) = ∑_{n ≥ 1} e^{-π n² x}` and the two-variable cosine theta function
`ϑ(X; Y) = ∑_{n ∈ ℤ} e^{-π n² X} cos(2π n Y)` for `X > 0`, as far as the lattice theta function
of `AnalyticRankExpDecay.ModularForms.JacobiTheta.LatticeTheta` needs them. `ϑ₃` and `ϑ(X; Y)` are identified
with Mathlib's `jacobiTheta` and `jacobiTheta₂`; the inversion formula for `ϑ₃` comes from
TauCeti's imaginary-axis transformation, and the Poisson form of `ϑ(X; Y)` from Gaussian Poisson
summation, which gives positivity and the bound by `ϑ₃(X)`.

## Main results

- `Real.jacobiTheta₃`, `Real.riemannPsi`, `Real.jacobiTheta₂Cos`: the three theta functions.
- `Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi`: `ϑ₃ = 1 + 2ψ`.
- `Real.jacobiTheta₃_inv`: `ϑ₃(1/x) = √x ϑ₃(x)` for `x > 0`.
- `Real.exists_riemannPsi_le_mul_exp`: `ψ(x) ≤ C e^{-π x}` for `x ≥ c > 0`.
- `Real.jacobiTheta₂Cos_eq_poisson`, `Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum`:
  `ϑ(X; Y) = X^{-1/2} ∑_{n ∈ ℤ} e^{-π (n - Y)² / X}`.
- `Real.jacobiTheta₂Cos_pos`, `Real.jacobiTheta₂Cos_nonneg`, `Real.jacobiTheta₂Cos_le_jacobiTheta₃`:
  `0 < ϑ(X; Y) ≤ ϑ₃(X)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

open scoped ContDiff Real

namespace Real

/-! ### Definitions, summability, positivity and comparison with `jacobiTheta` -/

/-- The real Jacobi theta function $\vartheta_3(x) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 x}$. -/
def jacobiTheta₃ (x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)

/-- Definitional unfolding of `Real.jacobiTheta₃`. -/
lemma jacobiTheta₃_def (x : ℝ) :
    jacobiTheta₃ x = ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := rfl

/-- Riemann's theta tail $\psi(x) = \sum_{n = 0}^{\infty} e^{-\pi (n + 1)^2 x}$. -/
def riemannPsi (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x)

/-- Definitional unfolding of `Real.riemannPsi`. -/
lemma riemannPsi_def (x : ℝ) :
    riemannPsi x = ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := rfl

/-- For every $x > 0$, the Gaussian lattice series $\sum_{n \in \mathbb{Z}} e^{-\pi n^2 x}$ is
summable. -/
theorem summable_exp_neg_pi_mul_sq_int {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  refine (HurwitzKernelBounds.summable_f_int 0 0 hx).congr fun n ↦ ?_
  simp only [HurwitzKernelBounds.f_int, add_zero, pow_zero, one_mul]

/-- For every $k \in \mathbb{N}$ and $x > 0$, the weighted series
$\sum_{n = 0}^{\infty} (n + 1)^k e^{-\pi (n + 1)^2 x}$ is summable. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_nat (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
  refine (HurwitzKernelBounds.summable_f_nat k 1 hx).congr fun n ↦ ?_
  simp only [HurwitzKernelBounds.f_nat, Nat.cast_add, Nat.cast_one]

/-- For every $x > 0$, the series $\sum_{n = 0}^{\infty} e^{-\pi (n + 1)^2 x}$ defining
`Real.riemannPsi` is summable. -/
theorem summable_exp_neg_pi_mul_sq_nat {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) := by
  simpa only [pow_zero, one_mul] using summable_pow_mul_exp_neg_pi_mul_sq_nat 0 hx

/-- `HasSum` witness for `Real.jacobiTheta₃` at $x > 0$. -/
theorem hasSum_jacobiTheta₃ {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) (jacobiTheta₃ x) :=
  (summable_exp_neg_pi_mul_sq_int hx).hasSum

private lemma jacobiTheta₃_eq_evenKernel {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = HurwitzZeta.evenKernel 0 x := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 hx
  simp only [add_zero, QuotientAddGroup.mk_zero] at h
  exact (hasSum_jacobiTheta₃ hx).unique h

/-- `Real.jacobiTheta₃` agrees with Mathlib's `jacobiTheta` on the positive imaginary axis:
$(\vartheta_3(x) : \mathbb{C}) = \theta(i x)$ for $x > 0$. -/
theorem ofReal_jacobiTheta₃ {x : ℝ} (hx : 0 < x) :
    (jacobiTheta₃ x : ℂ) = jacobiTheta (Complex.I * (x : ℂ)) := by
  rw [jacobiTheta₃_eq_evenKernel hx, ← QuotientAddGroup.mk_zero, HurwitzZeta.evenKernel_def,
    jacobiTheta_eq_jacobiTheta₂]
  simp

/-- For $x > 0$, $\vartheta_3(x) = 1 + 2\psi(x)$. -/
theorem jacobiTheta₃_eq_one_add_two_mul_riemannPsi {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ x = 1 + 2 * riemannPsi x := by
  apply Complex.ofReal_injective
  rw [ofReal_jacobiTheta₃ hx, jacobiTheta_eq_tsum_nat (by simpa : 0 < (Complex.I * (x : ℂ)).im)]
  push_cast [riemannPsi_def]
  congr 2
  refine tsum_congr fun n ↦ ?_
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Nonnegativity of `Real.riemannPsi` for all real arguments. -/
theorem riemannPsi_nonneg (x : ℝ) : 0 ≤ riemannPsi x :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Nonnegativity of `Real.jacobiTheta₃` for all real arguments. -/
theorem jacobiTheta₃_nonneg (x : ℝ) : 0 ≤ jacobiTheta₃ x :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-! ### Modular transformation laws -/

/-- Jacobi's modular transformation on the positive real axis:
$\vartheta_3(1 / x) = \sqrt{x}\,\vartheta_3(x)$ for $x > 0$. -/
theorem jacobiTheta₃_inv {x : ℝ} (hx : 0 < x) :
    jacobiTheta₃ (1 / x) = Real.sqrt x * jacobiTheta₃ x := by
  apply Complex.ofReal_injective
  have hsqrt : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hx)
  have hdiv : Complex.I * ((1 / x : ℝ) : ℂ) = Complex.I / (x : ℂ) := by
    push_cast
    ring
  rw [Complex.ofReal_mul, ofReal_jacobiTheta₃ (one_div_pos.mpr hx), ofReal_jacobiTheta₃ hx,
    hdiv, TauCeti.jacobiTheta_I_mul, mul_div_cancel₀ _ hsqrt]

/-! ### Exponential decay at $+\infty$ and $0^+$ -/

private lemma exists_tsum_pow_mul_exp_neg_pi_mul_sq_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c,
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x) ≤
        C * Real.exp (-Real.pi * x) := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * c)
  have ha : Summable a := summable_pow_mul_exp_neg_pi_mul_sq_nat k hc
  have ha_pos : 0 < ∑' n : ℕ, a n := ha.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  refine ⟨Real.exp (Real.pi * c) * ∑' n : ℕ, a n, by positivity, fun x hx ↦ ?_⟩
  have hxc : 0 < x := hc.trans_le hx
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine (summable_pow_mul_exp_neg_pi_mul_sq_nat k hxc).tsum_le_tsum (fun n ↦ ?_)
    ((ha.mul_left _).mul_right _)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hmul :
      Real.exp (Real.pi * c) * a n * Real.exp (-Real.pi * x) =
        ((n + 1 : ℕ) : ℝ) ^ k *
          Real.exp (Real.pi * c + -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * c + -Real.pi * x) := by
    simp only [a]
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [hmul]
  gcongr
  have hprod : 0 ≤ Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - 1) * (x - c) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
  linarith

/-- Uniform exponential decay of `Real.riemannPsi` on $[c, \infty)$ for any $c > 0$. -/
theorem exists_riemannPsi_le_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x ≥ c, riemannPsi x ≤ C * Real.exp (-Real.pi * x) := by
  simpa only [riemannPsi_def, pow_zero, one_mul] using
    exists_tsum_pow_mul_exp_neg_pi_mul_sq_le 0 hc

/-! ### The two-variable cosine theta function -/

/-- The real two-variable cosine theta function
$\vartheta(X; Y) = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 X} \cos(2\pi n Y)$. -/
def jacobiTheta₂Cos (X Y : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y)

/-- Definitional unfolding of `Real.jacobiTheta₂Cos`. -/
lemma jacobiTheta₂Cos_def (X Y : ℝ) :
    jacobiTheta₂Cos X Y =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) := rfl

/-- At $Y = 0$, `Real.jacobiTheta₂Cos` reduces to `Real.jacobiTheta₃`. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_zero_right (X : ℝ) : jacobiTheta₂Cos X 0 = jacobiTheta₃ X := by
  simp [jacobiTheta₂Cos_def, jacobiTheta₃_def]

/-- `Real.jacobiTheta₂Cos` is even in its second argument $Y$. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_neg_right (X Y : ℝ) : jacobiTheta₂Cos X (-Y) = jacobiTheta₂Cos X Y :=
  tsum_congr fun _ ↦ by rw [mul_neg, Real.cos_neg]

/-- `Real.jacobiTheta₂Cos` is invariant under integer shifts of $Y$. -/
@[simp, grind =]
theorem jacobiTheta₂Cos_add_intCast (X Y : ℝ) (k : ℤ) :
    jacobiTheta₂Cos X (Y + k) = jacobiTheta₂Cos X Y :=
  tsum_congr fun n ↦ by
    rw [show 2 * Real.pi * (n : ℝ) * (Y + (k : ℝ)) =
      2 * Real.pi * (n : ℝ) * Y + ((n * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]

/-- For $X > 0$, the series defining `Real.jacobiTheta₂Cos X Y` is absolutely summable. -/
theorem summable_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) :=
  (summable_exp_neg_pi_mul_sq_int hX).of_norm_bounded fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Triangle-inequality bound $|\vartheta(X; Y)| \le \vartheta_3(X)$ for $X > 0$. -/
theorem abs_jacobiTheta₂Cos_le_jacobiTheta₃ {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |jacobiTheta₂Cos X Y| ≤ jacobiTheta₃ X := by
  rw [jacobiTheta₂Cos_def, jacobiTheta₃_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_jacobiTheta₂Cos hX Y).norm).trans
    ((summable_jacobiTheta₂Cos hX Y).norm.tsum_le_tsum (fun _ ↦ ?_)
      (summable_exp_neg_pi_mul_sq_int hX))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma jacobiTheta₂Cos_eq_mul_gaussianLatticeSum {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      X ^ (-(1 / 2 : ℝ)) * gaussianLatticeSum Y (Real.sqrt (X / (2 * Real.pi))) := by
  set s : ℝ := Real.sqrt (X / (2 * Real.pi))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hX (by positivity))
  have hs_sq : s ^ 2 = X / (2 * Real.pi) := Real.sq_sqrt (div_nonneg hX.le (by positivity))
  have hfour := gaussianLatticeSum_eq_fourier Y s
  rw [show Real.sqrt (2 * Real.pi) * |s| = X ^ (1 / 2 : ℝ) by
    rw [abs_of_pos hs_pos, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), Real.sqrt_eq_rpow],
    show (∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * (n : ℝ) * Y)) = jacobiTheta₂Cos X Y by
      rw [jacobiTheta₂Cos_def]
      exact tsum_congr fun _ ↦ by congr 2; rw [hs_sq]; field_simp [Real.pi_ne_zero]] at hfour
  rw [hfour, ← mul_assoc, ← Real.rpow_add hX]; norm_num

/-- **Poisson summation for `Real.jacobiTheta₂Cos`**: for $X > 0$ and $Y \in \mathbb{R}$,
$\vartheta(X; Y) = X^{-1/2} \sum_{n \in \mathbb{Z}} e^{-\pi (n - Y)^2 / X}$. -/
theorem jacobiTheta₂Cos_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      X ^ (-(1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  rw [jacobiTheta₂Cos_eq_mul_gaussianLatticeSum hX Y, gaussianLatticeSum_def,
    Real.sq_sqrt (div_nonneg hX.le (by positivity))]
  congr 1; exact tsum_congr fun _ ↦ by congr 1; field_simp [Real.pi_ne_zero, hX.ne']

/-- Strict positivity $\vartheta(X; Y) > 0$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem jacobiTheta₂Cos_pos {X : ℝ} (hX : 0 < X) (Y : ℝ) : 0 < jacobiTheta₂Cos X Y := by
  rw [jacobiTheta₂Cos_eq_mul_gaussianLatticeSum hX Y]
  exact mul_pos (Real.rpow_pos_of_pos hX _)
    (gaussianLatticeSum_pos Y (Real.sqrt_ne_zero'.mpr (div_pos hX (by positivity))))

/-! ### Poisson form, positivity and the bound by `ϑ₃` -/

/-- Reflection symmetry $\vartheta(X; k - Y) = \vartheta(X; Y)$ for every integer $k$. -/
@[simp]
theorem jacobiTheta₂Cos_intCast_sub (X : ℝ) (k : ℤ) (Y : ℝ) :
    jacobiTheta₂Cos X (k - Y) = jacobiTheta₂Cos X Y := by
  rw [sub_eq_neg_add, jacobiTheta₂Cos_add_intCast, jacobiTheta₂Cos_neg_right]

/-- Pointwise upper bound $\vartheta(X; Y) \le \vartheta_3(X)$ for $X > 0$. -/
theorem jacobiTheta₂Cos_le_jacobiTheta₃ {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y ≤ jacobiTheta₃ X :=
  (le_abs_self _).trans (abs_jacobiTheta₂Cos_le_jacobiTheta₃ hX Y)

/-- Nonnegativity $0 \le \vartheta(X; Y)$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem jacobiTheta₂Cos_nonneg {X : ℝ} (hX : 0 < X) (Y : ℝ) : 0 ≤ jacobiTheta₂Cos X Y :=
  (jacobiTheta₂Cos_pos hX Y).le

/-- Square-root Poisson summation form
$\vartheta(X; Y) = (\sqrt{X})^{-1} \sum_{n \in \mathbb{Z}} e^{-\pi (n - Y)^2 / X}$ for $X > 0$. -/
theorem jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      (Real.sqrt X)⁻¹ * ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  rw [jacobiTheta₂Cos_eq_poisson hX Y, Real.sqrt_eq_rpow, ← Real.rpow_neg hX.le]

end Real

end

end
