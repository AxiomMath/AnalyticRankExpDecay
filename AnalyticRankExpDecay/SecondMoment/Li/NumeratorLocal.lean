module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.SpecialFunctions.Log.Summable

import AnalyticRankExpDecay.Analysis.Complex.Elementary
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local estimates for Li's regular numerator

The algebraic core of Li, Lemma 2.5 (last paragraph). At a good prime the local factor
`Z_{2,h,p}` of Li's regular numerator is a rational function of `l = λ_h(p)`, of
`x = p^{-(1/2 + α)}`, `y = p^{-(1/2 + β)}` and of `r = p^{1/2 - γ}`, built from
`Q(t) = 1 - l t + t²`, `A(a) = Q(a) Q(-a)`, `W(a, b) = (1 + a²)(1 + b²) + l² a b`,
`P(t) = (1 - t)(1 - (l² - 2) t + t²)` and `T = (1 - xy) P(x²) P(xy) P(y²)`. With `‖x‖, ‖y‖ ≤ ρ`
and `‖r‖ ≤ q`, the terms of degree one and two cancel (`W - A B = r² V`, `V = V₀ + O(ρ² q²)`,
`T = 1 - V₀ + O(ρ⁴)`), which gives `Z_{2,h,p} = 1 + O(ρ³ + ρ² q²)`, that is
`1 + O(p^{-3/2 + 3η/2} + p^{-1-η})`. The file ends with a uniform convergence criterion for
infinite products of functions.

## Main definitions

* `heckeQuad`, `heckeQuadProd`, `evenNumerator`, `symSquareCubic`, `localDenominator`,
  `quadraticTerm`, `evenDefect`: the rational expressions above.

## Main results

* `evenNumerator_sub_heckeQuadProd_mul_eq`: `W(xr, yr) - A(xr) A(yr) = r² V`.
* `norm_localDenominator_sub_le`: `‖T - (1 - V₀)‖ ≤ 20709 ρ⁴`.
* `norm_localExpr_sub_one_le_of_not_dvd`, `norm_localExpr_sub_one_le_of_dvd`: the local estimate
  `‖Z_{2,h,p} - 1‖ ≤ 10¹¹ (ρ³ + ρ² q²)` at a good prime not dividing, resp. dividing, `k₁`.
* `hasProdUniformlyOn_of_norm_sub_one_le`: if `‖f i x - 1‖ ≤ u i` on `K` with `u` summable, then
  `∏ f i` converges uniformly on `K`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733,
  Lemma 2.5.
-/

@[expose] public section

namespace AnalyticRankExpDecay.LiNumerator

open Complex

/-! ### The rational expressions -/

/-- `Q(t) = 1 - l t + t²`. -/
noncomputable def heckeQuad (l t : ℂ) : ℂ := 1 - l * t + t ^ 2

/-- `A(a) = Q(a) Q(-a)`. -/
noncomputable def heckeQuadProd (l a : ℂ) : ℂ := heckeQuad l a * heckeQuad l (-a)

/-- `W(a,b) = (1 + a²)(1 + b²) + l² a b`, the numerator of the even part. -/
noncomputable def evenNumerator (l a b : ℂ) : ℂ := (1 + a ^ 2) * (1 + b ^ 2) + l ^ 2 * a * b

/-- `P(t) = (1 - t)(1 - (l² - 2) t + t²)`. -/
noncomputable def symSquareCubic (l t : ℂ) : ℂ := (1 - t) * (1 - (l ^ 2 - 2) * t + t ^ 2)

/-- `T = (1 - xy) P(x²) P(xy) P(y²)`. -/
noncomputable def localDenominator (l x y : ℂ) : ℂ :=
  (1 - x * y) * symSquareCubic l (x ^ 2) * symSquareCubic l (x * y) * symSquareCubic l (y ^ 2)

/-- The quadratic part `V₀ = (l² - 1)(x² + y²) + l² x y`. -/
noncomputable def quadraticTerm (l x y : ℂ) : ℂ := (l ^ 2 - 1) * (x ^ 2 + y ^ 2) + l ^ 2 * x * y

/-- `V = (W - A B) / r²`. -/
noncomputable def evenDefect (l x y r : ℂ) : ℂ :=
  quadraticTerm l x y + r ^ 2 * (-l ^ 4 * x ^ 2 * y ^ 2 + 4 * l ^ 2 * x ^ 2 * y ^ 2 - x ^ 4 -
    3 * x ^ 2 * y ^ 2 - y ^ 4) +
    r ^ 4 * (l ^ 2 * x ^ 4 * y ^ 2 + l ^ 2 * x ^ 2 * y ^ 4 - 2 * x ^ 4 * y ^ 2 - 2 * x ^ 2 * y ^ 4)
        -
    r ^ 6 * x ^ 4 * y ^ 4

lemma evenNumerator_sub_heckeQuadProd_mul_eq (l x y r : ℂ) :
    evenNumerator l (x * r) (y * r) - heckeQuadProd l (x * r) * heckeQuadProd l (y * r) = r ^ 2 *
        evenDefect l x y r := by
  unfold evenNumerator heckeQuadProd heckeQuad evenDefect quadraticTerm
  ring

lemma heckeQuadProd_eq (l a : ℂ) : heckeQuadProd l a = 1 + (2 - l ^ 2) * a ^ 2 + a ^ 4 := by
  unfold heckeQuadProd heckeQuad
  ring

/-! ### Elementary norm bounds -/

private lemma norm_pow_le_pow_of_le {t : ℂ} {ρ : ℝ} (ht : ‖t‖ ≤ ρ) (n : ℕ) : ‖t ^ n‖ ≤ ρ ^ n := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht n

private lemma norm_sq_le_four {l : ℂ} (hl : ‖l‖ ≤ 2) : ‖l ^ 2‖ ≤ 4 := by
  have := norm_pow_le_pow_of_le hl 2; norm_num at this ⊢; linarith

private lemma norm_pow_four_le {l : ℂ} (hl : ‖l‖ ≤ 2) : ‖l ^ 4‖ ≤ 16 := by
  have := norm_pow_le_pow_of_le hl 4; norm_num at this ⊢; linarith

private lemma norm_one_le_one : ‖(1 : ℂ)‖ ≤ 1 := by simp

private lemma norm_sq_sub_one_le {l : ℂ} (hl : ‖l‖ ≤ 2) : ‖l ^ 2 - 1‖ ≤ 5 := by
  have := norm_sub_le_of_le (norm_sq_le_four hl) norm_one_le_one; linarith

private lemma norm_two_sub_sq_le {l : ℂ} (hl : ‖l‖ ≤ 2) : ‖2 - l ^ 2‖ ≤ 6 := by
  have := norm_sub_le_of_le (show ‖(2 : ℂ)‖ ≤ 2 by simp) (norm_sq_le_four hl); linarith

section Core

variable {l x y r : ℂ} {ρ q : ℝ}

lemma norm_quadraticTerm_le (hl : ‖l‖ ≤ 2) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖quadraticTerm l x y‖ ≤
    14 * ρ ^ 2 := by
  unfold quadraticTerm
  have h1 : ‖(l ^ 2 - 1) * (x ^ 2 + y ^ 2)‖ ≤ 5 * (ρ ^ 2 + ρ ^ 2) :=
    norm_mul_le_of_le (norm_sq_sub_one_le hl) (norm_add_le_of_le (norm_sq_le_sq_of_norm_le hx)
        (norm_sq_le_sq_of_norm_le hy))
  have h2 : ‖l ^ 2 * x * y‖ ≤ 4 * ρ * ρ :=
    norm_mul_le_of_le (norm_mul_le_of_le (norm_sq_le_four hl) hx) hy
  calc _ ≤ 5 * (ρ ^ 2 + ρ ^ 2) + 4 * ρ * ρ := norm_add_le_of_le h1 h2
    _ = 14 * ρ ^ 2 := by ring

/-- `‖V - V₀‖ ≤ 50 ρ² q²`. -/
lemma norm_evenDefect_sub_quadraticTerm_le (hl : ‖l‖ ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q) :
    ‖evenDefect l x y r - quadraticTerm l x y‖ ≤ 50 * (ρ ^ 2 * q ^ 2) := by
  have hx2 := norm_sq_le_sq_of_norm_le hx
  have hy2 := norm_sq_le_sq_of_norm_le hy
  have hx4 := norm_pow_le_pow_of_le hx 4
  have hy4 := norm_pow_le_pow_of_le hy 4
  have hr2 := norm_sq_le_sq_of_norm_le hr
  have hr4 := norm_pow_le_pow_of_le hr 4
  have hr6 := norm_pow_le_pow_of_le hr 6
  have hxy : ‖x ^ 2 * y ^ 2‖ ≤ ρ ^ 2 * ρ ^ 2 := norm_mul_le_of_le hx2 hy2
  have hx4y2 : ‖x ^ 4 * y ^ 2‖ ≤ ρ ^ 4 * ρ ^ 2 := norm_mul_le_of_le hx4 hy2
  have hx2y4 : ‖x ^ 2 * y ^ 4‖ ≤ ρ ^ 2 * ρ ^ 4 := norm_mul_le_of_le hx2 hy4
  have hx4y4 : ‖x ^ 4 * y ^ 4‖ ≤ ρ ^ 4 * ρ ^ 4 := norm_mul_le_of_le hx4 hy4
  have E2 : ‖-l ^ 4 * x ^ 2 * y ^ 2 + 4 * l ^ 2 * x ^ 2 * y ^ 2 - x ^ 4 - 3 * x ^ 2 * y ^ 2 -
      y ^ 4‖ ≤ 37 * ρ ^ 4 := by
    have e : -l ^ 4 * x ^ 2 * y ^ 2 + 4 * l ^ 2 * x ^ 2 * y ^ 2 - x ^ 4 - 3 * x ^ 2 * y ^ 2 -
        y ^ 4 = -(l ^ 4 * (x ^ 2 * y ^ 2)) + 4 * l ^ 2 * (x ^ 2 * y ^ 2) - x ^ 4 -
        3 * (x ^ 2 * y ^ 2) - y ^ 4 := by ring
    rw [e]
    have t1 : ‖-(l ^ 4 * (x ^ 2 * y ^ 2))‖ ≤ 16 * (ρ ^ 2 * ρ ^ 2) := by
      rw [norm_neg]; exact norm_mul_le_of_le (norm_pow_four_le hl) hxy
    have t2 : ‖4 * l ^ 2 * (x ^ 2 * y ^ 2)‖ ≤ 4 * 4 * (ρ ^ 2 * ρ ^ 2) :=
      norm_mul_le_of_le (norm_mul_le_of_le (by simp) (norm_sq_le_four hl)) hxy
    have t3 : ‖3 * (x ^ 2 * y ^ 2)‖ ≤ 3 * (ρ ^ 2 * ρ ^ 2) :=
      norm_mul_le_of_le (by simp) hxy
    have := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le t1 t2) hx4)
      t3) hy4
    calc _ ≤ _ := this
      _ = 37 * ρ ^ 4 := by ring
  have E4 : ‖l ^ 2 * x ^ 4 * y ^ 2 + l ^ 2 * x ^ 2 * y ^ 4 - 2 * x ^ 4 * y ^ 2 -
      2 * x ^ 2 * y ^ 4‖ ≤ 12 * ρ ^ 6 := by
    have e : l ^ 2 * x ^ 4 * y ^ 2 + l ^ 2 * x ^ 2 * y ^ 4 - 2 * x ^ 4 * y ^ 2 -
      2 * x ^ 2 * y ^ 4 = l ^ 2 * (x ^ 4 * y ^ 2) + l ^ 2 * (x ^ 2 * y ^ 4) - 2 * (x ^ 4 * y ^ 2) -
      2 * (x ^ 2 * y ^ 4) := by ring
    rw [e]
    have := norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le
      (norm_mul_le_of_le (norm_sq_le_four hl) hx4y2) (norm_mul_le_of_le (norm_sq_le_four hl) hx2y4))
      (norm_mul_le_of_le (show ‖(2 : ℂ)‖ ≤ 2 by simp) hx4y2))
      (norm_mul_le_of_le (show ‖(2 : ℂ)‖ ≤ 2 by simp) hx2y4)
    calc _ ≤ _ := this
      _ = 12 * ρ ^ 6 := by ring
  have e : evenDefect l x y r - quadraticTerm l x y = r ^ 2 *
      (-l ^ 4 * x ^ 2 * y ^ 2 + 4 * l ^ 2 * x ^ 2 * y ^ 2 -
      x ^ 4 - 3 * x ^ 2 * y ^ 2 - y ^ 4) + r ^ 4 * (l ^ 2 * x ^ 4 * y ^ 2 +
      l ^ 2 * x ^ 2 * y ^ 4 - 2 * x ^ 4 * y ^ 2 - 2 * x ^ 2 * y ^ 4) - r ^ 6 * (x ^ 4 * y ^ 4) := by
    unfold evenDefect; ring
  rw [e]
  have := norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hr2 E2)
    (norm_mul_le_of_le hr4 E4)) (norm_mul_le_of_le hr6 hx4y4)
  refine this.trans ?_
  have a1 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have a2 : ρ ^ 6 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have a3 : ρ ^ 4 * ρ ^ 4 ≤ ρ ^ 2 := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have b1 : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
  have b2 : q ^ 6 ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have hρ2 : 0 ≤ ρ ^ 2 := by positivity
  calc q ^ 2 * (37 * ρ ^ 4) + q ^ 4 * (12 * ρ ^ 6) + q ^ 6 * (ρ ^ 4 * ρ ^ 4)
      ≤ q ^ 2 * (37 * ρ ^ 2) + q ^ 2 * (12 * ρ ^ 2) + q ^ 2 * ρ ^ 2 := by
        gcongr
    _ ≤ 50 * (ρ ^ 2 * q ^ 2) := by nlinarith

lemma norm_evenDefect_le (hl : ‖l‖ ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q) : ‖evenDefect l x y r‖ ≤ 64 * ρ ^ 2 := by
  have h1 := norm_evenDefect_sub_quadraticTerm_le hl hρ0 hρ1 hq0 hq1 hx hy hr
  have h2 := norm_quadraticTerm_le hl hx hy
  have : ‖evenDefect l x y r‖ ≤ ‖evenDefect l x y r - quadraticTerm l x y‖ + ‖quadraticTerm l x
      y‖ := by
    simpa using norm_add_le (evenDefect l x y r - quadraticTerm l x y) (quadraticTerm l x y)
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have : ρ ^ 2 * q ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  linarith

/-- `‖A(a) - 1‖ ≤ 7 s²`. -/
lemma norm_heckeQuadProd_sub_one_le {s : ℝ} {a : ℂ} (hl : ‖l‖ ≤ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : ‖a‖ ≤ s) :
    ‖heckeQuadProd l a - 1‖ ≤ 7 * s ^ 2 := by
  rw [heckeQuadProd_eq, show 1 + (2 - l ^ 2) * a ^ 2 + a ^ 4 - 1 = (2 - l ^ 2) * a ^ 2 + a ^ 4 by
      ring]
  have := norm_add_le_of_le
      (norm_mul_le_of_le (norm_two_sub_sq_le hl) (norm_sq_le_sq_of_norm_le ha))
      (norm_pow_le_pow_of_le ha 4)
  have : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  linarith

/-- `‖A(a) A(b) - 1‖ ≤ 63 s²`. -/
lemma norm_heckeQuadProd_mul_sub_one_le {s : ℝ} {a b : ℂ} (hl : ‖l‖ ≤ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : ‖a‖ ≤ s)
    (hb : ‖b‖ ≤ s) : ‖heckeQuadProd l a * heckeQuadProd l b - 1‖ ≤ 63 * s ^ 2 := by
  have h1 := norm_heckeQuadProd_sub_one_le hl hs0 hs1 ha
  have h2 := norm_heckeQuadProd_sub_one_le (l := l) hl hs0 hs1 hb
  have e : heckeQuadProd l a * heckeQuadProd l b - 1 = (heckeQuadProd l a - 1) +
      (heckeQuadProd l b - 1) + (heckeQuadProd l a - 1) * (heckeQuadProd l b - 1) := by
    ring
  rw [e]
  have := norm_add_le_of_le (norm_add_le_of_le h1 h2) (norm_mul_le_of_le h1 h2)
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have : 7 * s ^ 2 * (7 * s ^ 2) ≤ 49 * s ^ 2 := by nlinarith [sq_nonneg s]
  linarith

/-- The four-factor product expansion. -/
private lemma norm_prod_four_sub_le {a b c d : ℂ} {D : ℝ} (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D)
    (hc : ‖c‖ ≤ D)
    (hd : ‖d‖ ≤ D) :
    ‖(1 + a) * (1 + b) * (1 + c) * (1 + d) - 1 - (a + b + c + d)‖ ≤
      6 * D ^ 2 + 4 * D ^ 3 + D ^ 4 := by
  have e : (1 + a) * (1 + b) * (1 + c) * (1 + d) - 1 - (a + b + c + d) =
      (a * b + a * c + a * d + b * c + b * d + c * d) +
        (a * b * c + a * b * d + a * c * d + b * c * d) + a * b * c * d := by ring
  rw [e]
  have m2 : ∀ {u v : ℂ}, ‖u‖ ≤ D → ‖v‖ ≤ D → ‖u * v‖ ≤ D * D := fun hu hv =>
    norm_mul_le_of_le hu hv
  have m3 : ∀ {u v w : ℂ}, ‖u‖ ≤ D → ‖v‖ ≤ D → ‖w‖ ≤ D → ‖u * v * w‖ ≤ D * D * D :=
    fun hu hv hw => norm_mul_le_of_le (norm_mul_le_of_le hu hv) hw
  have s2 := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (m2 ha hb) (m2 ha hc)) (m2 ha hd)) (m2 hb hc)) (m2 hb hd)) (m2 hc hd)
  have s3 := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (m3 ha hb hc) (m3 ha hb hd))
    (m3 ha hc hd)) (m3 hb hc hd)
  have s4 := norm_mul_le_of_le (m3 ha hb hc) hd
  have := norm_add_le_of_le (norm_add_le_of_le s2 s3) s4
  calc _ ≤ _ := this
    _ = 6 * D ^ 2 + 4 * D ^ 3 + D ^ 4 := by ring

private lemma symSquareCubic_eq_one_add (l t : ℂ) :
    symSquareCubic l t = 1 + (-(l ^ 2 - 1) * t + t ^ 2 * ((l ^ 2 - 1) - t)) := by
  unfold symSquareCubic; ring

private lemma norm_symSquareCubic_remainder_le {t : ℂ} {s : ℝ} (hl : ‖l‖ ≤ 2) (hs1 : s ≤ 1)
    (ht : ‖t‖ ≤ s) : ‖t ^ 2 * ((l ^ 2 - 1) - t)‖ ≤ 6 * s ^ 2 := by
  have h := norm_mul_le_of_le (norm_sq_le_sq_of_norm_le ht) (norm_sub_le_of_le
      (norm_sq_sub_one_le hl) ht)
  have : s ^ 2 * (5 + s) ≤ 6 * s ^ 2 := by nlinarith [sq_nonneg s]
  linarith

private lemma norm_symSquareCubic_sub_one_le {t : ℂ} {s : ℝ} (hl : ‖l‖ ≤ 2) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1)
    (ht : ‖t‖ ≤ s) : ‖-(l ^ 2 - 1) * t + t ^ 2 * ((l ^ 2 - 1) - t)‖ ≤ 11 * s := by
  have h1 : ‖-(l ^ 2 - 1) * t‖ ≤ 5 * s := by
    rw [neg_mul, norm_neg]; exact norm_mul_le_of_le (norm_sq_sub_one_le hl) ht
  have h2 := norm_symSquareCubic_remainder_le hl hs1 ht
  have := norm_add_le_of_le h1 h2
  have : s ^ 2 ≤ s := by nlinarith
  linarith

/-- `‖T - (1 - V₀)‖ ≤ 20709 ρ⁴`. -/
lemma norm_localDenominator_sub_le (hl : ‖l‖ ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : ‖x‖ ≤ ρ)
    (hy : ‖y‖ ≤ ρ) :
    ‖localDenominator l x y - (1 - quadraticTerm l x y)‖ ≤ 20709 * ρ ^ 4 := by
  have hs0 : 0 ≤ ρ ^ 2 := by positivity
  have hs1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hX := norm_sq_le_sq_of_norm_le hx
  have hY := norm_sq_le_sq_of_norm_le hy
  have hZ : ‖x * y‖ ≤ ρ ^ 2 := by
    have := norm_mul_le_of_le hx hy; nlinarith
  set d0 : ℂ := -(x * y)
  set e1 : ℂ := (x ^ 2) ^ 2 * ((l ^ 2 - 1) - x ^ 2)
  set e2 : ℂ := (x * y) ^ 2 * ((l ^ 2 - 1) - x * y)
  set e3 : ℂ := (y ^ 2) ^ 2 * ((l ^ 2 - 1) - y ^ 2)
  set d1 : ℂ := -(l ^ 2 - 1) * x ^ 2 + e1
  set d2 : ℂ := -(l ^ 2 - 1) * (x * y) + e2
  set d3 : ℂ := -(l ^ 2 - 1) * y ^ 2 + e3
  have hd0 : ‖d0‖ ≤ 11 * ρ ^ 2 := by
    simp only [d0, norm_neg]; linarith
  have hd1 : ‖d1‖ ≤ 11 * ρ ^ 2 := norm_symSquareCubic_sub_one_le hl hs0 hs1 hX
  have hd2 : ‖d2‖ ≤ 11 * ρ ^ 2 := norm_symSquareCubic_sub_one_le hl hs0 hs1 hZ
  have hd3 : ‖d3‖ ≤ 11 * ρ ^ 2 := norm_symSquareCubic_sub_one_le hl hs0 hs1 hY
  have he1 : ‖e1‖ ≤ 6 * (ρ ^ 2) ^ 2 := norm_symSquareCubic_remainder_le hl hs1 hX
  have he2 : ‖e2‖ ≤ 6 * (ρ ^ 2) ^ 2 := norm_symSquareCubic_remainder_le hl hs1 hZ
  have he3 : ‖e3‖ ≤ 6 * (ρ ^ 2) ^ 2 := norm_symSquareCubic_remainder_le hl hs1 hY
  have hT : localDenominator l x y = (1 + d0) * (1 + d1) * (1 + d2) * (1 + d3) := by
    unfold localDenominator;
        rw [symSquareCubic_eq_one_add, symSquareCubic_eq_one_add, symSquareCubic_eq_one_add];
        simp only
        [d0, d1, d2, d3, e1, e2, e3]; ring
  have hsum : d0 + d1 + d2 + d3 = -quadraticTerm l x y + (e1 + e2 + e3) := by
    simp only [d0, d1, d2, d3]; unfold quadraticTerm; ring
  have e : localDenominator l x y - (1 - quadraticTerm l x y) =
      ((1 + d0) * (1 + d1) * (1 + d2) * (1 + d3) - 1 - (d0 + d1 + d2 + d3)) + (e1 + e2 + e3) := by
    rw [hT, hsum]; ring
  rw [e]
  have h4 := norm_prod_four_sub_le hd0 hd1 hd2 hd3
  have := norm_add_le_of_le h4 (norm_add_le_of_le (norm_add_le_of_le he1 he2) he3)
  refine this.trans ?_
  have a1 : (ρ ^ 2) ^ 3 ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have a2 : (ρ ^ 2) ^ 4 ≤ (ρ ^ 2) ^ 2 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have e4 : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
  rw [e4]
  calc 6 * (11 * ρ ^ 2) ^ 2 + 4 * (11 * ρ ^ 2) ^ 3 + (11 * ρ ^ 2) ^ 4 +
        (6 * (ρ ^ 2) ^ 2 + 6 * (ρ ^ 2) ^ 2 + 6 * (ρ ^ 2) ^ 2)
      = 726 * (ρ ^ 2) ^ 2 + 5324 * (ρ ^ 2) ^ 3 + 14641 * (ρ ^ 2) ^ 4 + 18 * (ρ ^ 2) ^ 2 := by ring
    _ ≤ 20709 * (ρ ^ 2) ^ 2 := by nlinarith

/-- The degree-two cancellation for the twisted factors: with `μ² = l²`,
`(1 + μ(x+y)) Q_μ(x) Q_μ(y) = 1 - V₀ + O(ρ³)`. -/
lemma norm_heckeQuad_mul_heckeQuad_sub_le {μ : ℂ} (hμ : μ ^ 2 = l ^ 2) (hl : ‖l‖ ≤ 2)
    (hμn : ‖μ‖ ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖(1 + μ * (x + y)) * heckeQuad μ x * heckeQuad μ y - (1 - quadraticTerm l x y)‖ ≤ 41 * ρ ^
        3 := by
  have e : (1 + μ * (x + y)) * heckeQuad μ x * heckeQuad μ y - (1 - quadraticTerm l x y) =
      μ * (x ^ 3 + y ^ 3) + μ * l ^ 2 * (x * y) * (x + y) + μ * (x * y) ^ 2 * (x + y) -
        l ^ 2 * (x * y) * (x + y) ^ 2 + (x * y) ^ 2 := by
    unfold heckeQuad quadraticTerm
    linear_combination (μ * x ^ 2 * y + μ * x * y ^ 2 - x ^ 3 * y - 2 * x ^ 2 * y ^ 2 - x ^ 2 -
      x * y ^ 3 - x * y - y ^ 2) * hμ
  rw [e]
  have hs : ‖x + y‖ ≤ 2 * ρ := by have := norm_add_le_of_le hx hy; linarith
  have hm : ‖x * y‖ ≤ ρ * ρ := norm_mul_le_of_le hx hy
  have h3 : ‖x ^ 3 + y ^ 3‖ ≤ ρ ^ 3 + ρ ^ 3 :=
      norm_add_le_of_le (norm_pow_le_pow_of_le hx 3) (norm_pow_le_pow_of_le hy 3)
  have t1 := norm_mul_le_of_le hμn h3
  have t2 := norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le hμn (norm_sq_le_four hl)) hm) hs
  have t3 := norm_mul_le_of_le (norm_mul_le_of_le hμn (norm_sq_le_sq_of_norm_le hm)) hs
  have t4 := norm_mul_le_of_le (norm_mul_le_of_le (norm_sq_le_four hl) hm)
      (norm_sq_le_sq_of_norm_le hs)
  have t5 := norm_sq_le_sq_of_norm_le hm
  have := norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le t1 t2) t3)
    t4) t5
  refine this.trans ?_
  have a4 : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have a5 : ρ ^ 5 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  calc 2 * (ρ ^ 3 + ρ ^ 3) + 2 * 4 * (ρ * ρ) * (2 * ρ) + 2 * (ρ * ρ) ^ 2 * (2 * ρ) +
        4 * (ρ * ρ) * (2 * ρ) ^ 2 + (ρ * ρ) ^ 2
      = 20 * ρ ^ 3 + 4 * ρ ^ 5 + 17 * ρ ^ 4 := by ring
    _ ≤ 41 * ρ ^ 3 := by linarith

private lemma norm_div_le_of_le {u v : ℂ} {B m : ℝ} (hu : ‖u‖ ≤ B) (hm : 0 < m) (hv : m ≤ ‖v‖) :
    ‖u / v‖ ≤ B / m := by
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hu) hu hm hv

private lemma norm_heckeQuad_le {μ t : ℂ} (hμ : ‖μ‖ ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ht : ‖t‖ ≤ ρ) :
    ‖heckeQuad μ t‖ ≤ 4 := by
  unfold heckeQuad
  have := norm_add_le_of_le (norm_sub_le_of_le norm_one_le_one (norm_mul_le_of_le hμ ht))
      (norm_sq_le_sq_of_norm_le ht)
  nlinarith

/-- The even part: `‖(1 + c(W/D - 1))/(1 - w) - 1‖ ≤ 320002 ρ² q²`. -/
private lemma norm_even_part_sub_one_le {c w : ℂ} (hl : ‖l‖ ≤ 2) (hc : ‖c‖ ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q)
    (hw : ‖w‖ ≤ ρ ^ 2 * q ^ 2) (hw1 : 1 / 2 ≤ ‖1 - w‖)
    (hD : 1 / 2500 ≤ ‖heckeQuadProd l (x * r) * heckeQuadProd l (y * r)‖) :
    ‖(1 + c *
        (evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
        1)) / (1 - w) - 1‖ ≤
      320002 * (ρ ^ 2 * q ^ 2) := by
  set D := heckeQuadProd l (x * r) * heckeQuadProd l (y * r) with hDdef
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD; norm_num at hD
  have hw0 : 1 - w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; norm_num at hw1
  have e : (1 + c * (evenNumerator l (x * r) (y * r) / D - 1)) / (1 - w) - 1 =
      (c * ((evenNumerator l (x * r) (y * r) - D) / D) + w) / (1 - w) := by
    field_simp; ring
  rw [e, hDdef, evenNumerator_sub_heckeQuadProd_mul_eq, ← hDdef]
  have hV := norm_evenDefect_le hl hρ0 hρ1 hq0 hq1 hx hy hr
  have h1 : ‖r ^ 2 * evenDefect l x y r‖ ≤ q ^ 2 * (64 * ρ ^ 2) :=
      norm_mul_le_of_le (norm_sq_le_sq_of_norm_le hr) hV
  have h2 := norm_div_le_of_le h1 (by norm_num) hD
  have h3 := norm_add_le_of_le (norm_mul_le_of_le hc h2) hw
  have h4 := norm_div_le_of_le h3 (by norm_num) hw1
  refine h4.trans (le_of_eq ?_)
  ring

/-- The odd part: `‖ε l O / D - ε l (x + y)‖ ≤ 640000 ρ³ q²`. -/
private lemma norm_odd_part_sub_le {μ : ℂ} (hl : ‖l‖ ≤ 2) (hμ : ‖μ‖ ≤ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q)
    (hD : 1 / 2500 ≤ ‖heckeQuadProd l (x * r) * heckeQuadProd l (y * r)‖) :
    ‖μ * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) /
        (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
      μ * (x + y)‖ ≤ 640000 * (ρ ^ 3 * q ^ 2) := by
  set D := heckeQuadProd l (x * r) * heckeQuadProd l (y * r) with hDdef
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD; norm_num at hD
  have hs0 : 0 ≤ ρ * q := by positivity
  have hs1 : ρ * q ≤ 1 := by nlinarith
  have ha : ‖x * r‖ ≤ ρ * q := norm_mul_le_of_le hx hr
  have hb : ‖y * r‖ ≤ ρ * q := norm_mul_le_of_le hy hr
  have hD1 := norm_heckeQuadProd_mul_sub_one_le hl hs0 hs1 ha hb
  rw [← hDdef] at hD1
  have e : μ * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) / D - μ * (x + y) =
      μ * ((x * (y * r) ^ 2 + y * (x * r) ^ 2 - (x + y) * (D - 1)) / D) := by
    field_simp; ring
  rw [e]
  have hs : ‖x + y‖ ≤ 2 * ρ := by have := norm_add_le_of_le hx hy; linarith
  have h1 := norm_sub_le_of_le
      (norm_add_le_of_le (norm_mul_le_of_le hx (norm_sq_le_sq_of_norm_le hb))
    (norm_mul_le_of_le hy (norm_sq_le_sq_of_norm_le ha))) (norm_mul_le_of_le hs hD1)
  have h2 := norm_div_le_of_le h1 (by norm_num) hD
  have h3 := norm_mul_le_of_le hμ h2
  refine h3.trans (le_of_eq ?_)
  ring

private lemma norm_heckeQuadProd_mul_heckeQuadProd_ge {a b : ℂ} (hA : 1 / 50 ≤ ‖heckeQuadProd l a‖)
    (hB : 1 / 50 ≤ ‖heckeQuadProd l b‖) :
    1 / 2500 ≤ ‖heckeQuadProd l a * heckeQuadProd l b‖ := by
  rw [norm_mul]
  have : (1 / 50 : ℝ) * (1 / 50) ≤ ‖heckeQuadProd l a‖ * ‖heckeQuadProd l b‖ :=
    mul_le_mul hA hB (by norm_num) (norm_nonneg _)
  linarith

/-- **The core estimate at a good prime not dividing `k₁`.** -/
theorem norm_localExpr_sub_one_le_of_not_dvd {ε c w : ℂ} (hl : ‖l‖ ≤ 2) (hε : ε ^ 2 = 1)
    (hc : ‖c‖ ≤ 1)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q)
    (hw : ‖w‖ ≤ ρ ^ 2 * q ^ 2) (hw1 : 1 / 2 ≤ ‖1 - w‖) (hA : 1 / 50 ≤ ‖heckeQuadProd l (x * r)‖)
    (hB : 1 / 50 ≤ ‖heckeQuadProd l (y * r)‖) (hT : 1 / 2000 ≤ ‖localDenominator l x y‖) :
    ‖((1 + c *
        (evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
        1)) / (1 - w) +
        ε * l * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) /
          (heckeQuadProd l (x * r) * heckeQuadProd l (y * r))) * heckeQuad (ε * l) x * heckeQuad
              (ε * l) y / localDenominator l x y - 1‖ ≤
      100000000000 * (ρ ^ 3 + ρ ^ 2 * q ^ 2) := by
  have hD := norm_heckeQuadProd_mul_heckeQuadProd_ge hA hB
  have hT0 : localDenominator l x y ≠ 0 := fun h => by rw [h, norm_zero] at hT; norm_num at hT
  have hεn : ‖ε‖ = 1 := by
    have h := congrArg norm hε
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hμn : ‖ε * l‖ ≤ 2 := by rw [norm_mul, hεn, one_mul]; exact hl
  have hμ : (ε * l) ^ 2 = l ^ 2 := by rw [mul_pow, hε, one_mul]
  have hF := norm_even_part_sub_one_le (c := c) hl hc hρ0 hρ1 hq0 hq1 hx hy hr hw hw1 hD
  have hO := norm_odd_part_sub_le hl hμn hρ0 hρ1 hq0 hq1 hx hy hr hD
  set D := heckeQuadProd l (x * r) * heckeQuadProd l (y * r)
  set Fi := (1 + c * (evenNumerator l (x * r) (y * r) / D - 1)) / (1 - w)
  set Od := ε * l * (x * (1 + (y * r) ^ 2) + y * (1 + (x * r) ^ 2)) / D
  set Q2 := heckeQuad (ε * l) x * heckeQuad (ε * l) y
  have hQ2 : ‖Q2‖ ≤ 4 * 4 := norm_mul_le_of_le (norm_heckeQuad_le hμn hρ0 hρ1 hx)
      (norm_heckeQuad_le hμn hρ0 hρ1 hy)
  have hR1 := norm_heckeQuad_mul_heckeQuad_sub_le hμ hl hμn hρ0 hρ1 hx hy
  have hTJ := norm_localDenominator_sub_le hl hρ0 hρ1 hx hy
  have e : (Fi + Od) * heckeQuad (ε * l) x * heckeQuad (ε * l) y / localDenominator l x y - 1 =
      (((1 + ε * l * (x + y)) * heckeQuad (ε * l) x * heckeQuad (ε * l) y -
          (1 - quadraticTerm l x y)) -
        (localDenominator l x y - (1 - quadraticTerm l x y)) + ((Fi - 1) + (Od - ε * l * (x + y))) *
            Q2) / localDenominator l x y := by
    field_simp; simp only [Q2]; ring
  rw [e]
  have h1 := norm_add_le_of_le (norm_sub_le_of_le hR1 hTJ)
    (norm_mul_le_of_le (norm_add_le_of_le hF hO) hQ2)
  have h2 := norm_div_le_of_le h1 (by norm_num) hT
  refine h2.trans ?_
  have a4 : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have a5 : ρ ^ 3 * q ^ 2 ≤ ρ ^ 3 := by nlinarith [pow_nonneg hρ0 3]
  have : 0 ≤ ρ ^ 2 * q ^ 2 := by positivity
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- **The core estimate at a good prime dividing `k₁`.** -/
theorem norm_localExpr_sub_one_le_of_dvd {c w : ℂ} (hl : ‖l‖ ≤ 2) (hc : ‖c‖ ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (hr : ‖r‖ ≤ q)
    (hw : ‖w‖ ≤ ρ ^ 2 * q ^ 2) (hw1 : 1 / 2 ≤ ‖1 - w‖) (hA : 1 / 50 ≤ ‖heckeQuadProd l (x * r)‖)
    (hB : 1 / 50 ≤ ‖heckeQuadProd l (y * r)‖) (hT : 1 / 2000 ≤ ‖localDenominator l x y‖) :
    ‖((1 + c *
        (evenNumerator l (x * r) (y * r) / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r)) -
        1)) / (1 - w) -
        evenDefect l x y r / (heckeQuadProd l (x * r) * heckeQuadProd l (y * r))) / localDenominator
            l x y - 1‖ ≤
      100000000000 * (ρ ^ 3 + ρ ^ 2 * q ^ 2) := by
  have hD := norm_heckeQuadProd_mul_heckeQuadProd_ge hA hB
  have hT0 : localDenominator l x y ≠ 0 := fun h => by rw [h, norm_zero] at hT; norm_num at hT
  have hF := norm_even_part_sub_one_le (c := c) hl hc hρ0 hρ1 hq0 hq1 hx hy hr hw hw1 hD
  have hs0 : 0 ≤ ρ * q := by positivity
  have hs1 : ρ * q ≤ 1 := by nlinarith
  have hD1 := norm_heckeQuadProd_mul_sub_one_le hl hs0 hs1 (norm_mul_le_of_le hx hr)
      (norm_mul_le_of_le hy hr)
  set D := heckeQuadProd l (x * r) * heckeQuadProd l (y * r)
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD; norm_num at hD
  set Fi := (1 + c * (evenNumerator l (x * r) (y * r) / D - 1)) / (1 - w)
  have hTJ := norm_localDenominator_sub_le hl hρ0 hρ1 hx hy
  have hVV := norm_evenDefect_sub_quadraticTerm_le hl hρ0 hρ1 hq0 hq1 hx hy hr
  have hV0 := norm_quadraticTerm_le hl hx hy
  have e1 : evenDefect l x y r / D - quadraticTerm l x y =
      ((evenDefect l x y r - quadraticTerm l x y) + quadraticTerm l x y * (1 - D)) / D := by
    field_simp; ring
  have hVD : ‖evenDefect l x y r / D - quadraticTerm l x y‖ ≤
      (50 * (ρ ^ 2 * q ^ 2) + 14 * ρ ^ 2 * (63 * (ρ * q) ^ 2)) / (1 / 2500) := by
    rw [e1]
    refine norm_div_le_of_le (norm_add_le_of_le hVV (norm_mul_le_of_le hV0 ?_)) (by norm_num) hD
    rw [norm_sub_rev]; exact hD1
  have e : (Fi - evenDefect l x y r / D) / localDenominator l x y - 1 =
      ((Fi - 1) - (evenDefect l x y r / D - quadraticTerm l x y) -
          (localDenominator l x y - (1 - quadraticTerm l x y))) / localDenominator l x y := by
    field_simp; ring
  rw [e]
  have h1 := norm_sub_le_of_le (norm_sub_le_of_le hF hVD) hTJ
  have h2 := norm_div_le_of_le h1 (by norm_num) hT
  refine h2.trans ?_
  have a4 : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ0 hρ1 (by norm_num)
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have : 0 ≤ ρ ^ 2 * q ^ 2 := by positivity
  have a6 : ρ ^ 2 * (ρ * q) ^ 2 ≤ ρ ^ 2 * q ^ 2 := by
    have : ρ ^ 2 * (ρ * q) ^ 2 = ρ ^ 2 * (ρ ^ 2 * q ^ 2) := by ring
    rw [this]; nlinarith
  rw [div_le_iff₀ (by norm_num)]
  nlinarith


end Core

/-! ### Uniform convergence of products from a uniform summable bound -/

section Product

variable {ι α : Type*}

private lemma norm_prod_le_exp {f : ι → ℂ} {v : ι → ℝ} (hf : ∀ i, ‖f i - 1‖ ≤ v i)
    (s : Finset ι) : ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, v i) := by
  calc ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ i ∈ s, Real.exp (v i) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        calc ‖f i‖ = ‖(f i - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖f i - 1‖ + 1 := by simpa using norm_add_le (f i - 1) 1
          _ ≤ v i + 1 := by linarith [hf i]
          _ ≤ Real.exp (v i) := by linarith [Real.add_one_le_exp (v i)]
    _ = Real.exp (∑ i ∈ s, v i) := (Real.exp_sum _ _).symm

private lemma norm_prod_sub_one_le {f : ι → ℂ} {v : ι → ℝ} (hf : ∀ i, ‖f i - 1‖ ≤ v i)
    (s : Finset ι) : ‖∏ i ∈ s, f i - 1‖ ≤ Real.exp (∑ i ∈ s, v i) - 1 := by
  have h := Finset.norm_prod_one_add_sub_one_le s (fun i => f i - 1)
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  have : ∑ i ∈ s, ‖f i - 1‖ ≤ ∑ i ∈ s, v i := Finset.sum_le_sum fun i _ => hf i
  linarith [Real.exp_le_exp.mpr this]

/-- If `‖f i x - 1‖ ≤ u i` on `K` with `u` summable, then `∏ f i` converges uniformly on `K`. -/
theorem hasProdUniformlyOn_of_norm_sub_one_le [TopologicalSpace α] {f : ι → α → ℂ} {K : Set α}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, ∀ x ∈ K, ‖f i x - 1‖ ≤ u i) :
    HasProdUniformlyOn f (fun x => ∏' i, f i x) K := by
  classical
  set v : ι → ℝ := fun i => |u i| with hv
  have hvs : Summable v := hu.abs
  have hv0 : ∀ i, 0 ≤ v i := fun i => abs_nonneg _
  have hfv : ∀ x ∈ K, ∀ i, ‖f i x - 1‖ ≤ v i := fun x hx i => (hf i x hx).trans (le_abs_self _)
  set U := ∑' i, v i
  have hsU : ∀ s : Finset ι, ∑ i ∈ s, v i ≤ U := fun s => hvs.sum_le_tsum s (fun i _ => hv0 i)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ ?_
  · rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set M := Real.exp U
    have hM : 0 < M := Real.exp_pos _
    set δ : ℝ := min 1 (ε / (4 * M + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (4 * M + 1) := min_le_right _ _
    obtain ⟨s0, hs0⟩ := (summable_iff_vanishing_norm.1 hvs) δ hδ0
    have key : ∀ m : Finset ι, s0 ⊆ m → ∀ x ∈ K,
        ‖∏ i ∈ m, f i x - ∏ i ∈ s0, f i x‖ < ε / 2 := by
      intro m hm x hx
      rw [← Finset.prod_sdiff hm, ← sub_one_mul, norm_mul, mul_comm]
      have h1 := norm_prod_le_exp (hfv x hx) s0
      have h2 := norm_prod_sub_one_le (hfv x hx) (m \ s0)
      have hd : Disjoint (m \ s0) s0 := Finset.sdiff_disjoint
      have h3 := hs0 (m \ s0) hd
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => hv0 i)] at h3
      have h4 : Real.exp (∑ i ∈ m \ s0, v i) - 1 ≤ 2 * δ := by
        have habs : |∑ i ∈ m \ s0, v i| ≤ 1 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hv0 i)]; linarith
        have := Real.abs_exp_sub_one_le habs
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hv0 i)] at this
        linarith [le_abs_self (Real.exp (∑ i ∈ m \ s0, v i) - 1)]
      have h5 : ‖∏ i ∈ s0, f i x‖ ≤ M := h1.trans (Real.exp_le_exp.mpr (hsU s0))
      have h6 : 0 ≤ ‖∏ i ∈ m \ s0, f i x - 1‖ := norm_nonneg _
      calc ‖∏ i ∈ s0, f i x‖ * ‖∏ i ∈ m \ s0, f i x - 1‖ ≤ M * (2 * δ) :=
            mul_le_mul h5 (h2.trans h4) h6 hM.le
        _ ≤ M * (2 * (ε / (4 * M + 1))) := by gcongr
        _ < ε / 2 := by
            rw [show M * (2 * (ε / (4 * M + 1))) = ε / 2 * (4 * M / (4 * M + 1)) by
              field_simp; ring]
            have : 4 * M / (4 * M + 1) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            nlinarith
    refine ⟨s0, fun m hm n hn x hx => ?_⟩
    rw [dist_eq_norm]
    calc ‖∏ i ∈ m, f i x - ∏ i ∈ n, f i x‖
        = ‖(∏ i ∈ m, f i x - ∏ i ∈ s0, f i x) - (∏ i ∈ n, f i x - ∏ i ∈ s0, f i x)‖ := by
          congr 1; ring
      _ ≤ ‖∏ i ∈ m, f i x - ∏ i ∈ s0, f i x‖ + ‖∏ i ∈ n, f i x - ∏ i ∈ s0, f i x‖ :=
          norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (key m hm x hx) (key n hn x hx)
      _ = ε := add_halves ε
  · intro x hx
    have hs : Summable fun i => ‖f i x - 1‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hfv x hx) hvs
    have hm : Multipliable fun i => f i x := by
      simpa using multipliable_one_add_of_summable (f := fun i => f i x - 1) hs
    exact hm.hasProd


end Product


end AnalyticRankExpDecay.LiNumerator
