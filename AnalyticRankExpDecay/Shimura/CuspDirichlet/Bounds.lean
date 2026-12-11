module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.LF1
public import AnalyticRankExpDecay.Shimura.CuspDirichlet.NonZero

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Shimura.CuspDirichlet.Zero

/-!
# The entire function `(w - 1) ζ^{(N)}(2w) L(fN_m, w)` for `m ≠ 0`

`Zfac N m w = Gfac · Nfac · Tfac · Lfac` is the product of the `N`-part (a finite Dirichlet
polynomial), the Euler factors of `L(w, χ₀)` at the primes `p ∣ N`, the correction polynomials
`R_p(p^{-w})` at the primes of `m` prime to `N`, and `(w - 1) L(w, χ₀)`. By the factorization of
`CuspDirichlet/NonZero.lean` it equals `(w - 1) ζ^{(N)}(2w) L(fN_m, w)` for `Re w > 3`, and each
factor is entire. `PolyBd` is the polynomial bound in `(m, w)` on vertical strips that
`CuspDirichlet/FactorBounds.lean` proves for each factor.

## Main results

* `PolyBd`, `PolyBd.mul`: bounds `B (1 + |m|)^A (2 + ‖w‖)^A` on strips, closed under products.
* `differentiable_Zfac`: `Zfac N m` is entire.
* `Zfac_eq`: `Zfac N m w = (w - 1) ζ^{(N)}(2w) L(fN_m, w)` for `Re w > 3`.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped LSeries.notation

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-! ### Polynomial bounds on strips -/

/-- `‖F m w‖ ≤ B (1 + |m|)^A (2 + ‖w‖)^A` on every strip `|Re w| ≤ T`. -/
def PolyBd (F : ℤ → ℂ → ℂ) : Prop :=
  ∀ T : ℝ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (m : ℤ) (w : ℂ), |w.re| ≤ T →
    ‖F m w‖ ≤ B * (1 + |(m : ℝ)|) ^ A * (2 + ‖w‖) ^ A

theorem PolyBd.mul {F G : ℤ → ℂ → ℂ} (hF : PolyBd F) (hG : PolyBd G) :
    PolyBd (fun m w => F m w * G m w) := by
  intro T
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := hF T
  obtain ⟨A₂, B₂, hA₂, hB₂, h₂⟩ := hG T
  refine ⟨A₁ + A₂, B₁ * B₂, by positivity, by positivity, fun m w hw => ?_⟩
  have hm : (0 : ℝ) < 1 + |(m : ℝ)| := by positivity
  have hw' : (0 : ℝ) < 2 + ‖w‖ := by positivity
  rw [norm_mul, Real.rpow_add hm, Real.rpow_add hw']
  calc ‖F m w‖ * ‖G m w‖
      ≤ (B₁ * (1 + |(m : ℝ)|) ^ A₁ * (2 + ‖w‖) ^ A₁) *
          (B₂ * (1 + |(m : ℝ)|) ^ A₂ * (2 + ‖w‖) ^ A₂) :=
        mul_le_mul (h₁ m w hw) (h₂ m w hw) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_natCast_cpow_neg_le {a : ℕ} (ha : 1 ≤ a) {w : ℂ} {t : ℝ} (ht : -w.re ≤ t) :
    ‖(a : ℂ) ^ (-w)‖ ≤ (a : ℝ) ^ t := by
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) ht

theorem one_le_natAbs_add {m : ℤ} : (m.natAbs : ℝ) ≤ 1 + |(m : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]; linarith

/-! ### The factors -/

/-- The `N`-part `∑_{a ∣ 8N|m|} betaSmoothPart(a) a^{-w}`. -/
def Gfac (N : ℕ) (m : ℤ) (w : ℂ) : ℂ :=
  ∑ a ∈ (8 * N * m.natAbs).divisors, betaSmoothPart N m a * (a : ℂ) ^ (-w)

theorem natAbs_four_mul_sqfreePart_ne_zero {m : ℤ} (hm : m ≠ 0) :
    NeZero (4 * sqfreePart m).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero four_ne_zero (sqfreePart_ne_zero hm))⟩

/-- The Euler factors at `p ∣ N`. -/
def Nfac (N : ℕ) (m : ℤ) (w : ℂ) : ℂ :=
  if h : m = 0 then 0 else ∏ p ∈ N.primeFactors, (1 - chiM m h p * (p : ℂ) ^ (-w))

/-- The correction polynomials. -/
def Tfac (N : ℕ) (m : ℤ) (w : ℂ) : ℂ :=
  if h : m = 0 then 0 else ∏ p ∈ badT N m, locR m p (chiM m h p) ((p : ℂ) ^ (-w))

/-- `(w - 1) L(w, χ₀)`. -/
def Lfac (m : ℤ) (w : ℂ) : ℂ :=
  if h : m = 0 then 0 else
    haveI := natAbs_four_mul_sqfreePart_ne_zero h
    lFunctionMulSubOne (chiM m h) w

/-- The product. -/
def Zfac (N : ℕ) (m : ℤ) (w : ℂ) : ℂ := Gfac N m w * Nfac N m w * Tfac N m w * Lfac m w

/-! ### Differentiability -/

theorem differentiable_locR (m : ℤ) {p : ℕ} (hp : p ≠ 0) (c : ℂ) :
    Differentiable ℂ (fun w : ℂ => locR m p c ((p : ℂ) ^ (-w))) := by
  have hX := differentiable_natCast_cpow_neg hp
  unfold locR
  split_ifs
  · exact Differentiable.fun_sum (fun i _ => (differentiable_const _).mul (hX.pow _))
  · exact ((Differentiable.fun_sum (fun i _ => (differentiable_const _).mul (hX.pow _))).mul
      ((differentiable_const _).sub ((differentiable_const _).mul hX))).add
      ((differentiable_const _).mul (hX.pow _))

theorem differentiable_Zfac (N : ℕ) (m : ℤ) : Differentiable ℂ (Zfac N m) := by
  unfold Zfac
  refine ((?_ : Differentiable ℂ (Gfac N m)).mul ?_ |>.mul ?_).mul ?_
  · unfold Gfac
    exact Differentiable.fun_sum (fun a ha => (differentiable_const _).mul
      (differentiable_natCast_cpow_neg (Nat.ne_of_gt (Nat.pos_of_mem_divisors ha))))
  · unfold Nfac
    split_ifs
    · exact differentiable_const _
    · exact Differentiable.fun_finsetProd (fun p hp => (differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_natCast_cpow_neg
          (Nat.prime_of_mem_primeFactors hp).ne_zero)))
  · unfold Tfac
    split_ifs
    · exact differentiable_const _
    · exact Differentiable.fun_finsetProd (fun p hp => differentiable_locR m
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero _)
  · unfold Lfac
    split_ifs with h
    · exact differentiable_const _
    · have := natAbs_four_mul_sqfreePart_ne_zero h
      exact differentiable_lFunctionMulSubOne _

/-! ### The identity -/

theorem Zfac_eq {N : ℕ} (hN4 : 4 ∣ N) (hN0 : N ≠ 0) {m : ℤ} (hm : m ≠ 0) {w : ℂ} (hw : 3 < w.re) :
    (w - 1) * zetaDelSq N w * LSeries (betaDvd N m) w = Zfac N m w := by
  have hN2 : 2 ∣ N := (dvd_trans (by norm_num) hN4)
  have := natAbs_four_mul_sqfreePart_ne_zero hm
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
  rw [LSeries_betaDvd hN0 m hw, LSeries_betaCoprimePart_of_ne_zero hN2 hN0 hm hw,
      LSeries_betaSmoothPart_eq_sum hN0 hm,
    ← DirichletCharacter.LFunction_eq_LSeries _ (by linarith)]
  unfold Zfac Gfac Nfac Tfac Lfac
  rw [dite_eq_right hm, dite_eq_right hm, dite_eq_right hm, lFunctionMulSubOne_eq _ hw1]
  have hprod : ∏ p ∈ badT N m, corrA N m hm w p =
      ∏ p ∈ badT N m, locR m p (chiM m hm p) ((p : ℂ) ^ (-w)) :=
    Finset.prod_congr rfl (fun p hp => by rw [corrA, ite_eq_left hp])
  rw [hprod]
  have hz := zetaDelSq_ne_zero N (w := w) (by linarith)
  field_simp


end AnalyticRankExpDecay.Shimura.CuspDirichlet

end

end
