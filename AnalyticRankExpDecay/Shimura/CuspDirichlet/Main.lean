module

public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Bounds
public import AnalyticRankExpDecay.Shimura.CuspDirichlet.Zero
public import AnalyticRankExpDecay.Shimura.Eisenstein.CuspCoset

import AnalyticRankExpDecay.Shimura.CuspDirichlet.FactorBounds
import AnalyticRankExpDecay.Shimura.CuspDirichlet.KFormula

/-!
# The Dirichlet series of the Fourier coefficients at the cusp `∞`

For `4 ∣ N`, `n = 2k - 1` with `k ≥ 2` even, and `w = 2s + k - 1`, the Dirichlet series
`Z_1(ℓ, s)` of the `ℓ`-th Fourier coefficients of the Eisenstein series at the cusp `∞` is
`κ ∑_{N ∣ c} β_{ℓ/H}(c) c^{-w}` when `H ∣ ℓ`, and `0` otherwise, with `κ = e^{iπ/4}/√2`
(`cuspZ_one_eq`, from the Kloosterman-type formula `cuspK_one`). The pieces of the files
`CuspDirichlet/*` then give its continuation: for `ℓ ≠ 0` the series is
`Zfac N (ℓ/H) w / ((w - 1) ζ^{(N)}(2w))` with `Zfac` entire and polynomially bounded
(`CuspDirichlet/Bounds.lean`, `CuspDirichlet/FactorBounds.lean`); for `ℓ = 0` it is
`φ(N₁) N₁^{-2w} ζ(2w - 1) / ζ^{(N)}(2w)` (`CuspDirichlet/Zero.lean`).

## Main results

* `AnalyticRankExpDecay.Shimura.CuspDirichlet.cuspZ_one_eq`: `Z_1(ℓ, s)` as a Dirichlet series in `w`.
* `AnalyticRankExpDecay.Shimura.cuspZ_continuation`: `(w - 1) ζ^{(N)}(2w) Z_1(ℓ, s)` is entire for `ℓ ≠ 0`,
  `ζ^{(N)}(2w) Z_1(0, s) = ζ(2w - 1) P(s)` with `P` entire, and both are bounded by
  `B (1 + |ℓ|)^A e^{|s|^A}` on vertical strips.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic characters*,
  Math. Ann. 217 (1975), 271–285.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Graduate Texts in
  Mathematics 97, Springer, New York, 1993, Ch. IV, §2.
-/

@[expose] public section

open ArithmeticFunction Complex Finset

open scoped MatrixGroups

noncomputable section

namespace AnalyticRankExpDecay.Shimura.CuspDirichlet

/-- `κ = e^{iπ/4} / √2`. -/
def kappa : ℂ := cexp (Real.pi * I / 4) * ((√2 : ℝ) : ℂ)⁻¹

theorem weightShift_re (k : ℕ) (s : ℂ) : (weightShift k s).re = 2 * s.re + k - 1 := by
  simp [weightShift]

theorem sqrt_cast_eq_cpow {x : ℝ} (hx : 0 ≤ x) : ((√x : ℝ) : ℂ) = (x : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]

theorem cuspZ_term_eq {k : ℕ} (s : ℂ) {x : ℕ} (hx : 0 < x) :
    ((√(2 * x) : ℝ) : ℂ)⁻¹ * x * ((x : ℕ) : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) =
      ((√2 : ℝ) : ℂ)⁻¹ * (((x : ℕ) : ℂ) ^ (weightShift k s))⁻¹ := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxr : (0 : ℝ) ≤ x := by positivity
  rw [Real.sqrt_mul (by norm_num), Complex.ofReal_mul, mul_inv, sqrt_cast_eq_cpow hxr]
  have hsq : ((x : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_natCast]
    exact cpow_ne_zero_iff.mpr (Or.inl hx0)
  have key : (x : ℂ) * (x : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) =
      ((x : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) * ((x : ℂ) ^ (weightShift k s))⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hx0]
    calc (x : ℂ) * (x : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))
        = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) := by
          rw [cpow_one]
      _ = _ := by
          rw [← cpow_add _ _ hx0]
          congr 1
          simp only [weightShift]
          push_cast
          ring
  rw [Complex.ofReal_natCast] at hsq ⊢
  rw [mul_assoc, mul_assoc, key]
  field_simp

theorem natAbs_mod_four {k : ℕ} (hke : Even k) : (2 * (k : ℤ) - 1) % 4 = 3 := by
  obtain ⟨j, rfl⟩ := hke
  push_cast
  omega

theorem cuspZ_one_eq {N : ℕ} (hN : 4 ∣ N) (hN0 : 0 < N) {k : ℕ} (hk : 2 ≤ k) (hke : Even k)
    (ℓ : ℤ) {s : ℂ} (hs : 2 < s.re) :
    cuspZ N (2 * k - 1) 1 ℓ s =
      if (cuspPeriod N : ℤ) ∣ ℓ then kappa * LSeries (betaDvd N (ℓ / cuspPeriod N))
          (weightShift k s)
      else 0 := by
  have hn := natAbs_mod_four hke
  have hw : 3 < (weightShift k s).re := by
    rw [weightShift_re]; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold cuspZ
  have hterm : ∀ c : ℕ, cuspK N (2 * k - 1) 1 ℓ (c + 1) *
      (((c + 1 : ℕ) : ℂ)) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2)) =
      if (cuspPeriod N : ℤ) ∣ ℓ then
        kappa * LSeries.term (betaDvd N (ℓ / cuspPeriod N)) (weightShift k s) (c + 1) else 0 := by
    intro c
    rw [cuspK_one hN hN0 hn ℓ (Nat.succ_pos c)]
    by_cases hH : (cuspPeriod N : ℤ) ∣ ℓ
    · rw [ite_eq_left hH, LSeries.term_of_ne_zero (show c + 1 ≠ 0 by omega), betaDvd]
      by_cases hNc : (N : ℤ) ∣ ((c + 1 : ℕ) : ℤ)
      · rw [ite_eq_left ⟨hNc, hH⟩, ite_eq_left hNc]
        have := cuspZ_term_eq (k := k) s (x := c + 1) (by omega)
        unfold kappa
        rw [div_eq_mul_inv]
        calc cexp (Real.pi * I / 4) * ((√(2 * ((c + 1 : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ * ((c + 1 : ℕ) : ℂ) *
              (beta (ℓ / cuspPeriod N) (c + 1) : ℂ) *
              ((c + 1 : ℕ) : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))
            = cexp (Real.pi * I / 4) * (beta (ℓ / cuspPeriod N) (c + 1) : ℂ) *
              (((√(2 * ((c + 1 : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ * ((c + 1 : ℕ) : ℂ) *
              ((c + 1 : ℕ) : ℂ) ^ (-(2 * s + ((2 * (k : ℤ) - 1 : ℤ) : ℂ) / 2))) := by ring
          _ = _ := by rw [this]; ring_nf
      · rw [ite_eq_right (fun h => hNc h.1), ite_eq_right hNc]
        simp
    · rw [ite_eq_right (fun h => hH h.2), ite_eq_right hH, zero_mul]
  rw [tsum_congr hterm]
  by_cases hH : (cuspPeriod N : ℤ) ∣ ℓ
  · simp only [ite_eq_left hH]
    rw [tsum_mul_left, LSeries,
      (lseriesSummable_of_le_beta (ℓ / cuspPeriod N) (norm_betaDvd_le N _) hw).tsum_eq_zero_add,
      LSeries.term_zero, zero_add]
  · simp [ite_eq_right hH]

/-! ### Growth -/

theorem one_add_rpow_le_exp {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) :
    (1 + x) ^ A ≤ Real.exp (A ^ 2 / 4) * Real.exp (x ^ 2) := by
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith); linarith
  have : Real.log (1 + x) * A ≤ x * A := mul_le_mul_of_nonneg_right hlog hA
  nlinarith [sq_nonneg (x - A / 2)]

theorem sq_le_one_add_rpow {x A : ℝ} (hx : 0 ≤ x) (hA : 2 ≤ A) : x ^ 2 ≤ 1 + x ^ A := by
  rcases le_total x 1 with h | h
  · have : x ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ x ^ A := Real.rpow_nonneg hx A
    linarith
  · have : x ^ (2 : ℝ) ≤ x ^ A := Real.rpow_le_rpow_of_exponent_le h hA
    rw [Real.rpow_two] at this
    linarith

theorem exp_sq_le {x A : ℝ} (hx : 0 ≤ x) (hA : 2 ≤ A) :
    Real.exp (x ^ 2) ≤ Real.exp 1 * Real.exp (x ^ A) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (sq_le_one_add_rpow hx hA)

/-! ### The continuation package at `σ = 1` -/

/-- The entire functions. -/
def zfOne (N k : ℕ) (ℓ : ℤ) (s : ℂ) : ℂ :=
  if (cuspPeriod N : ℤ) ∣ ℓ then
    (if ℓ = 0 then kappa * (Nat.totient (halfN N) * (halfN N : ℂ) ^ (-(2 * weightShift k s)))
      else kappa * Zfac N (ℓ / cuspPeriod N) (weightShift k s))
  else 0

theorem differentiable_weightShift (k : ℕ) : Differentiable ℂ (weightShift k) := by
  unfold weightShift; fun_prop

theorem differentiable_zfOne (N k : ℕ) (ℓ : ℤ) : Differentiable ℂ (zfOne N k ℓ) := by
  unfold zfOne
  split_ifs
  · refine (differentiable_const _).mul ((differentiable_const _).mul ?_)
    exact
        (differentiable_neg.comp
        ((differentiable_const 2).mul (differentiable_weightShift k))).const_cpow
      (Or.inl (by exact_mod_cast halfN_ne_zero N))
  · exact (differentiable_const _).mul
      ((differentiable_Zfac N _).comp (differentiable_weightShift k))
  · exact differentiable_const _

theorem continuation_one {N : ℕ} (hN : 4 ∣ N) (hN0 : 0 < N) {k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    ∃ Zf : ℤ → ℂ → ℂ,
      (∀ ℓ : ℤ, Differentiable ℂ (Zf ℓ)) ∧
      (∀ (ℓ : ℤ) (s : ℂ), ℓ ≠ 0 → 2 < s.re →
        Zf ℓ s = (weightShift k s - 1) * zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) 1 ℓ
            s) ∧
      (∀ s : ℂ, 2 < s.re →
        zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) 1 0 s =
          riemannZeta (2 * weightShift k s - 1) * Zf 0 s) ∧
      (∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A)) := by
  have hN0' : N ≠ 0 := hN0.ne'
  have hw3 : ∀ s : ℂ, 2 < s.re → 3 < (weightShift k s).re := by
    intro s hs; rw [weightShift_re]; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨zfOne N k, differentiable_zfOne N k, ?_, ?_, ?_⟩
  · intro ℓ s hℓ hs
    rw [cuspZ_one_eq hN hN0 hk hke ℓ hs, zfOne]
    split_ifs with hH
    · obtain ⟨m, rfl⟩ := hH
      have hH0 : (cuspPeriod N : ℤ) ≠ 0 := by unfold cuspPeriod; push_cast; omega
      have hm : m ≠ 0 := by rintro rfl; exact hℓ (mul_zero _)
      rw [Int.mul_ediv_cancel_left _ hH0, ← Zfac_eq hN hN0' hm (hw3 s hs)]
      ring
    · ring
  · intro s hs
    rw [cuspZ_one_eq hN hN0 hk hke 0 hs, zfOne, ite_eq_left (dvd_zero _), ite_eq_left (dvd_zero _),
      ite_eq_left rfl, Int.zero_ediv]
    rw [show zetaDelSq N (weightShift k s) * (kappa * LSeries (betaDvd N 0) (weightShift k s)) =
      kappa * (zetaDelSq N (weightShift k s) * LSeries (betaDvd N 0) (weightShift k s)) by ring,
      zetaDelSq_mul_LSeries_betaDvd_zero hN0' (hw3 s hs)]
    ring
  · intro T
    set T' : ℝ := 2 * |T| + k + 1
    obtain ⟨A₀, B₀, hA₀, hB₀, hbd⟩ := polyBd_Zfac N T'
    set N₁ := halfN N
    have hN₁ : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (halfN_ne_zero N)
    set C₀ : ℝ := ‖kappa‖ * Nat.totient N₁ * (N₁ : ℝ) ^ (2 * T')
    set C₁ : ℝ := ‖kappa‖ * B₀ * ((k : ℝ) + 3) ^ A₀ * Real.exp (A₀ ^ 2 / 4) * Real.exp 1
    have hC₀ : 0 ≤ C₀ := by positivity
    have hC₁ : 0 ≤ C₁ := by positivity
    refine ⟨max A₀ 2, max C₀ C₁, fun ℓ s hs => ?_⟩
    set A := max A₀ 2
    have hA2 : 2 ≤ A := le_max_right _ _
    have hAA : A₀ ≤ A := le_max_left _ _
    have hwT : |(weightShift k s).re| ≤ T' := by
      rw [weightShift_re]
      have h1 : |s.re| ≤ |T| := hs.trans (le_abs_self T)
      have hk0 : (0 : ℝ) ≤ k := by positivity
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    have hℓ1 : (1 : ℝ) ≤ (1 + |(ℓ : ℝ)|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg (ℓ : ℝ)])
      (by positivity)
    have hexp1 : (1 : ℝ) ≤ Real.exp (‖s‖ ^ A) :=
      Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
    have hmain : 0 ≤ (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A) := by positivity
    rw [mul_assoc]
    unfold zfOne
    split_ifs with hH hℓ
    · -- the constant term
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hpow : ‖(N₁ : ℂ) ^ (-(2 * weightShift k s))‖ ≤ (N₁ : ℝ) ^ (2 * T') := by
        apply norm_natCast_cpow_neg_le (Nat.one_le_iff_ne_zero.mpr (halfN_ne_zero N))
        simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, neg_le]
        have := neg_abs_le (weightShift k s).re
        linarith
      calc ‖kappa‖ * (Nat.totient N₁ * ‖(N₁ : ℂ) ^ (-(2 * weightShift k s))‖) ≤ C₀ := by
            simp only [C₀]; rw [mul_assoc]; gcongr
        _ ≤ max C₀ C₁ * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ _ := by gcongr; nlinarith
    · -- the non-constant terms
      obtain ⟨m, rfl⟩ := hH
      have hH0 : (cuspPeriod N : ℤ) ≠ 0 := by unfold cuspPeriod; push_cast; omega
      rw [Int.mul_ediv_cancel_left _ hH0, norm_mul]
      have hm : |(m : ℝ)| ≤ |((cuspPeriod N * m : ℤ) : ℝ)| := by
        push_cast
        rw [abs_mul]
        have : (1 : ℝ) ≤ |((cuspPeriod N : ℕ) : ℝ)| := by
          rw [Nat.abs_cast]; unfold cuspPeriod; push_cast
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
          linarith
        nlinarith [abs_nonneg (m : ℝ)]
      have hw : 2 + ‖weightShift k s‖ ≤ ((k : ℝ) + 3) * (1 + ‖s‖) := by
        have : ‖weightShift k s‖ ≤ 2 * ‖s‖ + k + 1 := by
          unfold weightShift
          calc ‖2 * s + (k : ℂ) - 1‖ ≤ ‖2 * s‖ + ‖(k : ℂ)‖ + ‖(1 : ℂ)‖ :=
                (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
            _ = 2 * ‖s‖ + k + 1 := by
                rw [norm_mul, Complex.norm_natCast, norm_one]; norm_num
        have hk0 : (0 : ℝ) ≤ k := by positivity
        nlinarith [norm_nonneg s]
      have h1 := hbd m (weightShift k s) hwT
      calc ‖kappa‖ * ‖Zfac N m (weightShift k s)‖
          ≤ ‖kappa‖ * (B₀ * (1 + |(m : ℝ)|) ^ A₀ * (2 + ‖weightShift k s‖) ^ A₀) := by gcongr
        _ ≤ ‖kappa‖ * (B₀ * (1 + |((cuspPeriod N * m : ℤ) : ℝ)|) ^ A *
              (((k : ℝ) + 3) ^ A₀ * (Real.exp (A₀ ^ 2 / 4) * (Real.exp 1 *
                Real.exp (‖s‖ ^ A))))) := by
            gcongr
            · exact le_trans (Real.rpow_le_rpow (by positivity) (by linarith) hA₀)
                (Real.rpow_le_rpow_of_exponent_le
                  (by linarith [abs_nonneg ((cuspPeriod N * m : ℤ) : ℝ)]) hAA)
            · calc (2 + ‖weightShift k s‖) ^ A₀ ≤ (((k : ℝ) + 3) * (1 + ‖s‖)) ^ A₀ := by
                    gcongr
                _ = ((k : ℝ) + 3) ^ A₀ * (1 + ‖s‖) ^ A₀ :=
                    Real.mul_rpow (by positivity) (by positivity)
                _ ≤ _ := by
                    gcongr
                    exact (one_add_rpow_le_exp (norm_nonneg s) hA₀).trans
                      (by gcongr; exact exp_sq_le (norm_nonneg s) hA2)
        _ = C₁ * ((1 + |((cuspPeriod N * m : ℤ) : ℝ)|) ^ A * Real.exp (‖s‖ ^ A)) := by
            simp only [C₁]; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · rw [norm_zero]; positivity

end AnalyticRankExpDecay.Shimura.CuspDirichlet

namespace AnalyticRankExpDecay.Shimura

variable {N : ℕ}

/-- **The Dirichlet series of the Fourier coefficients at the cusp `∞`.** For `4 ∣ N` and
`k ≥ 2` even, with `w = 2s + k - 1`: `(w - 1) ζ^{(N)}(2w) Z_1(ℓ, s)` is entire for `ℓ ≠ 0`,
`ζ^{(N)}(2w) Z_1(0, s) = ζ(2w - 1) P(s)` with `P` entire, and both are bounded by
`B (1 + |ℓ|)^A e^{|s|^A}` on vertical strips. -/
theorem cuspZ_continuation (hN : 4 ∣ N) (hN0 : 0 < N) {k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    ∃ Zf : ℤ → ℂ → ℂ,
      (∀ ℓ : ℤ, Differentiable ℂ (Zf ℓ)) ∧
      (∀ (ℓ : ℤ) (s : ℂ), ℓ ≠ 0 → 2 < s.re →
        Zf ℓ s = (weightShift k s - 1) * zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) 1 ℓ
            s) ∧
      (∀ s : ℂ, 2 < s.re →
        zetaDelSq N (weightShift k s) * cuspZ N (2 * k - 1) 1 0 s =
          riemannZeta (2 * weightShift k s - 1) * Zf 0 s) ∧
      (∀ T : ℝ, ∃ A B : ℝ, ∀ (ℓ : ℤ) (s : ℂ), |s.re| ≤ T →
        ‖Zf ℓ s‖ ≤ B * (1 + |(ℓ : ℝ)|) ^ A * Real.exp (‖s‖ ^ A)) :=
  CuspDirichlet.continuation_one hN hN0 hk hke

end AnalyticRankExpDecay.Shimura

end

end
