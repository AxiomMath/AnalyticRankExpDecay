module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.Analysis.Complex.LineIntegrals
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff

/-!
# The gamma factor of Li's dual kernel and the contour shift

The dual kernel of Li's second moment is
`𝒢_t(x) = liDualKernel k t x c = 𝒱_c(Γ(k/2 + z - it) / Γ(k/2 - z + it) 𝔐G(-z) x^{-z})`.
Euler's product gives `log |Γ(x + iy)| = log Γ(x) - ½ ∑_k log(1 + y²/(x + k)²)`, from which a
polynomial bound for `Γ(x + iy)/Γ(z + iy)` uniform for `x, z` in a compact subset of `(0, ∞)`
follows; moving a gamma quotient by an integer costs explicit linear factors. This bounds the
gamma factor `Γ(k/2 + z - it)/Γ(k/2 - z + it)` polynomially on vertical strips, by
`4 (1 + |v - t|)^{-1}` on `Re z = -1/2` and by `≪ (1 + |v - t|)^8` on `Re z = 4`. With the decay
of `𝔐G`, Cauchy's theorem shows that `liDualKernel k t x c` does not depend on the line `c > -1`
(for `k ≥ 2`), and the line `c = 4` gives `‖𝒢_t(x)‖ ≪ x^{-4} (1 + |t|)^8`.

## Main results

* `log_norm_Gamma_vertical`: Euler's product for `log |Γ(x + iy)|`.
* `norm_Gamma_div_le_compact`: `‖Γ(x + iy)/Γ(z + iy)‖ ≤ C (1 + |y|)^N` for `x, z ∈ [a, b]`.
* `norm_Gamma_div_le_shift`: moving the denominator of a gamma quotient by an integer.
* `exists_norm_liGammaFactor_le`, `norm_liGammaFactor_neg_half_le`, `norm_liGammaFactor_four_le`:
  the bounds for the gamma factor.
* `liDualKernel_contour`: the dual kernel does not depend on the line `c > -1`.
* `exists_norm_liDualKernel_le`: `‖𝒢_t(x)‖ ≪_k x^{-4} (1 + |t|)^8`.
-/

@[expose] public section

open MeasureTheory Set Filter

open scoped Topology Interval

namespace AnalyticRankExpDecay

/-! ### The modulus of `Γ` on vertical lines -/

private theorem log_norm_vertical (x y : ℝ) (hx : 0 < x) :
    Real.log ‖(x : ℂ) + y * Complex.I‖ =
      Real.log x + Real.log (1 + (y / x) ^ 2) / 2 := by
  have hs : ‖(x : ℂ) + y * Complex.I‖ ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
    field_simp
  have hlog := congrArg Real.log hs
  rw [Real.log_mul (pow_ne_zero 2 hx.ne') (by positivity : 1 + (y / x) ^ 2 ≠ 0), Real.log_pow,
    Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem log_norm_GammaSeq_vertical (x y : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    Real.log ‖Complex.GammaSeq ((x : ℂ) + y * Complex.I) n‖ =
      Real.BohrMollerup.logGammaSeq x n -
        (∑ k ∈ Finset.range (n + 1), Real.log (1 + (y / (x + k)) ^ 2)) / 2 := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hp (k : ℕ) : 0 < x + k := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg k)
  have hnorm (k : ℕ) : 0 < ‖(x : ℂ) + y * Complex.I + k‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [hp k]
  have hc : ‖(n : ℂ) ^ ((x : ℂ) + y * Complex.I)‖ = (n : ℝ) ^ x := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hnp ((x : ℂ) + y * Complex.I)
  rw [Complex.GammaSeq, norm_div, norm_mul, norm_prod, hc]
  simp only [Complex.norm_natCast]
  rw [Real.log_div (mul_ne_zero (Real.rpow_pos_of_pos hnp x).ne'
      (by positivity : (n.factorial : ℝ) ≠ 0))
      (Finset.prod_ne_zero_iff.mpr (fun k _ => (hnorm k).ne')),
    Real.log_mul (Real.rpow_pos_of_pos hnp x).ne' (by positivity : (n.factorial : ℝ) ≠ 0),
    Real.log_rpow hnp, Real.log_prod (fun k _ => (hnorm k).ne')]
  have he (k : ℕ) : Real.log ‖(x : ℂ) + y * Complex.I + k‖ =
      Real.log (x + k) + Real.log (1 + (y / (x + k)) ^ 2) / 2 := by
    rw [show (x : ℂ) + y * Complex.I + k = ((x + k : ℝ) : ℂ) + y * Complex.I by push_cast; ring]
    exact log_norm_vertical (x + k) y (hp k)
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  unfold Real.BohrMollerup.logGammaSeq
  ring

private theorem summable_vertical_log_kernel (x y : ℝ) (hx : 0 < x) :
    Summable (fun k : ℕ => Real.log (1 + (y / (x + k)) ^ 2)) := by
  apply (summable_nat_add_iff 1).mp
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)⁻¹ ^ 2) 1).mpr
    simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  have hnonneg (k : ℕ) : 0 ≤ Real.log (1 + (y / (x + (k + 1 : ℕ))) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (y / (x + (k + 1 : ℕ)))])
  apply Summable.of_nonneg_of_le hnonneg _ (hs.mul_left (y ^ 2))
  intro k
  have hkp : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hxp : 0 < x + (k + 1 : ℕ) := by positivity
  calc
    _ ≤ (y / (x + (k + 1 : ℕ))) ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (y / (x + (k + 1 : ℕ))) ^ 2)
      linarith
    _ = y ^ 2 * (x + (k + 1 : ℕ))⁻¹ ^ 2 := by rw [div_eq_mul_inv, mul_pow]
    _ ≤ _ := by
      gcongr
      linarith

/-- `Σ_k log(1 + y²/(x+k)²)`, the Euler-product defect of `|Γ(x+iy)|`. -/
noncomputable def gammaVerticalSum (y x : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (1 + (y / (x + k)) ^ 2)

/-- Euler's product: `log |Γ(x+iy)| = log Γ(x) - ½ Σ_k log(1 + y²/(x+k)²)` for `x > 0`. -/
theorem log_norm_Gamma_vertical (x y : ℝ) (hx : 0 < x) :
    Real.log ‖Complex.Gamma ((x : ℂ) + y * Complex.I)‖ =
      Real.log (Real.Gamma x) - gammaVerticalSum y x / 2 := by
  have hg : Complex.Gamma ((x : ℂ) + y * Complex.I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
  have hl := ((Complex.GammaSeq_tendsto_Gamma ((x : ℂ) + y * Complex.I)).norm).log
    (norm_ne_zero_iff.mpr hg)
  have hr := (Real.BohrMollerup.tendsto_log_gamma hx).sub
    ((((summable_vertical_log_kernel x y hx).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)).div_const 2)
  apply tendsto_nhds_unique hl
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (log_norm_GammaSeq_vertical x y hx n hn).symm

private theorem gammaVerticalSum_step (y x : ℝ) (hx : 0 < x) :
    gammaVerticalSum y x - gammaVerticalSum y (x + 1) = Real.log (1 + (y / x) ^ 2) := by
  have hs := (summable_vertical_log_kernel x y hx).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] at hs
  have he : (fun k : ℕ => Real.log (1 + (y / (x + (k + 1))) ^ 2)) =
      fun k : ℕ => Real.log (1 + (y / (x + 1 + k)) ^ 2) := by
    funext k
    congr 4
    ring
  rw [he] at hs
  unfold gammaVerticalSum
  linarith

private theorem vertical_log_kernel_antitone (y : ℝ) {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z) :
    Real.log (1 + (y / z) ^ 2) ≤ Real.log (1 + (y / x) ^ 2) := by
  apply Real.log_le_log (by positivity)
  have hz : 0 < z := hx.trans_le hxz
  rw [div_pow, div_pow]
  have : y ^ 2 / z ^ 2 ≤ y ^ 2 / x ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
      (pow_le_pow_left₀ hx.le hxz 2)
  linarith

private theorem gammaVerticalSum_antitone (y : ℝ) {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z) :
    gammaVerticalSum y z ≤ gammaVerticalSum y x := by
  unfold gammaVerticalSum
  apply (summable_vertical_log_kernel z y (hx.trans_le hxz)).tsum_le_tsum _
    (summable_vertical_log_kernel x y hx)
  intro k
  exact vertical_log_kernel_antitone y (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg k))
    (by linarith)

private theorem gammaVerticalSum_sub_nat (y a : ℝ) (ha : 0 < a) (N : ℕ) :
    gammaVerticalSum y a - gammaVerticalSum y (a + N) ≤ N * Real.log (1 + (y / a) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := gammaVerticalSum_step y (a + N) (by positivity)
    have hk := vertical_log_kernel_antitone y ha (show a ≤ a + N by
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have he : a + ((N + 1 : ℕ) : ℝ) = a + N + 1 := by push_cast; ring
    rw [he]
    push_cast
    linarith

private theorem vertical_log_kernel_upper (x y : ℝ) (hx : 0 < x) :
    Real.log (1 + (y / x) ^ 2) ≤ 2 * Real.log (1 + |y|) + 2 * Real.log (1 + 1 / x) := by
  have h1 : 1 + (y / x) ^ 2 ≤ ((1 + |y|) * (1 + 1 / x)) ^ 2 := by
    have hyx : |y / x| ≤ |y| * (1 / x) := by
      rw [abs_div, abs_of_pos hx, div_eq_mul_one_div]
    have h0 : (y / x) ^ 2 = |y / x| ^ 2 := (sq_abs _).symm
    have hp : 0 ≤ |y| * (1 / x) := by positivity
    have hq : 0 ≤ 1 / x := by positivity
    rw [h0]
    nlinarith [abs_nonneg (y / x), abs_nonneg y, pow_le_pow_left₀ (abs_nonneg _) hyx 2]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h2
  push_cast at h2
  linarith

/-- A polynomial bound for `Γ(x+iy)/Γ(z+iy)`, uniform for `x, z` in a compact subset of
`(0, ∞)`. -/
theorem norm_Gamma_div_le_compact (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y : ℝ,
      ‖Complex.Gamma ((x : ℂ) + y * Complex.I) / Complex.Gamma ((z : ℂ) + y * Complex.I)‖ ≤
        C * (1 + |y|) ^ N := by
  have hG : ContinuousOn (fun x : ℝ => Real.log (Real.Gamma x)) (Icc a b) := by
    apply ContinuousOn.log
    · exact continuousOn_of_forall_continuousAt fun x hx =>
        (Real.differentiableAt_Gamma (fun m => by
          have : 0 < x := ha.trans_le hx.1
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).continuousAt
    · intro x hx
      exact (Real.Gamma_pos_of_pos (ha.trans_le hx.1)).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  set N : ℕ := ⌈b - a⌉₊ with hN
  have hbN : b ≤ a + N := by
    have := Nat.le_ceil (b - a)
    linarith
  set D : ℝ := 2 * B + N * (2 * Real.log (1 + 1 / a)) with hD
  refine ⟨Real.exp D, Real.exp_pos D, 2 * N, ?_⟩
  intro x hx z hz y
  have hx0 : 0 < x := ha.trans_le hx.1
  have hz0 : 0 < z := ha.trans_le hz.1
  have hga : 0 < ‖Complex.Gamma ((x : ℂ) + y * Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hx0))
  have hgb : 0 < ‖Complex.Gamma ((z : ℂ) + y * Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hz0))
  have hBx := hB x hx
  have hBz := hB z hz
  simp only [Real.norm_eq_abs, abs_le] at hBx hBz
  have hSz : gammaVerticalSum y z ≤ gammaVerticalSum y a := gammaVerticalSum_antitone y ha hz.1
  have hSx : gammaVerticalSum y (a + N) ≤ gammaVerticalSum y x :=
    gammaVerticalSum_antitone y hx0 (hx.2.trans hbN)
  have hSN := gammaVerticalSum_sub_nat y a ha N
  have hker := vertical_log_kernel_upper a y ha
  have hlog : Real.log ‖Complex.Gamma ((x : ℂ) + y * Complex.I)‖ -
      Real.log ‖Complex.Gamma ((z : ℂ) + y * Complex.I)‖ ≤
      D + (2 * N : ℕ) * Real.log (1 + |y|) := by
    rw [log_norm_Gamma_vertical x y hx0, log_norm_Gamma_vertical z y hz0]
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hm := mul_le_mul_of_nonneg_left hker hNn
    have hl1 : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    have hl2 : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (by
      have : 0 < 1 / a := by positivity
      linarith)
    have hm1 := mul_nonneg hNn hl1
    have hm2 := mul_nonneg hNn hl2
    push_cast
    rw [hD]
    nlinarith
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hga, Real.exp_log hgb, Real.exp_add] at h
  rw [norm_div]
  have hp : Real.exp ((2 * N : ℕ) * Real.log (1 + |y|)) = (1 + |y|) ^ (2 * N) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hp] at h
  exact h

/-! ### Integer shifts of `Γ` -/

theorem reciprocal_Gamma_add_nat (z : ℂ) (n : ℕ) :
    1 / Complex.Gamma z = (∏ j ∈ Finset.range n, (z + j)) / Complex.Gamma (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.prod_range_succ]
    have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + n)
    rw [div_eq_mul_inv, h]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, div_eq_mul_inv, mul_assoc]

theorem norm_Gamma_div_conj (z w : ℂ) :
    ‖Complex.Gamma z / Complex.Gamma (starRingEnd ℂ w)‖ =
      ‖Complex.Gamma z / Complex.Gamma w‖ := by
  rw [Complex.Gamma_conj, norm_div, norm_div, Complex.norm_conj]

/-- Moving the denominator of a gamma quotient by `n` costs the linear factors `w + j`. This holds
also at poles of the denominator. -/
theorem norm_Gamma_div_le_shift (w₁ w₂ : ℂ) (n : ℕ) :
    ‖Complex.Gamma w₁ / Complex.Gamma w₂‖ ≤
      ‖Complex.Gamma w₁ / Complex.Gamma (w₂ + n)‖ * ∏ j ∈ Finset.range n, ‖w₂ + j‖ := by
  rw [div_eq_mul_one_div, reciprocal_Gamma_add_nat w₂ n, norm_mul, norm_div, norm_prod,
    norm_div]
  apply le_of_eq
  ring

private theorem prod_norm_add_le (x y : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, ‖(x : ℂ) + y * Complex.I + j‖ ≤ (1 + |x| + n) ^ n * (1 + |y|) ^ n := by
  calc
    _ ≤ ∏ j ∈ Finset.range n, ((1 + |x| + n) * (1 + |y|)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hb : ‖(x : ℂ) + y * Complex.I + j‖ ≤ |x| + |y| + j := by
        calc
          _ ≤ ‖(x : ℂ) + y * Complex.I‖ + ‖(j : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖) + ‖(j : ℂ)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by simp
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [abs_nonneg x, abs_nonneg y]
    _ = _ := by simp [mul_pow]

/-! ### The gamma factor of the dual kernel -/

/-- The gamma factor `Γ(k/2 + z - it) / Γ(k/2 - z + it)` of the dual kernel. -/
noncomputable def liGammaFactor (k : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma ((k : ℂ) / 2 + z - (t : ℂ) * Complex.I) /
    Complex.Gamma ((k : ℂ) / 2 - z + (t : ℂ) * Complex.I)

theorem norm_liGammaFactor_vertical (k : ℕ) (t c v : ℝ) :
    ‖liGammaFactor k t ((c : ℂ) + v * Complex.I)‖ =
      ‖Complex.Gamma ((((k : ℝ) / 2 + c : ℝ) : ℂ) + (v - t : ℝ) * Complex.I) /
        Complex.Gamma ((((k : ℝ) / 2 - c : ℝ) : ℂ) + (v - t : ℝ) * Complex.I)‖ := by
  unfold liGammaFactor
  have hk2 : (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hk2]
  have hc : (((k : ℝ) / 2 : ℝ) : ℂ) - ((c : ℂ) + v * Complex.I) + (t : ℂ) * Complex.I =
      starRingEnd ℂ ((((k : ℝ) / 2 - c : ℝ) : ℂ) + (v - t : ℝ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.sub_im, Complex.mul_im] <;> ring
  rw [hc, norm_Gamma_div_conj]
  congr 3
  push_cast
  ring

theorem one_add_abs_sub_le (v t : ℝ) : 1 + |v - t| ≤ (1 + |t|) * (1 + |v|) := by
  have := abs_sub v t
  nlinarith [abs_nonneg v, abs_nonneg t, mul_nonneg (abs_nonneg v) (abs_nonneg t)]

/-- A polynomial bound for the gamma factor on vertical strips `Re z ∈ [a, b]`, `-k/2 < a`. -/
theorem exists_norm_liGammaFactor_le (k : ℕ) {a b : ℝ} (ha : -((k : ℝ) / 2) < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ c ∈ Icc a b, ∀ t v : ℝ,
      ‖liGammaFactor k t ((c : ℂ) + v * Complex.I)‖ ≤ C * (1 + |v - t|) ^ M := by
  set κ : ℝ := (k : ℝ) / 2 with hκ
  set n : ℕ := ⌈b - κ⌉₊ + 1 with hn
  have hn1 : b - κ + 1 ≤ n := by
    have := Nat.le_ceil (b - κ)
    rw [hn]
    push_cast
    linarith
  set lo : ℝ := min (κ + a) (κ - b + n) with hlo
  set hi : ℝ := max (κ + b) (κ - a + n) with hhi
  have hlo0 : 0 < lo := lt_min (by linarith) (by linarith)
  obtain ⟨C, hC, N, hbound⟩ := norm_Gamma_div_le_compact lo hi hlo0
  refine ⟨C * (1 + (|κ| + |a| + |b|) + n) ^ n, by positivity, N + n, ?_⟩
  intro c hc t v
  rw [norm_liGammaFactor_vertical]
  set y : ℝ := v - t
  have hs := norm_Gamma_div_le_shift ((((κ + c : ℝ)) : ℂ) + (y : ℝ) * Complex.I)
    ((((κ - c : ℝ)) : ℂ) + (y : ℝ) * Complex.I) n
  have he : (((κ - c : ℝ) : ℂ) + (y : ℝ) * Complex.I) + (n : ℂ) =
      (((κ - c + n : ℝ) : ℂ) + (y : ℝ) * Complex.I) := by push_cast; ring
  rw [he] at hs
  have hg := hbound (κ + c) ⟨(min_le_left _ _).trans (by linarith [hc.1]),
    (by linarith [hc.2] : κ + c ≤ κ + b).trans (le_max_left _ _)⟩ (κ - c + n)
    ⟨(min_le_right _ _).trans (by linarith [hc.2]),
      (by linarith [hc.1] : κ - c + n ≤ κ - a + n).trans (le_max_right _ _)⟩ y
  have hp := prod_norm_add_le (κ - c) y n
  have hca : |κ - c| ≤ |κ| + |a| + |b| := by
    have : |c| ≤ |a| + |b| := abs_le.2 ⟨by linarith [hc.1, neg_abs_le a, abs_nonneg b],
      by linarith [hc.2, le_abs_self b, abs_nonneg a]⟩
    linarith [abs_sub κ c]
  have hp' : (1 + |κ - c| + n) ^ n ≤ (1 + (|κ| + |a| + |b|) + n) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  calc _ ≤ _ := hs
    _ ≤ (C * (1 + |y|) ^ N) * ((1 + (|κ| + |a| + |b|) + n) ^ n * (1 + |y|) ^ n) :=
        mul_le_mul hg (hp.trans (mul_le_mul_of_nonneg_right hp' (by positivity)))
          (by positivity) (by positivity)
    _ = _ := by ring

/-- On the line `Re z = -1/2` the gamma factor is `1/|k/2 - 1/2 + i(v-t)| ≤ 4/(1+|v-t|)`. -/
theorem norm_liGammaFactor_neg_half_le (k : ℕ) (hk : 2 ≤ k) (t v : ℝ) :
    ‖liGammaFactor k t (((-1 / 2 : ℝ) : ℂ) + v * Complex.I)‖ ≤ 4 / (1 + |v - t|) := by
  rw [norm_liGammaFactor_vertical]
  set κ : ℝ := (k : ℝ) / 2
  have hκ : 1 ≤ κ := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [κ]
    linarith
  set w : ℂ := (((κ + -1 / 2 : ℝ)) : ℂ) + (v - t : ℝ) * Complex.I
  have hwre : w.re = κ - 1 / 2 := by simp [w]; ring
  have hwim : w.im = v - t := by simp [w]
  have hw0 : w ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [hwre] at this
    simp at this
    linarith
  have hgw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hwre]; linarith)
  have hden : (((κ - -1 / 2 : ℝ)) : ℂ) + (v - t : ℝ) * Complex.I = w + 1 := by
    simp only [w]
    push_cast
    ring
  rw [hden, Complex.Gamma_add_one w hw0, div_mul_eq_div_div_swap, div_self hgw, norm_div,
    norm_one]
  have h1 : κ - 1 / 2 ≤ ‖w‖ := by rw [← hwre]; exact Complex.re_le_norm w
  have h2 : |v - t| ≤ ‖w‖ := by rw [← hwim]; exact Complex.abs_im_le_norm w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [div_le_div_iff₀ hwpos (by positivity)]
  linarith

/-- On the line `Re z = 4` the gamma factor is at most `(9 + |k/2 - 4|)^8 (1+|v-t|)^8`. -/
theorem norm_liGammaFactor_four_le (k : ℕ) (t v : ℝ) :
    ‖liGammaFactor k t (((4 : ℝ) : ℂ) + v * Complex.I)‖ ≤
      (1 + |(k : ℝ) / 2 - 4| + 8) ^ 8 * (1 + |v - t|) ^ 8 := by
  rw [norm_liGammaFactor_vertical]
  set κ : ℝ := (k : ℝ) / 2
  have hs := norm_Gamma_div_le_shift ((((κ + 4 : ℝ)) : ℂ) + (v - t : ℝ) * Complex.I)
    ((((κ - 4 : ℝ)) : ℂ) + (v - t : ℝ) * Complex.I) 8
  have he : (((κ - 4 : ℝ) : ℂ) + (v - t : ℝ) * Complex.I) + ((8 : ℕ) : ℂ) =
      (((κ + 4 : ℝ) : ℂ) + (v - t : ℝ) * Complex.I) := by push_cast; ring
  have hg : Complex.Gamma ((((κ + 4 : ℝ)) : ℂ) + (v - t : ℝ) * Complex.I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [κ]
      linarith)
  rw [he, div_self hg, norm_one, one_mul] at hs
  exact hs.trans (prod_norm_add_le (κ - 4) (v - t) 8)

/-! ### The dual-kernel integrand and the contour shift -/

/-- The integrand `Γ(k/2+z-it)/Γ(k/2-z+it) 𝔐G(-z) x^{-z}` of `liDualKernel`. -/
noncomputable def liDualIntegrand (k : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  liGammaFactor k t z * mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) (-z) * (x : ℂ) ^ (-z)

theorem liDualKernel_eq_verticalIntegral (k : ℕ) (t x c : ℝ) :
    liDualKernel k t x c = verticalIntegral c (liDualIntegrand k t x) := rfl

theorem liGammaFactor_differentiableAt (k : ℕ) (t : ℝ) {z : ℂ} (hz : -((k : ℝ) / 2) < z.re) :
    DifferentiableAt ℂ (liGammaFactor k t) z := by
  have h1 : DifferentiableAt ℂ
      (fun z : ℂ => Complex.Gamma ((k : ℂ) / 2 + z - (t : ℂ) * Complex.I)) z := by
    refine (Complex.differentiableAt_Gamma _ ?_).comp z (by fun_prop)
    intro m h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      Complex.neg_re] at h'
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gamma ((k : ℂ) / 2 - z + (t : ℂ) * Complex.I))⁻¹) z := by
    have hf : DifferentiableAt ℂ (fun z : ℂ => (k : ℂ) / 2 - z + (t : ℂ) * Complex.I) z := by
      fun_prop
    exact (Complex.differentiable_one_div_Gamma _).comp z hf
  have he : liGammaFactor k t = fun z : ℂ =>
      Complex.Gamma ((k : ℂ) / 2 + z - (t : ℂ) * Complex.I) *
        (Complex.Gamma ((k : ℂ) / 2 - z + (t : ℂ) * Complex.I))⁻¹ := by
    funext z
    unfold liGammaFactor
    rw [div_eq_mul_inv]
  rw [he]
  exact h1.mul h2

theorem liDualIntegrand_differentiableAt (k : ℕ) (t : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : -((k : ℝ) / 2) < z.re) : DifferentiableAt ℂ (liDualIntegrand k t x) z := by
  unfold liDualIntegrand
  refine ((liGammaFactor_differentiableAt k t hz).mul
    ((liCutoff_mellin_differentiable _).comp z differentiableAt_id.neg)).mul ?_
  exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 hx.ne'))

private theorem rpow_neg_le_add {x a b c : ℝ} (hx : 0 < x) (hc : c ∈ Icc a b) :
    x ^ (-c) ≤ x ^ (-a) + x ^ (-b) := by
  rcases le_total 1 x with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show -c ≤ -a by linarith [hc.1])
    linarith [Real.rpow_nonneg hx.le (-b)]
  · have := Real.rpow_le_rpow_of_exponent_ge hx h (show -b ≤ -c by linarith [hc.2])
    linarith [Real.rpow_nonneg hx.le (-a)]

/-- Decay of the integrand on vertical strips `Re z ∈ [a, b]`, `-k/2 < a`. -/
theorem liDualIntegrand_strip_decay (k : ℕ) {a : ℝ} (b : ℝ) (ha : -((k : ℝ) / 2) < a)
    (t : ℝ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖liDualIntegrand k t x ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ m)⁻¹ := by
  obtain ⟨C₁, hC₁, M, hK⟩ := exists_norm_liGammaFactor_le (b := b) k ha
  obtain ⟨C₂, hC₂, hG⟩ := liCutoff_mellin_decay (-b) (-a) (M + m)
  refine ⟨C₁ * (1 + |t|) ^ M * C₂ * (x ^ (-a) + x ^ (-b)), by positivity, ?_⟩
  intro c hc v
  unfold liDualIntegrand
  rw [norm_mul, norm_mul]
  have h1 : ‖liGammaFactor k t ((c : ℂ) + v * Complex.I)‖ ≤ C₁ * (1 + |t|) ^ M * (1 + |v|) ^ M := by
    refine (hK c hc t v).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (one_add_abs_sub_le v t) M) hC₁.le
  have h2 : ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) (-((c : ℂ) + v * Complex.I))‖ ≤
      C₂ / (1 + |v|) ^ (M + m) := by
    have h := hG (-((c : ℂ) + v * Complex.I)) (by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      constructor <;> linarith [hc.1, hc.2])
    simpa using h
  have h3 : ‖(x : ℂ) ^ (-((c : ℂ) + v * Complex.I))‖ = x ^ (-c) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  rw [h3]
  calc _ ≤ (C₁ * (1 + |t|) ^ M * (1 + |v|) ^ M) * (C₂ / (1 + |v|) ^ (M + m)) *
        (x ^ (-a) + x ^ (-b)) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (rpow_neg_le_add hx hc)
          (by positivity) (by positivity)
    _ = C₁ * (1 + |t|) ^ M * C₂ * (x ^ (-a) + x ^ (-b)) * ((1 + |v|) ^ m)⁻¹ := by
        rw [pow_add]
        field_simp

/-- Cauchy's theorem moves a vertical contour across a strip on which the integrand is
holomorphic and decays like `(1+|v|)^{-3}`. -/
theorem verticalIntegral_eq_of_strip_decay {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z)
    (hb : ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖F ((c : ℂ) + v * Complex.I)‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹) :
    verticalIntegral a F = verticalIntegral b F := by
  have hc (c : ℝ) (hc : c ∈ Icc a b) :
      Continuous (fun v : ℝ => F ((c : ℂ) + v * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (hd _ (by simpa using hc)).continuousAt.comp
      (f := fun v : ℝ => (c : ℂ) + v * Complex.I) (by fun_prop)
  have hi (c : ℝ) (hcc : c ∈ Icc a b) :
      Integrable (fun v : ℝ => F ((c : ℂ) + v * Complex.I)) := by
    apply ((integrable_inv_one_add_abs_pow (n := 3) (by norm_num)).const_mul C).mono'
      (hc c hcc).aestronglyMeasurable
    filter_upwards with v
    exact hb c hcc v
  have htop := tendsto_horizontalIntegral_of_cubic_decay hab hb
  have hbot : Tendsto (fun v : ℝ => ∫ c : ℝ in a..b, F ((c : ℂ) + (-v) * Complex.I))
      atTop (𝓝 0) := by
    have hb' : ∀ c ∈ Icc a b, ∀ v : ℝ,
        ‖F (starRingEnd ℂ ((c : ℂ) + v * Complex.I))‖ ≤ C * ((1 + |v|) ^ (3 : ℕ))⁻¹ := by
      intro c hcc v
      simpa using hb c hcc (-v)
    simpa using tendsto_horizontalIntegral_of_cubic_decay (F := fun z => F (starRingEnd ℂ z)) hab
        hb'
  have ha := intervalIntegral_tendsto_integral (hi a ⟨le_rfl, hab⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hbb := intervalIntegral_tendsto_integral (hi b ⟨hab, le_rfl⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop)
  have hrect (v : ℝ) :
      (∫ c : ℝ in a..b, F ((c : ℂ) + (-v) * Complex.I)) -
      (∫ c : ℝ in a..b, F ((c : ℂ) + v * Complex.I)) +
      Complex.I * (∫ y : ℝ in -v..v, F ((b : ℂ) + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in -v..v, F ((a : ℂ) + y * Complex.I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((a : ℂ) + (-v) * Complex.I) ((b : ℂ) + v * Complex.I) (by
        intro z hz
        apply (hd z _).differentiableWithinAt
        have hh := hz.1
        simpa [uIcc_of_le hab] using hh)
    simpa [smul_eq_mul] using h
  have he := tendsto_nhds_unique
    (((hbot.sub htop).add (hbb.const_mul Complex.I)).sub (ha.const_mul Complex.I))
    (tendsto_const_nhds.congr (fun v => (hrect v).symm))
  simp only [sub_self, zero_add, sub_eq_zero] at he
  have he' := mul_left_cancel₀ Complex.I_ne_zero he
  unfold verticalIntegral
  rw [he']

theorem neg_half_weight_lt (k : ℕ) (hk : 2 ≤ k) {c : ℝ} (hc : -1 < c) :
    -((k : ℝ) / 2) < c := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- **The dual kernel does not depend on the line**: `liDualKernel k t x c = liDualKernel k t x d`
for `c, d > -1`, `k ≥ 2`, `x > 0`. -/
theorem liDualKernel_contour (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {x : ℝ} (hx : 0 < x) {c d : ℝ}
    (hc : -1 < c) (hd : -1 < d) : liDualKernel k t x c = liDualKernel k t x d := by
  have key : ∀ {c d : ℝ}, -1 < c → c ≤ d → liDualKernel k t x c = liDualKernel k t x d := by
    intro c d hc hcd
    obtain ⟨C, -, hC⟩ := liDualIntegrand_strip_decay k d (neg_half_weight_lt k hk hc) t hx 3
    exact verticalIntegral_eq_of_strip_decay hcd
      (fun z hz => liDualIntegrand_differentiableAt k t hx
        ((neg_half_weight_lt k hk hc).trans_le hz.1)) hC
  rcases le_total c d with h | h
  · exact key hc h
  · exact (key hd h).symm

/-- `‖𝒱_c F‖ ≤ (2π)⁻¹ ∫ ‖F(c+iv)‖ dv`. -/
theorem norm_verticalIntegral_le_integral (c : ℝ) (F : ℂ → ℂ) :
    ‖verticalIntegral c F‖ ≤ (2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖F ((c : ℂ) + v * Complex.I)‖ := by
  unfold verticalIntegral
  rw [norm_mul]
  have h : ‖(1 / (2 * (Real.pi : ℂ)))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- `‖𝒢_t(x)‖ ≪_k x^{-4} (1+|t|)^8`, uniformly in the line `c > -1`. -/
theorem exists_norm_liDualKernel_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t x c : ℝ), 0 < x → -1 < c →
      ‖liDualKernel k t x c‖ ≤ C * x ^ (-(4 : ℝ)) * (1 + |t|) ^ 8 := by
  obtain ⟨C₂, hC₂, hG⟩ := liCutoff_mellin_decay (-4) (-4) 10
  set A : ℝ := (1 + |(k : ℝ) / 2 - 4| + 8) ^ 8
  set J : ℝ := ∫ v : ℝ, ((1 + |v|) ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun v => by positivity
  refine ⟨(2 * Real.pi)⁻¹ * (A * C₂ * J), by positivity, ?_⟩
  intro t x c hx hc
  rw [liDualKernel_contour k hk t hx hc (show (-1 : ℝ) < 4 by norm_num),
    liDualKernel_eq_verticalIntegral]
  refine (norm_verticalIntegral_le_integral _ _).trans ?_
  have hpt : ∀ v : ℝ, ‖liDualIntegrand k t x (((4 : ℝ) : ℂ) + v * Complex.I)‖ ≤
      A * C₂ * (1 + |t|) ^ 8 * x ^ (-(4 : ℝ)) * ((1 + |v|) ^ 2)⁻¹ := by
    intro v
    unfold liDualIntegrand
    rw [norm_mul, norm_mul]
    have h1 : ‖liGammaFactor k t (((4 : ℝ) : ℂ) + v * Complex.I)‖ ≤
        A * (1 + |t|) ^ 8 * (1 + |v|) ^ 8 := by
      refine (norm_liGammaFactor_four_le k t v).trans ?_
      change A * (1 + |v - t|) ^ 8 ≤ A * (1 + |t|) ^ 8 * (1 + |v|) ^ 8
      have hA : 0 ≤ A := by positivity
      calc A * (1 + |v - t|) ^ 8 ≤ A * ((1 + |t|) * (1 + |v|)) ^ 8 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (one_add_abs_sub_le v t) 8) hA
        _ = A * (1 + |t|) ^ 8 * (1 + |v|) ^ 8 := by rw [mul_pow]; ring
    have h2 : ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ))
        (-(((4 : ℝ) : ℂ) + v * Complex.I))‖ ≤ C₂ / (1 + |v|) ^ 10 := by
      have h := hG (-(((4 : ℝ) : ℂ) + v * Complex.I)) (by simp)
      simpa using h
    have h3 : ‖(x : ℂ) ^ (-(((4 : ℝ) : ℂ) + v * Complex.I))‖ = x ^ (-(4 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    rw [h3]
    calc _ ≤ (A * (1 + |t|) ^ 8 * (1 + |v|) ^ 8) * (C₂ / (1 + |v|) ^ 10) * x ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            (by positivity)
      _ = A * C₂ * (1 + |t|) ^ 8 * x ^ (-(4 : ℝ)) * ((1 + |v|) ^ 2)⁻¹ := by
          rw [show (10 : ℕ) = 8 + 2 by norm_num, pow_add]
          field_simp
  have hint : Integrable (fun v : ℝ =>
      A * C₂ * (1 + |t|) ^ 8 * x ^ (-(4 : ℝ)) * ((1 + |v|) ^ 2)⁻¹) :=
    (integrable_inv_one_add_abs_pow le_rfl).const_mul _
  have hmono := integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _) hint
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at hmono
  calc _ ≤ (2 * Real.pi)⁻¹ * (A * C₂ * (1 + |t|) ^ 8 * x ^ (-(4 : ℝ)) * J) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = _ := by ring

end AnalyticRankExpDecay
