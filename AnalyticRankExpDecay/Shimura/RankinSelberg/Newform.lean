module

public import AnalyticRankExpDecay.ModularForms.RankinSelberg.RegularizedPole
public import AnalyticRankExpDecay.Shimura.Defs
public import AnalyticRankExpDecay.Shimura.ZeroOrder.CuspSeries

import AnalyticRankExpDecay.NewForms.Hecke
import Mathlib.Tactic.Lemma

/-!
# Rankin–Selberg for a newform: `(w - 1) R_g(w)` is entire and vanishes at `0` when `q > 1`

`R_g(w) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w}) ∑ λ(n)² n^{-w}` (`rankinSelf`). The Rankin–Selberg
function of `AnalyticRankExpDecay.ModularForms.RankinSelberg` is defined for a cusp form `f` on `Γ₁(N)` with a
nebentypus: `entireRankinSelbergReg f` is entire and equals
`(s - 1) L(2s, 1_N) ∑ |a_n|² n^{-(s+k-1)}` on `Re s > 1`. For `f = toGamma1 g.f` (`rsForm g`,
trivial nebentypus), `|a_n|² n^{-(k-1)} = λ(n)²` since the coefficients are real, and
`L(2w, 1_q) = ζ(2w) ∏_{p ∣ q} (1 - p^{-2w})`, so
`entireRankinSelbergReg (rsForm g) w = (w - 1) R_g(w)` on `Re w > 1`.

At `w = 0`, `entireRankinSelbergReg (rsForm g) 0` is a multiple of `∑_{d ∣ q} μ(d)`, which is `0`
for `q > 1`.

## Main results

* `AnalyticRankExpDecay.Shimura.RankinSelberg.rsReg_eq`: `entireRankinSelbergReg (rsForm g) = (w - 1) R_g`
  on `Re w > 1`.
* `AnalyticRankExpDecay.Shimura.RankinSelberg.differentiable_rsReg`: it is entire.
* `AnalyticRankExpDecay.Shimura.rankin_reg`: an entire `Rr` with `Rr(w) = (w - 1) R_g(w)` on `Re w > 1` and
  `Rr(0) = 0` for `q > 1`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I, II*, Proc. Cambridge Philos. Soc. 35 (1939), 351–356 and 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, Providence, RI, 1997, Ch. 13.
-/

@[expose] public section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup AnalyticRankExpDecay

noncomputable section

namespace AnalyticRankExpDecay.Shimura.RankinSelberg

theorem rsForm_mem (g : HolomorphicNewform) :
    rsForm g ∈ TauCeti.cuspFormCharSpace (N := g.q) (g.k : ℤ) (1 : (ZMod g.q)ˣ →* ℂˣ) :=
  toGamma1_mem_cuspFormCharSpace_one g.f

/-- `‖a_n‖² n^{-(w + k - 1)} = λ(n)² n^{-w}` termwise. -/
theorem heckeEigenC_sq_eq (g : HolomorphicNewform) {n : ℕ} (hn : n ≠ 0) :
    heckeEigenC g n ^ 2 =
      ((‖(UpperHalfPlane.qExpansion 1 (rsForm g)).coeff n‖ ^ 2 : ℝ) : ℂ) /
        ((n : ℝ) ^ ((g.k : ℝ) - 1) : ℝ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set a := (UpperHalfPlane.qExpansion 1 (g.f : UpperHalfPlane → ℂ)).coeff n with ha
  have him : a.im = 0 := im_qExpansion_coeff_eq_zero g n
  have hnorm : ‖a‖ ^ 2 = a.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
  have hcoe : (UpperHalfPlane.qExpansion 1 (rsForm g)).coeff n = a := rfl
  rw [hcoe, hnorm, heckeEigenC, normalizedHeckeCoeff, ite_eq_right hn, weight]
  have hpow : ((n : ℝ) ^ (-(((g.k : ℝ) - 1) / 2))) ^ 2 = ((n : ℝ) ^ ((g.k : ℝ) - 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, ← Real.rpow_neg hnpos.le]
    congr 1; push_cast; ring
  have hne : (n : ℝ) ^ ((g.k : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
  rw [← Complex.ofReal_pow, mul_pow, hpow, ← Complex.ofReal_div, div_eq_mul_inv]

/-- The mean-square series `normSqCoeffLSeries` of `rsForm g` is `∑ λ(n)² n^{-w}`. -/
theorem normSqCoeffLSeries_eq (g : HolomorphicNewform) (w : ℂ) :
    ThetaRankinSelberg.normSqCoeffLSeries (rsForm g) w = LSeries (fun n => heckeEigenC g n ^ 2)
        w := by
  rw [ThetaRankinSelberg.normSqCoeffLSeries_def]
  unfold LSeries
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, heckeEigenC_sq_eq g hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcp : (n : ℂ) ^ (w + ((g.k : ℤ) : ℂ) - 1) = (n : ℂ) ^ w * (n : ℂ) ^ ((g.k : ℂ) - 1) := by
    rw [← Complex.cpow_add _ _ hn0]; push_cast; ring_nf
  have hr : ((((n : ℝ) ^ ((g.k : ℝ) - 1) : ℝ)) : ℂ) = (n : ℂ) ^ ((g.k : ℂ) - 1) := by
    rw [Complex.ofReal_cpow hnpos]; push_cast; rfl
  rw [hcp, hr, div_div, mul_comm ((n : ℂ) ^ ((g.k : ℂ) - 1))]

theorem one_lt_re_ne (w : ℂ) (hw : 1 < w.re) : w ≠ 0 ∧ w ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> norm_num at hw

/-- **Comparison of the Rankin–Selberg functions.** `entireRankinSelbergReg (toGamma1 g.f)` is
`(w - 1) R_g(w)` on `Re w > 1`. -/
theorem rsReg_eq (g : HolomorphicNewform) {w : ℂ} (hw : 1 < w.re) :
    ModularForm.entireRankinSelbergReg (rsForm g) w = (w - 1) * rankinSelf g w := by
  obtain ⟨h0, h1⟩ := one_lt_re_ne w hw
  have hk : 1 ≤ g.k := le_trans (by norm_num) g.two_le_k
  rw [ModularForm.entireRankinSelbergReg_eq_sub_one_mul _ h0 h1,
    ModularForm.rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries hk (rsForm g)
      (rsForm_mem g) hw, normSqCoeffLSeries_eq]
  have h2 : 2 * w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := g.q) h2
  unfold DirichletCharacter.LFunctionTrivChar at hL
  rw [hL, rankinSelf, level]
  ring

/-- `entireRankinSelbergReg (toGamma1 g.f)` is entire. -/
theorem differentiable_rsReg (g : HolomorphicNewform) :
    Differentiable ℂ (ModularForm.entireRankinSelbergReg (rsForm g)) :=
  ModularForm.differentiable_entireRankinSelbergReg _

end AnalyticRankExpDecay.Shimura.RankinSelberg

namespace AnalyticRankExpDecay.Shimura

open RankinSelberg

/-- `∑_{d ∣ N} μ(d) = 0` for `N ≠ 1`. -/
private lemma sum_divisors_moebius_eq_zero {N : ℕ} (hN : N ≠ 1) :
    ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) = 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F N) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hN] at h
  exact_mod_cast h

/-- `Rr(0) = ½ (4π)^{k-1} Γ(k-1)⁻¹ f₀ ∑_{d ∣ q} μ(d) = 0` for `q > 1` (`Γ(0)⁻¹ = 0`). -/
private lemma rsReg_zero (g : HolomorphicNewform) (hq : 1 < g.q) :
    ModularForm.entireRankinSelbergReg (rsForm g) 0 = 0 := by
  rw [ModularForm.entireRankinSelbergReg_def]
  apply mul_eq_zero_of_right
  simp only [Complex.Gamma_zero, inv_zero, mul_zero, zero_sub, zero_add, Complex.Gamma_one,
    inv_one, mul_one, neg_zero, Complex.cpow_zero, neg_mul, one_mul, sub_neg_eq_add]
  rw [← Finset.sum_mul,
    Finset.sum_attach g.q.divisors (fun d => (ArithmeticFunction.moebius d : ℂ)),
    sum_divisors_moebius_eq_zero hq.ne', zero_mul]

theorem rankin_reg (g : HolomorphicNewform) :
    ∃ Rr : ℂ → ℂ, Differentiable ℂ Rr ∧
      (∀ w : ℂ, 1 < w.re → Rr w = (w - 1) * rankinSelf g w) ∧
      (1 < level g → Rr 0 = 0) :=
  ⟨_, differentiable_rsReg g, fun _ hw => rsReg_eq g hw, rsReg_zero g⟩

end AnalyticRankExpDecay.Shimura

end

end
