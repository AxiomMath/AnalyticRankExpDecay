/- This file is adapted from google-deepmind/formal-papers (PaperLib, commit e40841e3,
Apache License 2.0). -/
module

public import AnalyticRankExpDecay.Shimura.Defs

import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.PhragmenLindelof
import AnalyticRankExpDecay.ModularForms.RankinSelberg.ThetaUnfolding
import AnalyticRankExpDecay.Shimura.RankinSelberg.Newform
public import AnalyticRankExpDecay.ModularForms.RankinSelberg.Continuation
import Mathlib.Tactic.Lemma

/-!
# Rankin–Selberg on the line `Re w = -δ`: `|(w - 1) R_g(w)| ≪ (1 + |t|)^{3 + 4δ}`

With `Λ_M = (thetaWeakFEPair f M).Λ`, the completed Rankin–Selberg function
`entireRankinSelbergReg` is `½ q^{-s} ∑_{d ∣ q} μ(d) d^{-s} Λ_{q/d}(s)`. Each piece satisfies the
functional equation `Λ_M(1 - s) = Λ_M(s)` and, on `Re s = σ > 1`, the unfolding bound
`‖Λ_M(σ - it)‖ ≤ C ‖Γ(σ - it)‖ ‖Γ(σ + k - 1 - it)‖`. On `Re s = -δ` this gives
`|R_g(s)| ≤ C' |Γ(1+δ-it)/Γ(-δ+it)| |Γ(k+δ-it)/Γ(k-1-δ+it)| ≪ |t|^{2+4δ}` by the bounds for Gamma
ratios on vertical lines, and `|w - 1| ≤ 2 + |t|`. The statement is about any entire `Rr` agreeing
with `(w - 1) R_g` on `Re w > 1`, which is `entireRankinSelbergReg` by the identity theorem.

## Main results

* `exists_norm_rankinSelf_left_le`: `|Rr(-δ + it)| ≤ C (1 + |t|)^{3 + 4δ}` for `0 < δ ≤ 1/4`.
-/

@[expose] public section

open Complex MeasureTheory AnalyticRankExpDecay AnalyticRankExpDecay.ThetaRankinSelberg
  AnalyticRankExpDecay.ThetaRankinSelberg AnalyticRankExpDecay.Shimura.RankinSelberg

open scoped ComplexConjugate UpperHalfPlane

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### The functional equation of the theta pieces -/

private lemma thetaWeakFEPair_g_eq_f {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    (thetaWeakFEPair f M hM).g x = (thetaWeakFEPair f M hM).f x := by
  let P := thetaWeakFEPair f M hM
  have hfeq := P.h_feq x hx
  simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_k, thetaWeakFEPair_ε, Real.rpow_one, one_mul,
    smul_eq_mul] at hfeq
  have hinv : scaledLatticeThetaIntegral f M (1 / x) =
      (x : ℂ) * scaledLatticeThetaIntegral f M x := by
    have hx_inv : 0 < 1 / x := one_div_pos.mpr hx
    rw [scaledLatticeThetaIntegral_of_pos f hM hx_inv, scaledLatticeThetaIntegral_of_pos f hM hx,
      ← Complex.ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
    have hlat := Real.latticeTheta_inv hx (natScaleH M hM ((q.out)⁻¹ • τ))
    change _ = x * _
    rw [one_div, show (⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ), _⟩ : ℍ) =
      natScaleH M hM ((q.out)⁻¹ • τ) from rfl, hlat]
    ring
  rw [hinv] at hfeq
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [thetaWeakFEPair_f]
  exact mul_left_cancel₀ hxC hfeq.symm

private lemma thetaWeakFEPair_Lambda_one_sub {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    {M : ℕ} (hM : 0 < M) (s : ℂ) :
    (thetaWeakFEPair f M hM).Λ (1 - s) = (thetaWeakFEPair f M hM).Λ s := by
  let P := thetaWeakFEPair f M hM
  have hΛ0_symm : P.symm.Λ₀ s = P.Λ₀ s := by
    rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    congr 1
    simp only [WeakFEPair.f_modif, WeakFEPair.symm, Pi.add_apply, Set.indicator_apply,
      P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k, thetaWeakFEPair_ε, inv_one,
      thetaWeakFEPair_g_eq_f f hM ht]
  have hΛ_symm : P.symm.Λ s = P.Λ s := by
    rw [WeakFEPair.Λ, WeakFEPair.Λ, hΛ0_symm]
    simp only [WeakFEPair.symm, P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k,
      thetaWeakFEPair_ε, inv_one]
  have hfe := P.functional_equation s
  rw [hΛ_symm] at hfe
  simpa [P, thetaWeakFEPair_k, thetaWeakFEPair_ε] using hfe

/-! ### Gamma ratios on vertical lines -/

private lemma norm_ofReal_add_mul_I_le (a t : ℝ) :
    ‖(a : ℂ) + t * I‖ ≤ (|a| + 1) * (1 + |t|) := by
  have h := norm_add_le (a : ℂ) (t * I)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at h
  nlinarith [abs_nonneg a, abs_nonneg t]

private lemma norm_ofReal_add_mul_I_pos {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    0 < ‖(a : ℂ) + t * I‖ := by
  refine norm_pos_iff.mpr fun h => ha ?_
  simpa using congrArg Complex.re h

private lemma norm_ofReal_add_mul_I_mono {a b : ℝ} (h : |a| ≤ |b|) (t : ℝ) :
    ‖(a : ℂ) + t * I‖ ≤ ‖(b : ℂ) + t * I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), AnalyticRankExpDecay.Stirling.sq_norm_eq,
    AnalyticRankExpDecay.Stirling.sq_norm_eq]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a]

private lemma Gamma_shift (a t : ℝ) (h : (a : ℂ) + t * I ≠ 0) :
    Complex.Gamma (((a + 1 : ℝ) : ℂ) + t * I) =
      ((a : ℂ) + t * I) * Complex.Gamma ((a : ℂ) + t * I) := by
  rw [← Complex.Gamma_add_one _ h]; congr 1; push_cast; ring

private lemma ne_zero_of_re_ne {a : ℝ} (ha : a ≠ 0) (t : ℝ) : (a : ℂ) + t * I ≠ 0 :=
  norm_pos_iff.mp (norm_ofReal_add_mul_I_pos ha t)

/-- `‖Γ(1+δ+it)‖ ≤ e¹⁰ ‖2-δ+it‖^{2δ} ‖-δ+it‖ ‖Γ(-δ+it)‖`. -/
private lemma gamma_ratio_left {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (t : ℝ) :
    ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp 10 * ‖((2 - δ : ℝ) : ℂ) + t * I‖ ^ (2 * δ) * ‖((-δ : ℝ) : ℂ) + t * I‖ *
        ‖Complex.Gamma (((-δ : ℝ) : ℂ) + t * I)‖ := by
  have hR := AnalyticRankExpDecay.Stirling.norm_Gamma_ratio_le_of_le (α := 2 + δ) (β := 2 - δ)
    (by linarith) (by linarith) 0 (by push_cast; linarith) t
  rw [show (2 + δ) - (2 - δ) = 2 * δ by ring, Nat.factorial_one, Nat.cast_one, one_mul] at hR
  have e1 : (2 + δ : ℝ) = (1 + δ) + 1 := by ring
  have e2 : (2 - δ : ℝ) = (1 - δ) + 1 := by ring
  have e3 : (1 - δ : ℝ) = (-δ) + 1 := by ring
  rw [e1, Gamma_shift _ _ (ne_zero_of_re_ne (by linarith) t), e2,
    Gamma_shift _ _ (ne_zero_of_re_ne (by linarith) t), e3,
    Gamma_shift _ _ (ne_zero_of_re_ne (by linarith) t), ← e3, ← e2] at hR
  simp only [norm_mul] at hR
  have hpos := norm_ofReal_add_mul_I_pos (a := 1 + δ) (by linarith) t
  have hmono := norm_ofReal_add_mul_I_mono (a := 1 - δ) (b := 1 + δ)
    (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith) t
  have h0 : 0 ≤ Real.exp 10 * ‖((2 - δ : ℝ) : ℂ) + t * I‖ ^ (2 * δ) *
      ‖((-δ : ℝ) : ℂ) + t * I‖ * ‖Complex.Gamma (((-δ : ℝ) : ℂ) + t * I)‖ := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc ‖((1 + δ : ℝ) : ℂ) + t * I‖ * ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖
      ≤ Real.exp 10 * ‖((2 - δ : ℝ) : ℂ) + t * I‖ ^ (2 * δ) *
        (‖((1 - δ : ℝ) : ℂ) + t * I‖ * (‖((-δ : ℝ) : ℂ) + t * I‖ *
          ‖Complex.Gamma (((-δ : ℝ) : ℂ) + t * I)‖)) := hR
    _ ≤ Real.exp 10 * ‖((2 - δ : ℝ) : ℂ) + t * I‖ ^ (2 * δ) *
        (‖((1 + δ : ℝ) : ℂ) + t * I‖ * (‖((-δ : ℝ) : ℂ) + t * I‖ *
          ‖Complex.Gamma (((-δ : ℝ) : ℂ) + t * I)‖)) := by gcongr
    _ = _ := by ring

/-- `‖Γ(k+δ+it)‖ ≤ e¹⁰ ‖k-δ+it‖^{2δ} ‖k-1-δ+it‖ ‖Γ(k-1-δ+it)‖`. -/
private lemma gamma_ratio_right {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {k : ℝ} (hk : 2 ≤ k)
    (t : ℝ) :
    ‖Complex.Gamma (((k + δ : ℝ) : ℂ) + t * I)‖ ≤
      Real.exp 10 * ‖((k - δ : ℝ) : ℂ) + t * I‖ ^ (2 * δ) * ‖((k - 1 - δ : ℝ) : ℂ) + t * I‖ *
        ‖Complex.Gamma (((k - 1 - δ : ℝ) : ℂ) + t * I)‖ := by
  have hR := AnalyticRankExpDecay.Stirling.norm_Gamma_ratio_le_of_le (α := k + δ) (β := k - δ)
    (by linarith) (by linarith) 0 (by push_cast; linarith) t
  rw [show (k + δ) - (k - δ) = 2 * δ by ring, Nat.factorial_one, Nat.cast_one, one_mul] at hR
  have e2 : (k - δ : ℝ) = (k - 1 - δ) + 1 := by ring
  rw [e2, Gamma_shift _ _ (ne_zero_of_re_ne (by linarith) t), ← e2, norm_mul] at hR
  linarith

/-! ### The bound -/

theorem exists_norm_rankinSelf_left_le (g : HolomorphicNewform) {Rr : ℂ → ℂ}
    (hRr : Differentiable ℂ Rr)
    (hRe : ∀ w : ℂ, 1 < w.re → Rr w = (w - 1) * rankinSelf g w) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, ∀ t : ℝ,
      ‖Rr (-(δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (3 + 4 * δ) := by
  intro δ hδ hδ'
  have hk2 : (2 : ℝ) ≤ g.k := by exact_mod_cast g.two_le_k
  have hk1 : 1 ≤ g.k := le_trans (by norm_num) g.two_le_k
  -- `Rr` is `entireRankinSelbergReg (rsForm g)`, by the identity theorem.
  have hEq : Rr = ModularForm.entireRankinSelbergReg (rsForm g) := by
    refine (hRr.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      ((differentiable_rsReg g).differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    rw [hRe w hw, rsReg_eq g hw]
  -- the unfolding bounds of the theta pieces on `Re = 1 + δ`
  have hCd : ∀ d : {x // x ∈ g.q.divisors}, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖(thetaWeakFEPair (rsForm g) (g.q / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ ≤
        C * ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (((1 + δ + (g.k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := fun d ↦
    exists_norm_thetaWeakFEPair_Lambda_le hk1 (rsForm g) (rsForm_mem g)
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q) (Nat.dvd_of_mem_divisors d.2))
        (Nat.pos_of_mem_divisors d.2))
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)) (by linarith)
  choose Cd hCd_pos hCd_bd using hCd
  set K_sum : ℝ := ∑ d ∈ g.q.divisors.attach, (d.1 : ℝ) ^ δ * Cd d with hKs
  have hKs_nn : 0 ≤ K_sum := Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (hCd_pos d).le
  have hNpos : (0 : ℝ) < g.q := Nat.cast_pos.mpr (NeZero.pos g.q)
  set A0 : ℝ := Real.pi ^ δ * (4 * Real.pi) ^ (-((g.k : ℝ) - 1 - δ)) with hA0
  have hA0pos : 0 < A0 := by positivity
  set K0 : ℝ := (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * K_sum * (Real.exp 10 * Real.exp 10) / A0 with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  refine ⟨K0 * ((g.k : ℝ) + 2) ^ (3 + 4 * δ), fun t ↦ ?_⟩
  set s : ℂ := ((-δ : ℝ) : ℂ) + (t : ℂ) * I with hs
  have hs' : -(δ : ℂ) + (t : ℂ) * Complex.I = s := by rw [hs]; push_cast; ring
  rw [hs', hEq]
  have hs0 : s ≠ 0 := ne_zero_of_re_ne (by linarith) t
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hs] at this; linarith
  rw [ModularForm.entireRankinSelbergReg_eq_sub_one_mul (rsForm g) hs0 hs1, norm_mul,
    rankinSelbergContinuation_def, norm_div]
  -- the shifted points
  have hs_re : s.re = -δ := by simp [hs]
  have hsk : s + (g.k : ℂ) - 1 = (((g.k : ℝ) - 1 - δ : ℝ) : ℂ) + t * I := by
    rw [hs]; push_cast; ring
  have hs_sub : s - 1 = (((-1 - δ : ℝ)) : ℂ) + t * I := by rw [hs]; push_cast; ring
  have h1s : 1 - s = ((1 + δ : ℝ) : ℂ) - (t : ℂ) * I := by rw [hs]; push_cast; ring
  have hconj : ∀ a : ℝ, ‖Complex.Gamma ((a : ℂ) - (t : ℂ) * I)‖ =
      ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * I)‖ := fun a => by
    have : (a : ℂ) - (t : ℂ) * I = conj ((a : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  -- Gamma values
  set G0 := ‖Complex.Gamma s‖ with hG0
  set G1 := ‖Complex.Gamma (s + (g.k : ℂ) - 1)‖ with hG1
  have hGs_ne : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    have h1 := congrArg Complex.re hm
    have h2 := congrArg Complex.im hm
    simp [hs] at h1 h2
    -- `-δ = -m` with `0 < δ ≤ 1/4`
    have : (m : ℝ) = δ := by linarith
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at this; linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      linarith
  have hGsk_ne : Complex.Gamma (s + (g.k : ℂ) - 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hsk]; simp; linarith)
  -- the completed function
  have hnum : ‖completedRankinSelberg (rsForm g) s‖ ≤ (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * K_sum *
      ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
        ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖ := by
    rw [completedRankinSelberg_def, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
      Complex.norm_natCast_cpow_of_pos (NeZero.pos g.q),
      show (-s).re = δ by simp [hs_re]]
    have hsum_le : ‖∑ d ∈ g.q.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) *
        (d.1 : ℂ) ^ (-s) * (thetaWeakFEPair (rsForm g) (g.q / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos g.q) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ s‖ ≤
        K_sum * (‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
          ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖) := by
      refine (norm_sum_le _ _).trans ?_
      rw [hKs, Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors d.2),
        show (-s).re = δ by simp [hs_re], ← thetaWeakFEPair_Lambda_one_sub (rsForm g) _ s, h1s]
      have hmob : ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or d.1 with h | h | h <;> simp [h]
      have hbd := hCd_bd d t
      rw [hconj, show (1 + δ + (g.k : ℝ) - 1 : ℝ) = (g.k : ℝ) + δ by ring, hconj] at hbd
      calc ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ * (d.1 : ℝ) ^ δ *
            ‖(thetaWeakFEPair (rsForm g) (g.q / d.1) _).Λ (((1 + δ : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖
          ≤ 1 * (d.1 : ℝ) ^ δ * (Cd d * ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
              ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmob (by positivity)) hbd (norm_nonneg _)
              (by positivity)
        _ = (d.1 : ℝ) ^ δ * Cd d * (‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
              ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖) := by ring
    calc (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * ‖∑ d ∈ g.q.divisors.attach, _‖
        ≤ (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * (K_sum * (‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
            ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  -- the archimedean factor
  have hden : ‖rankinSelbergArchFactor g.k s‖ = A0 * G0 * G1 := by
    rw [rankinSelbergArchFactor_def, norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
      show (-s).re = δ by simp [hs_re],
      show (-(s + (g.k : ℂ) - 1)).re = -((g.k : ℝ) - 1 - δ) by rw [hsk]; simp]
    rw [hA0, hG0, hG1]; ring
  have hden_pos : 0 < ‖rankinSelbergArchFactor g.k s‖ := by
    rw [hden]
    exact mul_pos (mul_pos hA0pos (norm_pos_iff.mpr hGs_ne)) (norm_pos_iff.mpr hGsk_ne)
  -- Gamma ratios
  have hrA := gamma_ratio_left hδ hδ' t
  have hrB := gamma_ratio_right hδ hδ' hk2 t
  rw [← hs, ← hG0] at hrA
  rw [show ((g.k : ℝ) - 1 - δ : ℝ) = (g.k : ℝ) - 1 - δ from rfl, ← hsk, ← hG1] at hrB
  set PA := ‖((2 - δ : ℝ) : ℂ) + t * I‖ with hPA
  set PB := ‖(((g.k : ℝ) - δ : ℝ) : ℂ) + t * I‖ with hPB
  have hratio : ‖completedRankinSelberg (rsForm g) s‖ / ‖rankinSelbergArchFactor g.k s‖ ≤
      K0 * (PA ^ (2 * δ) * ‖s‖ * (PB ^ (2 * δ) * ‖s + (g.k : ℂ) - 1‖)) := by
    rw [div_le_iff₀ hden_pos, hden]
    refine hnum.trans ?_
    have hstep : (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * K_sum *
        ‖Complex.Gamma (((1 + δ : ℝ) : ℂ) + t * I)‖ *
          ‖Complex.Gamma ((((g.k : ℝ) + δ : ℝ) : ℂ) + t * I)‖ ≤
        (2 : ℝ)⁻¹ * (g.q : ℝ) ^ δ * K_sum *
          (Real.exp 10 * PA ^ (2 * δ) * ‖s‖ * G0) *
          (Real.exp 10 * PB ^ (2 * δ) * ‖s + (g.k : ℂ) - 1‖ * G1) := by
      gcongr
    refine hstep.trans (le_of_eq ?_)
    rw [hK0]; field_simp
  -- polynomial bounds
  set X : ℝ := ((g.k : ℝ) + 2) * (1 + |t|) with hX
  have hX1 : 1 ≤ X := by
    rw [hX]; nlinarith [abs_nonneg t]
  have hle : ∀ a : ℝ, |a| + 1 ≤ (g.k : ℝ) + 2 → ‖(a : ℂ) + t * I‖ ≤ X := fun a ha =>
    (norm_ofReal_add_mul_I_le a t).trans (by rw [hX]; gcongr)
  have hPA' : PA ≤ X := hle _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hPB' : PB ≤ X := hle _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hS : ‖s‖ ≤ X := by
    rw [hs]; exact hle _ (by rw [abs_of_neg (by linarith)]; linarith)
  have hSk : ‖s + (g.k : ℂ) - 1‖ ≤ X := by
    rw [hsk]; exact hle _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hS1 : ‖s - 1‖ ≤ X := by
    rw [hs_sub]; exact hle _ (by rw [abs_of_neg (by linarith)]; linarith)
  have hδ2 : 0 ≤ 2 * δ := by linarith
  have hPAr : PA ^ (2 * δ) ≤ X ^ (2 * δ) := Real.rpow_le_rpow (norm_nonneg _) hPA' hδ2
  have hPBr : PB ^ (2 * δ) ≤ X ^ (2 * δ) := Real.rpow_le_rpow (norm_nonneg _) hPB' hδ2
  have hXpos : 0 < X := by linarith
  have hXpow : X ^ (3 + 4 * δ) = X * (X ^ (2 * δ) * X * (X ^ (2 * δ) * X)) := by
    rw [show (3 + 4 * δ) = 2 * δ + 2 * δ + 1 + 1 + 1 by ring, Real.rpow_add hXpos,
      Real.rpow_add hXpos, Real.rpow_add hXpos, Real.rpow_add hXpos, Real.rpow_one]
    ring
  have hXsplit : X ^ (3 + 4 * δ) = ((g.k : ℝ) + 2) ^ (3 + 4 * δ) * (1 + |t|) ^ (3 + 4 * δ) := by
    rw [hX, Real.mul_rpow (by positivity) (by positivity)]
  calc ‖s - 1‖ * (‖completedRankinSelberg (rsForm g) s‖ / ‖rankinSelbergArchFactor g.k s‖)
      ≤ X * (K0 * (PA ^ (2 * δ) * ‖s‖ * (PB ^ (2 * δ) * ‖s + (g.k : ℂ) - 1‖))) :=
        mul_le_mul hS1 hratio (by positivity) (by positivity)
    _ ≤ X * (K0 * (X ^ (2 * δ) * X * (X ^ (2 * δ) * X))) := by gcongr
    _ = K0 * X ^ (3 + 4 * δ) := by rw [hXpow]; ring
    _ = K0 * ((g.k : ℝ) + 2) ^ (3 + 4 * δ) * (1 + |t|) ^ (3 + 4 * δ) := by rw [hXsplit]; ring


end AnalyticRankExpDecay.Shimura

end

end
