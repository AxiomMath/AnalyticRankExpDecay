module

public import AnalyticRankExpDecay.Shimura.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.ModularForms.Bounds

import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.Modular

import AnalyticRankExpDecay.Analysis.Complex.HolomorphicDominatedIntegral
import AnalyticRankExpDecay.Shimura.Eisenstein.Continuation.Basic
import AnalyticRankExpDecay.Shimura.Theta
import AnalyticRankExpDecay.Shimura.Unfolding.Basic
import AnalyticRankExpDecay.Shimura.Unfolding.StripIntegral
import AnalyticRankExpDecay.SymmetricSquare.Imprimitive
import Aesop.Main
import Mathlib.Tactic.Lemma

/-!
# Shimura's theorem at level `4q`: `(w - 1)(w - 1/2) G_g(w)` is entire of finite order

`G_g(w) = ζ(2w) ∏_{p ∣ 2q} (1 - p^{-2w}) ∑ λ(n²) n^{-w}` (`symSqImp2`). Let `E` be the entire
continuation of the normalized Eisenstein series of level `N = 4q` (`eis_continuation`). The
function `I(s) = gamma0Integral N (shimuraIntegrand g (E s))` is entire, by holomorphy of a
dominated integral: on each translate `σ𝒟` of the fundamental domain the cusp-form decay of `g`,
the bound of `θ` at the cusps (`exists_norm_thetaS_smul_le`) and the bound of `E` give an integrable
majorant, the powers of `Im(στ)` cancelling since `k - k/2 - 1/4 - (2k-1)/4 = 0`. By the unfolding
(`unfolding`), `I(s) = eisNorm(s) 2 Γ(s+k-1) (4π)^{-(s+k-1)} ∑ λ(m²) m^{-w}` for `Re s > 2`, and
`eisNorm(s) ∑ λ(m²) m^{-w} = (w-1)(w-1/2) G_g(w)` since `4q` and `2q` have the same prime factors.
Dividing by the entire `Γ`-factor and changing variables `w = 2s + k - 1` gives `Gr`; the identity
extends from `Re w > k + 3` to `Re w > 1` by the identity theorem, `G_g` being holomorphic there
by the Ramanujan–Petersson bound.

## Main results

* `shimura_reg`: an entire `Gr` with `Gr(w) = (w - 1)(w - 1/2) G_g(w)` on `Re w > 1`, of finite
  order on vertical strips.

## References

* G. Shimura, *On the holomorphy of certain Dirichlet series*, Proc. London Math. Soc. (3) 31
  (1975), 79–98.
* J. Sturm, *Special values of zeta functions, and Eisenstein series of half integral weight*, Amer.
  J. Math. 102 (1980), 219–240.
-/

@[expose] public section

open Complex

open scoped MatrixGroups ModularForm

noncomputable section

namespace AnalyticRankExpDecay.Shimura

/-! ### Elementary real bounds -/

/-- `y^b e^{-a y}` is bounded on `[1/2, ∞)`. -/
private lemma exists_rpow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 1 / 2 ≤ y → y ^ b * Real.exp (-a * y) ≤ M := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b a ha
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hcont : ContinuousOn (fun y : ℝ => y ^ b * Real.exp (-a * y)) (Set.Icc (1 / 2) Y) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.rpow_const continuousOn_id
      (fun y hy => Or.inl (by have := hy.1; dsimp; linarith))
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M', le_trans zero_le_one (le_max_left _ _), fun y hy => ?_⟩
  rcases le_total Y y with hYy | hyY
  · exact (hY y hYy).le.trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hM' y ⟨hy, hyY⟩).trans (le_max_right _ _))

/-- `C (x + c)^A ≤ Q + x^{A + 1}` for `x ≥ 0`. -/
private lemma exists_mul_add_rpow_le {C c A : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 0 ≤ A) :
    ∃ A' Q : ℝ, ∀ x : ℝ, 0 ≤ x → C * (x + c) ^ A ≤ Q + x ^ A' := by
  set θ := max (max c (C * 2 ^ A)) 1 with hθ
  refine ⟨A + 1, C * (θ + c) ^ A, fun x hx => ?_⟩
  have hxA' : 0 ≤ x ^ (A + 1) := Real.rpow_nonneg hx _
  rcases le_total x θ with hxθ | hθx
  · have : C * (x + c) ^ A ≤ C * (θ + c) ^ A := by
      gcongr
    linarith
  · have hc' : c ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hθx
    have h1 : 1 ≤ x := (le_max_right _ _).trans hθx
    have hC2 : C * 2 ^ A ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hθx
    have hx0 : 0 < x := by linarith
    have h2 : (x + c) ^ A ≤ (2 * x) ^ A := by
      apply Real.rpow_le_rpow (by linarith) (by linarith) hA
    have h3 : C * (x + c) ^ A ≤ x ^ (A + 1) := by
      calc C * (x + c) ^ A ≤ C * (2 * x) ^ A := by gcongr
        _ = (C * 2 ^ A) * x ^ A := by
          rw [Real.mul_rpow (by norm_num) hx]; ring
        _ ≤ x * x ^ A := by gcongr
        _ = x ^ (A + 1) := by rw [Real.rpow_add_one hx0.ne']; ring
    have hQ : 0 ≤ C * (θ + c) ^ A := by
      apply mul_nonneg hC
      apply Real.rpow_nonneg
      have : (1 : ℝ) ≤ θ := le_max_right _ _
      linarith
    linarith

/-! ### A normalized form of the Eisenstein bound -/

/-- The bound of `eis_continuation`, with a nonnegative exponent of `‖s‖`: near `s = 0` the bound
is obtained from the maximum modulus principle on the disc of radius `2`. -/
private lemma eis_bound_normalize {e : ℝ} (E : ℂ → UpperHalfPlane → ℂ)
    (hE : ∀ z, Differentiable ℂ (fun s => E s z))
    (hB : ∀ T : ℝ, ∃ A B : ℝ, ∀ s : ℂ, |s.re| ≤ T → ∀ σ : SL(2, ℤ), ∀ τ ∈ ModularGroup.fd,
        ‖E s (σ • τ)‖ * (σ • τ).im ^ e ≤ B * Real.exp (‖s‖ ^ A) * τ.im ^ A) (T : ℝ) :
    ∃ A B a : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ, |s.re| ≤ T → ∀ σ : SL(2, ℤ),
      ∀ τ ∈ ModularGroup.fd,
        ‖E s (σ • τ)‖ * (σ • τ).im ^ e ≤ B * Real.exp (‖s‖ ^ A) * τ.im ^ a := by
  obtain ⟨A0, B0, h0⟩ := hB (max T 2)
  refine ⟨max A0 0, |B0| * Real.exp (2 ^ A0), A0, le_max_right _ _, by positivity, ?_⟩
  intro s hs σ τ hτ
  set z := σ • τ
  have hu : 0 < z.im ^ e := Real.rpow_pos_of_pos z.im_pos _
  have hv : 0 < τ.im ^ A0 := Real.rpow_pos_of_pos τ.im_pos _
  have hexp1 : 1 ≤ Real.exp (‖s‖ ^ max A0 0) :=
    Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
  have hexp2 : 1 ≤ Real.exp (2 ^ A0) := Real.one_le_exp (by positivity)
  rcases le_or_gt ‖s‖ 2 with hs2 | hs2
  · -- maximum modulus on the disc of radius `2`
    have hmax : ‖E s z‖ ≤ |B0| * Real.exp (2 ^ A0) * τ.im ^ A0 / z.im ^ e := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 2)
        (f := fun s => E s z) Metric.isBounded_ball (hE z).diffContOnCl ?_ ?_
      · intro w hw
        rw [frontier_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hw
        have hre : |w.re| ≤ max T 2 := (Complex.abs_re_le_norm w).trans (hw.le.trans
          (le_max_right _ _))
        have h := h0 w hre σ τ hτ
        rw [hw] at h
        rw [le_div_iff₀ hu]
        refine h.trans ?_
        gcongr
        exact le_abs_self _
      · rw [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
        simpa using hs2
    rw [le_div_iff₀ hu] at hmax
    refine hmax.trans ?_
    calc |B0| * Real.exp (2 ^ A0) * τ.im ^ A0
        = |B0| * Real.exp (2 ^ A0) * 1 * τ.im ^ A0 := by ring
      _ ≤ |B0| * Real.exp (2 ^ A0) * Real.exp (‖s‖ ^ max A0 0) * τ.im ^ A0 := by gcongr
  · have hre : |s.re| ≤ max T 2 := hs.trans (le_max_left _ _)
    refine (h0 s hre σ τ hτ).trans ?_
    have hpow : ‖s‖ ^ A0 ≤ ‖s‖ ^ max A0 0 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    calc B0 * Real.exp (‖s‖ ^ A0) * τ.im ^ A0
        ≤ |B0| * Real.exp (‖s‖ ^ max A0 0) * τ.im ^ A0 := by
          gcongr
          exact le_abs_self _
      _ = |B0| * 1 * Real.exp (‖s‖ ^ max A0 0) * τ.im ^ A0 := by ring
      _ ≤ |B0| * Real.exp (2 ^ A0) * Real.exp (‖s‖ ^ max A0 0) * τ.im ^ A0 := by gcongr

/-! ### Decay of the newform at the cusps -/

open ConjAct Pointwise in
/-- `|g(στ)|² Im(στ)^k ≤ C e^{-a Im τ}` for a fixed `σ ∈ SL₂(ℤ)`: `g ∣ σ` is a cusp form for the
conjugate arithmetic group, so its Petersson integrand decays exponentially at `i∞`
(`petersson_exp_decay_left`), and it is bounded everywhere
(`CuspFormClass.petersson_bounded_left`). -/
private lemma petersson_decay (g : HolomorphicNewform) (σ : SL(2, ℤ)) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ τ : UpperHalfPlane,
      ‖UpperHalfPlane.petersson (g.k : ℤ) g.f g.f (σ • τ)‖ ≤ C * Real.exp (-a * τ.im) := by
  have : NeZero g.q := ⟨by have := g.one_le_q; omega⟩
  set Γ : Subgroup (GL (Fin 2) ℝ) :=
    (CongruenceSubgroup.Gamma0 g.q).map (Matrix.SpecialLinearGroup.mapGL ℝ) with hΓ
  have : ((toConjAct (σ : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv,
      Matrix.SpecialLinearGroup.map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (Matrix.SpecialLinearGroup.mapGL ℚ σ)⁻¹
  have hO : ∃ a > 0, UpperHalfPlane.petersson (g.k : ℤ) (⇑g.f ∣[(g.k : ℤ)] σ)
      (⇑g.f ∣[(g.k : ℤ)] σ) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (-a * τ.im) :=
    (CuspFormClass.zero_at_infty
      (CuspForm.translate g.f (σ : GL (Fin 2) ℝ))).petersson_exp_decay_left
        (g.k : ℤ) _ (CuspForm.translate g.f (σ : GL (Fin 2) ℝ))
  obtain ⟨a, ha, hO⟩ := hO
  obtain ⟨C0, hC0⟩ := CuspFormClass.petersson_bounded_left (g.k : ℤ) Γ g.f g.f
  obtain ⟨C1, hC1⟩ := hO.bound
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC1
  set A' := max A 1 with hA'
  refine ⟨a, |C1| + |C0| * Real.exp (a * A'), ha, by positivity, fun τ => ?_⟩
  have hsl : UpperHalfPlane.petersson (g.k : ℤ) g.f g.f (σ • τ) =
      UpperHalfPlane.petersson (g.k : ℤ) (⇑g.f ∣[(g.k : ℤ)] σ) (⇑g.f ∣[(g.k : ℤ)] σ) τ :=
    (UpperHalfPlane.petersson_slash_SL _ _ _ σ τ).symm
  have he : 0 < Real.exp (-a * τ.im) := Real.exp_pos _
  rcases le_or_gt A τ.im with hAt | hAt
  · have h1 := hA τ hAt
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos he] at h1
    rw [hsl]
    calc _ ≤ C1 * Real.exp (-a * τ.im) := h1
      _ ≤ |C1| * Real.exp (-a * τ.im) := by gcongr; exact le_abs_self _
      _ ≤ (|C1| + |C0| * Real.exp (a * A')) * Real.exp (-a * τ.im) := by
          gcongr; nlinarith [abs_nonneg C0, Real.exp_pos (a * A')]
  · have h2 : ‖UpperHalfPlane.petersson (g.k : ℤ) g.f g.f (σ • τ)‖ ≤ |C0| :=
      (hC0 _).trans (le_abs_self _)
    have h3 : 1 ≤ Real.exp (a * A') * Real.exp (-a * τ.im) := by
      rw [← Real.exp_add]; apply Real.one_le_exp
      have : τ.im ≤ A' := (le_max_left A 1).trans' hAt.le
      nlinarith
    calc _ ≤ |C0| := h2
      _ ≤ |C0| * (Real.exp (a * A') * Real.exp (-a * τ.im)) :=
          le_mul_of_one_le_right (abs_nonneg _) h3
      _ ≤ (|C1| + |C0| * Real.exp (a * A')) * Real.exp (-a * τ.im) := by
          nlinarith [abs_nonneg C1]

/-- `|g(στ)| Im(στ)^{k/2} ≤ C e^{-a Im τ}` for a fixed `σ ∈ SL₂(ℤ)`. -/
private lemma newform_decay (g : HolomorphicNewform) (σ : SL(2, ℤ)) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ τ : UpperHalfPlane,
      ‖g.f (σ • τ)‖ * (σ • τ).im ^ ((g.k : ℝ) / 2) ≤ C * Real.exp (-a * τ.im) := by
  obtain ⟨a, C, ha, hC, h⟩ := petersson_decay g σ
  refine ⟨a / 2, Real.sqrt C, by positivity, Real.sqrt_nonneg _, fun τ => ?_⟩
  set z := σ • τ
  have hz : 0 < z.im := z.im_pos
  have hnorm : ‖UpperHalfPlane.petersson (g.k : ℤ) g.f g.f z‖ =
      (‖g.f z‖ * z.im ^ ((g.k : ℝ) / 2)) ^ 2 := by
    have hk : z.im ^ (g.k : ℤ) = (z.im ^ ((g.k : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (z.im ^ ((g.k : ℝ) / 2)), ← Real.rpow_mul hz.le, zpow_natCast,
        ← Real.rpow_natCast]
      congr 1
      push_cast; ring
    simp only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    rw [hk]; ring
  have hx : 0 ≤ ‖g.f z‖ * z.im ^ ((g.k : ℝ) / 2) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hz.le _)
  have hy : 0 ≤ Real.sqrt C * Real.exp (-(a / 2) * τ.im) := by positivity
  refine (pow_le_pow_iff_left₀ hx hy (two_ne_zero)).mp ?_
  rw [← hnorm, mul_pow, Real.sq_sqrt hC, ← Real.exp_nat_mul]
  refine (h τ).trans (le_of_eq ?_)
  congr 2
  push_cast; ring

/-! ### The integrand -/

/-- The powers of `Im z` split as `k = k/2 + 1/4 + (2k-1)/4`. -/
private lemma norm_shimuraIntegrand (g : HolomorphicNewform) (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    ‖shimuraIntegrand g F z‖ = (‖g.f z‖ * z.im ^ ((g.k : ℝ) / 2)) *
      (‖thetaS z‖ * z.im ^ (1 / 4 : ℝ)) * (‖F z‖ * z.im ^ ((2 * (g.k : ℝ) - 1) / 4)) := by
  have hz : 0 < z.im := z.im_pos
  have hk : z.im ^ g.k = z.im ^ ((g.k : ℝ) / 2) * z.im ^ (1 / 4 : ℝ) *
      z.im ^ ((2 * (g.k : ℝ) - 1) / 4) := by
    rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_natCast]
    congr 1; ring
  simp only [shimuraIntegrand, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos hz _)]
  rw [hk]; ring

private lemma one_half_le_im_of_mem_fd {τ : UpperHalfPlane} (hτ : τ ∈ ModularGroup.fd) :
    1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have h0 := τ.im_pos
  nlinarith

/-- The integrable majorant: on `σ 𝒟`, `|g θ̄ E y^k| ≤ M e^{‖s‖^A}`. -/
private lemma integrand_bound (g : HolomorphicNewform) (E : ℂ → UpperHalfPlane → ℂ)
    {T A B a : ℝ} (hB : 0 ≤ B)
    (hE : ∀ s : ℂ, |s.re| ≤ T → ∀ σ : SL(2, ℤ), ∀ τ ∈ ModularGroup.fd,
      ‖E s (σ • τ)‖ * (σ • τ).im ^ ((2 * (g.k : ℝ) - 1) / 4) ≤
        B * Real.exp (‖s‖ ^ A) * τ.im ^ a)
    (σ : SL(2, ℤ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, |s.re| ≤ T → ∀ τ ∈ ModularGroup.fd,
      ‖shimuraIntegrand g (E s) (σ • τ)‖ ≤ M * Real.exp (‖s‖ ^ A) := by
  obtain ⟨ag, Cg, hag, hCg, hg⟩ := newform_decay g σ
  obtain ⟨Cθ, hθ⟩ := exists_norm_thetaS_smul_le
  obtain ⟨M0, hM0, hM0'⟩ := exists_rpow_mul_exp_neg_le hag (1 / 4 + a)
  refine ⟨Cg * |Cθ| * B * M0, by positivity, fun s hs τ hτ => ?_⟩
  have ht := one_half_le_im_of_mem_fd hτ
  have ht0 : 0 < τ.im := τ.im_pos
  set z := σ • τ
  rw [norm_shimuraIntegrand]
  have hX : ‖g.f z‖ * z.im ^ ((g.k : ℝ) / 2) ≤ Cg * Real.exp (-ag * τ.im) := hg τ
  have hY : ‖thetaS z‖ * z.im ^ (1 / 4 : ℝ) ≤ |Cθ| * τ.im ^ (1 / 4 : ℝ) :=
    (hθ σ τ hτ).trans (by gcongr; exact le_abs_self _)
  have hZ := hE s hs σ τ hτ
  have hX0 : 0 ≤ ‖g.f z‖ * z.im ^ ((g.k : ℝ) / 2) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)
  have hY0 : 0 ≤ ‖thetaS z‖ * z.im ^ (1 / 4 : ℝ) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)
  have hZ0 : 0 ≤ ‖E s z‖ * z.im ^ ((2 * (g.k : ℝ) - 1) / 4) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)
  have h1 := mul_le_mul (mul_le_mul hX hY hY0 (by positivity)) hZ hZ0 (by positivity)
  refine h1.trans ?_
  have hpow : τ.im ^ (1 / 4 : ℝ) * τ.im ^ a = τ.im ^ (1 / 4 + a) :=
    (Real.rpow_add ht0 _ _).symm
  have hM := hM0' τ.im ht
  calc Cg * Real.exp (-ag * τ.im) * (|Cθ| * τ.im ^ (1 / 4 : ℝ)) *
        (B * Real.exp (‖s‖ ^ A) * τ.im ^ a)
      = Cg * |Cθ| * B * (τ.im ^ (1 / 4 : ℝ) * τ.im ^ a * Real.exp (-ag * τ.im)) *
          Real.exp (‖s‖ ^ A) := by ring
    _ ≤ Cg * |Cθ| * B * M0 * Real.exp (‖s‖ ^ A) := by
        rw [hpow]; gcongr

private lemma continuous_smul_SL (σ : SL(2, ℤ)) :
    Continuous fun τ : UpperHalfPlane => σ • τ := by
  simp only [MulAction.compHom_smul_def]
  exact continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ σ)

private lemma continuous_shimuraIntegrand (g : HolomorphicNewform) {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) : Continuous (shimuraIntegrand g F) := by
  unfold shimuraIntegrand
  have hg : Continuous (fun z : UpperHalfPlane => g.f z) := ModularFormClass.continuous g.f
  have hθ : Continuous fun z : UpperHalfPlane => starRingEnd ℂ (thetaS z) :=
    Complex.continuous_conj.comp continuous_thetaS
  have hy : Continuous fun z : UpperHalfPlane => ((z.im ^ g.k : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((hg.mul hθ).mul hF).mul hy

/-- **The integral over one translate of `𝒟` is entire in `s`** (holomorphic dominated
integral). -/
private lemma differentiable_integral (g : HolomorphicNewform) (E : ℂ → UpperHalfPlane → ℂ)
    (hEd : ∀ z, Differentiable ℂ (fun s => E s z)) (hEc : ∀ s, Continuous (E s))
    (hEb : ∀ T : ℝ, ∃ A B a : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s : ℂ, |s.re| ≤ T → ∀ σ : SL(2, ℤ),
      ∀ τ ∈ ModularGroup.fd,
        ‖E s (σ • τ)‖ * (σ • τ).im ^ ((2 * (g.k : ℝ) - 1) / 4) ≤
          B * Real.exp (‖s‖ ^ A) * τ.im ^ a)
    (σ : SL(2, ℤ)) :
    Differentiable ℂ (fun s => ∫ τ in ModularGroup.fd, shimuraIntegrand g (E s) (σ • τ)) := by
  have hfd : MeasurableSet ModularGroup.fd := ModularGroup.isClosed_fd.measurableSet
  have heq : (fun s => ∫ τ in ModularGroup.fd, shimuraIntegrand g (E s) (σ • τ)) =
      fun s => ∫ τ, Set.indicator ModularGroup.fd
        (fun τ => shimuraIntegrand g (E s) (σ • τ)) τ := by
    funext s; rw [MeasureTheory.integral_indicator hfd]
  rw [heq]
  refine AnalyticRankExpDecay.HolomorphicIntegral.differentiable_integral MeasureTheory.volume
    _ ?_ ?_ ?_
  · intro s
    exact ((continuous_shimuraIntegrand g (hEc s)).comp
      (continuous_smul_SL σ)).measurable.indicator hfd
  · intro τ
    by_cases hτ : τ ∈ ModularGroup.fd
    · simp only [Set.indicator_of_mem hτ, shimuraIntegrand]
      exact ((hEd (σ • τ)).const_mul _).mul_const _
    · simp only [Set.indicator_of_notMem hτ]
      exact differentiable_const _
  · intro c
    obtain ⟨A, B, a, hA, hB, hb⟩ := hEb (|c.re| + 2)
    obtain ⟨M, hM, hMb⟩ := integrand_bound g E hB hb σ
    refine ⟨Set.indicator ModularGroup.fd (fun _ => M * Real.exp ((‖c‖ + 2) ^ A)), ?_, ?_⟩
    · exact (MeasureTheory.integrable_indicator_iff hfd).mpr
        (MeasureTheory.integrableOn_const ModularGroup.volume_fd_lt_top.ne)
    · intro s hs τ
      by_cases hτ : τ ∈ ModularGroup.fd
      · simp only [Set.indicator_of_mem hτ]
        have hsc : ‖s - c‖ < 2 := by simpa [dist_eq_norm] using hs
        have hre : |s.re| ≤ |c.re| + 2 := by
          have h1 : |s.re| ≤ |c.re| + |(s - c).re| := by
            have := abs_add_le c.re (s - c).re
            simpa using this
          have h2 : |(s - c).re| ≤ ‖s - c‖ := Complex.abs_re_le_norm _
          linarith
        have hn : ‖s‖ ≤ ‖c‖ + 2 := by
          have := norm_le_norm_add_norm_sub' s c
          linarith
        refine (hMb s hre τ hτ).trans ?_
        gcongr
      · simp [Set.indicator_of_notMem hτ]

/-! ### Linearity, primes, and holomorphy of `G_g` -/

private lemma gamma0Integral_const_mul (N : ℕ) [NeZero N] (g : HolomorphicNewform) (c : ℂ)
    (F : UpperHalfPlane → ℂ) :
    gamma0Integral N (shimuraIntegrand g (fun z => c * F z)) =
      c * gamma0Integral N (shimuraIntegrand g F) := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  unfold gamma0Integral
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext τ
  simp only [shimuraIntegrand]
  ring

private lemma primeFactors_four_mul {q : ℕ} (hq : q ≠ 0) :
    (4 * q).primeFactors = (2 * q).primeFactors := by
  rw [Nat.primeFactors_mul (by norm_num) hq, Nat.primeFactors_mul (by norm_num) hq]
  congr 1
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.prime_two.primeFactors]

private lemma differentiableOn_symSqImp2 (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    DifferentiableOn ℂ (symSqImp2 g) {w : ℂ | 1 < w.re} := by
  intro w hw
  have hw : 1 < w.re := hw
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold symSqImp2
  have hζ : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * w)) w := by
    have h1 : (2 * w) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (differentiableAt_riemannZeta h1).comp w (differentiableAt_id.const_mul 2)
  have hP : DifferentiableAt ℂ
      (fun w : ℂ => ∏ p ∈ (2 * level g).primeFactors, (1 - (p : ℂ) ^ (-(2 * w)))) w := by
    refine DifferentiableAt.fun_finsetProd fun p hp => ?_
    have hp0 : (p : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (differentiableAt_const _).sub
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp0))
  have habs : LSeries.abscissaOfAbsConv
      (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) ≤ (1 : ℝ) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    exact AnalyticRankExpDecay.lseriesSummable_lamSq g hRP (by simpa using hy)
  have hL : DifferentiableAt ℂ (LSeries fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) w := by
    have hlt : LSeries.abscissaOfAbsConv
        (fun n => ((normalizedHeckeCoeff g (n ^ 2) : ℝ) : ℂ)) < w.re :=
      lt_of_le_of_lt habs (by exact_mod_cast hw)
    exact (LSeries_differentiableOn _).differentiableAt
      ((Complex.isOpen_re_gt_EReal _).mem_nhds hlt)
  exact (hζ.mul hP).mul hL

theorem shimura_reg (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ Gr : ℂ → ℂ, Differentiable ℂ Gr ∧
      (∀ w : ℂ, 1 < w.re → Gr w = (w - 1) * (w - 1 / 2) * symSqImp2 g w) ∧
      (∀ T : ℝ, ∃ A B : ℝ, ∀ w : ℂ, |w.re| ≤ T → ‖Gr w‖ ≤ B * Real.exp (‖w‖ ^ A)) := by
  set N := 4 * level g with hNdef
  set k := weight g with hkdef
  have hq0 : level g ≠ 0 := by have := g.one_le_q; unfold level; omega
  have hN0 : 0 < N := by positivity
  have : NeZero N := ⟨hN0.ne'⟩
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  obtain ⟨E, hEd, hEc, hEeq, hEb⟩ :=
    eis_continuation (N := N) (dvd_mul_right 4 _) hN0 (k := k) g.two_le_k g.even_k
  have hEb' := eis_bound_normalize E hEd hEb
  -- the Shimura integral
  set I : ℂ → ℂ := fun s => gamma0Integral N (shimuraIntegrand g (E s)) with hIdef
  have hIsum : ∀ s, I s = ∑ r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
      ∫ τ in ModularGroup.fd, shimuraIntegrand g (E s) ((Quotient.out r)⁻¹ • τ) := fun s => by
    simp only [hIdef, gamma0Integral, finsum_eq_sum_of_fintype]
  have hId : Differentiable ℂ I := by
    have : I = fun s => ∑ r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
        ∫ τ in ModularGroup.fd, shimuraIntegrand g (E s) ((Quotient.out r)⁻¹ • τ) :=
      funext hIsum
    rw [this]
    exact Differentiable.fun_sum fun r _ =>
      differentiable_integral g E hEd hEc hEb' (Quotient.out r)⁻¹
  have hIb : ∀ T : ℝ, ∃ K A : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ ∀ s : ℂ, |s.re| ≤ T →
      ‖I s‖ ≤ K * Real.exp (‖s‖ ^ A) := by
    intro T
    obtain ⟨A, B, a, hA, hB, hb⟩ := hEb' T
    choose M hM hMb using fun r : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N =>
      integrand_bound g E hB hb (Quotient.out r)⁻¹
    refine ⟨∑ r, M r * MeasureTheory.volume.real ModularGroup.fd, A, ?_, hA, fun s hs => ?_⟩
    · exact Finset.sum_nonneg fun r _ => mul_nonneg (hM r) MeasureTheory.measureReal_nonneg
    rw [hIsum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const ModularGroup.volume_fd_lt_top
      (hMb r s hs)).trans (le_of_eq ?_)
    ring
  -- the unfolding
  have hunf : ∀ s : ℂ, 2 < s.re → I s = eisNorm N k s * (2 * Complex.Gamma (s + k - 1) *
      (4 * Real.pi : ℂ) ^ (-(s + k - 1)) * LSeries (fun m => heckeEigenC g (m ^ 2))
          (weightShift k s)) := by
    intro s hs
    have hE : E s = fun z => eisNorm N k s * shimuraEis N (2 * k - 1) s z :=
      funext fun z => hEeq s z hs
    simp only [hIdef]
    rw [hE, gamma0Integral_const_mul, unfolding g hs]
  -- the regularized function
  set Gr : ℂ → ℂ :=
      fun w => I (weightUnshift k w) * ((Complex.Gamma (weightUnshift k w + k - 1))⁻¹ *
      (4 * Real.pi : ℂ) ^ (weightUnshift k w + k - 1) / 2) with hGrdef
  have hsOf : Differentiable ℂ (weightUnshift k) := by unfold weightUnshift; fun_prop
  have h4π : (4 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 4 * Real.pi := by positivity
    exact_mod_cast this.ne'
  have hGrd : Differentiable ℂ Gr := by
    have h1 : Differentiable ℂ fun w => (Complex.Gamma (weightUnshift k w + k - 1))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp (by fun_prop)
    have h2 : Differentiable ℂ fun w => (4 * Real.pi : ℂ) ^ (weightUnshift k w + k - 1) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl h4π)
    exact (hId.comp hsOf).mul ((h1.mul h2).div_const 2)
  -- the identity far to the right
  have hright : ∀ w : ℂ, (k : ℝ) + 3 < w.re →
      Gr w = (w - 1) * (w - 1 / 2) * symSqImp2 g w := by
    intro w hw
    set s := weightUnshift k w with hs
    have hsre : s.re = (w.re - k + 1) / 2 := by simp [hs, weightUnshift]
    have hs2 : 2 < s.re := by rw [hsre]; linarith
    have hws : weightShift k s = w := by simp only [hs, weightShift, weightUnshift]; ring
    have hzre : 0 < (s + k - 1).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) g.two_le_k)
      linarith
    have hΓ := Complex.Gamma_ne_zero_of_re_pos hzre
    have hpow : (4 * Real.pi : ℂ) ^ (s + k - 1) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h4π]; exact Complex.exp_ne_zero _
    simp only [hGrdef]
    rw [← hs, hunf s hs2, hws, Complex.cpow_neg]
    have hnorm : eisNorm N k s = (w - 1) * (w - 1 / 2) * zetaDelSq N w := by
      simp only [eisNorm, hws]
    have hsym : zetaDelSq N w * LSeries (fun m => heckeEigenC g (m ^ 2)) w = symSqImp2 g w := by
      simp only [zetaDelSq, symSqImp2, hNdef, primeFactors_four_mul hq0, heckeEigenC]
    rw [hnorm, ← hsym]
    field_simp
  -- the identity theorem
  have hU : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEq : Set.EqOn Gr (fun w => (w - 1) * (w - 1 / 2) * symSqImp2 g w) {w : ℂ | 1 < w.re} := by
    have hf : AnalyticOnNhd ℂ Gr {w : ℂ | 1 < w.re} :=
      hGrd.differentiableOn.analyticOnNhd hU
    have hg : AnalyticOnNhd ℂ (fun w => (w - 1) * (w - 1 / 2) * symSqImp2 g w)
        {w : ℂ | 1 < w.re} := by
      refine DifferentiableOn.analyticOnNhd ?_ hU
      exact ((differentiableOn_id.sub_const _).mul (differentiableOn_id.sub_const _)).mul
        (differentiableOn_symSqImp2 hRP g)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hz0 : ((k : ℂ) + 4) ∈ {w : ℂ | 1 < w.re} := by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.natCast_re]
      norm_num; linarith
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 1).isPreconnected
      hz0 ?_
    have hV : IsOpen {w : ℂ | (k : ℝ) + 3 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hz0' : ((k : ℂ) + 4) ∈ {w : ℂ | (k : ℝ) + 3 < w.re} := by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.natCast_re]
      norm_num
    exact Filter.eventually_of_mem (hV.mem_nhds hz0') fun w hw => hright w hw
  refine ⟨Gr, hGrd, fun w hw => hEq hw, ?_⟩
  -- finite order
  intro T
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set Ts : ℝ := (T + k + 1) / 2 with hTs
  obtain ⟨K, A, hK, hA, hIbT⟩ := hIb Ts
  set P : ℝ := (4 * Real.pi) ^ (Ts + k) with hP
  set A1 : ℝ := max A 2 with hA1
  obtain ⟨A2, Q, hQ⟩ := exists_mul_add_rpow_le (C := 13) (c := 2 * k + 2) (A := A1)
    (by norm_num) (by positivity) (le_trans (by norm_num) (le_max_right _ _))
  refine ⟨A2, K * P / 2 * Real.exp Q, fun w hw => ?_⟩
  set s := weightUnshift k w with hs
  set z := s + k - 1 with hz
  have hsre : s.re = (w.re - k + 1) / 2 := by simp [hs, weightUnshift]
  have hwT := abs_le.mp hw
  have hsT : |s.re| ≤ Ts := by
    rw [hsre, abs_le]
    constructor <;> linarith [hwT.1, hwT.2]
  have hzre : z.re ≤ Ts + k := by
    have : z.re = s.re + k - 1 := by simp [hz]
    have := (abs_le.mp hsT).2
    linarith
  have hkn : ‖(k : ℂ)‖ = k := Complex.norm_natCast k
  have hsn : ‖s‖ ≤ (‖w‖ + k + 1) / 2 := by
    have h1 : ‖w - k + 1‖ ≤ ‖w‖ + k + 1 := by
      calc ‖w - k + 1‖ ≤ ‖w - k‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖w‖ + ‖(k : ℂ)‖ + ‖(1 : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖w‖ + k + 1 := by rw [hkn, norm_one]
    have h2 : ‖s‖ = ‖w - k + 1‖ / 2 := by
      rw [hs, weightUnshift, norm_div]; norm_num
    rw [h2]; linarith
  have hzn : ‖z‖ ≤ ‖s‖ + k + 1 := by
    calc ‖z‖ ≤ ‖s + k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖s‖ + ‖(k : ℂ)‖ + ‖(1 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖s‖ + k + 1 := by rw [hkn, norm_one]
  set R : ℝ := ‖w‖ + (2 * k + 2) with hR
  have hw0 := norm_nonneg w
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hsR : ‖s‖ ≤ R := by rw [hR]; linarith
  have hzR : ‖z‖ ≤ R := by rw [hR]; linarith
  have hG : ‖(Complex.Gamma z)⁻¹‖ ≤
      Real.exp (2 * ‖z‖ * Real.log (1 + ‖z‖) + 10 * ‖z‖) := Complex.norm_inv_Gamma_le z
  have hcp : ‖(4 * Real.pi : ℂ) ^ z‖ ≤ P := by
    have h : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) hzre
  have hexp : ‖s‖ ^ A + (2 * ‖z‖ * Real.log (1 + ‖z‖) + 10 * ‖z‖) ≤ 13 * R ^ A1 := by
    have h1 : ‖s‖ ^ A ≤ R ^ A1 :=
      (Real.rpow_le_rpow (norm_nonneg _) hsR hA).trans
        (Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _))
    have hR2 : R ^ (2 : ℝ) ≤ R ^ A1 := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right _ _)
    rw [Real.rpow_two] at hR2
    have hz0 := norm_nonneg z
    have hlog : Real.log (1 + ‖z‖) ≤ ‖z‖ := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖z‖)
      linarith
    have hl0 : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith)
    have h2 : 2 * ‖z‖ * Real.log (1 + ‖z‖) ≤ 2 * R ^ 2 := by
      have : ‖z‖ * Real.log (1 + ‖z‖) ≤ R * R :=
        mul_le_mul hzR (hlog.trans hzR) hl0 (by linarith)
      nlinarith
    have h3 : 10 * ‖z‖ ≤ 10 * R ^ 2 := by nlinarith
    nlinarith
  have hQw : 13 * R ^ A1 ≤ Q + ‖w‖ ^ A2 := hQ ‖w‖ hw0
  have hGr : Gr w = I s * ((Complex.Gamma z)⁻¹ * (4 * Real.pi : ℂ) ^ z / 2) := rfl
  have hP0 : 0 ≤ P := by positivity
  calc ‖Gr w‖ = ‖I s‖ * (‖(Complex.Gamma z)⁻¹‖ * ‖(4 * Real.pi : ℂ) ^ z‖ / 2) := by
        rw [hGr, norm_mul, norm_div, norm_mul]; norm_num
    _ ≤ (K * Real.exp (‖s‖ ^ A)) *
          (Real.exp (2 * ‖z‖ * Real.log (1 + ‖z‖) + 10 * ‖z‖) * P / 2) := by
        gcongr
        exact hIbT s hsT
    _ = K * P / 2 * Real.exp (‖s‖ ^ A + (2 * ‖z‖ * Real.log (1 + ‖z‖) + 10 * ‖z‖)) := by
        rw [Real.exp_add (‖s‖ ^ A)]; ring
    _ ≤ K * P / 2 * Real.exp (Q + ‖w‖ ^ A2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = K * P / 2 * Real.exp Q * Real.exp (‖w‖ ^ A2) := by rw [Real.exp_add]; ring


end AnalyticRankExpDecay.Shimura

end

end
