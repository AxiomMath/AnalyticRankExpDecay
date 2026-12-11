module


import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import AnalyticRankExpDecay.Count.Multiplicity.HadamardLogDerivative
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import Mathlib.Tactic.Lemma
public import AnalyticRankExpDecay.Twists.Defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The central zero and the logarithmic derivative at two

In the zero-sum formula `hasSum_re_logDeriv_primitiveCentralCompletion` at `z = 3/2` every zero
contributes nonnegatively and the central zero, of multiplicity `r_{f,Δ}`, contributes `2/3` each,
which gives `(2/3) r_{f,Δ} ≤ Re Λ*'(3/2)/Λ*(3/2)`. On the other side the Euler product bounds the
logarithmic derivative of the twisted `L`-function at `2` by `log 2π`.

## Main results

* `analyticRank_le_completion_logDeriv`: `(2/3) r_{f,Δ} ≤ Re Λ*'(3/2)/Λ*(3/2)`.
* `twistL_logDeriv_two_lt`: `|L'(2, f ⊗ χ_Δ)/L(2, f ⊗ χ_Δ)| < log 2π`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, proof of Lemma 12.1.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology

/-- The completed twist equals the primitive `L`-function shifted by `1/2`, up to a nonzero
gamma-and-conductor factor, in a neighbourhood of `z = 0`. -/
private lemma primitiveCentralCompletion_eq_mul_twistL (f : HolomorphicNewform) (Δ : ℤ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      primitiveCentralCompletion f Δ z =
        ((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) / Complex.Gamma ((weight f : ℂ) / 2) *
          (((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2)) *
          Complex.Gamma (z + (weight f : ℂ) / 2) /
            ((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2))) *
          twistL f Δ (z + 1 / 2) := by
  have hk2 : 0 < ((weight f : ℂ) / 2).re := by
    have hk : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
    have hre : ((weight f : ℂ) / 2).re = (weight f : ℝ) / 2 := by
      rw [Complex.div_re]
      norm_num
      ring
    rw [hre]
    nlinarith
  have hU0 : (0 : ℂ) ∈ {z : ℂ | 0 < (z + (weight f : ℂ) / 2).re} := by
    simpa using hk2
  have hUopen : IsOpen {z : ℂ | 0 < (z + (weight f : ℂ) / 2).re} := by
    exact isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ))
      (Complex.continuous_re.comp (continuous_id.add continuous_const))
  refine (IsOpen.eventually_mem hUopen hU0).mono ?_
  intro z hz
  let w : ℂ := z + (weight f : ℂ) / 2
  let M : ℂ := ∫ t : ℝ, ((primitiveTwist f Δ).f : UpperHalfPlane → ℂ) (impExp t) *
    Complex.exp (((weight f : ℂ) / 2 + z) * (t : ℂ))
  have hw : (z + 1 / 2 : ℂ) + (((weight (primitiveTwist f Δ) : ℂ) - 1) / 2) = w := by
    dsimp [w]
    rw [weight_primitiveTwist f]
    ring_nf
  have hInt : (∫ t : ℝ, ((primitiveTwist f Δ).f : UpperHalfPlane → ℂ) (impExp t) *
      Complex.exp ((z + (weight f : ℂ) / 2) * (t : ℂ))) = M := by
    unfold M
    apply congrArg (fun g : ℝ → ℂ => ∫ t : ℝ, g t)
    funext t
    apply congrArg (fun x : ℂ =>
      ((primitiveTwist f Δ).f : UpperHalfPlane → ℂ) (impExp t) * Complex.exp (x * (t : ℂ)))
    ring
  have hTwist : twistL f Δ (z + 1 / 2) = ((2 * Real.pi : ℂ) ^ w) / Complex.Gamma w * M := by
    unfold twistL
    rw [unitaryL, hw, hInt]
  have hPC : primitiveCentralCompletion f Δ z =
      ((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) / Complex.Gamma ((weight f : ℂ) / 2) *
        (((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2))) * M := by
    unfold primitiveCentralCompletion M
    rfl
  have hΓw : Complex.Gamma w ≠ 0 := by
    dsimp [w]
    exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hz)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpw : (2 * Real.pi : ℂ) ^ w ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)
  have hM : M = Complex.Gamma w / ((2 * Real.pi : ℂ) ^ w) * twistL f Δ (z + 1 / 2) := by
    rw [hTwist]
    field_simp [hΓw, hpw]
  rw [hPC, hM]
  ring

/-- The vanishing order of the completed twist at `z = 0` is the analytic rank of the twist. -/
private lemma completedOrder_eq_rank (f : HolomorphicNewform) (Δ : ℤ) :
    analyticOrderNatAt (primitiveCentralCompletion f Δ) 0 = analyticRank f Δ := by
  let T : ℂ → ℂ := twistL f Δ ∘ (fun z : ℂ => z + 1 / 2)
  let Φ : ℂ → ℂ := fun z =>
    ((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) / Complex.Gamma ((weight f : ℂ) / 2) *
      (((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2)) *
      Complex.Gamma (z + (weight f : ℂ) / 2) /
        ((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2)))
  have hΛ : ∀ᶠ z in 𝓝 (0 : ℂ), primitiveCentralCompletion f Δ z = Φ z * T z := by
    simpa [Φ, T] using primitiveCentralCompletion_eq_mul_twistL f Δ
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hk2 : 0 < ((weight f : ℂ) / 2).re := by
    have hk : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
    have hre : ((weight f : ℂ) / 2).re = (weight f : ℝ) / 2 := by
      rw [Complex.div_re]
      norm_num
      ring
    rw [hre]
    nlinarith
  -- analyticity of Φ at 0
  have hA : AnalyticAt ℂ
      (fun _ : ℂ => (2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) /
        Complex.Gamma ((weight f : ℂ) / 2)) 0 :=
    analyticAt_const
  have hq : AnalyticAt ℂ (fun z : ℂ => ((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2)) 0 := by
    have hqne : (level (primitiveTwist f Δ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt
        (lt_of_lt_of_le (by decide : (0 : ℕ) < 1) (primitiveTwist f Δ).one_le_q))
    have hdiff : Differentiable ℂ
        (fun z : ℂ => ((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2)) := by
      exact (differentiable_id.div_const 2).const_cpow (Or.inl hqne)
    exact DifferentiableOn.analyticAt (s := Set.univ)
      (f := fun z : ℂ => ((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2))
      hdiff.differentiableOn Filter.univ_mem
  have hG : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma (z + (weight f : ℂ) / 2)) 0 := by
    have hGinv : AnalyticAt ℂ (fun z : ℂ => (Complex.Gamma (z + (weight f : ℂ) / 2))⁻¹) 0 := by
      have hdiff : Differentiable ℂ (fun z : ℂ => (Complex.Gamma (z + (weight f : ℂ) / 2))⁻¹) := by
        exact Differentiable.comp
          (g := fun w : ℂ => (Complex.Gamma w)⁻¹)
          (f := fun z : ℂ => z + (weight f : ℂ) / 2)
          (Complex.differentiable_one_div_Gamma)
          (differentiable_id.add (differentiable_const ((weight f : ℂ) / 2)))
      exact DifferentiableOn.analyticAt (s := Set.univ)
        (f := fun z : ℂ => (Complex.Gamma (z + (weight f : ℂ) / 2))⁻¹)
        hdiff.differentiableOn Filter.univ_mem
    have hGinv0 : (Complex.Gamma (0 + (weight f : ℂ) / 2))⁻¹ ≠ 0 := by
      exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hk2))
    have heq : (fun z : ℂ => Complex.Gamma (z + (weight f : ℂ) / 2)) =
        fun z : ℂ => ((Complex.Gamma (z + (weight f : ℂ) / 2))⁻¹)⁻¹ := by
      funext z
      rw [inv_inv]
    rw [heq]
    exact hGinv.inv hGinv0
  have hpw : AnalyticAt ℂ
      (fun z : ℂ => ((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2))⁻¹) 0 := by
    have hdiff : Differentiable ℂ (fun z : ℂ => (2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2)) := by
      exact (differentiable_id.add_const ((weight f : ℂ) / 2)).const_cpow (Or.inl h2pi)
    have hne : ∀ z : ℂ, (2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2) ≠ 0 := by
      intro z
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)
    have hdiff' : Differentiable ℂ
        (fun z : ℂ => ((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2))⁻¹) :=
      hdiff.inv hne
    exact DifferentiableOn.analyticAt (s := Set.univ)
      (f := fun z : ℂ => ((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2))⁻¹)
      hdiff'.differentiableOn Filter.univ_mem
  have hΦan : AnalyticAt ℂ Φ 0 := by
    change AnalyticAt ℂ (fun z : ℂ =>
      ((2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) / Complex.Gamma ((weight f : ℂ) / 2)) *
        (((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ (z / 2)) *
        (Complex.Gamma (z + (weight f : ℂ) / 2)) *
        (((2 * Real.pi : ℂ) ^ (z + (weight f : ℂ) / 2))⁻¹)) 0
    exact ((hA.mul hq).mul hG).mul hpw
  have hΦ0 : Φ 0 ≠ 0 := by
    dsimp [Φ]
    have hA0 : (2 * Real.pi : ℂ) ^ ((weight f : ℂ) / 2) /
        Complex.Gamma ((weight f : ℂ) / 2) ≠ 0 := by
      exact div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi))
        (Complex.Gamma_ne_zero_of_re_pos (by simpa using hk2))
    have hq0 : ((level (primitiveTwist f Δ) : ℕ) : ℂ) ^ ((0 : ℂ) / 2) ≠ 0 := by simp
    have hG0 : Complex.Gamma (0 + (weight f : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hk2)
    have hpw0 : (2 * Real.pi : ℂ) ^ (0 + (weight f : ℂ) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi)
    simpa [div_eq_mul_inv, mul_assoc] using
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 hq0) hG0) (inv_ne_zero hpw0))
  -- analyticity of T at 0
  have hTan : AnalyticAt ℂ T 0 := by
    have hfan : AnalyticAt ℂ (twistL f Δ) (1 / 2 : ℂ) := by
      exact DifferentiableOn.analyticAt (s := Set.univ) (f := twistL f Δ)
        (differentiable_twistL f Δ).differentiableOn
        (Filter.univ_mem : Set.univ ∈ 𝓝 (1 / 2 : ℂ))
    have hg : AnalyticAt ℂ (fun z : ℂ => z + 1 / 2) 0 :=
      analyticAt_id.add analyticAt_const
    change AnalyticAt ℂ (twistL f Δ ∘ (fun z : ℂ => z + 1 / 2)) 0
    exact AnalyticAt.comp_of_eq (g := twistL f Δ) (f := fun z : ℂ => z + 1 / 2)
      (y := (1 / 2 : ℂ)) (x := (0 : ℂ)) hfan hg (by simp)
  -- the order of T at 0 is the analytic rank
  have hTrank : analyticOrderNatAt T 0 = analyticRank f Δ := by
    have hd : deriv (fun z : ℂ => z + 1 / 2) 0 = 1 := by
      exact ((hasDerivAt_id (x := (0 : ℂ))).add_const (1 / 2 : ℂ)).deriv
    have hcomp : analyticOrderAt T 0 = analyticOrderAt (twistL f Δ) (1 / 2 : ℂ) := by
      dsimp [T]
      have hc : analyticOrderAt (twistL f Δ ∘ (fun z : ℂ => z + 1 / 2)) 0 =
          analyticOrderAt (twistL f Δ) ((fun z : ℂ => z + 1 / 2) 0) :=
        analyticOrderAt_comp_of_deriv_ne_zero (f := twistL f Δ)
          (g := fun z : ℂ => z + 1 / 2) (z₀ := (0 : ℂ))
          (analyticAt_id.add analyticAt_const) (by rw [hd]; norm_num)
      simpa using hc
    unfold analyticRank analyticOrderNatAt
    rw [hcomp]
  -- assemble
  have hord1 : analyticOrderAt (primitiveCentralCompletion f Δ) 0 =
      analyticOrderAt (Φ * T) 0 := analyticOrderAt_congr hΛ
  have hord2 : analyticOrderAt (Φ * T) 0 = analyticOrderAt Φ 0 + analyticOrderAt T 0 :=
    analyticOrderAt_mul hΦan hTan
  have hord3 : analyticOrderAt Φ 0 = 0 := (AnalyticAt.analyticOrderAt_eq_zero hΦan).mpr hΦ0
  unfold analyticOrderNatAt
  rw [hord1, hord2, hord3]
  simpa [analyticOrderNatAt, T] using hTrank

/-- Positive contribution of the central zero. For every primitive twist `f ⊗ χ_Δ`, the central
zero of multiplicity `r_{f,Δ}` contributes `2/3` each to the logarithmic derivative of the
completion at `3/2`:
`(2/3) r_{f,Δ} ≤ Re ((Λ*_{f,Δ})'(3/2) / Λ*_{f,Δ}(3/2))`. -/
theorem analyticRank_le_completion_logDeriv (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (Delta : ℤ) :
    (2 / 3 : ℝ) * (analyticRank f Delta : ℝ) ≤
      (deriv (primitiveCentralCompletion f Delta) (3 / 2 : ℂ) /
        primitiveCentralCompletion f Delta (3 / 2 : ℂ)).re := by
  let Λ : ℂ → ℂ := primitiveCentralCompletion f Delta
  have hsum := hasSum_re_logDeriv_primitiveCentralCompletion hRP f Delta (3 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 2)
  have hterm_nonneg : ∀ ζ : ℂ,
      0 ≤ (analyticOrderNatAt Λ ζ : ℝ) * (1 / ((3 / 2 : ℂ) - ζ)).re := by
    intro ζ
    by_cases hn : analyticOrderNatAt Λ ζ = 0
    · rw [hn]
      simp
    · have hΛζ : Λ ζ = 0 := by
        dsimp [Λ]
        exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hn
      have hstrip : |ζ.re| ≤ 1 / 2 := primitiveCentralCompletion_zero_re_le hRP f hΛζ
      have hre_nonneg : 0 ≤ (1 / ((3 / 2 : ℂ) - ζ)).re := by
        have hζ : ζ.re ≤ 1 / 2 := (abs_le.mp hstrip).2
        have hdiv : (1 / ((3 / 2 : ℂ) - ζ)).re =
            (3 / 2 - ζ.re) / ‖(3 / 2 : ℂ) - ζ‖ ^ 2 := by
          rw [Complex.div_re]
          simp [Complex.normSq_eq_norm_sq]
        rw [hdiv]
        exact div_nonneg (by linarith : 0 ≤ 3 / 2 - ζ.re) (sq_nonneg _)
      exact mul_nonneg (by exact_mod_cast (Nat.zero_le (analyticOrderNatAt Λ ζ))) hre_nonneg
  have hle0 : (analyticOrderNatAt Λ 0 : ℝ) * (1 / ((3 / 2 : ℂ) - 0)).re ≤
      (deriv Λ (3 / 2 : ℂ) / Λ (3 / 2 : ℂ)).re := by
    simpa [Λ] using (le_hasSum hsum 0 (fun j _ => by simpa [Λ] using hterm_nonneg j))
  have hc : (1 / ((3 / 2 : ℂ) - 0)).re = 2 / 3 := by
    norm_num
  have hterm0 : (analyticOrderNatAt Λ 0 : ℝ) * (1 / ((3 / 2 : ℂ) - 0)).re =
      (2 / 3 : ℝ) * (analyticRank f Delta : ℝ) := by
    dsimp [Λ]
    rw [hc]
    rw [completedOrder_eq_rank f Delta]
    ring
  rw [hterm0] at hle0
  simpa [Λ] using hle0

/-- `‖c p^{-z}‖ ≤ p^{-3/2} ≤ 1/2` for `‖c‖ ≤ 1`, `p ≥ 2` and `Re z > 3/2`. -/
private lemma norm_mul_cpow_neg_le {c : ℂ} (hc : ‖c‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {z : ℂ}
    (hz : 3 / 2 < z.re) :
    ‖c * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have h1 : (p : ℝ) ^ (-z).re ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
    have h0 : 0 ≤ (p : ℝ) ^ (-z).re := Real.rpow_nonneg (by linarith) _
    nlinarith [norm_nonneg c]
  · have h1 : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith

private lemma one_sub_mul_cpow_neg_mem_slitPlane {c : ℂ} (hc : ‖c‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {z : ℂ}
    (hz : 3 / 2 < z.re) :
    1 - c * (p : ℂ) ^ (-z) ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := norm_mul_cpow_neg_le hc hp hz
  refine Or.inl ?_
  have := Complex.re_le_norm (c * (p : ℂ) ^ (-z))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma hasDerivAt_log_one_sub_mul_cpow_neg (c : ℂ) {p : ℕ} (hp : 2 ≤ p) {z : ℂ}
    (hs : 1 - c * (p : ℂ) ^ (-z) ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (1 - c * (p : ℂ) ^ (-w)))
      (c * (p : ℂ) ^ (-z) * Complex.log (p : ℂ) / (1 - c * (p : ℂ) ^ (-z))) z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (-w)) ((p : ℂ) ^ (-z) * Complex.log p * (-1)) z :=
    (hasDerivAt_neg z).const_cpow (Or.inl hp0)
  have h2 := ((h1.const_mul c).const_sub 1).clog hs
  convert h2 using 1
  ring

/-- `‖x / (1 - y)‖ ≤ ‖x‖ / (1 - ‖y‖)` for `‖y‖ < 1`. -/
private lemma norm_div_one_sub_le (x y : ℂ) (hy : ‖y‖ < 1) : ‖x / (1 - y)‖ ≤ ‖x‖ / (1 - ‖y‖) := by
  rw [norm_div]
  have h : 1 - ‖y‖ ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp at this
    linarith
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) h

private lemma norm_logDeriv_eulerFactor_le {c : ℂ} (hc : ‖c‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) :
    ‖c * (p : ℂ) ^ (-(2 : ℂ)) * Complex.log (p : ℂ) / (1 - c * (p : ℂ) ^ (-(2 : ℂ)))‖ ≤
      Real.log p / ((p : ℝ) ^ 2 - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set r : ℝ := ((p : ℝ) ^ 2)⁻¹ with hr
  have hw : ‖(p : ℂ) ^ (-(2 : ℂ))‖ = r := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp only [Complex.neg_re, Complex.re_ofNat]
    rw [Real.rpow_neg (by linarith), hr]
    norm_cast
  have hL : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
  have hy : ‖c * (p : ℂ) ^ (-(2 : ℂ))‖ ≤ r := by
    rw [norm_mul, hw]; nlinarith [norm_nonneg c]
  have hx : ‖c * (p : ℂ) ^ (-(2 : ℂ)) * Complex.log (p : ℂ)‖ ≤ r * Real.log p := by
    rw [norm_mul, hL]; exact mul_le_mul_of_nonneg_right hy hlog0
  refine (norm_div_one_sub_le _ _ (by linarith)).trans ?_
  have h1 : ‖c * (p : ℂ) ^ (-(2 : ℂ)) * Complex.log (p : ℂ)‖ / (1 - ‖c * (p : ℂ) ^ (-(2 : ℂ))‖) ≤
      r * Real.log p / (1 - r) := by
    apply div_le_div₀ (by positivity) hx (by linarith) (by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [hr]
  have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have : (p : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp

/-- Primitive logarithmic derivative at two. For every actual primitive twist,
`|L'(2, f ⊗ χ_Δ) / L(2, f ⊗ χ_Δ)| < log (2π)`, for the unitary `L`-function. -/
theorem twistL_logDeriv_two_lt (hRP : RamanujanPetersson) (f : HolomorphicNewform) (Delta : ℤ) :
    ‖deriv (twistL f Delta) (2 : ℂ) / twistL f Delta (2 : ℂ)‖ < Real.log (2 * Real.pi) := by
  set g := primitiveTwist f Delta with hg
  let α : Nat.Primes → ℂ := fun p => satakeAlpha g p
  let β : Nat.Primes → ℂ := fun p => satakeBeta g p
  have hα : ∀ p : Nat.Primes, ‖α p‖ ≤ 1 := fun p => (hRP.norm_satake_le_one g p p.property).1
  have hβ : ∀ p : Nat.Primes, ‖β p‖ ≤ 1 := fun p => (hRP.norm_satake_le_one g p p.property).2
  have h2 : ∀ p : Nat.Primes, 2 ≤ (p : ℕ) := fun p => p.property.two_le
  let ℓ : Nat.Primes → ℂ → ℂ := fun p w =>
    -(Complex.log (1 - α p * ((p : ℕ) : ℂ) ^ (-w)) + Complex.log (1 - β p * ((p : ℕ) : ℂ) ^ (-w)))
  let U : Set ℂ := {w | 3 / 2 < w.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2U : (2 : ℂ) ∈ U := by change (3 / 2 : ℝ) < (2 : ℂ).re; norm_num
  let u : Nat.Primes → ℝ := fun p => 3 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hu : Summable u := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2 : ℝ)) < -1)).mul_left 3
    exact h.comp_injective Subtype.val_injective
  have hlog_le : ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ p : Nat.Primes, ∀ w ∈ U,
      ‖Complex.log (1 - c * ((p : ℕ) : ℂ) ^ (-w))‖ ≤ 3 / 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro c hc p w hw
    obtain ⟨h1, h1'⟩ := norm_mul_cpow_neg_le hc (h2 p) hw
    have := Complex.norm_log_one_add_half_le_self (z := -(c * ((p : ℕ) : ℂ) ^ (-w)))
      (by rw [norm_neg]; linarith)
    rw [← sub_eq_add_neg, norm_neg] at this
    linarith
  have hℓ_le : ∀ p : Nat.Primes, ∀ w ∈ U, ‖ℓ p w‖ ≤ u p := by
    intro p w hw
    simp only [ℓ, u, norm_neg]
    refine (norm_add_le _ _).trans ?_
    linarith [hlog_le _ (hα p) p w hw, hlog_le _ (hβ p) p w hw]
  have hℓ_deriv : ∀ p : Nat.Primes, ∀ w ∈ U, HasDerivAt (ℓ p)
      (-(α p * ((p : ℕ) : ℂ) ^ (-w) * Complex.log ((p : ℕ) : ℂ) / (1 - α p * ((p : ℕ) : ℂ) ^ (-w)) +
        β p * ((p : ℕ) : ℂ) ^ (-w) * Complex.log ((p : ℕ) : ℂ) /
          (1 - β p * ((p : ℕ) : ℂ) ^ (-w)))) w := by
    intro p w hw
    exact ((hasDerivAt_log_one_sub_mul_cpow_neg _ (h2 p)
        (one_sub_mul_cpow_neg_mem_slitPlane (hα p) (h2 p) hw)).add
      (hasDerivAt_log_one_sub_mul_cpow_neg _ (h2 p)
          (one_sub_mul_cpow_neg_mem_slitPlane (hβ p) (h2 p) hw))).neg
  have hℓ_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (ℓ p) U := fun p w hw =>
    (hℓ_deriv p w hw).differentiableAt.differentiableWithinAt
  let F : ℂ → ℂ := fun w => ∑' p : Nat.Primes, ℓ p w
  have hF_sum : ∀ w ∈ U, HasSum (fun p => ℓ p w) (F w) := fun w hw =>
    (Summable.of_norm_bounded hu (fun p => hℓ_le p w hw)).hasSum
  -- the Euler product identifies `L` with `exp ∘ F` on `U`
  have hexp : ∀ p : Nat.Primes, ∀ w ∈ U, Complex.exp (ℓ p w) =
      ((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-w)))⁻¹ := by
    intro p w hw
    rw [reciprocalLocalPolynomial_eval_eq g p]
    have ha := one_sub_mul_cpow_neg_mem_slitPlane (hα p) (h2 p) hw
    have hb := one_sub_mul_cpow_neg_mem_slitPlane (hβ p) (h2 p) hw
    simp only [ℓ, Complex.exp_neg, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero ha),
      Complex.exp_log (Complex.slitPlane_ne_zero hb)]
    rw [mul_inv]
  have hLF : ∀ w ∈ U, twistL f Delta w = Complex.exp (F w) := by
    intro w hw
    have hre : 1 < w.re := by have : 3 / 2 < w.re := hw; linarith
    have h1 := (unitaryL_hasProd_euler hRP g w hre).1
    have h3 := (hF_sum w hw).cexp
    have h4 : HasProd (fun p : Nat.Primes =>
        ((reciprocalLocalPolynomial g (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-w)))⁻¹)
        (Complex.exp (F w)) := by
      convert h3 using 1
      funext p
      exact (hexp p w hw).symm
    exact h1.unique h4
  have hFd : DifferentiableAt ℂ F 2 :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hℓ_diff hUo hℓ_le).differentiableAt
      (hUo.mem_nhds h2U)
  have hev : twistL f Delta =ᶠ[𝓝 (2 : ℂ)] fun w => Complex.exp (F w) :=
    Filter.eventually_of_mem (hUo.mem_nhds h2U) hLF
  have hderiv : deriv (twistL f Delta) 2 = Complex.exp (F 2) * deriv F 2 := by
    rw [hev.deriv_eq]
    exact (hFd.hasDerivAt.cexp).deriv
  have hratio : deriv (twistL f Delta) (2 : ℂ) / twistL f Delta (2 : ℂ) = deriv F 2 := by
    rw [hderiv, hLF 2 h2U]
    field_simp [Complex.exp_ne_zero]
  rw [hratio]
  have hsumD := Complex.hasSum_deriv_of_summable_norm hu hℓ_diff hUo hℓ_le h2U
  rw [← hsumD.tsum_eq]
  -- bound each derivative
  obtain ⟨hsumm, hlt⟩ := two_mul_tsum_log_prime_div_pow_lt_log_two_pi
  set v : Nat.Primes → ℝ := fun p => ∑' m : ℕ, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ (2 * (m + 1))
  have hv : HasSum (fun p => 2 * v p) (2 * ∑' p, v p) := (hsumm.mul_left 2).hasSum.congr_fun
    (fun _ => rfl) |>.trans_eq (by rw [tsum_mul_left])
  have hbound : ∀ p : Nat.Primes, ‖deriv (ℓ p) 2‖ ≤ 2 * v p := by
    intro p
    rw [(hℓ_deriv p 2 h2U).deriv, norm_neg]
    have e : v p = Real.log (p : ℕ) / (((p : ℕ) : ℝ) ^ 2 - 1) := tsum_log_div_pow_two_mul_eq p
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_logDeriv_eulerFactor_le (hα p) (h2 p), norm_logDeriv_eulerFactor_le
        (hβ p) (h2 p)]
  exact (tsum_of_norm_bounded hv hbound).trans_lt hlt

end AnalyticRankExpDecay

end
