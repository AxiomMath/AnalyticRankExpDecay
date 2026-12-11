module

public import AnalyticRankExpDecay.Shimura.Defs
public import AnalyticRankExpDecay.Shimura.ZeroOrder.Multiplicative

import AnalyticRankExpDecay.Shimura.RankinSelberg.DirichletSeries
import AnalyticRankExpDecay.Shimura.RankinSelberg.Newform
import AnalyticRankExpDecay.Shimura.ZetaFacts
import Mathlib.Tactic.Lemma

/-!
# The residual zero `G_g(0) = 0` from the multiplicativity of the theta pieces

Let `g` be a newform of odd level `q`, `ω = ω(q)`, and `Gr` an entire continuation of
`(w - 1)(w - 1/2) G_g(w)`, where `G_g = symSqImp2 g` is Shimura's imprimitive symmetric square.
On `Re w > 1` the Rankin–Selberg comparison gives
`Gr(w) · zetaReg(w) ∏_{p ∣ q} (1 - p^{-w}) = (w - 1)(w - 1/2)(1 - 4^{-w}) Rr(w)`, with
`Rr = entireRankinSelbergReg`; by the identity theorem this holds on all of `ℂ`. The product
`∏_{p ∣ q} (1 - p^{-w})` vanishes to order exactly `ω` at `w = 0`, and when the theta pieces are
multiplicative, `Rr` vanishes to order at least `ω` there (`rsReg_vanishes_of_multiplicative`).
Cancelling `w^ω` and using the zero of `1 - 4^{-w}` and `zetaReg(0) = 1/2 ≠ 0` gives `Gr(0) = 0`.

## Main results

* `eq_zero_of_thetaMultiplicative`: `Gr(0) = 0` when the theta pieces of `g` are multiplicative.
-/

@[expose] public noncomputable section

open Complex Filter Topology AnalyticRankExpDecay.Shimura.RankinSelberg

namespace AnalyticRankExpDecay.Shimura.ZeroOrder

/-- `zetaReg 0 = (0 - 1) ζ(0) = 1/2`. -/
private lemma zetaReg_zero : zetaReg 0 = 1 / 2 := by
  simp [zetaReg, riemannZeta_zero]; norm_num

/-- The identity theorem on `ℂ`: two entire functions agreeing on `Re w > 1` are equal. -/
private lemma eq_of_eq_on_re_gt_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ w : ℂ, 1 < w.re → f w = g w) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have hU : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with w hw using h w hw
  funext z
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ z)

/-- **`G_g` vanishes at `w = 0`** for odd `q` when the theta pieces of `g` are multiplicative:
any entire continuation `Gr` of `(w - 1)(w - 1/2) G_g` vanishes at `0`. -/
theorem eq_zero_of_thetaMultiplicative (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (hodd : Odd (level g)) (hm : ThetaMultiplicative g)
    {Gr : ℂ → ℂ} (hGd : Differentiable ℂ Gr)
    (hGe : ∀ w : ℂ, 1 < w.re → Gr w = (w - 1) * (w - 1 / 2) * symSqImp2 g w) :
    Gr 0 = 0 := by
  set q := level g
  set ω := q.primeFactors.card
  set Rr := ModularForm.entireRankinSelbergReg (rsForm g)
  have hq2 : ¬ 2 ∣ q := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hRrd : Differentiable ℂ Rr := differentiable_rsReg g
  have hcpow : ∀ {n : ℕ}, n ≠ 0 → Differentiable ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) :=
    fun hn w => (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hn))
  have hPd : Differentiable ℂ (fun w : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))) := by
    intro w
    exact DifferentiableAt.fun_finsetProd (fun p hp => (differentiableAt_const _).sub
      (hcpow (Nat.prime_of_mem_primeFactors hp).ne_zero w))
  have hId : (fun w => Gr w * (zetaReg w * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w)))) =
      fun w => (w - 1) * (w - 1 / 2) * (1 - (4 : ℂ) ^ (-w)) * Rr w := by
    apply eq_of_eq_on_re_gt_one (hGd.mul (differentiable_zetaReg.mul hPd))
    · refine (((differentiable_id.sub_const _).mul (differentiable_id.sub_const _)).mul ?_).mul hRrd
      exact (differentiable_const _).sub (by exact_mod_cast hcpow (n := 4) (by norm_num))
    · intro w hw
      have hw1 : w ≠ 1 := by rintro rfl; simp at hw
      have htf : twoFactor q w = 1 - (4 : ℂ) ^ (-w) := by simp [twoFactor, hq2]
      simp only [Pi.mul_apply]
      rw [hGe w hw, symSqImp2_eq, htf, show Rr w = _ from RankinSelberg.rsReg_eq g hw,
        rankinSelf_eq hRP g hw]
      simp only [zetaReg, ite_eq_right hw1, zetaDel]
      ring
  obtain ⟨E, hEd, hE0, hE⟩ := exists_prod_one_sub_cpow_eq q.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  obtain ⟨e₄, he₄d, -, he₄⟩ := exists_one_sub_cpow_eq_mul (n := 4) (by norm_num)
  obtain ⟨h, hhc, hh⟩ := rsReg_vanishes_of_multiplicative g hm
  -- cancel `w^ω` near `0`
  have hcont : ContinuousAt (fun w => Gr w * zetaReg w * E w) 0 :=
    ((hGd.mul differentiable_zetaReg).mul hEd).continuous.continuousAt
  have hcont' : ContinuousAt (fun w : ℂ => (w - 1) * (w - 1 / 2) * (w * e₄ w) * h w) 0 :=
    ((((differentiable_id.sub_const _).mul (differentiable_id.sub_const _)).mul
      (differentiable_id.mul he₄d)).continuous.continuousAt).mul hhc
  have hEq : (fun w => Gr w * zetaReg w * E w) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun w : ℂ => (w - 1) * (w - 1 / 2) * (w * e₄ w) * h w := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hh] with w hw hw0
    have h1 := congrFun hId w
    have h4 : (1 : ℂ) - (4 : ℂ) ^ (-w) = w * e₄ w := by exact_mod_cast he₄ w
    rw [hE w, h4, show Rr w = _ from hw] at h1
    have hpow : w ^ ω ≠ 0 := pow_ne_zero _ hw0
    apply mul_right_cancel₀ hpow
    linear_combination h1
  have h0 : Gr 0 * zetaReg 0 * E 0 = (0 - 1) * (0 - 1 / 2) * (0 * e₄ 0) * h 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont'.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm)
  simp only [zero_mul, mul_zero] at h0
  rw [zetaReg_zero] at h0
  rcases mul_eq_zero.mp h0 with h0 | h0
  · rcases mul_eq_zero.mp h0 with h0 | h0
    · exact h0
    · norm_num at h0
  · exact absurd h0 hE0

end AnalyticRankExpDecay.Shimura.ZeroOrder
