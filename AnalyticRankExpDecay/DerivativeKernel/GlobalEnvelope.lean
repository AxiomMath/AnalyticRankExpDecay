module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import AnalyticRankExpDecay.Analysis.Mellin.Decay
import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.TaylorRemainder
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.TypeStar

/-!
# The global envelope of the pre-gamma detector

Mixed partial derivatives of smooth functions of two real variables commute and can be computed
one variable at a time. Applied to the pre-gamma detector `F_{0;ρ,j,d,γ,v}(r)`, combined with the
central error of `CentralError` near the centre and the cutoff bounds of `Kernel` away from it,
this gives a bound for all mixed derivatives in `(d, γ, r)` of the detector and of its difference
with `e^{-r}`, uniform in `j`.

## Main results

* `iteratedDeriv_preGammaDetector_sub_exp_le`: the mixed derivatives of
  `F_{0;ρ,j,d,γ,v}(r) - e^{-r}`.
* `iteratedDeriv_preGammaDetector_le`: the global envelope of the mixed derivatives of
  `F_{0;ρ,j,d,γ,v}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.4 (global envelope, including all
  cutoff and parameter derivatives).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Metric MeasureTheory Filter

open scoped Topology Interval Real

/-! ### The central error -/

/-- Fix `M > 0`, `0 < ρ ≤ ϱ` and `a, ν ∈ ℕ`. There are `J_*` and a constant `C = C_{M,ρ,a,ν}`
such that for all `j ≥ J_*`, real `d` with `|d| ≤ M`, `4/5 ≤ γ ≤ 5/4`, `0 < v ≤ 1/2` and
`|r| ≤ T_ρ j`,
`|∂_d^a ∂_r^ν (F_{0;ρ,j,d,γ,v}(r) - e^{-r})| ≤ C e^{-(log 4 - 1/2) ρ j} e^{-r}`.
The `d`-derivative holds `ρ, j, γ, v` fixed (and varies both occurrences of `d` in `F₀`);
`e^{-r}` does not depend on `d`. -/
theorem iteratedDeriv_preGammaDetector_sub_exp_le {M : ℝ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction) (a ν : ℕ) :
    ∃ Jstar : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Jstar ≤ j → ∀ d γ v r : ℝ, |d| ≤ M →
      4 / 5 ≤ γ → γ ≤ 5 / 4 → 0 < v → v ≤ 1 / 2 → |r| ≤ centralRadius ρ * j →
        ‖iteratedDeriv a (fun d' : ℝ => iteratedDeriv ν
            (fun r' : ℝ => preGammaDetector ρ j d' γ v r' - ((Real.exp (-r') : ℝ) : ℂ)) r) d‖ ≤
          C * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) * Real.exp (-r) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    norm_derivativeGenerator_sub_detectorTaylorPolynomial_le (M := M + 1) hρ hρϱ
  have hT0 : 0 < centralRadius ρ := by
    rw [centralRadius, coefficientRadius]
    exact div_pos (Real.sqrt_pos.mpr hρ) (by norm_num)
  refine ⟨⌈5 * (M + 1) + 1 / centralRadius ρ⌉₊, a.factorial * ν.factorial * C₁ * Real.exp (M + 5),
    by positivity, ?_⟩
  intro j hj d γ v r hd hγ hγ' hv hv' hr
  have hjc : 5 * (M + 1) + 1 / centralRadius ρ ≤ j :=
    (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hjM : 5 * (M + 1) ≤ j := by
    have : 0 < 1 / centralRadius ρ := by positivity
    linarith
  have hjT : 1 ≤ centralRadius ρ * j := by
    have h1 : 1 / centralRadius ρ ≤ j := by linarith
    rw [div_le_iff₀ hT0] at h1
    linarith
  set G : ℂ → ℂ := fun δ => iteratedDeriv ν (centralErr ρ j δ) (r : ℂ) with hGdef
  set U : Set ℂ := {δ | (j : ℂ) + δ ≠ 0} with hUdef
  have hUo : IsOpen U := isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hGd : DifferentiableOn ℂ G U := by
    intro δ hδ
    have h := (contDiffAt_iteratedDeriv_centralErr ρ j ν (p := (δ, (r : ℂ))) hδ).comp δ
      (contDiffAt_id.prodMk contDiffAt_const)
    exact (h.differentiableAt (by simp)).differentiableWithinAt
  -- the inner derivative is `G` near `d`
  have hinner : (fun d' : ℝ => iteratedDeriv ν
      (fun r' : ℝ => preGammaDetector ρ j d' γ v r' - ((Real.exp (-r') : ℝ) : ℂ)) r) =ᶠ[𝓝 d]
      fun d' : ℝ => G (d' : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds d one_pos] with d' hd'
    rw [mem_ball, Real.dist_eq] at hd'
    have hd'M : |d'| ≤ M + 1 := by
      have := abs_sub_abs_le_abs_sub d' d
      linarith
    have hev : (fun r' : ℝ => preGammaDetector ρ j d' γ v r' - ((Real.exp (-r') : ℝ) : ℂ)) =ᶠ[𝓝 r]
        fun r' : ℝ => centralErr ρ j (d' : ℂ) (r' : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds r one_pos] with r' hr'
      rw [mem_ball, Real.dist_eq] at hr'
      apply preGammaDetector_sub_exp_eq_centralErr hM hρϱ hjM hjT hd'M hγ hγ' hv hv'
      have := abs_sub_abs_le_abs_sub r' r
      linarith
    rw [hev.iteratedDeriv_eq]
    have hA0 : (j : ℂ) + (d' : ℂ) ≠ 0 := natCast_add_ne_zero_of_norm_le hM hjM
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hd'M)
    have := iteratedDeriv_comp_ofReal (B := centralErr ρ j (d' : ℂ))
      (fun n => contDiff_centralErr_right ρ j hA0) ν
    exact congrFun this r
  rw [hinner.iteratedDeriv_eq]
  have hdU : (d : ℂ) ∈ U := natCast_add_ne_zero_of_norm_le hM hjM
    (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [iteratedDeriv_ofReal_of_differentiableOn hUo hGd a d hdU]
  have hball : closure (ball (d : ℂ) 1) ⊆ U := by
    rw [closure_ball _ one_ne_zero]
    intro δ hδ
    rw [mem_closedBall, dist_eq_norm] at hδ
    apply natCast_add_ne_zero_of_norm_le hM hjM
    have h1 := norm_add_le (δ - d) (d : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (d : ℂ)) a one_pos
    ((hGd.mono hball).diffContOnCl) (fun δ hδ =>
      norm_iteratedDeriv_centralErr_le hM hρ hρϱ hC₁ hjM hjT hd hr ν
        (by rw [mem_sphere, dist_eq_norm] at hδ; exact hδ.le))
  rw [one_pow, div_one] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ### Mixed partial derivatives in two real variables -/

section Partials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two first-order partial derivatives commute (Schwarz). -/
private theorem deriv_partial_swap {G : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun x => deriv (fun y => G (x, y)) p.2) p.1 =
      deriv (fun y => deriv (fun x => G (x, y)) p.1) p.2 := by
  have hG' : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hdiff : ∀ q ∈ U, DifferentiableAt ℝ G q := fun q hq =>
    (hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hsnd : ∀ q ∈ U, deriv (fun y => G (q.1, y)) q.2 = fderiv ℝ G q (0, 1) := by
    intro q hq
    have hc : HasDerivAt (fun y : ℝ => (q.1, y)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hdiff q hq).hasFDerivAt.comp_hasDerivAt q.2 hc).deriv
  have hfst : ∀ q ∈ U, deriv (fun x => G (x, q.2)) q.1 = fderiv ℝ G q (1, 0) := by
    intro q hq
    have hc : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hdiff q hq).hasFDerivAt.comp_hasDerivAt q.1 hc).deriv
  have hD2 : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG'.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have happly (v w : ℝ × ℝ) (c : ℝ → ℝ × ℝ) (t₀ : ℝ) (hc : HasDerivAt c w t₀) (hc0 : c t₀ = p) :
      HasDerivAt (fun t => fderiv ℝ G (c t) v) (fderiv ℝ (fderiv ℝ G) p w v) t₀ := by
    have h1 : HasFDerivAt (fun q => fderiv ℝ G q v)
        ((fderiv ℝ G p).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) + (fderiv ℝ (fderiv ℝ G) p).flip v) p :=
      hD2.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    have h1' : HasFDerivAt (fun q => fderiv ℝ G q v)
        ((fderiv ℝ G p).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) + (fderiv ℝ (fderiv ℝ G) p).flip v)
        (c t₀) := by
      rw [hc0]; exact h1
    have h2 := h1'.comp_hasDerivAt t₀ hc
    simpa [Function.comp_def] using h2
  have hUx : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa using hp))
  have hUy : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa using hp))
  have hL : deriv (fun x => deriv (fun y => G (x, y)) p.2) p.1 =
      fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) := by
    have he : (fun x => deriv (fun y => G (x, y)) p.2) =ᶠ[𝓝 p.1]
        fun x => fderiv ℝ G (x, p.2) (0, 1) := by
      filter_upwards [hUx] with x hx
      exact hsnd (x, p.2) hx
    rw [he.deriv_eq]
    have hc : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (happly (0, 1) (1, 0) _ p.1 hc rfl).deriv
  have hR : deriv (fun y => deriv (fun x => G (x, y)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0) := by
    have he : (fun y => deriv (fun x => G (x, y)) p.1) =ᶠ[𝓝 p.2]
        fun y => fderiv ℝ G (p.1, y) (1, 0) := by
      filter_upwards [hUy] with y hy
      exact hfst (p.1, y) hy
    rw [he.deriv_eq]
    have hc : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (happly (1, 0) (0, 1) _ p.2 hc rfl).deriv
  rw [hL, hR]
  exact (ContDiffAt.isSymmSndFDerivAt (hG.contDiffAt (hU.mem_nhds hp)) (by simp)).eq _ _

/-- A first partial derivative commutes with iterated second partial derivatives. -/
private theorem deriv_iteratedDeriv_partial_swap {G : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (hU : IsOpen U) (n : ℕ) :
    ∀ p ∈ U, deriv (fun x => iteratedDeriv n (fun y => G (x, y)) p.2) p.1 =
      iteratedDeriv n (fun y => deriv (fun x => G (x, y)) p.1) p.2 := by
  induction n generalizing G with
  | zero => intro p hp; simp
  | succ n ih =>
    intro p hp
    have hG1 := contDiffOn_iteratedDeriv_partialSnd hG hU n
    have hG2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => deriv (fun x => G (x, q.2)) q.1) U := by
      simpa only [iteratedDeriv_one] using contDiffOn_iteratedDeriv_partialFst hG hU 1
    have hUy : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hp))
    simp only [iteratedDeriv_succ]
    have h1 := deriv_partial_swap hG1 hU hp
    simp only at h1
    rw [h1]
    have he : (fun y => deriv (fun x => iteratedDeriv n (fun y' => G (x, y')) y) p.1) =ᶠ[𝓝 p.2]
        fun y => iteratedDeriv n (fun y' => deriv (fun x => G (x, y')) p.1) y := by
      filter_upwards [hUy] with y hy
      exact ih hG (p.1, y) hy
    rw [he.deriv_eq]

/-- Iterated partial derivatives in the two variables commute. -/
private theorem iteratedDeriv_partial_swap {G : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (hU : IsOpen U) (m n : ℕ) :
    ∀ p ∈ U, iteratedDeriv m (fun x => iteratedDeriv n (fun y => G (x, y)) p.2) p.1 =
      iteratedDeriv n (fun y => iteratedDeriv m (fun x => G (x, y)) p.1) p.2 := by
  induction m generalizing G with
  | zero => intro p hp; simp
  | succ m ih =>
    intro p hp
    have hUx : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hp))
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (fun x => iteratedDeriv n (fun y => G (x, y)) p.2) =ᶠ[𝓝 p.1]
        fun x => iteratedDeriv n (fun y => iteratedDeriv m (fun x' => G (x', y)) x) p.2 := by
      filter_upwards [hUx] with x hx
      exact ih hG (x, p.2) hx
    rw [he.deriv_eq]
    have hGm := contDiffOn_iteratedDeriv_partialFst hG hU m
    have h := deriv_iteratedDeriv_partial_swap hGm hU n p hp
    simp only at h
    rw [h]
    simp only [iteratedDeriv_succ]

end Partials

/-! ### The global envelope -/

private theorem iteratedDeriv_one_sub_mul {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => f (1 - c * y)) x = (-c) ^ n * iteratedDeriv n f (1 - c * x) := by
  have he : (fun y => f (1 - c * y)) = fun y => (fun z => f (z + 1)) ((-c) * y) := by
    funext y
    ring_nf
  have hg : ContDiff ℝ n (fun z => f (z + 1)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  rw [he, iteratedDeriv_comp_const_smul hg (-c), iteratedDeriv_comp_add_const]
  simp only [smul_eq_mul]
  ring_nf

private theorem iteratedDeriv_iteratedDeriv' (f : ℝ → ℝ) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add]
  rfl

/-- `s^n ≤ e^{(n-j)²/j} e^{-j(1-s)}` for `s > 0`. -/
private theorem pow_le_exp_sq_mul_exp {s j : ℝ} (hs : 0 < s) (hj : 0 < j) (n : ℕ) :
    s ^ n ≤ Real.exp (((n : ℝ) - j) ^ 2 / j) * Real.exp (-(j * (1 - s))) := by
  rw [← Real.exp_add]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [pow_zero, Nat.cast_zero, zero_sub]
    apply Real.one_le_exp
    have : (-j) ^ 2 / j = j := by field_simp
    rw [this]
    nlinarith [mul_pos hj hs]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 < (n : ℝ) / j := div_pos hn' hj
    have h1 : Real.log (s / ((n : ℝ) / j)) ≤ s / ((n : ℝ) / j) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hs hs0)
    rw [Real.log_div hs.ne' hs0.ne'] at h1
    have h2 : Real.log ((n : ℝ) / j) ≤ (n : ℝ) / j - 1 := Real.log_le_sub_one_of_pos hs0
    have hpow : s ^ n = Real.exp ((n : ℝ) * Real.log s) := by
      rw [Real.exp_nat_mul, Real.exp_log hs]
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have h3 : (n : ℝ) * Real.log s ≤ (n : ℝ) * (Real.log ((n : ℝ) / j) + s / ((n : ℝ) / j) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    have h4 : (n : ℝ) * (s / ((n : ℝ) / j)) = j * s := by field_simp
    have h5 : (n : ℝ) * Real.log ((n : ℝ) / j) ≤ (n : ℝ) * ((n : ℝ) / j - 1) :=
      mul_le_mul_of_nonneg_left h2 hn'.le
    have h6 : (n : ℝ) * ((n : ℝ) / j - 1) = ((n : ℝ) - j) ^ 2 / j + n - j := by
      field_simp
      ring
    nlinarith

/-- `Φ_N(γ, σ) = ρ_cut(2σ/(vγ) - 1) σ^N`, with the variables in the order `(γ, σ)`. -/
private noncomputable def cutoffMonomial (v : ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  detectorCutoff (2 * p.2 / (v * p.1) - 1) * p.2 ^ N

private theorem contDiffOn_cutoffMonomial {v : ℝ} (hv : 0 < v) (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cutoffMonomial v N) {p : ℝ × ℝ | 0 < p.1} := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => detectorCutoff (2 * p.2 / (v * p.1) - 1))
      {p : ℝ × ℝ | 0 < p.1} :=
    detectorCutoff_contDiff.comp_contDiffOn (((contDiffOn_const.mul contDiffOn_snd).div
      (contDiffOn_const.mul contDiffOn_fst) (fun p hp => (mul_pos hv hp).ne')).sub contDiffOn_const)
  exact h1.mul (contDiffOn_snd.pow N)

private theorem contDiff_cutoffMonomial_snd (v γ : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun σ => cutoffMonomial v N (γ, σ)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun σ : ℝ => detectorCutoff (2 * σ / (v * γ) - 1)) :=
    detectorCutoff_contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  exact h1.mul (contDiff_id.pow N)

/-- `Ψ_N(σ) = ∂_γ^b Φ_N(γ, σ)`. -/
private noncomputable def cutoffPartial (v γ : ℝ) (b N : ℕ) (σ : ℝ) : ℝ :=
  iteratedDeriv b (fun γ' => cutoffMonomial v N (γ', σ)) γ

private theorem contDiff_cutoffPartial {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (b N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffPartial v γ b N) := by
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h := contDiffOn_iteratedDeriv_partialFst (contDiffOn_cutoffMonomial hv N) hU b
  rw [contDiff_iff_contDiffAt]
  intro σ
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv b (fun y => cutoffMonomial v N (y, p.2)) p.1) (γ, σ) :=
    h.contDiffAt (hU.mem_nhds hγ)
  exact hc.comp σ (contDiffAt_const.prodMk contDiffAt_id)

private theorem cutoffPartial_eq_zero {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ) (b N : ℕ) {σ : ℝ}
    (hσ : σ < v * γ / 4) : cutoffPartial v γ b N σ = 0 := by
  unfold cutoffPartial
  have he : (fun γ' => cutoffMonomial v N (γ', σ)) =ᶠ[𝓝 γ] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (by linarith : γ / 2 < γ)] with γ' hγ'
    unfold cutoffMonomial
    have hγ'0 : 0 < γ' := by linarith
    have hlt : 2 * σ / (v * γ') - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]
      nlinarith [mul_pos hv hγ'0]
    simp [detectorCutoff_eq_zero hlt]
  rw [he.iteratedDeriv_eq]
  simp

private theorem iteratedDeriv_cutoffPartial_eq_zero {v γ : ℝ} (hv : 0 < v) (hγ : 0 < γ)
    (b N t : ℕ) {σ : ℝ} (hσ : σ < v * γ / 4) :
    iteratedDeriv t (cutoffPartial v γ b N) σ = 0 := by
  have he : cutoffPartial v γ b N =ᶠ[𝓝 σ] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hσ] with σ' hσ'
    exact cutoffPartial_eq_zero hv hγ b N hσ'
  rw [he.iteratedDeriv_eq]
  simp

private theorem abs_iteratedDeriv_cutoffPartial_le (b t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, t < N → ∀ σ v γ : ℝ, 0 < v → v ≤ 1 / 2 → 4 / 5 ≤ γ →
      γ ≤ 5 / 4 → |iteratedDeriv t (cutoffPartial v γ b N) σ| ≤
        C * (1 + (N : ℝ)) ^ t * (max σ 0) ^ (N - t) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedDeriv_detectorCutoff_mul_pow_le t b
  refine ⟨C, hC, ?_⟩
  intro N hN σ v γ hv hv' hγ hγ'
  rcases lt_or_ge 0 σ with hσ | hσ
  · rw [max_eq_left hσ.le]
    have := hb N hN.le σ hσ v hv hv' γ hγ hγ'
    rw [Real.norm_eq_abs] at this
    exact this
  · rw [iteratedDeriv_cutoffPartial_eq_zero hv (by linarith) b N t
      (by nlinarith : σ < v * γ / 4), abs_zero]
    positivity

/-- The `r`-derivatives of the pre-gamma detector, coefficient by coefficient. -/
private theorem iteratedDeriv_r_preGammaDetector (ρ : ℝ) (j : ℕ) {d' γ' v : ℝ}
    (ν : ℕ) (r : ℝ) :
    iteratedDeriv ν (fun r' => preGammaDetector ρ j d' γ' v r') r =
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), detectorMonomialCoeff ρ j h (d' : ℂ) *
        (((-((j : ℝ) + d')⁻¹) ^ ν * iteratedDeriv ν (fun σ => cutoffMonomial v (j + 2 * h) (γ', σ))
          (1 - ((j : ℝ) + d')⁻¹ * r) : ℝ) : ℂ) := by
  have hF : (fun r' => preGammaDetector ρ j d' γ' v r') = fun r' =>
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), detectorMonomialCoeff ρ j h (d' : ℂ) *
        ((cutoffMonomial v (j + 2 * h) (γ', 1 - ((j : ℝ) + d')⁻¹ * r') : ℝ) : ℂ) := by
    funext r'
    unfold preGammaDetector cutoffMonomial
    rw [parameterDetectorPolynomial_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have he : 1 - r' / ((j : ℝ) + d') = 1 - ((j : ℝ) + d')⁻¹ * r' := by ring
    rw [he]
    push_cast
    ring
  have hc (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun r' : ℝ => cutoffMonomial v N (γ', 1 - ((j : ℝ) + d')⁻¹ * r')) :=
    (contDiff_cutoffMonomial_snd v γ' N).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))
  rw [hF, iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [iteratedDeriv_const_mul_field, Mellin.iteratedDeriv_ofReal
      (((hc _).of_le (by exact_mod_cast le_top)).contDiffAt),
      iteratedDeriv_one_sub_mul (contDiff_cutoffMonomial_snd v γ' _)]
  · intro h _
    exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp
      ((hc _).of_le (by exact_mod_cast le_top))).contDiffAt

/-- The `γ`-derivatives of the `r`-derivatives: after the interchange of the two partial
derivatives only the cutoff partials `Ψ_N = ∂_γ^b Φ_N` remain. -/
private theorem iteratedDeriv_gamma_r_preGammaDetector (ρ : ℝ) (j : ℕ) {d' γ v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (b ν : ℕ) (r : ℝ) :
    iteratedDeriv b (fun γ' => iteratedDeriv ν (fun r' => preGammaDetector ρ j d' γ' v r') r) γ =
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), detectorMonomialCoeff ρ j h (d' : ℂ) *
        (((-((j : ℝ) + d')⁻¹) ^ ν * iteratedDeriv ν (cutoffPartial v γ b (j + 2 * h))
          (1 - ((j : ℝ) + d')⁻¹ * r) : ℝ) : ℂ) := by
  set s₀ : ℝ := 1 - ((j : ℝ) + d')⁻¹ * r with hs₀
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have he : (fun γ' => iteratedDeriv ν (fun r' => preGammaDetector ρ j d' γ' v r') r) =ᶠ[𝓝 γ]
      fun γ' => ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), detectorMonomialCoeff ρ j h (d' : ℂ) *
        (((-((j : ℝ) + d')⁻¹) ^ ν *
          iteratedDeriv ν (fun σ => cutoffMonomial v (j + 2 * h) (γ', σ)) s₀ : ℝ) : ℂ) := by
    filter_upwards [lt_mem_nhds hγ] with γ' hγ'
    exact iteratedDeriv_r_preGammaDetector ρ j ν r
  rw [he.iteratedDeriv_eq]
  have hg (N : ℕ) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun γ' => iteratedDeriv ν (fun σ => cutoffMonomial v N (γ', σ)) s₀) γ := by
    have h := (contDiffOn_iteratedDeriv_partialSnd (contDiffOn_cutoffMonomial hv N) hU ν).contDiffAt
      (hU.mem_nhds (show (γ, s₀) ∈ {p : ℝ × ℝ | 0 < p.1} from hγ))
    exact h.comp γ (contDiffAt_id.prodMk contDiffAt_const)
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [iteratedDeriv_const_mul_field, Mellin.iteratedDeriv_ofReal
      ((contDiffAt_const.mul (hg _)).of_le (by exact_mod_cast le_top)),
      iteratedDeriv_const_mul_field]
    congr 3
    have hsw := iteratedDeriv_partial_swap (contDiffOn_cutoffMonomial hv (j + 2 * h)) hU b ν
      (γ, s₀) hγ
    exact hsw
  · intro h _
    exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp γ
      ((contDiffAt_const.mul (hg _)).of_le (by exact_mod_cast le_top)))

private theorem abs_iteratedDeriv_inv_add {c d : ℝ} (hcd : 0 < c + d) (p : ℕ) :
    |iteratedDeriv p (fun d' => (c + d')⁻¹) d| = p.factorial * ((c + d)⁻¹) ^ (p + 1) := by
  have he : (fun d' : ℝ => (c + d')⁻¹) = fun d' => (fun z : ℝ => z ^ (-1 : ℤ)) (d' + c) := by
    funext d'
    change (c + d')⁻¹ = (d' + c) ^ (-1 : ℤ)
    rw [zpow_neg_one, add_comm]
  rw [he, iteratedDeriv_comp_add_const p (fun z : ℝ => z ^ (-1 : ℤ)) c, iteratedDeriv_eq_iterate]
  change |deriv^[p] (fun z : ℝ => z ^ (-1 : ℤ)) (d + c)| = _
  rw [iter_deriv_zpow]
  have hx : 0 < d + c := by linarith
  rw [abs_mul, Finset.abs_prod]
  have hp : ∏ i ∈ Finset.range p, |((-1 : ℤ) : ℝ) - (i : ℝ)| = p.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (-1 : ℝ) - i = -((i : ℝ) + 1) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [hp, abs_of_pos (zpow_pos hx _), add_comm d c]
  congr 1
  rw [show ((-1 : ℤ) - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    inv_pow]

/-- The `d`-derivatives of `(-(c+d)⁻¹)^ν Ψ_N^{(ν)}(1 - r (c+d)⁻¹)`. -/
private theorem abs_iteratedDeriv_envelope_le (b ν m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, m + ν < N → ∀ c d r v γ : ℝ, 1 ≤ c + d →
      1 + (N : ℝ) ≤ 3 * (c + d) → 0 < v → v ≤ 1 / 2 → 4 / 5 ≤ γ → γ ≤ 5 / 4 →
        |iteratedDeriv m (fun d' => (-(c + d')⁻¹) ^ ν *
            iteratedDeriv ν (cutoffPartial v γ b N) (1 - (c + d')⁻¹ * r)) d| ≤
          K * ∑ q ∈ Finset.range (m + 1),
            |r * (c + d)⁻¹| ^ q * (max (1 - (c + d)⁻¹ * r) 0) ^ (N - q - ν) := by
  choose C hC0 hC using fun t : ℕ => abs_iteratedDeriv_cutoffPartial_le b t
  set Cs : ℝ := ∑ t ∈ Finset.range (m + ν + 1), C t with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun t _ => hC0 t
  set K₀ : ℝ := (m.factorial : ℝ) ^ m * 2 ^ m * ((ν : ℝ) + 1) ^ m * Cs * 3 ^ (m + ν) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨(Fintype.card (OrderedFinpartition m) : ℝ) * (m + 1) * K₀ + 1, by positivity, ?_⟩
  intro N hN c d r v γ hcd hNcd hv hv' hγ hγ'
  set X : ℝ := (c + d)⁻¹ with hXdef
  have hX0 : 0 < X := by positivity
  have hX1 : X ≤ 1 := inv_le_one_of_one_le₀ hcd
  have hXN : X * (1 + N) ≤ 3 := by
    rw [hXdef, inv_mul_le_iff₀ (by linarith)]
    linarith
  set s : ℝ := 1 - X * r with hsdef
  set S : ℝ := ∑ q ∈ Finset.range (m + 1), |r * X| ^ q * (max s 0) ^ (N - q - ν) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => by positivity
  set Ψν : ℝ → ℝ := iteratedDeriv ν (cutoffPartial v γ b N) with hΨν
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) (cutoffPartial v γ b N) :=
    contDiff_cutoffPartial hv (by linarith) b N
  have hΨν' : ContDiff ℝ (⊤ : ℕ∞) Ψν := by
    rw [hΨν, iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv ν hΨ
  set Ξ : ℝ → ℝ := fun y => (-y) ^ ν * Ψν (1 - r * y) with hΞdef
  have hΞ : ContDiff ℝ (⊤ : ℕ∞) Ξ :=
    (contDiff_id.neg.pow ν).mul (hΨν'.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  set x : ℝ → ℝ := fun d' => (c + d')⁻¹ with hxdef
  have hcomp : (fun d' => (-(c + d')⁻¹) ^ ν *
      iteratedDeriv ν (cutoffPartial v γ b N) (1 - (c + d')⁻¹ * r)) = Ξ ∘ x := by
    funext d'
    simp only [Function.comp_apply, hΞdef, hxdef, hΨν, mul_comm r]
  have hxc : ContDiffAt ℝ m x d := by
    have : ContDiffAt ℝ m (fun d' : ℝ => c + d') d := contDiffAt_const.add contDiffAt_id
    exact this.inv (by linarith)
  rw [hcomp, iteratedDeriv_scomp_eq_sum_orderedFinpartition
    ((hΞ.of_le (by exact_mod_cast le_top)).contDiffAt) hxc le_rfl]
  -- the term bound
  have hterm : ∀ (cp : OrderedFinpartition m) (i : ℕ), i ∈ Finset.range (cp.length + 1) →
      |(cp.length.choose i : ℝ) * iteratedDeriv i (fun y => (-y) ^ ν) X *
        iteratedDeriv (cp.length - i) (fun y => Ψν (1 - r * y)) X| *
        |∏ l, iteratedDeriv (cp.partSize l) x d| ≤ K₀ * S := by
    intro cp i hi
    have hik : i ≤ cp.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hkm : cp.length ≤ m := cp.length_le
    set k := cp.length with hk
    set q := k - i with hq
    -- product of the inner derivatives
    have hprod : |∏ l, iteratedDeriv (cp.partSize l) x d| ≤ ((m.factorial : ℝ) * X ^ 2) ^ k := by
      rw [Finset.abs_prod]
      calc ∏ l, |iteratedDeriv (cp.partSize l) x d|
          ≤ ∏ _l : Fin k, ((m.factorial : ℝ) * X ^ 2) := by
            gcongr with l
            rw [hxdef, abs_iteratedDeriv_inv_add (by linarith) (cp.partSize l), ← hXdef]
            have hp1 := cp.partSize_pos l
            have hpm := cp.partSize_le l
            apply mul_le_mul _ _ (by positivity) (by positivity)
            · exact_mod_cast Nat.factorial_le hpm
            · exact pow_le_pow_of_le_one hX0.le hX1 (by omega)
        _ = _ := by simp
    -- the polynomial factor
    have hpoly : |iteratedDeriv i (fun y => (-y) ^ ν) X| ≤ ((ν : ℝ) + 1) ^ m * X ^ (ν - i) := by
      have he : (fun y : ℝ => (-y) ^ ν) = fun y => (-1) ^ ν * y ^ ν := by
        funext y
        rw [neg_pow]
      rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_pow, abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_pow, abs_of_pos hX0]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (ν.descFactorial i : ℝ) ≤ (ν : ℝ) ^ i := by exact_mod_cast Nat.descFactorial_le_pow ν i
        _ ≤ ((ν : ℝ) + 1) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
        _ ≤ ((ν : ℝ) + 1) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
    -- the cutoff factor
    have hcut : |iteratedDeriv q (fun y => Ψν (1 - r * y)) X| ≤
        |r| ^ q * (Cs * (1 + (N : ℝ)) ^ (q + ν) * (max s 0) ^ (N - q - ν)) := by
      rw [iteratedDeriv_one_sub_mul hΨν' r q X, abs_mul, abs_pow, abs_neg, hΨν,
        iteratedDeriv_iteratedDeriv']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hb := hC (q + ν) N (by omega) (1 - r * X) v γ hv hv' hγ hγ'
      have hsr : 1 - r * X = s := by rw [hsdef]; ring
      rw [hsr, show N - (q + ν) = N - q - ν by omega] at hb
      rw [hsr]
      refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by positivity))
      exact Finset.single_le_sum (f := C) (fun t _ => hC0 t)
        (Finset.mem_range.mpr (by omega))
    have hqS : |r * X| ^ q * (max s 0) ^ (N - q - ν) ≤ S :=
      Finset.single_le_sum (f := fun q => |r * X| ^ q * (max s 0) ^ (N - q - ν))
        (fun q _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hchoose : (k.choose i : ℝ) ≤ 2 ^ m := by
      calc (k.choose i : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k i
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hkm
    have hfact : ((m.factorial : ℝ)) ^ k ≤ (m.factorial : ℝ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)) hkm
    have hXpow : X ^ (2 * k) * X ^ (ν - i) ≤ X ^ (2 * q + ν) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hX0.le hX1 (by omega)
    have hkey : X ^ (2 * q + ν) * |r| ^ q * (1 + (N : ℝ)) ^ (q + ν) ≤
        3 ^ (m + ν) * |r * X| ^ q := by
      have h1 : X ^ (2 * q + ν) * |r| ^ q * (1 + (N : ℝ)) ^ (q + ν) =
          |r * X| ^ q * (X * (1 + N)) ^ (q + ν) := by
        rw [abs_mul, abs_of_pos hX0, mul_pow, mul_pow]
        ring
      rw [h1, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (X * (1 + N)) ^ (q + ν) ≤ 3 ^ (q + ν) := pow_le_pow_left₀ (by positivity) hXN _
        _ ≤ 3 ^ (m + ν) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    calc (k.choose i : ℝ) * |iteratedDeriv i (fun y => (-y) ^ ν) X| *
          |iteratedDeriv q (fun y => Ψν (1 - r * y)) X| * |∏ l, iteratedDeriv (cp.partSize l) x d|
        ≤ 2 ^ m * (((ν : ℝ) + 1) ^ m * X ^ (ν - i)) *
          (|r| ^ q * (Cs * (1 + (N : ℝ)) ^ (q + ν) * (max s 0) ^ (N - q - ν))) *
          ((m.factorial : ℝ) * X ^ 2) ^ k := by gcongr
      _ = 2 ^ m * ((ν : ℝ) + 1) ^ m * Cs * (m.factorial : ℝ) ^ k *
          ((X ^ (2 * k) * X ^ (ν - i)) * |r| ^ q * (1 + (N : ℝ)) ^ (q + ν)) *
          (max s 0) ^ (N - q - ν) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 k]
        ring
      _ ≤ 2 ^ m * ((ν : ℝ) + 1) ^ m * Cs * (m.factorial : ℝ) ^ m *
          (X ^ (2 * q + ν) * |r| ^ q * (1 + (N : ℝ)) ^ (q + ν)) * (max s 0) ^ (N - q - ν) := by
        gcongr
      _ ≤ 2 ^ m * ((ν : ℝ) + 1) ^ m * Cs * (m.factorial : ℝ) ^ m *
          (3 ^ (m + ν) * |r * X| ^ q) * (max s 0) ^ (N - q - ν) := by gcongr
      _ = K₀ * (|r * X| ^ q * (max s 0) ^ (N - q - ν)) := by rw [hK₀]; ring
      _ ≤ K₀ * S := mul_le_mul_of_nonneg_left hqS hK₀0
  have hxd : x d = X := rfl
  have hLeib (k : ℕ) : iteratedDeriv k Ξ X = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i (fun y => (-y) ^ ν) X *
        iteratedDeriv (k - i) (fun y => Ψν (1 - r * y)) X := by
    have h1 : ContDiffAt ℝ k (fun y : ℝ => (-y) ^ ν) X :=
      (contDiff_id.neg.pow ν).contDiffAt
    have h2 : ContDiffAt ℝ k (fun y => Ψν (1 - r * y)) X :=
      ((hΨν'.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).of_le
        (by exact_mod_cast le_top)).contDiffAt
    exact iteratedDeriv_fun_mul h1 h2
  have hcard : ∀ cp : OrderedFinpartition m,
      |(∏ l, iteratedDeriv (cp.partSize l) x d) • iteratedDeriv cp.length Ξ (x d)| ≤
        (m + 1) * (K₀ * S) := by
    intro cp
    rw [hxd, hLeib, smul_eq_mul, abs_mul, mul_comm]
    calc _ ≤ (∑ i ∈ Finset.range (cp.length + 1), |(cp.length.choose i : ℝ) *
            iteratedDeriv i (fun y => (-y) ^ ν) X *
              iteratedDeriv (cp.length - i) (fun y => Ψν (1 - r * y)) X|) *
            |∏ l, iteratedDeriv (cp.partSize l) x d| :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ i ∈ Finset.range (cp.length + 1), |(cp.length.choose i : ℝ) *
            iteratedDeriv i (fun y => (-y) ^ ν) X *
              iteratedDeriv (cp.length - i) (fun y => Ψν (1 - r * y)) X| *
            |∏ l, iteratedDeriv (cp.partSize l) x d| := Finset.sum_mul _ _ _
      _ ≤ ∑ _i ∈ Finset.range (cp.length + 1), K₀ * S := Finset.sum_le_sum (hterm cp)
      _ = (cp.length + 1) * (K₀ * S) := by simp
      _ ≤ (m + 1) * (K₀ * S) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := cp.length_le
          have : (cp.length : ℝ) ≤ m := by exact_mod_cast this
          linarith
  calc _ ≤ ∑ cp : OrderedFinpartition m,
        |(∏ l, iteratedDeriv (cp.partSize l) x d) • iteratedDeriv cp.length Ξ (x d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _cp : OrderedFinpartition m, (m + 1) * (K₀ * S) := Finset.sum_le_sum fun cp _ => hcard cp
    _ = (Fintype.card (OrderedFinpartition m) : ℝ) * (m + 1) * K₀ * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ((Fintype.card (OrderedFinpartition m) : ℝ) * (m + 1) * K₀ + 1) * S := by
        nlinarith

private theorem one_add_pow_le (q : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ q ≤ 2 ^ q * (1 + s ^ q) := by
  rcases le_or_gt s 1 with h | h
  · calc (1 + s) ^ q ≤ 2 ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      _ ≤ 2 ^ q * (1 + s ^ q) := by
        have : 0 ≤ s ^ q := pow_nonneg hs q
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q]
  · calc (1 + s) ^ q ≤ (2 * s) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      _ = 2 ^ q * s ^ q := mul_pow _ _ _
      _ ≤ 2 ^ q * (1 + s ^ q) := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q]

private theorem sq_div_le_of_mem {ρ j ω : ℝ} (hj : 99 ^ 2 ≤ j) (hlo : -99 ≤ ω)
    (hhi : ω ≤ 2 * ρ * j) : ω ^ 2 / j ≤ 4 * ρ ^ 2 * j + 1 := by
  have hj0 : 0 < j := by linarith
  rw [div_le_iff₀ hj0]
  have h4 : 0 ≤ 4 * ρ ^ 2 * j * j := by positivity
  rcases le_or_gt 0 ω with h | h
  · nlinarith
  · have : ω ^ 2 ≤ 99 ^ 2 := by nlinarith
    nlinarith

/-- One monomial of the envelope against `e^{B_ρ j - 4ρ²j... }`. -/
private theorem envelope_term_le {ρ : ℝ} {j h q ν : ℕ} (hj : 99 ^ 2 ≤ j)
    (hh : (h : ℝ) ≤ ρ * j) (hqν : q + ν ≤ 99) (s : ℝ) :
    |1 - s| ^ q * (max s 0) ^ (j + 2 * h - q - ν) ≤
      2 ^ (q + 1) * Real.exp (4 * ρ ^ 2 * j + 1) * Real.exp (-((j : ℝ) * (1 - s))) := by
  have hj0 : (0 : ℝ) < j := by
    have : (99 ^ 2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hjr : (99 ^ 2 : ℝ) ≤ j := by exact_mod_cast hj
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, zero_pow (by omega), mul_zero]
    positivity
  · rw [max_eq_left hs.le]
    have hbound (n : ℕ) (hlo : (-99 : ℝ) ≤ (n : ℝ) - j) (hhi : (n : ℝ) - j ≤ 2 * ρ * j) :
        s ^ n ≤ Real.exp (4 * ρ ^ 2 * j + 1) * Real.exp (-((j : ℝ) * (1 - s))) := by
      refine (pow_le_exp_sq_mul_exp hs hj0 n).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (sq_div_le_of_mem hjr hlo hhi)
    have hq1 : |1 - s| ≤ 1 + s := by
      rw [abs_le]
      constructor <;> linarith
    have hn1 : (((j + 2 * h - q - ν : ℕ) : ℝ)) = j + 2 * h - q - ν := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hn2 : (((j + 2 * h - ν : ℕ) : ℝ)) = j + 2 * h - ν := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hqr : (q : ℝ) + ν ≤ 99 := by exact_mod_cast hqν
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    have hb1 := hbound (j + 2 * h - q - ν) (by rw [hn1]; linarith) (by rw [hn1]; linarith)
    have hb2 := hbound (j + 2 * h - ν) (by rw [hn2]; linarith) (by rw [hn2]; linarith)
    have hsplit : s ^ q * s ^ (j + 2 * h - q - ν) = s ^ (j + 2 * h - ν) := by
      rw [← pow_add]
      congr 1
      omega
    calc |1 - s| ^ q * s ^ (j + 2 * h - q - ν)
        ≤ (2 ^ q * (1 + s ^ q)) * s ^ (j + 2 * h - q - ν) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (pow_le_pow_left₀ (abs_nonneg _) hq1 q).trans (one_add_pow_le q hs.le)
      _ = 2 ^ q * (s ^ (j + 2 * h - q - ν) + s ^ (j + 2 * h - ν)) := by
          rw [← hsplit]
          ring
      _ ≤ 2 ^ q * (Real.exp (4 * ρ ^ 2 * j + 1) * Real.exp (-((j : ℝ) * (1 - s))) +
            Real.exp (4 * ρ ^ 2 * j + 1) * Real.exp (-((j : ℝ) * (1 - s)))) := by gcongr
      _ = _ := by ring

/-- Fix `M > 0`, `0 < ρ ≤ ϱ` and `a, b, ν ∈ ℕ` with `a + b + ν ≤ 99`. There is a constant
`C = C_{M,ρ,a,b,ν}` (independent of the form `f`, which enters only through `J₀(f)`) such that
for all `j ≥ J₀(f)`, real `d` with `|d| ≤ M` and `4j/5 ≤ j + d ≤ 5j/4`, `4/5 ≤ γ ≤ 5/4`,
`0 < v ≤ 1/2` and every real `r`,
`|∂_d^a ∂_γ^b ∂_r^ν F_{0;ρ,j,d,γ,v}(r)| ≤ C e^{B_ρ j} e^{-j r/(j+d)}`. -/
theorem iteratedDeriv_preGammaDetector_le {M : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction) (a b ν : ℕ) (habν : a + b + ν ≤ 99) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HolomorphicNewform) (j : ℕ), initialDerivativeOrder f ≤ j →
      ∀ d γ v r : ℝ, |d| ≤ M → 4 * (j : ℝ) / 5 ≤ j + d → (j : ℝ) + d ≤ 5 * (j : ℝ) / 4 →
        4 / 5 ≤ γ → γ ≤ 5 / 4 → 0 < v → v ≤ 1 / 2 →
          ‖iteratedDeriv a (fun d' : ℝ => iteratedDeriv b (fun γ' : ℝ =>
              iteratedDeriv ν (fun r' : ℝ => preGammaDetector ρ j d' γ' v r') r) γ) d‖ ≤
            C * Real.exp (envelopeCost ρ * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d))) := by
  choose Cb hCb0 hCb using fun i : ℕ =>
    sum_norm_iteratedDeriv_detectorMonomialCoeff_le i hρ hρϱ
  choose K hK0 hK using fun m : ℕ => abs_iteratedDeriv_envelope_le b ν m
  set C : ℝ := ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * Cb i *
    (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1))) + 1 with hCdef
  have hC0 : 0 < C := by
    have : 0 ≤ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * Cb i *
        (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1))) :=
      Finset.sum_nonneg fun i _ => by
        have := hCb0 i
        have := hK0 (a - i)
        positivity
    linarith
  refine ⟨C, hC0, ?_⟩
  intro f j hj d γ v r hd hA1 hA2 hγ hγ' hv hv'
  have hj40 : 2 ^ 40 ≤ j := le_trans (by simp [initialDerivativeOrder]) hj
  have hjr : (2 ^ 40 : ℝ) ≤ j := by exact_mod_cast hj40
  have hj0 : (0 : ℝ) < j := by linarith
  set H := degreeCutoff ρ j with hHdef
  have hHρ : (H : ℝ) ≤ ρ * j := Nat.floor_le (by positivity)
  have hρ2 : ρ ≤ 1 / 2 := hρϱ.trans (by norm_num [orderFraction])
  set A : ℝ := (j : ℝ) + d with hAdef
  have hA0 : 0 < A := by linarith
  set X : ℝ := A⁻¹ with hXdef
  set E : ℝ := Real.exp (4 * ρ ^ 2 * j + 1) * Real.exp (-((j : ℝ) * (1 - (1 - X * r))))
    with hEdef
  have hγ0 : 0 < γ := by linarith
  -- the inner derivatives in closed form
  set Λ : ℕ → ℝ → ℝ := fun h d' => (-((j : ℝ) + d')⁻¹) ^ ν *
    iteratedDeriv ν (cutoffPartial v γ b (j + 2 * h)) (1 - ((j : ℝ) + d')⁻¹ * r) with hΛdef
  have hfun : (fun d' : ℝ => iteratedDeriv b (fun γ' : ℝ =>
      iteratedDeriv ν (fun r' : ℝ => preGammaDetector ρ j d' γ' v r') r) γ) =
      fun d' : ℝ => ∑ h ∈ Finset.range (H + 1), detectorMonomialCoeff ρ j h (d' : ℂ) *
        ((Λ h d' : ℝ) : ℂ) := by
    funext d'
    exact iteratedDeriv_gamma_r_preGammaDetector ρ j hγ0 hv b ν r
  have hΛc (h : ℕ) : ContDiffAt ℝ a (Λ h) d := by
    have hΨ := contDiff_cutoffPartial hv hγ0 b (j + 2 * h)
    have hΨν : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv ν (cutoffPartial v γ b (j + 2 * h))) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv ν hΨ
    have hinv : ContDiffAt ℝ a (fun d' : ℝ => ((j : ℝ) + d')⁻¹) d :=
      (contDiffAt_const.add contDiffAt_id).inv hA0.ne'
    exact (hinv.neg.pow ν).mul (((hΨν.of_le (by exact_mod_cast le_top)).contDiffAt).comp d
      (contDiffAt_const.sub (hinv.mul contDiffAt_const)))
  have hbc (h : ℕ) : ContDiffAt ℝ a (fun d' : ℝ => detectorMonomialCoeff ρ j h (d' : ℂ)) d :=
    (((contDiff_detectorMonomialCoeff ρ j h).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff).contDiffAt
  have hΛc' (h : ℕ) : ContDiffAt ℝ a (fun d' : ℝ => ((Λ h d' : ℝ) : ℂ)) d :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp d (hΛc h)
  rw [hfun, iteratedDeriv_fun_sum (fun h _ => (hbc h).mul (hΛc' h))]
  have hterm (h : ℕ) : iteratedDeriv a (fun d' : ℝ => detectorMonomialCoeff ρ j h (d' : ℂ) *
      ((Λ h d' : ℝ) : ℂ)) d = ∑ i ∈ Finset.range (a + 1), (a.choose i : ℂ) *
        iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ) *
          ((iteratedDeriv (a - i) (Λ h) d : ℝ) : ℂ) := by
    rw [iteratedDeriv_fun_mul (hbc h) (hΛc' h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [congrFun (iteratedDeriv_comp_ofReal (fun n => contDiff_detectorMonomialCoeff ρ j h) i) d,
      Mellin.iteratedDeriv_ofReal ((hΛc h).of_le (by exact_mod_cast Nat.sub_le a i))]
  simp only [hterm]
  rw [Finset.sum_comm]
  -- the bound for one `Λ_h` derivative
  have hΛb (h : ℕ) (hh : h ∈ Finset.range (H + 1)) (m : ℕ) (hm : m ≤ a) :
      |iteratedDeriv m (Λ h) d| ≤ K m * ((m + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1)) *
        (Real.exp (4 * ρ ^ 2 * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d)))) := by
    have hhH : h ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hhr : (h : ℝ) ≤ ρ * j := (Nat.cast_le.mpr hhH).trans hHρ
    have hN : m + ν < j + 2 * h := by
      have : m + ν ≤ 99 := by omega
      have : 99 < j := lt_of_lt_of_le (by norm_num) hj40
      omega
    have h1 : 1 ≤ (j : ℝ) + d := by linarith
    have h3 : 1 + ((j + 2 * h : ℕ) : ℝ) ≤ 3 * ((j : ℝ) + d) := by
      push_cast
      nlinarith
    have hb := hK m (j + 2 * h) hN (j : ℝ) d r v γ h1 h3 hv hv' hγ hγ'
    refine hb.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hK0 m).le
    have hq (q : ℕ) (hq : q ∈ Finset.range (m + 1)) :
        |r * ((j : ℝ) + d)⁻¹| ^ q * (max (1 - ((j : ℝ) + d)⁻¹ * r) 0) ^ (j + 2 * h - q - ν) ≤
          2 ^ (a + 1) * Real.exp 1 *
            (Real.exp (4 * ρ ^ 2 * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d)))) := by
      have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have ht := envelope_term_le (ρ := ρ) (j := j) (h := h) (q := q) (ν := ν)
        (le_trans (by norm_num) hj40) hhr (by omega) (1 - ((j : ℝ) + d)⁻¹ * r)
      have he1 : |1 - (1 - ((j : ℝ) + d)⁻¹ * r)| = |r * ((j : ℝ) + d)⁻¹| := by
        rw [sub_sub_cancel, mul_comm]
      have he2 : -((j : ℝ) * (1 - (1 - ((j : ℝ) + d)⁻¹ * r))) = -((j : ℝ) * r / ((j : ℝ) + d)) := by
        field_simp
        ring
      rw [he1, he2] at ht
      refine ht.trans ?_
      rw [Real.exp_add]
      have h2q : (2 : ℝ) ^ (q + 1) ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hp : 0 ≤ Real.exp (4 * ρ ^ 2 * j) * Real.exp 1 *
          Real.exp (-((j : ℝ) * r / ((j : ℝ) + d))) := by positivity
      nlinarith
    calc _ ≤ ∑ _q ∈ Finset.range (m + 1), 2 ^ (a + 1) * Real.exp 1 *
          (Real.exp (4 * ρ ^ 2 * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d)))) :=
        Finset.sum_le_sum hq
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  set G : ℝ := Real.exp (4 * ρ ^ 2 * j) * Real.exp (-((j : ℝ) * r / ((j : ℝ) + d))) with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hdM : ‖(d : ℂ)‖ ≤ M := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hd
  have hrow (i : ℕ) (hi : i ∈ Finset.range (a + 1)) :
      ‖∑ h ∈ Finset.range (H + 1), (a.choose i : ℂ) *
        iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ) *
          ((iteratedDeriv (a - i) (Λ h) d : ℝ) : ℂ)‖ ≤
        (a.choose i : ℝ) * Cb i * (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1))) *
          (Real.exp (coefficientCost ρ * j) * G) := by
    have hia : a - i ≤ a := Nat.sub_le a i
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h ∈ Finset.range (H + 1), ‖(a.choose i : ℂ) *
          iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ) *
            ((iteratedDeriv (a - i) (Λ h) d : ℝ) : ℂ)‖
        ≤ ∑ h ∈ Finset.range (H + 1), (a.choose i : ℝ) *
            ‖iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ)‖ *
              (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1)) * G) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hΛb h hh (a - i) hia) (by positivity)
      _ = (a.choose i : ℝ) * (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1)) * G) *
            ∑ h ∈ Finset.range (H + 1),
              ‖iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          ring
      _ ≤ (a.choose i : ℝ) * (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1)) * G) *
            (Cb i * Real.exp (coefficientCost ρ * j)) := by
          apply mul_le_mul_of_nonneg_left (hCb i j (d : ℂ) hdM)
          have := (hK0 (a - i)).le
          positivity
      _ = _ := by ring
  have hcost : Real.exp (envelopeCost ρ * j) = Real.exp (coefficientCost ρ * j) *
      Real.exp (4 * ρ ^ 2 * j) := by
    rw [← Real.exp_add, envelopeCost]
    congr 1
    ring
  calc _ ≤ ∑ i ∈ Finset.range (a + 1), ‖∑ h ∈ Finset.range (H + 1), (a.choose i : ℂ) *
        iteratedDeriv i (detectorMonomialCoeff ρ j h) (d : ℂ) *
          ((iteratedDeriv (a - i) (Λ h) d : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * Cb i *
          (K (a - i) * ((a - i + 1 : ℕ) * (2 ^ (a + 1) * Real.exp 1))) *
          (Real.exp (coefficientCost ρ * j) * G) := Finset.sum_le_sum hrow
    _ = (C - 1) * (Real.exp (coefficientCost ρ * j) * G) := by
        rw [hCdef, add_sub_cancel_right, Finset.sum_mul]
    _ ≤ C * (Real.exp (coefficientCost ρ * j) * G) := by
        have : 0 ≤ Real.exp (coefficientCost ρ * j) * G := by positivity
        nlinarith
    _ = _ := by
        rw [hcost, hGdef]
        ring

end AnalyticRankExpDecay

end
