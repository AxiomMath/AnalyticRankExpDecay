module

public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Detector.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.TypeStar

/-!
# A proportional-order derivative kernel

Elementary properties of the kernel built from the generating function
`exp (j ℬ_ker(u) + d 𝒞_ker(u))`, where `𝒞_ker(u) = √(1 + u) - 1` is the root correction and
`ℬ_ker` the quadratic correction. We compute the derivatives of both corrections on the disk
`‖u‖ ≤ 1/2` and bound `ℬ_ker` by integrating its derivative along a segment, expand the parameter
polynomial `P^♯_{ρ,j,d}` into monomials `s^{j+2a}`, bound the range of monomial degrees, and
bound the mixed derivatives of the detector cutoff times a monomial uniformly in the degree. The
file also records two general facts used throughout `DerivativeKernel`: iterated partial
derivatives of a smooth function of two real variables are smooth, and the Fourier transform of
any function is continuous.

## Main results

* `norm_quadraticCorrection_le`: `‖ℬ_ker(u)‖ ≤ ‖u‖² / 2` for `‖u‖ ≤ 1/2`.
* `parameterDetectorPolynomial_eq_sum`: the monomial expansion of `P^♯_{ρ,j,d}`.
* `cast_add_two_mul_degreeCutoff_le`: `j + 2 H_ρ(j) ≤ (1 + 2ρ) j < L / 16`.
* `exists_norm_iteratedDeriv_detectorCutoff_mul_pow_le`: the mixed derivatives of
  `ρ_cut(2s/(vγ) - 1) s^N` are `≪_{k,ℓ} (1 + N)^k s^{N-k}`.
* `contDiffOn_iteratedDeriv_partialFst`, `contDiffOn_iteratedDeriv_partialSnd`: smoothness of
  iterated partial derivatives.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.2 (coefficient growth and
  averaging derivatives) and §11.4 (global envelope, including all cutoff and parameter
  derivatives).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Finset

open scoped Topology ContDiff

/-! #### The quadratic correction bound -/

private theorem halfPower_re_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [one_div, Complex.cpow_inv_two_re]
  positivity

private theorem norm_rootCorrection_le_norm (u : ℂ) : ‖rootCorrection u‖ ≤ ‖u‖ := by
  have hs : ((1 + u) ^ (1 / 2 : ℂ)) ^ 2 = 1 + u := by
    simpa only [one_div, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow (1 + u) (n := 2)
        (by norm_num)
  have hre := halfPower_re_nonneg (1 + u)
  have hn : 1 ≤ ‖(1 + u) ^ (1 / 2 : ℂ) + 1‖ := by
    have hh := Complex.re_le_norm ((1 + u) ^ (1 / 2 : ℂ) + 1)
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith
  have he : rootCorrection u * ((1 + u) ^ (1 / 2 : ℂ) + 1) = u := by
    dsimp [rootCorrection]
    linear_combination hs
  calc
    ‖rootCorrection u‖ ≤ ‖rootCorrection u‖ * ‖(1 + u) ^ (1 / 2 : ℂ) + 1‖ := by
      nlinarith [norm_nonneg (rootCorrection u)]
    _ = ‖u‖ := by rw [← norm_mul, he]

private theorem quadraticCorrection_deriv_bound {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖rootCorrection u / (2 * (1 + u))‖ ≤ ‖u‖ := by
  have hn : 1 ≤ 2 * ‖1 + u‖ := by
    have hh := norm_sub_le (1 + u) u
    simp only [add_sub_cancel_right, norm_one] at hh
    linarith
  rw [norm_div, norm_mul]
  norm_num only [Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) hn).trans (norm_rootCorrection_le_norm u)

/-- For `|u| ≤ 1/2`, `|ℬ_ker(u)| ≤ |u|² / 2`. -/
theorem norm_quadraticCorrection_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖quadraticCorrection u‖ ≤ ‖u‖ ^ 2 / 2 := by
  have htu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.1, ht.2]
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 + (t : ℂ) * u).re :=
    one_add_re_pos_of_norm_le_half (htu t ht)
  let g : ℝ → ℂ := fun t => rootCorrection ((t : ℂ) * u) / (2 * (1 + (t : ℂ) * u)) * u
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => quadraticCorrection ((t : ℂ) * u)) (g t) t := by
    convert! ((hasDerivAt_quadraticCorrection (hpos t ht)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal using 1
    simp only [g, one_mul]
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => rootCorrection ((t : ℂ) * u)) t := by
      convert! ((hasDerivAt_rootCorrection (hpos t ht)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal.continuousAt using 1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul_const
    apply hc.div
    · fun_prop
    · exact mul_ne_zero (by norm_num) (by
        intro h
        have hh := hpos t ht
        simp [h] at hh)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t ht => hd t (by simpa using ht))
    (ContinuousOn.intervalIntegrable (by simpa using hg))
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖g t‖ ≤ t * ‖u‖ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (quadraticCorrection_deriv_bound (htu t ⟨ht.1.le, ht.2⟩)) (norm_nonneg u)
    dsimp only [g]
    rw [norm_mul]
    apply hh.trans_eq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (by norm_num : (0 : ℝ) ≤ 1) (Filter.Eventually.of_forall hb)
    ((continuous_id.mul_const (‖u‖ ^ 2)).intervalIntegrable 0 1)
  rw [hi] at hnorm
  have hqc0 : quadraticCorrection 0 = 0 := by
    unfold quadraticCorrection rootCorrection
    simp
  have hnorm' : ‖quadraticCorrection u‖ ≤ (∫ t in (0 : ℝ)..1, t * ‖u‖ ^ 2) := by
    simpa [hqc0] using hnorm
  have hint : (∫ t in (0 : ℝ)..1, t * ‖u‖ ^ 2) = ‖u‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hid : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
      rw [integral_id]
      norm_num
    rw [hid]
    ring
  simpa [hint] using hnorm'

/-! #### The monomial expansion of the parameter polynomial -/

private theorem binomial_monomial_expansion (H j : ℕ) (q : ℕ → ℂ) (s : ℂ) :
    s ^ j * (∑ h ∈ range (H + 1), q h * (s ^ 2 - 1) ^ h) =
      ∑ a ∈ range (H + 1), (∑ h ∈ Ico a (H + 1),
        (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * q h) * s ^ (j + 2 * a) := by
  symm
  simp only [sum_mul]
  rw [← Nat.Ico_zero_eq_range (H + 1), Finset.sum_Ico_Ico_comm,
    Nat.Ico_zero_eq_range, mul_sum]
  apply sum_congr rfl
  intro h hh
  rw [Nat.Ico_zero_eq_range]
  calc
    _ = s ^ j * (q h * ∑ a ∈ range (h + 1),
        (s ^ 2) ^ a * (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [pow_add, pow_mul]
      ring
    _ = _ := by rw [← add_pow]; congr 2

private theorem detectorMonomialCoeff_eq_Ico (ρ : ℝ) (j a : ℕ) (d : ℂ) :
    detectorMonomialCoeff ρ j a d =
      ∑ h ∈ Ico a (degreeCutoff ρ j + 1),
        (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * detectorTaylorCoeff j h d := by
  unfold detectorMonomialCoeff
  rw [show Finset.Icc a (degreeCutoff ρ j) = Finset.Ico a (degreeCutoff ρ j + 1) by
    ext h
    simp [Finset.mem_Icc, Finset.mem_Ico]]

/-- For every complex `s, d` (and every `ρ`, `j`),
`P^♯_{ρ,j,d}(s) = ∑_{a=0}^{H_ρ(j)} b_a(j,d) s^{j+2a}`. -/
theorem parameterDetectorPolynomial_eq_sum (ρ : ℝ) (j : ℕ) (d s : ℂ) :
    parameterDetectorPolynomial ρ j d s =
      ∑ a ∈ range (degreeCutoff ρ j + 1),
        detectorMonomialCoeff ρ j a d * s ^ (j + 2 * a) := by
  rw [parameterDetectorPolynomial, detectorTaylorPolynomial]
  rw [binomial_monomial_expansion]
  simp_rw [detectorMonomialCoeff_eq_Ico]

/-! #### The degree range -/

private theorem degreeCutoff_le {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    (degreeCutoff ρ j : ℝ) ≤ ρ * j :=
  Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg j))

/-- For `D > 1`, `J₀ ≤ j ≤ L / 32` (`L = log D`, `J₀ = J₀(f)`) and `0 < ρ ≤ ϱ`,
`j + 2 H_ρ(j) ≤ (1 + 2ρ) j < L / 16`. -/
theorem cast_add_two_mul_degreeCutoff_le {D ρ : ℝ} {j : ℕ} (hD : 1 < D)
    (hjL : (j : ℝ) ≤ logScale D / 32)
    (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ((j + 2 * degreeCutoff ρ j : ℕ) : ℝ) ≤ (1 + 2 * ρ) * j ∧
      (1 + 2 * ρ) * (j : ℝ) < logScale D / 16 := by
  have hf := degreeCutoff_le hρ.le j
  have hsmall : ρ < 1 / 2 := by
    have : orderFraction < 1 / 2 := by norm_num [orderFraction]
    exact hρϱ.trans_lt this
  have hlog : 0 < logScale D := by simpa [logScale] using Real.log_pos hD
  constructor
  · push_cast
    nlinarith
  · calc
      (1 + 2 * ρ) * (j : ℝ) ≤ (1 + 2 * ρ) * (logScale D / 32) :=
        mul_le_mul_of_nonneg_left hjL (by positivity)
      _ < logScale D / 16 := by
        rw [logScale]
        have hlogD : 0 < Real.log D := by simpa [logScale] using hlog
        have hδ : 1 + 2 * ρ < (2 : ℝ) := by nlinarith
        have hpos32 : (0 : ℝ) < Real.log D / 32 := div_pos hlogD (by norm_num)
        calc
          (1 + 2 * ρ) * (Real.log D / 32) < 2 * (Real.log D / 32) :=
            mul_lt_mul_of_pos_right hδ hpos32
          _ = Real.log D / 16 := by ring

/-! #### Uniform derivative bounds through the detector cutoff -/

/-- The iterated partial derivatives in the second variable of a smooth function of two real
variables are smooth. -/
theorem contDiffOn_iteratedDeriv_partialSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (r : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => iteratedDeriv r (fun y => F (p.1, y)) p.2) U := by
  induction r with
  | zero => simpa using hF
  | succ r ih =>
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ
        (fun q : ℝ × ℝ => iteratedDeriv r (fun y => F (q.1, y)) q.2) p (0, 1)) U :=
      (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    apply hd.congr
    intro p hp
    have hh := ((ih.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa only [iteratedDeriv_succ, Function.comp_def] using (hh.comp_hasDerivAt p.2 hc).deriv

/-- The iterated partial derivatives in the first variable of a smooth function of two real
variables are smooth. -/
theorem contDiffOn_iteratedDeriv_partialFst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hU : IsOpen U) (r : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => iteratedDeriv r (fun y => F (y, p.2)) p.1) U := by
  induction r with
  | zero => simpa using hF
  | succ r ih =>
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ
        (fun q : ℝ × ℝ => iteratedDeriv r (fun y => F (y, q.2)) q.1) p (1, 0)) U :=
      (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    apply hd.congr
    intro p hp
    have hh := ((ih.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun y : ℝ => (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa only [iteratedDeriv_succ, Function.comp_def] using (hh.comp_hasDerivAt p.1 hc).deriv

private noncomputable def normalizedDetectorCutoff (t γ : ℝ) : ℝ :=
  detectorCutoff (2 * t / γ - 1)

private theorem normalizedDetectorCutoff_mixed_contDiffOn (k ℓ : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv k (fun t =>
        iteratedDeriv ℓ (normalizedDetectorCutoff t) p.2) p.1) {p : ℝ × ℝ | 0 < p.2} := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => normalizedDetectorCutoff p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
    unfold normalizedDetectorCutoff
    apply detectorCutoff_contDiff.comp_contDiffOn
    exact ((contDiffOn_const.mul contDiffOn_fst).div contDiffOn_snd (fun p hp => ne_of_gt hp)).sub
      contDiffOn_const
  have hs : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_Ioi.preimage continuous_snd
  exact contDiffOn_iteratedDeriv_partialFst (contDiffOn_iteratedDeriv_partialSnd hf hs ℓ) hs k

private theorem normalizedDetectorCutoff_mixed_compact_bound (k ℓ : ℕ) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 2, ∀ γ ∈ Icc (4 / 5 : ℝ) (5 / 4),
      |iteratedDeriv k (fun u => iteratedDeriv ℓ (normalizedDetectorCutoff u) γ) t| ≤ C := by
  have hc := (normalizedDetectorCutoff_mixed_contDiffOn k ℓ).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact ((Icc (0 : ℝ) 2) ×ˢ (Icc (4 / 5 : ℝ) (5 / 4)))).exists_bound_of_continuousOn
    (hc.mono (by intro p hp; have := hp.2.1; dsimp; linarith))
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro t ht γ hγ
  have hh := hC (t, γ) ⟨ht, hγ⟩
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (by linarith [le_max_left C 0])

private theorem eventuallyEq_mixed_scalar_derivatives {F G : ℝ × ℝ → ℝ} {d r : ℝ}
    (h : F =ᶠ[𝓝 (d, r)] G) (a ν : ℕ) :
    iteratedDeriv a (fun e => iteratedDeriv ν (fun t => F (e, t)) r) d =
      iteratedDeriv a (fun e => iteratedDeriv ν (fun t => G (e, t)) r) d := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [hs] with e he
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [ht] with u hu
  exact hst (show (e, u) ∈ s ×ˢ t from ⟨he, hu⟩)

private theorem normalizedDetectorCutoff_mixed_zero {t γ : ℝ} (ht : 2 ≤ t)
    (hγ : γ ∈ Icc (4 / 5 : ℝ) (5 / 4)) {k ℓ : ℕ} (hkℓ : 0 < k + ℓ) :
    iteratedDeriv k (fun u => iteratedDeriv ℓ (normalizedDetectorCutoff u) γ) t = 0 := by
  have hγp : 0 < γ := by linarith [hγ.1]
  have hc : ContinuousAt (fun p : ℝ × ℝ => 2 * p.1 / p.2 - 1) (t, γ) :=
    ((continuousAt_const.mul continuousAt_fst).div continuousAt_snd hγp.ne').sub continuousAt_const
  have hgt : 1 < 2 * t / γ - 1 := by
    have hh := (lt_div_iff₀ hγp).mpr (by linarith [hγ.2] : 2 * γ < 2 * t)
    linarith
  have he : (fun p : ℝ × ℝ => normalizedDetectorCutoff p.1 p.2) =ᶠ[𝓝 (t, γ)] (fun _ => 1) := by
    filter_upwards [hc.eventually (lt_mem_nhds hgt)] with p hp
    exact detectorCutoff_eq_one hp.le
  rw [eventuallyEq_mixed_scalar_derivatives he k ℓ]
  rcases ℓ with _ | ℓ
  · have hk : k ≠ 0 := by omega
    simp [iteratedDeriv_const, hk]
  · simp [iteratedDeriv_const]

private theorem normalizedDetectorCutoff_mixed_weighted_bound (k ℓ : ℕ) :
    ∃ C > 0, ∀ t > 0, ∀ γ ∈ Icc (4 / 5 : ℝ) (5 / 4),
      t ^ k * |iteratedDeriv k (fun u => iteratedDeriv ℓ (normalizedDetectorCutoff u) γ) t| ≤
        C := by
  obtain ⟨C, hC, hb⟩ := normalizedDetectorCutoff_mixed_compact_bound k ℓ
  refine ⟨2 ^ k * C + 1, by positivity, ?_⟩
  intro t ht γ hγ
  by_cases ht' : t ≤ 2
  · have hh := mul_le_mul (pow_le_pow_left₀ ht.le ht' k) (hb t ⟨ht.le, ht'⟩ γ hγ)
      (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 ^ k)
    linarith
  · by_cases hkl : 0 < k + ℓ
    · rw [normalizedDetectorCutoff_mixed_zero (by linarith) hγ hkl, abs_zero, mul_zero]
      positivity
    · have hk : k = 0 := by omega
      have hl : ℓ = 0 := by omega
      subst k; subst ℓ
      simp only [pow_zero, iteratedDeriv_zero, one_mul]
      have hh := detectorCutoff_mem_Icc (2 * t / γ - 1)
      change |detectorCutoff (2 * t / γ - 1)| ≤ _
      rw [abs_of_nonneg hh.1]
      linarith [hh.2]

private theorem normalizedDetectorCutoff_partial_contDiff (ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => iteratedDeriv ℓ (normalizedDetectorCutoff u) γ) := by
  have hh := normalizedDetectorCutoff_mixed_contDiffOn 0 ℓ
  simp only [iteratedDeriv_zero] at hh
  rw [contDiff_iff_contDiffAt]
  intro u
  have hs : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_Ioi.preimage continuous_snd
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => iteratedDeriv ℓ (normalizedDetectorCutoff p.1) p.2) (u, γ) :=
    hh.contDiffAt (hs.mem_nhds hγ)
  exact hc.comp u (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, γ)) u from
    contDiffAt_id.prodMk contDiffAt_const)

private theorem detectorCutoff_partial_contDiff (ℓ : ℕ) (v : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => iteratedDeriv ℓ (fun g => detectorCutoff (2 * s / (v * g) - 1))
        γ) := by
  have he : (fun s => iteratedDeriv ℓ (fun g => detectorCutoff (2 * s / (v * g) - 1)) γ) =
      (fun s => iteratedDeriv ℓ (normalizedDetectorCutoff (v⁻¹ * s)) γ) := by
    funext s
    congr 2
    funext g
    unfold normalizedDetectorCutoff
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  exact (normalizedDetectorCutoff_partial_contDiff ℓ hγ).comp (contDiff_const.mul contDiff_id)

private theorem detectorCutoff_mixed_weighted_bound (k ℓ : ℕ) :
    ∃ C > 0, ∀ s > 0, ∀ v > 0, ∀ γ ∈ Icc (4 / 5 : ℝ) (5 / 4),
      s ^ k * |iteratedDeriv k (fun u => iteratedDeriv ℓ
        (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ) s| ≤ C := by
  obtain ⟨C, hC, hb⟩ := normalizedDetectorCutoff_mixed_weighted_bound k ℓ
  refine ⟨C, hC, ?_⟩
  intro s hs v hv γ hγ
  have hγp : 0 < γ := by linarith [hγ.1]
  have he : (fun u => iteratedDeriv ℓ (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ) =
      (fun u => iteratedDeriv ℓ (normalizedDetectorCutoff (v⁻¹ * u)) γ) := by
    funext u
    congr 2
    funext g
    unfold normalizedDetectorCutoff
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, iteratedDeriv_comp_const_mul (n := k)
    ((normalizedDetectorCutoff_partial_contDiff ℓ hγp).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))]
  simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hv]
  have hh := hb (v⁻¹ * s) (by positivity) γ hγ
  convert! hh using 1
  rw [mul_pow]
  ring

private theorem detectorCutoff_monomial_derivatives (k ℓ : ℕ) :
    ∃ C > 0, ∀ N : ℕ, k ≤ N → ∀ s > 0, ∀ v > 0, ∀ γ ∈ Icc (4 / 5 : ℝ) (5 / 4),
      |iteratedDeriv k (fun u => iteratedDeriv ℓ
        (fun g => detectorCutoff (2 * u / (v * g) - 1) * u ^ N) γ) s| ≤
          C * (1 + (N : ℝ)) ^ k * s ^ (N - k) := by
  choose C hC hb using (fun i : ℕ => detectorCutoff_mixed_weighted_bound i ℓ)
  refine ⟨∑ i ∈ range (k + 1), (k.choose i : ℝ) * C i, ?_, ?_⟩
  · apply sum_pos'
    · intro i hi
      exact mul_nonneg (Nat.cast_nonneg _) (hC i).le
    · refine ⟨0, by simp, ?_⟩
      simpa using hC 0
  intro N hNk s hs v hv γ hγ
  have hγp : 0 < γ := by linarith [hγ.1]
  have hf : ContDiffAt ℝ k (fun u => iteratedDeriv ℓ
      (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ) s :=
    ((detectorCutoff_partial_contDiff ℓ v hγp).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt
  have he : (fun u => iteratedDeriv ℓ (fun g => detectorCutoff (2 * u / (v * g) - 1) * u ^ N) γ) =
      (fun u => iteratedDeriv ℓ (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ * u ^ N) := by
    funext u
    exact iteratedDeriv_mul_const_field _ _
  have hg : ContDiffAt ℝ k (fun u : ℝ => u ^ N) s := contDiffAt_id.pow N
  rw [he, iteratedDeriv_fun_mul hf hg]
  simp only [iteratedDeriv_pow]
  calc
    _ ≤ ∑ i ∈ range (k + 1), |(k.choose i : ℝ) *
        iteratedDeriv i (fun u => iteratedDeriv ℓ
            (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ) s *
        ((N.descFactorial (k - i) : ℝ) * s ^ (N - (k - i)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) * C i * (1 + (N : ℝ)) ^ k * s ^ (N - k) := by
      apply sum_le_sum
      intro i hi
      have hik : i ≤ k := by simpa using (Nat.le_of_lt_succ (mem_range.mp hi))
      have hexp : N - (k - i) = i + (N - k) := by omega
      have hdesc : (N.descFactorial (k - i) : ℝ) ≤ (1 + (N : ℝ)) ^ k := by
        have hh : (N.descFactorial (k - i) : ℝ) ≤ (N : ℝ) ^ (k - i) := by
          exact_mod_cast Nat.descFactorial_le_pow N (k - i)
        exact hh.trans ((pow_le_pow_left₀ (by positivity) (by linarith : (N : ℝ) ≤ 1 + N) _).trans
          (pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ 1 + (N : ℝ)) (Nat.sub_le k i)))
      simp only [abs_mul, Nat.abs_cast, abs_pow, abs_of_pos hs]
      rw [hexp, pow_add]
      calc
        _ = (k.choose i : ℝ) * (s ^ i * |iteratedDeriv i
            (fun u => iteratedDeriv ℓ (fun g => detectorCutoff (2 * u / (v * g) - 1)) γ) s|) *
            (N.descFactorial (k - i) : ℝ) * s ^ (N - k) := by ring
        _ ≤ (k.choose i : ℝ) * C i * (1 + (N : ℝ)) ^ k * s ^ (N - k) := by
          have hCi : 0 ≤ C i := (hC i).le
          gcongr
          exact hb i s hs v hv γ hγ
    _ = _ := by rw [sum_mul, sum_mul]

/-- For fixed integers `k, ℓ ≥ 0` there is `C_{k,ℓ}` (depending only on `k, ℓ`) such that for all
`N ≥ k`, `s > 0`, `0 < v ≤ 1/2` and `4/5 ≤ γ ≤ 5/4`,
`|∂_s^k ∂_γ^ℓ {ρ_cut(2s/(vγ) - 1) s^N}| ≤ C_{k,ℓ} (1 + N)^k s^{N-k}`.
The mixed derivative is the `k`-th derivative in `s` of the `ℓ`-th derivative in `γ`. -/
theorem exists_norm_iteratedDeriv_detectorCutoff_mul_pow_le (k ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), k ≤ N → ∀ s : ℝ, 0 < s → ∀ v : ℝ, 0 < v → v ≤ 1 / 2 →
      ∀ γ : ℝ, 4 / 5 ≤ γ → γ ≤ 5 / 4 →
        ‖iteratedDeriv k
            (fun s' : ℝ => iteratedDeriv ℓ
              (fun γ' : ℝ => detectorCutoff (2 * s' / (v * γ') - 1) * s' ^ N) γ) s‖ ≤
          C * (1 + (N : ℝ)) ^ k * s ^ (N - k) := by
  rcases detectorCutoff_monomial_derivatives k ℓ with ⟨C, hCpos, hb⟩
  refine ⟨C, le_of_lt hCpos, ?_⟩
  intro N hNk s hs v hv hvl γ hγ1 hγ2
  simpa [Real.norm_eq_abs] using hb N hNk s hs v hv γ ⟨hγ1, hγ2⟩

end AnalyticRankExpDecay

end
