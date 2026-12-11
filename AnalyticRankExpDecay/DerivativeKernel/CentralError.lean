module

public import AnalyticRankExpDecay.Detector.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.Liouville

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.DerivativeKernel.FirstEstimates
import AnalyticRankExpDecay.DerivativeKernel.TaylorCoefficients
import AnalyticRankExpDecay.Detector.TransferLift
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Holomorphy of the coefficients and the central error

The monomial coefficients `b_a(j, ·)` are entire in the displacement, so their real derivatives
along the real axis are complex derivatives; this bounds the envelope
`∑_a U_{a,b}(D, j) ≪_{f,b,ρ} e^{a_ρ j}` of their `y`-derivatives. The central error
`H(δ, z) = P^♯_{ρ,j,δ}(1 - z/(j+δ)) - e^{-z}` is holomorphic in `z`; on the real line near the
centre it is the pre-gamma error, and Cauchy's estimate bounds its `z`-derivatives there.

## Main results

* `contDiff_detectorMonomialCoeff`: `b_a(j, ·)` is smooth.
* `sum_coefficientEnvelope_le`: the coefficient envelope bound.
* `preGammaDetector_sub_exp_eq_centralErr`: the pre-gamma error is the central error.
* `norm_iteratedDeriv_centralErr_le`: Cauchy's estimate for the central error.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §11.2 (coefficient growth and
  averaging derivatives) and §11.3 (uniform approximation on the central interval).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set Metric MeasureTheory Filter

open scoped Topology Interval Real

/-! ### Holomorphy of the coefficients in the displacement -/

theorem contDiff_detectorMonomialCoeff (ρ : ℝ) (j a : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (detectorMonomialCoeff ρ j a) := by
  unfold detectorMonomialCoeff
  exact ContDiff.sum fun h _ => contDiff_const.mul (contDiff_detectorTaylorCoeff j h)

/-- The parameter derivatives of `b_a` are the binomial combinations of those of the `q_h`. -/
private theorem iteratedDeriv_detectorMonomialCoeff (ρ : ℝ) (j a k : ℕ) (d : ℂ) :
    iteratedDeriv k (detectorMonomialCoeff ρ j a) d =
      ∑ h ∈ Finset.Icc a (degreeCutoff ρ j),
        (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * iteratedDeriv k (detectorTaylorCoeff j h) d := by
  have he : detectorMonomialCoeff ρ j a = fun d => ∑ h ∈ Finset.Icc a (degreeCutoff ρ j),
      (-1 : ℂ) ^ (h - a) * (h.choose a : ℂ) * detectorTaylorCoeff j h d := by
    funext d
    rfl
  rw [he, iteratedDeriv_fun_sum (fun h _ => (contDiff_const.mul
    (contDiff_detectorTaylorCoeff j h)).contDiffAt)]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact iteratedDeriv_const_mul_field _ _

/-- The per-coefficient Cauchy majorant, independent of the point `d`. -/
private theorem norm_iteratedDeriv_detectorMonomialCoeff_le (j a k : ℕ) {M ρ : ℝ} (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction) {d : ℂ} (hd : ‖d‖ ≤ M) :
    ‖iteratedDeriv k (detectorMonomialCoeff ρ j a) d‖ ≤
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), (h.choose a : ℝ) *
        (coefficientRadius ρ ^ ((k : ℤ) - (h : ℤ)) *
          Real.exp (ρ * (j : ℝ) / 2 + M * coefficientRadius ρ)) := by
  rw [iteratedDeriv_detectorMonomialCoeff]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun h _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => by
      simp only [Finset.mem_Icc] at hh
      simp only [Finset.mem_range]
      omega) (fun h _ _ => by
        have hR : 0 < coefficientRadius ρ := Real.sqrt_pos.mpr hρ
        positivity))
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedDeriv_detectorTaylorCoeff_le j k h hρ hρϱ hd) (by positivity)

/-- The summed majorants of all the monomial coefficients. -/
private theorem sum_majorant_le (j k : ℕ) {M ρ : ℝ} (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction) :
    ∑ a ∈ Finset.range (degreeCutoff ρ j + 1),
      ∑ h ∈ Finset.range (degreeCutoff ρ j + 1), (h.choose a : ℝ) *
        (coefficientRadius ρ ^ ((k : ℤ) - (h : ℤ)) *
          Real.exp (ρ * (j : ℝ) / 2 + M * coefficientRadius ρ)) ≤
      2 * coefficientRadius ρ ^ k * Real.exp (M * coefficientRadius ρ) *
        Real.exp (coefficientCost ρ * j) := by
  set R := coefficientRadius ρ with hRdef
  set H := degreeCutoff ρ j with hHdef
  have hR : 0 < R := Real.sqrt_pos.mpr hρ
  have hR2 : R ≤ 1 / 2 := by
    rw [hRdef, coefficientRadius, Real.sqrt_le_iff]
    constructor
    · positivity
    · norm_num [orderFraction] at hρϱ
      nlinarith
  rw [Finset.sum_comm]
  have hrow (h : ℕ) (hh : h ∈ Finset.range (H + 1)) :
      ∑ a ∈ Finset.range (H + 1), (h.choose a : ℝ) *
        (R ^ ((k : ℤ) - (h : ℤ)) * Real.exp (ρ * (j : ℝ) / 2 + M * R)) =
      R ^ k * Real.exp (ρ * (j : ℝ) / 2 + M * R) * (2 / R) ^ h := by
    rw [← Finset.sum_mul]
    have hc : ∑ a ∈ Finset.range (H + 1), (h.choose a : ℝ) = 2 ^ h := by
      have hs : Finset.range (h + 1) ⊆ Finset.range (H + 1) := by
        intro x hx
        simp only [Finset.mem_range] at hx hh ⊢
        omega
      rw [← Finset.sum_subset hs (fun a _ ha => by
        simp only [Finset.mem_range, not_lt] at ha
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])]
      exact_mod_cast Nat.sum_range_choose h
    rw [hc, zpow_sub₀ hR.ne', zpow_natCast, zpow_natCast, div_pow]
    field_simp
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  have hx : 2 ≤ 2 / R := by
    rw [le_div_iff₀ hR]
    linarith
  have hg := geom_sum_le_two_mul_pow hx H
  have hHle : (H : ℝ) ≤ ρ * j := by
    rw [hHdef, degreeCutoff]
    exact Nat.floor_le (by positivity)
  have hpow : (2 / R) ^ H ≤ Real.exp (ρ * j * Real.log (2 / R)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ Real.log (2 / R) := Real.log_nonneg (by linarith)
    nlinarith
  have hcost : Real.exp (ρ * (j : ℝ) / 2 + M * R) * Real.exp (ρ * j * Real.log (2 / R)) =
      Real.exp (M * R) * Real.exp (coefficientCost ρ * j) := by
    rw [← Real.exp_add, ← Real.exp_add, coefficientCost, hRdef, coefficientRadius]
    congr 1
    ring
  calc R ^ k * Real.exp (ρ * (j : ℝ) / 2 + M * R) * ∑ h ∈ Finset.range (H + 1), (2 / R) ^ h
      ≤ R ^ k * Real.exp (ρ * (j : ℝ) / 2 + M * R) * (2 * Real.exp (ρ * j * Real.log (2 / R))) :=
        mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
            (by positivity)
    _ = 2 * R ^ k * (Real.exp (ρ * (j : ℝ) / 2 + M * R) * Real.exp (ρ * j * Real.log (2 / R))) := by
        ring
    _ = _ := by rw [hcost]; ring

/-- Real derivatives of an entire function along the real axis are its complex derivatives. -/
theorem iteratedDeriv_comp_ofReal {B : ℂ → ℂ} (hB : ∀ n : ℕ, ContDiff ℂ n B) (k : ℕ) :
    (iteratedDeriv k fun t : ℝ => B (t : ℂ)) = fun t : ℝ => iteratedDeriv k B (t : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [iteratedDeriv_succ]
    have hd : Differentiable ℂ (iteratedDeriv k B) :=
      (hB (k + 1)).differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
    exact (hd (t : ℂ)).hasDerivAt.comp_ofReal.deriv

/-- The conductor displacement is smooth at every positive averaging point. -/
private theorem contDiffAt_conductorDisplacement (f : HolomorphicNewform) {D : ℝ} (hD : 0 < D)
    (j : ℕ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ContDiffAt ℝ n (conductorDisplacement f D j) y := by
  have hq : (0 : ℝ) < level f := by
    have := f.one_le_q
    unfold level
    exact_mod_cast this
  have hpos : 0 < conductorScale f D y := by
    unfold conductorScale
    have := Real.sqrt_pos.mpr hq
    positivity
  have hlin : ContDiffAt ℝ n (fun y => conductorScale f D y) y := by
    unfold conductorScale
    fun_prop
  have hlog := (Real.contDiffAt_log.mpr hpos.ne').comp y hlin
  have he : conductorDisplacement f D j =
      fun y => modelShift D j * Real.log (conductorScale f D y) - j := by
    funext y
    rfl
  rw [he]
  exact (contDiffAt_const.mul hlog).sub contDiffAt_const

/-- Fix a newform `f` and the extended averaging interval `I^ext = [a_e, a_f] ⊂ (0, ∞)`.
There is a threshold `D₀` (chosen once, before `b` and `ρ`) such that for every `b ∈ ℕ` and
`0 < ρ ≤ ϱ` there is a constant `C = C_{f,b,ρ}` with
`∑_{a=0}^{H_ρ(j)} U_{a,b}(D,j) ≤ C e^{a_ρ j}` for all `D ≥ D₀` and all `J₀(f) ≤ j ≤ L/32`,
where `L = log D`. (The corresponding estimate in §11.2 of *Exponential tails for
analytic ranks of quadratic twists* also carries a point `y ∈ I^ext`, which does not occur in the
supremum `U_{a,b}` and is therefore omitted.) -/
theorem sum_coefficientEnvelope_le (f : HolomorphicNewform) {ae af : ℝ} (hae : 0 < ae)
    (haf : ae ≤ af) :
    ∃ D₀ : ℝ, ∀ (b : ℕ) {ρ : ℝ}, 0 < ρ → ρ ≤ orderFraction →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
        (j : ℝ) ≤ logScale D / 32 →
          ∑ a ∈ Finset.range (degreeCutoff ρ j + 1), coefficientEnvelope f ρ D ae af j a b ≤
            C * Real.exp (coefficientCost ρ * j) := by
  obtain ⟨D₁, hD₁⟩ := exists_norm_iteratedDeriv_parameters_le f hae hae
  refine ⟨max D₁ 2, ?_⟩
  intro b ρ hρ hρϱ
  choose Cr hCr using hD₁
  set K : ℝ := 1 + ∑ r ∈ Finset.range (b + 1), |Cr r| with hKdef
  set M : ℝ := 1 + |Cr 0| with hMdef
  set R := coefficientRadius ρ with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr hρ
  have hR1 : R ≤ 1 := by
    rw [hRdef, coefficientRadius, Real.sqrt_le_one]
    refine hρϱ.trans ?_
    norm_num [orderFraction]
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ r ∈ Finset.range (b + 1), |Cr r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM : 0 < M := by positivity
  set card : ℝ := (Fintype.card (OrderedFinpartition b) : ℝ)
  refine ⟨K ^ b * card * (2 * Real.exp (M * R)) + 1, by positivity, ?_⟩
  intro D hD j hj hjL
  set H := degreeCutoff ρ j with hHdef
  have hD₁D : D₁ ≤ D := (le_max_left _ _).trans hD
  have hD0 : 0 < D := by linarith [le_max_right D₁ 2]
  -- bounds on the displacement and its derivatives
  have hdK (r : ℕ) (hr : r ≤ b) (y : ℝ) (hy : y ∈ Icc ae af) :
      |iteratedDeriv r (conductorDisplacement f D j) y| ≤ K := by
    have h1 := hCr r D hD₁D j hjL y hy
    have h2 := norm_nonneg (iteratedDeriv r (fun y' : ℝ => cutoffScaleRatio f D ae y') y)
    have h3 : |Cr r| ≤ ∑ r ∈ Finset.range (b + 1), |Cr r| :=
      Finset.single_le_sum (f := fun r => |Cr r|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    rw [← Real.norm_eq_abs]
    change ‖iteratedDeriv r (fun y' : ℝ => conductorDisplacement f D j y') y‖ ≤ K
    linarith [le_abs_self (Cr r)]
  have hdM (y : ℝ) (hy : y ∈ Icc ae af) :
      ‖((conductorDisplacement f D j y : ℝ) : ℂ)‖ ≤ M := by
    have h1 := hCr 0 D hD₁D j hjL y hy
    have h2 := norm_nonneg (cutoffScaleRatio f D ae y)
    simp only [iteratedDeriv_zero] at h1
    rw [Complex.norm_real]
    linarith [le_abs_self (Cr 0)]
  -- the majorant of one coefficient
  let m : ℕ → ℕ → ℝ := fun a k => ∑ h ∈ Finset.range (H + 1), (h.choose a : ℝ) *
    (R ^ ((k : ℤ) - (h : ℤ)) * Real.exp (ρ * (j : ℝ) / 2 + M * R))
  have hm0 (a k : ℕ) : 0 ≤ m a k :=
    Finset.sum_nonneg fun h _ => by positivity
  have hper (a : ℕ) : coefficientEnvelope f ρ D ae af j a b ≤
      K ^ b * ∑ c : OrderedFinpartition b, m a c.length := by
    unfold coefficientEnvelope
    apply csSup_le ((nonempty_Icc.mpr haf).image _)
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : 0 < y := hae.trans_le hy.1
    have hB : ∀ n : ℕ, ContDiff ℂ n (detectorMonomialCoeff ρ j a) :=
      fun n => contDiff_detectorMonomialCoeff ρ j a
    have hcomp : (fun y' : ℝ => detectorMonomialCoeff ρ j a
        ((conductorDisplacement f D j y' : ℝ) : ℂ)) =
        (fun t : ℝ => detectorMonomialCoeff ρ j a (t : ℂ)) ∘ conductorDisplacement f D j := rfl
    have hg : ContDiffAt ℝ b (fun t : ℝ => detectorMonomialCoeff ρ j a (t : ℂ))
        (conductorDisplacement f D j y) :=
      (((hB b).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff).contDiffAt
    rw [hcomp]
    beta_reduce
    rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hg
      (contDiffAt_conductorDisplacement f hD0 j hy0 b) le_rfl]
    simp only [iteratedDeriv_comp_ofReal hB]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [norm_smul]
    apply mul_le_mul _ (norm_iteratedDeriv_detectorMonomialCoeff_le j a c.length hρ hρϱ (hdM y hy))
      (norm_nonneg _) (by positivity)
    rw [norm_prod]
    calc ∏ i, ‖iteratedDeriv (c.partSize i) (conductorDisplacement f D j) y‖
        ≤ ∏ _i : Fin c.length, K := by
          gcongr with i
          rw [Real.norm_eq_abs]
          exact hdK _ (c.partSize_le i) y hy
      _ = K ^ c.length := by simp
      _ ≤ K ^ b := pow_le_pow_right₀ hK1 c.length_le
  calc ∑ a ∈ Finset.range (H + 1), coefficientEnvelope f ρ D ae af j a b
      ≤ ∑ a ∈ Finset.range (H + 1), K ^ b * ∑ c : OrderedFinpartition b, m a c.length :=
        Finset.sum_le_sum fun a _ => hper a
    _ = K ^ b * ∑ c : OrderedFinpartition b, ∑ a ∈ Finset.range (H + 1), m a c.length := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ K ^ b * ∑ _c : OrderedFinpartition b,
          2 * Real.exp (M * R) * Real.exp (coefficientCost ρ * j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun c _ => ?_
        refine (sum_majorant_le j c.length hρ hρϱ).trans ?_
        have hRk : R ^ c.length ≤ 1 := pow_le_one₀ hR.le hR1
        calc 2 * R ^ c.length * Real.exp (M * R) * Real.exp (coefficientCost ρ * j)
            = R ^ c.length * (2 * Real.exp (M * R) * Real.exp (coefficientCost ρ * j)) := by ring
          _ ≤ 1 * (2 * Real.exp (M * R) * Real.exp (coefficientCost ρ * j)) :=
            mul_le_mul_of_nonneg_right hRk (by positivity)
          _ = _ := one_mul _
    _ = K ^ b * card * (2 * Real.exp (M * R)) * Real.exp (coefficientCost ρ * j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ (K ^ b * card * (2 * Real.exp (M * R)) + 1) * Real.exp (coefficientCost ρ * j) := by
        have := Real.exp_pos (coefficientCost ρ * j)
        nlinarith

/-! ### The central error -/

private theorem complex_log_sq' (s : ℂ) (hs : 0 < s.re) :
    Complex.log (s ^ 2) = 2 * Complex.log s := by
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hsarg_lo : -(Real.pi / 2) < s.arg :=
    Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl hs)
  have hsarg_hi : s.arg ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.2 (Or.inl hs.le)
  have hmem : s.arg + s.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith
  have hlog : Complex.log (s * s) = Complex.log s + Complex.log s :=
    Complex.log_mul (x := s) (y := s) hsne hsne hmem
  rw [show s ^ 2 = s * s by ring]
  rw [hlog]
  ring

/-- The exact local identity on the explicit disc `‖s - 1‖ < 1`. -/
private theorem local_identity_one (j : ℕ) (d s : ℂ) (hs : ‖s - 1‖ < 1) :
    s ^ j * derivativeGenerator j d (s ^ 2 - 1) = Complex.exp (((j : ℂ) + d) * (s - 1)) := by
  have hsrep : -1 < (s - 1).re := by
    have h1 := Complex.abs_re_le_norm (s - 1)
    have hlt : |(s - 1).re| < 1 := lt_of_le_of_lt h1 hs
    exact (abs_lt.mp hlt).1
  have hsre : 0 < s.re := by
    have hsub : (s - 1).re = s.re - 1 := by simp
    linarith
  have hsne : s ≠ 0 := by
    intro h
    simp [h] at hsre
  have hsq : Complex.cpow (s ^ 2) (1 / 2 : ℂ) = s := by
    simpa [one_div] using Complex.sq_cpow_two_inv (x := s) hsre
  have hlog : Complex.log (s ^ 2) = 2 * Complex.log s := complex_log_sq' s hsre
  have hroot : rootCorrection (s ^ 2 - 1) = s - 1 := by
    unfold rootCorrection
    have hu : 1 + (s ^ 2 - 1) = s ^ 2 := by ring
    rw [hu, hsq]
  have hq : quadraticCorrection (s ^ 2 - 1) = (s - 1) - Complex.log s := by
    unfold quadraticCorrection
    have hu : 1 + (s ^ 2 - 1) = s ^ 2 := by ring
    rw [hroot, hu, hlog]
    ring
  have hes : Complex.exp ((j : ℂ) * Complex.log s) = s ^ j := by
    rw [Complex.exp_nat_mul (Complex.log s) j]
    rw [Complex.exp_log hsne]
  have hdg : derivativeGenerator j d (s ^ 2 - 1) =
      Complex.exp (((j : ℂ) + d) * (s - 1) - (j : ℂ) * Complex.log s) := by
    unfold derivativeGenerator
    rw [hq, hroot]
    congr 1
    ring
  rw [← hes, hdg, ← Complex.exp_add]
  congr 1
  ring

/-- The error `H(δ, z) = P^♯_{ρ,j,δ}(1 - z/(j+δ)) - e^{-z}` of the central approximation. -/
noncomputable def centralErr (ρ : ℝ) (j : ℕ) (δ z : ℂ) : ℂ :=
  parameterDetectorPolynomial ρ j δ (1 - z / ((j : ℂ) + δ)) - Complex.exp (-z)

private theorem contDiffAt_centralErr (ρ : ℝ) (j : ℕ) {n : WithTop ℕ∞} {p : ℂ × ℂ}
    (hp : (j : ℂ) + p.1 ≠ 0) :
    ContDiffAt ℂ n (Function.uncurry (centralErr ρ j)) p := by
  have hs : ContDiffAt ℂ n (fun q : ℂ × ℂ => 1 - q.2 / ((j : ℂ) + q.1)) p :=
    contDiffAt_const.sub (contDiffAt_snd.div (contDiffAt_const.add contDiffAt_fst) hp)
  have hc (h : ℕ) : ContDiffAt ℂ n (fun q : ℂ × ℂ => detectorTaylorCoeff j h q.1) p :=
    (contDiff_detectorTaylorCoeff j h).contDiffAt.comp p contDiffAt_fst
  have he : Function.uncurry (centralErr ρ j) = fun q : ℂ × ℂ =>
      (1 - q.2 / ((j : ℂ) + q.1)) ^ j * ∑ h ∈ Finset.range (degreeCutoff ρ j + 1),
        detectorTaylorCoeff j h q.1 * ((1 - q.2 / ((j : ℂ) + q.1)) ^ 2 - 1) ^ h -
        Complex.exp (-q.2) := by
    funext q
    rfl
  rw [he]
  refine ((hs.pow j).mul (ContDiffAt.sum fun h _ => (hc h).mul ((hs.pow 2).sub
    contDiffAt_const |>.pow h))).sub ?_
  exact (contDiffAt_snd.neg).cexp

theorem contDiff_centralErr_right (ρ : ℝ) (j : ℕ) {δ : ℂ} (hδ : (j : ℂ) + δ ≠ 0)
    {n : WithTop ℕ∞} : ContDiff ℂ n (centralErr ρ j δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have h := (contDiffAt_centralErr ρ j (n := n) (p := (δ, z)) hδ).comp z
    (contDiffAt_const.prodMk contDiffAt_id)
  exact h

/-- The `z`-derivatives of the central error are jointly smooth off `δ = -j`. -/
theorem contDiffAt_iteratedDeriv_centralErr (ρ : ℝ) (j : ℕ) (k : ℕ) {p : ℂ × ℂ}
    (hp : (j : ℂ) + p.1 ≠ 0) :
    ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℂ × ℂ => iteratedDeriv k (centralErr ρ j q.1) q.2) p := by
  induction k generalizing p with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact contDiffAt_centralErr ρ j hp
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    have hf : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Function.uncurry fun (q : ℂ × ℂ) (z : ℂ) => iteratedDeriv k (centralErr ρ j q.1) z)
        (p, p.2) := by
      have hg : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x : (ℂ × ℂ) × ℂ => (x.1.1, x.2)) (p, p.2) :=
        (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
      exact (ih (p := (p.1, p.2)) hp).comp (p, p.2) hg
    have hd := hf.fderiv (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (g := fun q : ℂ × ℂ => q.2)
      contDiffAt_snd (by exact_mod_cast le_of_eq (top_add (1 : ℕ∞)))
    have := hd.clm_apply (contDiffAt_const (c := (1 : ℂ)))
    simpa only [fderiv_apply_one_eq_deriv] using this

/-- Real derivatives along the real axis of a function holomorphic on an open set. -/
theorem iteratedDeriv_ofReal_of_differentiableOn {B : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hB : DifferentiableOn ℂ B U) (k : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv k (fun t : ℝ => B (t : ℂ)) x = iteratedDeriv k B (x : ℂ) := by
  have hBk : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k B) U := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hB
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv hU
  have hV : IsOpen {t : ℝ | (t : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ => B (t : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ => iteratedDeriv k B (t : ℂ) := by
      filter_upwards [hV.mem_nhds hx] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hdx : DifferentiableAt ℂ (iteratedDeriv k B) (x : ℂ) :=
      (hBk k).differentiableAt (hU.mem_nhds hx)
    exact hdx.hasDerivAt.comp_ofReal.deriv

/-- The pointwise bound for the central error on the bidisc of radius one. -/
private theorem norm_centralErr_le {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hρϱ : ρ ≤ orderFraction)
    {C₁ : ℝ} (hC₁ : ∀ (j : ℕ) (d u : ℂ), ‖d‖ ≤ M + 1 →
      ‖u‖ ≤ coefficientRadius ρ / 4 →
      ‖derivativeGenerator j d u - detectorTaylorPolynomial ρ j d u‖ ≤
        C₁ * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j))
    {j : ℕ} (hjM : 5 * (M + 1) ≤ j) (hjT : 1 ≤ centralRadius ρ * j)
    {d r : ℝ} (hd : |d| ≤ M) (hr : |r| ≤ centralRadius ρ * j) {δ z : ℂ}
    (hδ : ‖δ - d‖ ≤ 1) (hz : ‖z - r‖ ≤ 1) :
    ‖centralErr ρ j δ z‖ ≤
      C₁ * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) * Real.exp (M + 5) * Real.exp (-r) := by
  set R := coefficientRadius ρ with hRdef
  set T := centralRadius ρ with hTdef
  have hR0 : 0 < R := Real.sqrt_pos.mpr hρ
  have hR1 : R ≤ 1 := by
    rw [hRdef, coefficientRadius, Real.sqrt_le_one]
    refine hρϱ.trans ?_
    norm_num [orderFraction]
  have hTR : T = R / 32 := rfl
  have hT0 : 0 < T := by rw [hTR]; positivity
  have hT1 : T ≤ 1 / 32 := by rw [hTR]; linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hδn : ‖δ‖ ≤ M + 1 := by
    have h1 := norm_add_le (δ - d) (d : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  set A : ℂ := (j : ℂ) + δ with hAdef
  have hA : 4 * (j : ℝ) / 5 ≤ ‖A‖ := by
    have h1 := norm_sub_le A δ
    rw [hAdef, add_sub_cancel_right, Complex.norm_natCast] at h1
    linarith
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    linarith
  have hzn : ‖z‖ ≤ 2 * T * j := by
    have h1 := norm_add_le (z - r) (r : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  set w : ℂ := z / A with hwdef
  have hw : ‖w‖ ≤ 5 * T / 2 := by
    rw [hwdef, norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hw1 : ‖w‖ < 1 := by linarith
  set s : ℂ := 1 - w with hsdef
  have hs1 : ‖s - 1‖ < 1 := by
    rw [hsdef, show (1 : ℂ) - w - 1 = -w by ring, norm_neg]
    exact hw1
  have hid : s ^ j * derivativeGenerator j δ (s ^ 2 - 1) = Complex.exp (-z) := by
    rw [local_identity_one j δ s hs1]
    congr 1
    have hA0' : (j : ℂ) + δ ≠ 0 := hA0
    rw [hsdef, hwdef, hAdef]
    field_simp
    ring
  have hErr : centralErr ρ j δ z =
      -(s ^ j * (derivativeGenerator j δ (s ^ 2 - 1) -
        detectorTaylorPolynomial ρ j δ (s ^ 2 - 1))) := by
    rw [mul_sub, hid]
    simp only [centralErr, parameterDetectorPolynomial]
    ring
  have hu : ‖s ^ 2 - 1‖ ≤ R / 4 := by
    have he : s ^ 2 - 1 = w ^ 2 - 2 * w := by rw [hsdef]; ring
    rw [he]
    have h1 := norm_sub_le (w ^ 2) (2 * w)
    rw [norm_pow, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    have hw0 := norm_nonneg w
    have h2 : ‖w‖ ^ 2 ≤ (5 * T / 2) ^ 2 := pow_le_pow_left₀ hw0 hw 2
    rw [hTR] at h2 hw
    nlinarith
  -- the multiplier `|s|^j`
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hsn : ‖s‖ ≤ 1 - w.re + |w.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have h2 : s.re = 1 - w.re := by rw [hsdef]; simp
    have h3 : s.im = -w.im := by rw [hsdef]; simp
    rw [h2, h3, abs_neg, abs_of_pos (by linarith [abs_le.mp hre |>.2])] at h1
    exact h1
  have hjre : r - 1 - (M + 1) ≤ (j : ℝ) * w.re := by
    have hjw : (j : ℂ) * w = z - δ * w := by
      rw [hwdef]
      field_simp
      rw [hAdef]
      ring
    have h1 : (j : ℝ) * w.re = z.re - (δ * w).re := by
      have := congrArg Complex.re hjw
      simpa using this
    have h2 : |z.re - r| ≤ 1 := by
      have := Complex.abs_re_le_norm (z - r)
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    have h3 : (δ * w).re ≤ M + 1 := by
      have := Complex.re_le_norm (δ * w)
      rw [norm_mul] at this
      have : ‖δ‖ * ‖w‖ ≤ (M + 1) * 1 :=
        mul_le_mul hδn (by linarith) (norm_nonneg _) (by linarith)
      linarith
    rw [h1]
    linarith [abs_le.mp h2 |>.1]
  have hjim : (j : ℝ) * |w.im| ≤ 3 := by
    set B : ℝ := (j : ℝ) + d with hBdef
    have hB : 4 * (j : ℝ) / 5 ≤ B := by
      rw [hBdef]
      linarith [neg_abs_le d]
    have hB0 : 0 < B := by linarith
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
    have him : w.im = (w - ((r / B : ℝ) : ℂ)).im := by simp
    have hnum : w - ((r / B : ℝ) : ℂ) = ((z - r) * B + r * (d - δ)) / (A * B) := by
      rw [hwdef]
      push_cast
      field_simp
      rw [hAdef, hBdef]
      push_cast
      ring
    have hnn : ‖(z - r) * B + r * (d - δ)‖ ≤ B + T * j := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hB0]
      have h1 : ‖z - r‖ * B ≤ 1 * B := mul_le_mul_of_nonneg_right hz hB0.le
      have h2 : |r| * ‖(d : ℂ) - δ‖ ≤ (T * j) * 1 :=
        mul_le_mul hr (by rw [norm_sub_rev]; exact hδ) (norm_nonneg _) (by positivity)
      linarith
    have hden : (4 * (j : ℝ) / 5) * B ≤ ‖A * B‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB0]
      exact mul_le_mul_of_nonneg_right hA hB0.le
    have hq : ‖w - ((r / B : ℝ) : ℂ)‖ * ((4 * (j : ℝ) / 5) * B) ≤ B + T * j := by
      have hpos : 0 < ‖A * B‖ := norm_pos_iff.mpr (mul_ne_zero hA0 hBc)
      calc ‖w - ((r / B : ℝ) : ℂ)‖ * ((4 * (j : ℝ) / 5) * B)
          ≤ ‖w - ((r / B : ℝ) : ℂ)‖ * ‖A * B‖ :=
            mul_le_mul_of_nonneg_left hden (norm_nonneg _)
        _ = ‖(z - r) * B + r * (d - δ)‖ := by
            rw [hnum, norm_div, div_mul_cancel₀ _ hpos.ne']
        _ ≤ B + T * j := hnn
    have hi : |w.im| ≤ ‖w - ((r / B : ℝ) : ℂ)‖ := by
      rw [him]
      exact Complex.abs_im_le_norm _
    -- `j |Im w| ≤ (5/4)(B + T j)/B ≤ 3`
    have hjB : (j : ℝ) ≤ 5 * B / 4 := by linarith
    have hTj : T * j ≤ B / 25 := by nlinarith
    have hX : ((j : ℝ) * ‖w - ((r / B : ℝ) : ℂ)‖) * (4 / 5 * B) ≤ B + B / 25 := by
      have : ((j : ℝ) * ‖w - ((r / B : ℝ) : ℂ)‖) * (4 / 5 * B) =
          ‖w - ((r / B : ℝ) : ℂ)‖ * ((4 * (j : ℝ) / 5) * B) := by ring
      linarith
    have hY : (j : ℝ) * ‖w - ((r / B : ℝ) : ℂ)‖ ≤ 3 := by
      by_contra hcon
      have hcon := lt_of_not_ge hcon
      nlinarith
    calc (j : ℝ) * |w.im| ≤ (j : ℝ) * ‖w - ((r / B : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hi hj0.le
      _ ≤ 3 := hY
  have hsj : ‖s‖ ^ j ≤ Real.exp (M + 5) * Real.exp (-r) := by
    have h1 : ‖s‖ ≤ Real.exp (‖s‖ - 1) := by linarith [Real.add_one_le_exp (‖s‖ - 1)]
    have h2 : ‖s‖ ^ j ≤ Real.exp ((j : ℝ) * (‖s‖ - 1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 j
    refine h2.trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : (j : ℝ) * (‖s‖ - 1) ≤ (j : ℝ) * (-w.re + |w.im|) :=
      mul_le_mul_of_nonneg_left (by linarith) hj0.le
    nlinarith
  rw [hErr, norm_neg, norm_mul, norm_pow]
  have hT := hC₁ j δ (s ^ 2 - 1) hδn hu
  calc ‖s‖ ^ j * ‖derivativeGenerator j δ (s ^ 2 - 1) - detectorTaylorPolynomial ρ j δ (s ^ 2 - 1)‖
      ≤ (Real.exp (M + 5) * Real.exp (-r)) * (C₁ * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j)) :=
        mul_le_mul hsj hT (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem natCast_add_ne_zero_of_norm_le {M : ℝ} (hM : 0 < M) {j : ℕ}
    (hjM : 5 * (M + 1) ≤ j) {δ : ℂ} (hδ : ‖δ‖ ≤ M + 1) : (j : ℂ) + δ ≠ 0 := by
  intro h
  have h1 := norm_sub_le ((j : ℂ) + δ) δ
  rw [add_sub_cancel_right, Complex.norm_natCast, h, norm_zero] at h1
  linarith

/-- On the real line near `(d, r)` the pre-gamma error is the central error. -/
theorem preGammaDetector_sub_exp_eq_centralErr {M ρ : ℝ} (hM : 0 < M)
    (hρϱ : ρ ≤ orderFraction) {j : ℕ} (hjM : 5 * (M + 1) ≤ j)
    (hjT : 1 ≤ centralRadius ρ * j) {d' γ v r' : ℝ} (hd' : |d'| ≤ M + 1) (hγ : 4 / 5 ≤ γ)
    (hγ' : γ ≤ 5 / 4) (hv : 0 < v) (hv' : v ≤ 1 / 2) (hr' : |r'| ≤ centralRadius ρ * j + 1) :
    preGammaDetector ρ j d' γ v r' - ((Real.exp (-r') : ℝ) : ℂ) =
      centralErr ρ j (d' : ℂ) (r' : ℂ) := by
  set T := centralRadius ρ with hTdef
  have hR1 : coefficientRadius ρ ≤ 1 := by
    rw [coefficientRadius, Real.sqrt_le_one]
    refine hρϱ.trans ?_
    norm_num [orderFraction]
  have hT1 : T ≤ 1 / 32 := by
    rw [hTdef, centralRadius]
    linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hB : 4 * (j : ℝ) / 5 ≤ j + d' := by linarith [neg_abs_le d']
  have hB0 : (0 : ℝ) < j + d' := by linarith
  have hq : r' / (j + d') ≤ 5 / 64 := by
    rw [div_le_iff₀ hB0]
    have := le_abs_self r'
    nlinarith
  have hcut : detectorCutoff (2 * (1 - r' / ((j : ℝ) + d')) / (v * γ) - 1) = 1 := by
    apply detectorCutoff_eq_one
    have hvγ : 0 < v * γ := by positivity
    have hvγ' : v * γ ≤ 5 / 8 := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ hvγ]
    nlinarith
  simp only [preGammaDetector, centralErr, hcut, Complex.ofReal_one, one_mul]
  push_cast
  rfl

/-- Cauchy's estimate in `z`: the `z`-derivatives of the central error at the real point. -/
theorem norm_iteratedDeriv_centralErr_le {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hρϱ : ρ ≤ orderFraction)
    {C₁ : ℝ} (hC₁ : ∀ (j : ℕ) (d u : ℂ), ‖d‖ ≤ M + 1 →
      ‖u‖ ≤ coefficientRadius ρ / 4 →
      ‖derivativeGenerator j d u - detectorTaylorPolynomial ρ j d u‖ ≤
        C₁ * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j))
    {j : ℕ} (hjM : 5 * (M + 1) ≤ j) (hjT : 1 ≤ centralRadius ρ * j)
    {d r : ℝ} (hd : |d| ≤ M) (hr : |r| ≤ centralRadius ρ * j) (ν : ℕ) {δ : ℂ}
    (hδ : ‖δ - d‖ ≤ 1) :
    ‖iteratedDeriv ν (centralErr ρ j δ) (r : ℂ)‖ ≤ ν.factorial *
      (C₁ * Real.exp (-(Real.log 4 - 1 / 2) * ρ * j) * Real.exp (M + 5) * Real.exp (-r)) := by
  have hδn : ‖δ‖ ≤ M + 1 := by
    have h1 := norm_add_le (δ - d) (d : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hA0 := natCast_add_ne_zero_of_norm_le hM hjM hδn
  have hdiff : Differentiable ℂ (centralErr ρ j δ) :=
    (contDiff_centralErr_right ρ j hA0 (n := 1)).differentiable one_ne_zero
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (r : ℂ)) ν one_pos
    hdiff.diffContOnCl (fun z hz => norm_centralErr_le hM hρ hρϱ hC₁ hjM hjT hd hr hδ
      (by rw [mem_sphere, dist_eq_norm] at hz; exact hz.le))
  simpa only [one_pow, div_one] using h

end AnalyticRankExpDecay

end
