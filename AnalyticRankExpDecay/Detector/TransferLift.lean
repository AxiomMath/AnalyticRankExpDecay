module

public import AnalyticRankExpDecay.Analysis.Transforms
public import AnalyticRankExpDecay.Detector.Defs

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma

/-!
# The transfer lift and the Gamma measure

Basic properties of the objects of the detector: the smooth cutoff `ρ_cut`
(`detectorCutoff`), the lower, numerator and averaging cutoffs built from it, the transfer lift
`𝒯_Y W` (`transferLift`) and the Gamma probability measure `μ_κ` (`gammaMeasure`).

The cutoffs are `C^∞` and their iterated logarithmic derivatives `𝒟^m`, `𝒟 H(x) = x H'(x)`, are
bounded uniformly in the numerator length; this gives the fixed mixed costs of the transfer-lift
multiplier. The transfer lift agrees with `W(y, n) ψ_num(n / Y)` on integers, vanishes outside
`I^ext × [1/2, 2Y]` and is smooth. Finally `μ_κ` has the Gamma density, its moments are
`∫ x^h dμ_κ = Γ(κ + h) / Γ(κ)`, and the Gamma normalizer is bounded above and below.

## Main results

* `detectorCutoff_contDiff`, `detectorCutoff_mem_Icc`: `ρ_cut` is smooth with values in `[0, 1]`.
* `exists_norm_iteratedDeriv_liftMultiplier_le`: uniform bounds for the mixed derivatives of the
  cutoff multiplier.
* `transferLift_integer_coefficients`, `transferLift_eq_zero_of_not_mem`,
  `transferLift_contDiff`: integer values, support and smoothness of `𝒯_Y W`.
* `gammaMeasure_eq_withDensity`, `gammaMeasure_moment`: density and moments of `μ_κ`.
* `gammaNormalizer_bounds`: `C_f⁻¹ ≤ G_f(D, j) ≤ C_f` for `0 ≤ δ ≤ 1/32`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3 (the seminorm `𝓜`) and §9 (the
  cutoffs `ρ_cut`, `ψ_num` and the numerator length).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Finset Set MeasureTheory

open scoped ContDiff Topology

/-- `ρ_cut` is `C^∞` on `ℝ`. -/
theorem detectorCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) detectorCutoff := by
  simpa [detectorCutoff] using (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))

/-- For every real `t`, `0 ≤ ρ_cut t ≤ 1`. -/
theorem detectorCutoff_mem_Icc (t : ℝ) : 0 ≤ detectorCutoff t ∧ detectorCutoff t ≤ 1 := by
  simpa [detectorCutoff] using
    And.intro (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)

/-- For `t ≤ 0`, `ρ_cut t = 0`. -/
theorem detectorCutoff_eq_zero {t : ℝ} (ht : t ≤ 0) : detectorCutoff t = 0 := by
  simpa [detectorCutoff] using (Real.smoothTransition.zero_of_nonpos ht)

/-- For `t ≥ 1`, `ρ_cut t = 1`. -/
theorem detectorCutoff_eq_one {t : ℝ} (ht : 1 ≤ t) : detectorCutoff t = 1 := by
  simpa [detectorCutoff] using (Real.smoothTransition.one_of_one_le ht)

/-- Every derivative of the smooth transition cutoff is bounded. -/
theorem detectorCutoff_iteratedDeriv_bounded (i : ℕ) :
    ∃ B > 0, ∀ t : ℝ, ‖iteratedDeriv i detectorCutoff t‖ ≤ B := by
  have hcont := ContDiff.continuous_iteratedDeriv' i (detectorCutoff_contDiff.of_le
    (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro t
  by_cases ht0 : t < 0
  · have he : EqOn detectorCutoff (fun _ : ℝ => 0) (Iio 0) := by
      intro x hx
      exact detectorCutoff_eq_zero (le_of_lt hx)
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio i ht0]
    simp only [iteratedDeriv_fun_const_zero, norm_zero, ge_iff_le]
    positivity
  · by_cases ht1 : 1 < t
    · have he : EqOn detectorCutoff (fun _ : ℝ => 1) (Ioi 1) := by
        intro x hx
        exact detectorCutoff_eq_one (le_of_lt hx)
      rw [he.iteratedDeriv_of_isOpen isOpen_Ioi i ht1]
      rw [iteratedDeriv_const]
      by_cases hi : i = 0
      · subst i
        norm_num
      · simp only [hi, ↓reduceIte, norm_zero, ge_iff_le]
        positivity
    · have hh := hB t ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩
      exact hh.trans (by linarith [le_abs_self B])

/-- The `k`-th derivative of `s ↦ ρ_cut((2/A)s - 1)` factors the scaling out. -/
theorem detectorCutoff_scaled_iteratedDeriv (k : ℕ) (A : ℝ) (hA : A ≠ 0) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s =
      (2 / A) ^ k * iteratedDeriv k detectorCutoff ((2 / A) * s - 1) := by
  calc
    iteratedDeriv k (fun t : ℝ => detectorCutoff ((2 / A) * t - 1)) s
        = iteratedDeriv k (fun t : ℝ => detectorCutoff ((2 / A) * (t - A / 2))) s := by
          congr 1
          funext t
          field_simp [hA]
    _ = iteratedDeriv k (fun t : ℝ => detectorCutoff ((2 / A) * t)) (s - A / 2) := by
          simpa using congrFun (iteratedDeriv_comp_sub_const k
            (fun t : ℝ => detectorCutoff ((2 / A) * t)) (A / 2)) s
    _ = (2 / A) ^ k * iteratedDeriv k detectorCutoff ((2 / A) * (s - A / 2)) := by
          simpa using congrFun (iteratedDeriv_comp_const_mul
            (f := detectorCutoff) (n := k)
            (detectorCutoff_contDiff.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
            (2 / A)) (s - A / 2)
    _ = (2 / A) ^ k * iteratedDeriv k detectorCutoff ((2 / A) * s - 1) := by
          congr 2
          field_simp [hA]

/-- `κ_f ≥ 1`. -/
theorem one_le_halfWeight (f : HolomorphicNewform) : 1 ≤ halfWeight f := by
  rw [halfWeight, weight]
  rcases f.even_k with ⟨m, hm⟩
  have hmpos : 1 ≤ m := by
    have : 2 ≤ m + m := by
      rw [← hm]
      exact f.two_le_k
    omega
  rw [hm, Nat.cast_add]
  rw [show ((m : ℝ) + (m : ℝ)) / 2 = (m : ℝ) by ring]
  exact_mod_cast hmpos

/-- For `κ > 0`, the measure `μ_κ` has density `1_{x>0} x^{κ-1} e^{-x} / Γ(κ)` with respect to
Lebesgue measure. -/
theorem gammaMeasure_eq_withDensity {κ : ℝ} :
    gammaMeasure κ = MeasureTheory.volume.withDensity
      (Set.indicator (Set.Ioi (0 : ℝ))
        (fun x : ℝ => ENNReal.ofReal (x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ))) := by
  rw [gammaMeasure]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

/-! ### Smoothness of the detector cutoffs -/

/-- The lower coefficient cutoff `χ_low = ρ_cut (2n-1)` is `C^∞`. -/
theorem lowerCoefficientCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) lowerCoefficientCutoff :=
  detectorCutoff_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The numerator cutoff `ψ_num = 1 - ρ_cut (t-1)` is `C^∞`. -/
theorem numeratorCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) numeratorCutoff :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_id.sub contDiff_const))

/-- The averaging cutoff `ω(y) = ρ_cut((y-a_e)/(a₀-a_e)) · ρ_cut((a_f-y)/(a_f-a₁))` is `C^∞`. -/
theorem averagingCutoff_contDiff (ae a₀ a₁ af : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (averagingCutoff ae a₀ a₁ af) :=
  (detectorCutoff_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (detectorCutoff_contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-! ### Uniform bounds for the transfer-lift multiplier -/

/-- The fixed lower cutoff has bounded logarithmic derivatives of each order. -/
theorem exists_norm_logDeriv_iterate_lowerCoefficientCutoff_le (m : ℕ) :
    ∃ C > 0, ∀ x, ‖((logarithmicDerivative^[m]) (fun y => (lowerCoefficientCutoff y:ℂ))) x‖ ≤
        C := by
  apply LogJet.logarithmicDerivative_iterate_bounded
    (Complex.ofRealCLM.contDiff.comp lowerCoefficientCutoff_contDiff)
    (l := 1/2) (u := 1) (a := 0) (b := 1) ?_ ?_ m
  · intro x hx
    have hx' : x < 1/2 := hx
    change (lowerCoefficientCutoff x : ℂ) = 0
    rw [lowerCoefficientCutoff, detectorCutoff_eq_zero (by linarith), Complex.ofReal_zero]
  · intro x hx
    have hx' : 1 < x := hx
    change (lowerCoefficientCutoff x : ℂ) = 1
    rw [lowerCoefficientCutoff, detectorCutoff_eq_one (by linarith), Complex.ofReal_one]

/-- The upper cutoff has bounded logarithmic derivatives before rescaling. -/
theorem exists_norm_logDeriv_iterate_numeratorCutoff_le (m : ℕ) :
    ∃ C > 0, ∀ x, ‖((logarithmicDerivative^[m]) (fun y => (numeratorCutoff y:ℂ))) x‖ ≤ C := by
  apply LogJet.logarithmicDerivative_iterate_bounded
    (Complex.ofRealCLM.contDiff.comp numeratorCutoff_contDiff)
    (l := 1) (u := 2) (a := 1) (b := 0) ?_ ?_ m
  · intro x hx
    have hx' : x < 1 := hx
    change (numeratorCutoff x : ℂ) = 1
    simp only [numeratorCutoff, Real.smoothTransition.zero_of_nonpos (show x-1 ≤ 0 by linarith),
      sub_zero, Complex.ofReal_one]
  · intro x hx
    have hx' : 2 < x := hx
    change (numeratorCutoff x : ℂ) = 0
    simp only [numeratorCutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ x-1 by linarith),
      sub_self, Complex.ofReal_zero]

/-- The complete numerator cutoff has uniform logarithmic costs independent of its length. -/
theorem exists_norm_logDeriv_iterate_cutoff_mul_le (m : ℕ) :
    ∃ C > 0, ∀ Y x : ℝ, ‖((logarithmicDerivative^[m])
      (fun n => (lowerCoefficientCutoff n:ℂ)*(numeratorCutoff (n/Y):ℂ))) x‖ ≤ C := by
  choose L hL hbL using exists_norm_logDeriv_iterate_lowerCoefficientCutoff_le
  choose U hU hbU using exists_norm_logDeriv_iterate_numeratorCutoff_le
  refine ⟨∑ k ∈ range (m+1), (m.choose k:ℝ)*L k*U (m-k), ?_, ?_⟩
  · apply sum_pos'
    · intro k hk
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL k).le) (hU (m-k)).le
    · refine ⟨0, by simp, ?_⟩
      simpa using mul_pos (hL 0) (hU m)
  intro Y x
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun n => (lowerCoefficientCutoff n:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp lowerCoefficientCutoff_contDiff
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun n => (numeratorCutoff n:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp numeratorCutoff_contDiff
  have huY : ContDiff ℝ (⊤ : ℕ∞) (fun n => (numeratorCutoff (n/Y):ℂ)) :=
    hu.comp (contDiff_id.div_const Y)
  rw [LogJet.logarithmicDerivative_iterate_mul hl huY]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k hk
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have he : (fun n => (numeratorCutoff (n/Y):ℂ)) = (fun n => (numeratorCutoff (Y⁻¹*n):ℂ)) := by
    funext n
    rw [div_eq_mul_inv, mul_comm]
  rw [he, LogJet.logarithmicDerivative_iterate_scale hu]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbL k x) (Nat.cast_nonneg _))
    (hbU (m-k) (Y⁻¹*x)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hL k).le)

/-- Every ordinary derivative of the averaging cutoff is uniformly bounded. -/
theorem exists_norm_iteratedDeriv_averagingCutoff_le {ae a₀ a₁ af : ℝ}
    (he : ae < a₀) (hf : a₁ < af) (h : ℕ) :
    ∃ C > 0, ∀ y, ‖iteratedDeriv h (fun z => (averagingCutoff ae a₀ a₁ af z:ℂ)) y‖ ≤ C := by
  let f : ℝ → ℂ := fun z => (averagingCutoff ae a₀ a₁ af z:ℂ)
  have hs : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp (averagingCutoff_contDiff ae a₀ a₁ af)
  have hl : EqOn f (fun _ => 0) (Iio ae) := by
    intro y hy
    change (averagingCutoff ae a₀ a₁ af y:ℂ) = 0
    rw [averagingCutoff, detectorCutoff_eq_zero (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_lt hy)) (sub_pos.mpr he).le), zero_mul, Complex.ofReal_zero]
  have hu : EqOn f (fun _ => 0) (Ioi af) := by
    intro y hy
    change (averagingCutoff ae a₀ a₁ af y:ℂ) = 0
    rw [averagingCutoff, detectorCutoff_eq_zero (t := (af-y)/(af-a₁))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hy))
        (sub_pos.mpr hf).le), mul_zero, Complex.ofReal_zero]
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc ae af)).exists_bound_of_continuousOn
    ((ContDiff.continuous_iteratedDeriv' h
        (hs.of_le (by exact_mod_cast (le_top : (h:ℕ∞) ≤ ⊤)))).continuousOn)
  refine ⟨|B|+1, by positivity, ?_⟩
  intro y
  change ‖iteratedDeriv h f y‖ ≤ |B|+1
  by_cases hyl : y < ae
  · rw [hl.iteratedDeriv_of_isOpen isOpen_Iio h hyl]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    positivity
  by_cases hyu : af < y
  · rw [hu.iteratedDeriv_of_isOpen isOpen_Ioi h hyu]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    positivity
  exact (hB y ⟨le_of_not_gt hyl,le_of_not_gt hyu⟩).trans (by linarith [le_abs_self B])

/-- Fixed mixed costs of the cutoff multipliers, uniform in the numerator length. -/
theorem exists_norm_iteratedDeriv_liftMultiplier_le {ae a₀ a₁ af : ℝ}
    (he : ae < a₀) (hf : a₁ < af) (h m : ℕ) :
    ∃ C > 0, ∀ Y y n : ℝ,
      ‖iteratedDeriv h (fun z => ((logarithmicDerivative^[m]) (fun x =>
        (averagingCutoff ae a₀ a₁ af z:ℂ) * (lowerCoefficientCutoff x:ℂ) *
          (numeratorCutoff (x/Y):ℂ))) n) y‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := exists_norm_iteratedDeriv_averagingCutoff_le he hf h
  obtain ⟨B,hB,hb⟩ := exists_norm_logDeriv_iterate_cutoff_mul_le m
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro Y y n
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => (lowerCoefficientCutoff x:ℂ)*(numeratorCutoff (x/Y):ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp lowerCoefficientCutoff_contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (numeratorCutoff_contDiff.comp (contDiff_id.div_const Y)))
  simp_rw [mul_assoc, LogJet.logarithmicDerivative_iterate_const_mul hs]
  rw [iteratedDeriv_mul_const_field, norm_mul]
  exact mul_le_mul (ha y) (hb Y n) (norm_nonneg _) hA.le

/-! ### The transfer lift: integer coefficients, product form, support and smoothness -/

/-- On `y ∈ [a₀, a₁]` and integer `n ≥ 1` the transfer lift is the raw coefficient times the
numerator cutoff. -/
theorem transferLift_integer {ae a₀ a₁ af Y y : ℝ} (he : ae < a₀) (hf : a₁ < af)
    (hy : y ∈ Icc a₀ a₁) (W : ℝ → ℝ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    transferLift ae a₀ a₁ af Y W y n = W y n * (numeratorCutoff ((n:ℝ)/Y):ℂ) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [transferLift, ite_eq_left ⟨lt_of_lt_of_le he hy.1, lt_of_le_of_lt hy.2 hf, by linarith⟩]
  have hω : averagingCutoff ae a₀ a₁ af y = 1 := by
    rw [averagingCutoff, detectorCutoff_eq_one
        ((le_div_iff₀ (sub_pos.mpr he)).mpr (by linarith [hy.1])),
      detectorCutoff_eq_one ((le_div_iff₀ (sub_pos.mpr hf)).mpr (by linarith [hy.2])), mul_one]
  have hl : lowerCoefficientCutoff n = 1 := detectorCutoff_eq_one (by linarith)
  simp [hω, hl]

/-- On the interior of the averaging window the transfer lift is the product of the multiplier,
the raw function and the numerator cutoff. -/
theorem transferLift_eq_product {ae a₀ a₁ af Y : ℝ} (he : ae < a₀) (hf : a₁ < af)
    (W : ℝ → ℝ → ℂ) (y n : ℝ) :
    transferLift ae a₀ a₁ af Y W y n =
      (averagingCutoff ae a₀ a₁ af y:ℂ) * (lowerCoefficientCutoff n:ℂ) * W y n *
        (numeratorCutoff (n/Y):ℂ) := by
  unfold transferLift
  split_ifs with h
  · rfl
  · simp only [not_and_or, not_lt] at h
    rcases h with h | h | h
    · have hz : averagingCutoff ae a₀ a₁ af y = 0 := by
        rw [averagingCutoff, detectorCutoff_eq_zero (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr h) (sub_pos.mpr he).le), zero_mul]
      simp [hz]
    · have hz : averagingCutoff ae a₀ a₁ af y = 0 := by
        rw [averagingCutoff, detectorCutoff_eq_zero (t := (af-y)/(af-a₁))
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hf).le), mul_zero]
      simp [hz]
    · have hz : lowerCoefficientCutoff n = 0 := detectorCutoff_eq_zero (by linarith)
      simp [hz]

/-- For `Y > 0` the transfer lift vanishes outside `I^ext × [1/2, 2Y]`. -/
theorem transferLift_support {ae a₀ a₁ af Y : ℝ} (hY : 0 < Y) (W : ℝ → ℝ → ℂ) :
    Function.support (fun p : ℝ × ℝ => transferLift ae a₀ a₁ af Y W p.1 p.2) ⊆
      Icc ae af ×ˢ Icc (1/2) (2*Y) := by
  rintro ⟨y,n⟩ hp
  change transferLift ae a₀ a₁ af Y W y n ≠ 0 at hp
  by_cases h : ae < y ∧ y < af ∧ 1/2 < n
  · have hn : n ≤ 2*Y := by
      by_contra hn
      have hz : numeratorCutoff (n/Y) = 0 := by
        rw [numeratorCutoff, Real.smoothTransition.one_of_one_le]
        · ring
        · have := (le_div_iff₀ hY).mpr (le_of_lt (not_le.mp hn))
          linarith
      exact hp (by rw [transferLift, ite_eq_left h, hz, Complex.ofReal_zero, mul_zero])
    exact ⟨⟨h.1.le,h.2.1.le⟩,⟨h.2.2.le,hn⟩⟩
  · exact False.elim (hp (by rw [transferLift, ite_eq_right h]))

/-- If `W` is smooth at every point of `I^ext × (0, ∞)`, then the transfer lift is smooth. -/
theorem transferLift_contDiff_of {ae a₀ a₁ af Y : ℝ} (he : ae < a₀) (hf : a₁ < af)
    (W : ℝ → ℝ → ℂ)
    (hW : ∀ p ∈ Set.Icc ae af ×ˢ Set.Ioi (0 : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry W) p) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => transferLift ae a₀ a₁ af Y W p.1 p.2) := by
  have hω : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (averagingCutoff ae a₀ a₁ af p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((averagingCutoff_contDiff ae a₀ a₁ af).comp contDiff_fst)
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (lowerCoefficientCutoff p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (lowerCoefficientCutoff_contDiff.comp contDiff_snd)
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (numeratorCutoff (p.2/Y):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (numeratorCutoff_contDiff.comp (contDiff_snd.div_const Y))
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ Icc ae af ×ˢ Ici (1/2:ℝ)
  · have hw := hW p ⟨hp.1, by change 0 < p.2; linarith [show (1/2:ℝ) ≤ p.2 from hp.2]⟩
    convert! ((hω.contDiffAt.mul hl.contDiffAt).mul hw).mul hn.contDiffAt using 1
    simp only [transferLift_eq_product he hf, Function.uncurry_def]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hc : IsClosed (Icc ae af ×ˢ Ici (1/2:ℝ)) := isClosed_Icc.prod isClosed_Ici
    filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
    by_cases h : ae < q.1 ∧ q.1 < af ∧ 1/2 < q.2
    · exact False.elim (hq ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.le⟩)
    · rw [transferLift, ite_eq_right h]

/-! ### Gamma measure: integral against the density and uniform ratios -/

/-- The integral of `g` against `μ_κ` is the integral of `g` against the Gamma density on
`(0, ∞)`. -/
theorem gammaMeasure_integral {κ : ℝ} (hκ : 0 < κ) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure κ) =
      ∫ x in Ioi (0:ℝ), (x^(κ-1) * Real.exp (-x) / Real.Gamma κ) * g x := by
  unfold gammaMeasure
  simp only [Real.rpow_eq_pow]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with x
    by_cases hx : 0 < x
    · simp only [ite_eq_left hx, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (show 0 ≤ x ^ (κ - 1) * Real.exp (-x) / Real.Gamma κ by
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le)
          (Real.Gamma_pos_of_pos hκ).le), indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
    · simp [hx]
  · apply Measurable.ennreal_ofReal
    exact Measurable.ite (by exact measurableSet_Ioi)
      (by
        exact ((Measurable.pow measurable_id measurable_const : Measurable fun x : ℝ => x ^
            (κ - 1)).mul
          (Real.continuous_exp.measurable.comp measurable_neg)).div measurable_const)
      measurable_const
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

/-- The Gamma measure is supported on the strictly positive half-line. -/
theorem gammaMeasure_ae_pos (κ : ℝ) : ∀ᵐ x ∂gammaMeasure κ, 0 < x := by
  unfold gammaMeasure
  simp only [Real.rpow_eq_pow]
  rw [ae_withDensity_iff (by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)]
  filter_upwards [] with x hx
  by_contra hn
  simp [hn] at hx

/-- Gamma moments are integrable. -/
theorem gammaMeasure_integrable_rpow {κ h : ℝ} (hκ : 0 < κ) (hh : -κ < h) :
    Integrable (fun x : ℝ => x ^ h) (gammaMeasure κ) := by
  unfold gammaMeasure
  simp only [Real.rpow_eq_pow]
  rw [integrable_withDensity_iff_integrable_smul' (by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hi := (Real.GammaIntegral_convergent (by linarith : 0 < κ + h)).div_const
    (Real.Gamma κ)
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  apply hi'.congr
  filter_upwards [] with x
  by_cases hx : 0 < x
  · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ite_eq_left hx,
      smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by
      have := Real.Gamma_pos_of_pos hκ
      have : 0 ≤ x ^ (κ - 1) := Real.rpow_nonneg hx.le _
      positivity)]
    rw [show κ + h - 1 = (κ - 1) + h by ring, Real.rpow_add hx]
    ring
  · simp [hx]

/-- The Gamma moment: for `κ > 0` and `h > -κ`, `∫ x^h dμ_κ = Γ(κ+h) / Γ(κ)`. -/
theorem gammaMeasure_moment {κ h : ℝ} (hκ : 0 < κ) (hh : -κ < h) :
    (∫ x : ℝ, x^h ∂gammaMeasure κ) = Real.Gamma (κ+h) / Real.Gamma κ := by
  rw [gammaMeasure_integral hκ]
  have he : (∫ x in Ioi (0:ℝ), (x^(κ-1) * Real.exp (-x) / Real.Gamma κ) * x^h) =
      (∫ x in Ioi (0:ℝ), Real.exp (-x) * x^(κ+h-1)) / Real.Gamma κ := by
    rw [← MeasureTheory.integral_div]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show κ+h-1 = (κ-1)+h by ring, Real.rpow_add hx]
    ring
  rw [he, ← Real.Gamma_eq_integral (by linarith : 0 < κ+h)]

/-- The Gamma ratio `Γ(κ+δ)/Γ(κ)` is bounded above and below by positive constants uniformly for
`δ ∈ [0, b]`. -/
theorem gammaRatio_uniform {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Icc (0:ℝ) b,
      Real.Gamma (κ+δ) / Real.Gamma κ ∈ Icc C⁻¹ C := by
  let G : ℝ → ℝ := fun δ => Real.Gamma (κ+δ) / Real.Gamma κ
  have hG : ContinuousOn G (Icc (0:ℝ) b) := by
    intro δ hδ
    exact (((Real.differentiableAt_Gamma (s := κ+δ) (by
        intro m
        have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hδ.1])).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).div_const _).continuousWithinAt
  have hpos (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) b) : 0 < G δ :=
    div_pos (Real.Gamma_pos_of_pos (by linarith [hδ.1])) (Real.Gamma_pos_of_pos hκ)
  obtain ⟨lo, hlo, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hb⟩ hG
  obtain ⟨hi, hhi, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hb⟩ hG
  have hm := hpos lo hlo
  refine ⟨max (1/G lo) (G hi), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro δ hδ
  constructor
  · have h := one_div_le_one_div_of_le (by positivity : 0 < 1/G lo)
      (le_max_left (1/G lo) (G hi))
    simp only [one_div, inv_inv] at h
    simpa only [one_div] using h.trans (hmin hδ)
  · exact (hmax hδ).trans (le_max_right _ _)

/-- For `y ∈ I = [a₀, a₁]`, every positive integer `n` and every `Y > 0`,
`(𝒯_Y W)(y, n) = W(y, n) ψ_num(n / Y)`. -/
theorem transferLift_integer_coefficients {ae a₀ a₁ af Y : ℝ} (h0 : ae < a₀) (h1 : a₁ < af)
    (W : ℝ → ℝ → ℂ) {y : ℝ} (hy : y ∈ Set.Icc a₀ a₁) {n : ℕ} (hn : 0 < n) :
    transferLift ae a₀ a₁ af Y W y (n : ℝ) = W y (n : ℝ) * (numeratorCutoff ((n : ℝ) / Y) : ℂ) := by
  exact transferLift_integer h0 h1 hy W (Nat.succ_le_iff.mpr hn)

/-- For `Y > 0`, `𝒯_Y W` vanishes outside `I^ext × [1/2, 2Y]`. -/
theorem transferLift_eq_zero_of_not_mem {ae a₀ a₁ af Y : ℝ} (hY : 0 < Y)
    (W : ℝ → ℝ → ℂ) {y n : ℝ}
    (hyn : (y, n) ∉ Set.Icc ae af ×ˢ Set.Icc (1 / 2 : ℝ) (2 * Y)) :
    transferLift ae a₀ a₁ af Y W y n = 0 := by
  by_contra hnz
  exact hyn (transferLift_support hY W hnz)

/-- Let `Y > 0`. If `W` is smooth on an open neighborhood of `I^ext × (0, ∞)`, then `𝒯_Y W` is
smooth on all of `ℝ²`. -/
theorem transferLift_contDiff {ae a₀ a₁ af Y : ℝ} (h0 : ae < a₀) (h1 : a₁ < af)
    (W : ℝ → ℝ → ℂ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : Set.Icc ae af ×ˢ Set.Ioi (0 : ℝ) ⊆ U)
    (hW : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2) U) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => transferLift ae a₀ a₁ af Y W p.1 p.2) := by
  apply transferLift_contDiff_of h0 h1 W
  intro p hp
  exact hW.contDiffAt (hU.mem_nhds (hsub hp))

/-- For fixed `f` and `0 ≤ δ ≤ 1/32`, where `δ = j / L`, there is a positive constant `C_f`
depending only on `f` with `C_f⁻¹ ≤ G_f(D, j) ≤ C_f`. -/
theorem gammaNormalizer_bounds (f : HolomorphicNewform) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ) (j : ℕ), 0 ≤ modelShift D j → modelShift D j ≤ 1 / 32 →
      C⁻¹ ≤ gammaNormalizer f D j ∧ gammaNormalizer f D j ≤ C := by
  have hκ : 0 < halfWeight f := by
    have h1 : 1 ≤ halfWeight f := one_le_halfWeight f
    linarith
  rcases gammaRatio_uniform hκ (by norm_num : (0 : ℝ) ≤ (1 / 32 : ℝ)) with ⟨C, hCpos, hC⟩
  refine ⟨C, hCpos, ?_⟩
  intro D j hδ0 hδ1
  have hδ : modelShift D j ∈ Icc (0 : ℝ) (1 / 32) := ⟨hδ0, hδ1⟩
  simpa [gammaNormalizer] using hC (modelShift D j) hδ

/-! ### Elementary inequalities used with the gamma measure -/

/-- The constant function is integrable against the gamma measure. -/
theorem gammaMeasure_integrable_const {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure κ) := by
  simpa [Real.rpow_zero] using (gammaMeasure_integrable_rpow hκ (by linarith : -κ < (0 : ℝ)))

/-- For `0 < δ`, `|log x| ≤ δ⁻¹(x^δ + x^{-δ})` on the positive reals. -/
lemma abs_log_le_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    |Real.log x| ≤ (1 / δ) * (x ^ δ + x ^ (-δ)) := by
  by_cases h1 : 1 ≤ x
  · have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx δ
    have hle1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hxδ
    have hlog : Real.log (x ^ δ) = δ * Real.log x := Real.log_rpow hx δ
    have hmain : δ * Real.log x ≤ x ^ δ := by linarith
    have hnonneg : 0 ≤ Real.log x := Real.log_nonneg h1
    calc
      |Real.log x| = Real.log x := abs_of_nonneg hnonneg
      _ ≤ x ^ δ / δ := by
        simpa [mul_comm] using (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hmain)
      _ ≤ (1 / δ) * (x ^ δ + x ^ (-δ)) := by
        rw [show x ^ δ / δ = (1 / δ) * x ^ δ by ring]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_pos_of_pos hx (-δ)).le)
          (one_div_pos.mpr hδ).le
  · have hx1 : x ≤ 1 := by linarith
    have hy : 1 ≤ x⁻¹ := by
      rw [one_le_inv₀ hx]
      exact hx1
    have hy' : 0 < x⁻¹ := inv_pos.mpr hx
    have hle1 : Real.log ((x⁻¹) ^ δ) ≤ (x⁻¹) ^ δ - 1 := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos hy' δ)
    have hlog : Real.log ((x⁻¹) ^ δ) = δ * Real.log (x⁻¹) := Real.log_rpow hy' δ
    have hmain : δ * Real.log (x⁻¹) ≤ (x⁻¹) ^ δ := by linarith
    have hloginv : Real.log (x⁻¹) = -Real.log x := by
      rw [Real.log_inv x]
    have hnonpos : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    calc
      |Real.log x| = -Real.log x := abs_of_nonpos hnonpos
      _ ≤ (1 / δ) * x ^ (-δ) := by
        have hxinv : x ^ (-δ) = (x⁻¹) ^ δ := by
          rw [Real.rpow_neg hx.le δ]
          rw [← Real.inv_rpow hx.le δ]
        have hmain' : Real.log (x⁻¹) ≤ (1 / δ) * x ^ (-δ) := by
          rw [hxinv]
          have hstep : Real.log (x⁻¹) ≤ (x⁻¹) ^ δ / δ :=
            (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hmain)
          simpa [div_eq_mul_inv, one_div, mul_comm] using hstep
        simpa only [← hloginv] using hmain'
      _ ≤ (1 / δ) * (x ^ δ + x ^ (-δ)) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_pos_of_pos hx δ).le)
          (one_div_pos.mpr hδ).le

/-- `(a + b)^m ≤ 2^m (a^m + b^m)` for nonnegative `a, b`. -/
lemma add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  by_cases h : a ≤ b
  · have hab : a + b ≤ 2 * b := by nlinarith
    calc
      (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by nlinarith) hab m
      _ = (2 : ℝ) ^ m * b ^ m := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (pow_nonneg ha m)) (by positivity)
  · have hab : a + b ≤ 2 * a := by nlinarith
    calc
      (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by nlinarith) hab m
      _ = (2 : ℝ) ^ m * a ^ m := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hb m)) (by positivity)

end AnalyticRankExpDecay
