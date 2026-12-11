module

public import AnalyticRankExpDecay.Mollifier.Defs

/-!
# The arithmetic Fourier transform and the quadratic Poisson transform

The Fourier transform `ℱ₂(F)(y) = ∫ F(t) e^{-2πity} dt` (`arithmeticFourier`) of §5 of
*Exponential tails for analytic ranks of quadratic twists* is Mathlib's `𝓕`, and the quadratic
Poisson transform `F̃(y) = ∫ F(t) (cos 2πty + sin 2πty) dt` (`quadraticPoissonTransform`) of an
integrable `F` is the combination `F̃(y) = (1+i)/2 ℱ₂(F)(y) + (1-i)/2 ℱ₂(F)(-y)`. We also record
that the samples of a Schwartz function on a lattice `c ℤ`, `c ≠ 0`, are summable.

## Main results

* `arithmeticFourier_eq_fourier`: `ℱ₂(F) = 𝓕 F`.
* `quadraticPoissonTransform_eq`: `F̃(y) = (1+i)/2 ℱ₂(F)(y) + (1-i)/2 ℱ₂(F)(-y)` for integrable
  `F`.
* `summable_schwartz_mul_int`: `n ↦ G(n c)` is summable over `ℤ` for a Schwartz function `G`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

open MeasureTheory

open scoped FourierTransform SchwartzMap

namespace AnalyticRankExpDecay

/-- The arithmetic Fourier transform is Mathlib's Fourier transform. -/
theorem arithmeticFourier_eq_fourier (F : ℝ → ℂ) (y : ℝ) :
    arithmeticFourier F y = 𝓕 F y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold arithmeticFourier
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- The integrand of the arithmetic Fourier transform of an integrable function is
integrable. -/
theorem integrable_arithmeticFourier_integrand {F : ℝ → ℂ} (hF : Integrable F) (y : ℝ) :
    Integrable (fun t : ℝ => F t * Complex.exp ((-2 * Real.pi * t * y : ℝ) * Complex.I)) := by
  refine hF.mul_bdd (c := 1) (by fun_prop : Continuous fun t : ℝ =>
    Complex.exp ((-2 * Real.pi * t * y : ℝ) * Complex.I)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Complex.norm_exp]
  simp

/-- `F̃(y) = (1+i)/2 ℱ₂(F)(y) + (1-i)/2 ℱ₂(F)(-y)` for an integrable function `F`. -/
theorem quadraticPoissonTransform_eq (F : ℝ → ℂ) (hF : Integrable F) (y : ℝ) :
    quadraticPoissonTransform F y =
      ((1 + Complex.I) / 2) * arithmeticFourier F y +
      ((1 - Complex.I) / 2) * arithmeticFourier F (-y) := by
  have he (t : ℝ) :
      ((Real.cos (2 * Real.pi * t * y) + Real.sin (2 * Real.pi * t * y) : ℝ) : ℂ) * F t =
      ((1 + Complex.I) / 2) *
        (F t * Complex.exp ((-2 * Real.pi * t * y : ℝ) * Complex.I)) +
      ((1 - Complex.I) / 2) *
        (F t * Complex.exp ((-2 * Real.pi * t * (-y) : ℝ) * Complex.I)) := by
    have hneg : -2 * Real.pi * t * y = -(2 * Real.pi * t * y) := by ring
    have hpos : -2 * Real.pi * t * (-y) = 2 * Real.pi * t * y := by ring
    rw [hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hA : ∀ z : ℝ, arithmeticFourier F z =
      ∫ t : ℝ, F t * Complex.exp ((-2 * Real.pi * t * z : ℝ) * Complex.I) := by
    intro z
    unfold arithmeticFourier
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    push_cast
    ring_nf
  unfold quadraticPoissonTransform
  simp_rw [he]
  rw [integral_add ((integrable_arithmeticFourier_integrand hF y).const_mul _)
    ((integrable_arithmeticFourier_integrand hF (-y)).const_mul _), integral_const_mul,
    integral_const_mul, hA, hA]

/-- The samples `n ↦ G(n c)` of a Schwartz function on a lattice `c ℤ`, `c ≠ 0`, are absolutely
summable. -/
theorem summable_schwartz_mul_int (G : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) :
    Summable (fun n : ℤ => G ((n : ℝ) * c)) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  let H : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e G
  have hH (t : ℝ) : H t = G (t * c) := by
    simp [H, e, ContinuousLinearEquiv.unitsEquivAut_apply]
  have hsum : Summable (fun n : ℤ => H (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((H.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  simpa only [hH] using hsum

end AnalyticRankExpDecay

end
