module

public import AnalyticRankExpDecay.SecondMoment.Li.NumeratorFactor

import Mathlib.NumberTheory.LSeries.Nonvanishing

import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NumberTheory.Zeta.Inverse
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.Deletion.DyadicSum
import AnalyticRankExpDecay.SecondMoment.ElementaryBounds
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorBound
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import Mathlib.Tactic.Lemma

/-!
# The residual smoothing series: analytic properties of the residual

The analytic facts behind the residual smoothing of the Gauss–Euler factorization. The function
`ζ⁻¹` (extended by `0` at `s = 1`) is holomorphic on `Re s ≥ 1` and satisfies
`|ζ(z)⁻¹| ≪ log (3 + |Im z|)` on `1 ≤ Re z ≤ 5`; the finite products `∏_{p ∈ S} (1 - p^{-z})` do
not vanish there and have bounded inverses. The local factors of the regular numerator
`Z_{2,h}(·, ·, ·; k₁, 1)` are polynomials in `p^{-z}` (Deligne's bound), so `Z_{2,h}` is continuous
and holomorphic on Li's region. Together these give the size and the holomorphy in the first
variable of the residual `Y_h(α, β, s; k₁, 1)` on the box `0 ≤ Re α, Re β ≤ 2`.

## Main results

* `differentiableAt_analyticZetaInverse`: `ζ⁻¹` is holomorphic on `Re s ≥ 1`.
* `continuousOn_gaussRegularNumerator`, `differentiableOn_gaussRegularNumerator_comp`:
  continuity and holomorphy of `Z_{2,h}` on Li's region.
* `differentiableAt_inv_deletedSymmetricSquareL`: `L^{(S)}(z, sym² h)⁻¹` is holomorphic on
  `Re z ≥ 1`.
* `prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le`: `∏_{p ∈ S} (1 - p^{-z}) ≠ 0` with inverse of
  norm `≤ 2^{#S}` on `Re z ≥ 1`.
* `norm_gaussEulerResidual_le`: the size of `Y_h(α, β, s; k₁, 1)` on the box.
* `differentiableAt_gaussEulerResidual_left`: holomorphy of `Y_h` in `α`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### `ζ⁻¹` on `Re s ≥ 1` -/

/-- `ζ(s)⁻¹ → 0` as `s → 1`. -/
private lemma tendsto_inv_riemannZeta_one :
    Filter.Tendsto (fun s : ℂ => 1 / riemannZeta s) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℂ => s - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have : Filter.Tendsto (fun s : ℂ => s - 1) (nhds 1) (nhds (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.div riemannZeta_residue_one one_ne_zero
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [Pi.div_apply]
  by_cases hz : riemannZeta s = 0
  · simp [hz]
  · field_simp

/-- `ζ⁻¹` (with value `0` at `1`) is holomorphic at every point of `Re s ≥ 1`. -/
lemma differentiableAt_analyticZetaInverse {z : ℂ} (hz : 1 ≤ z.re) :
    DifferentiableAt ℂ analyticZetaInverse z := by
  have hne : ∀ s : ℂ, s ≠ 1 → 1 ≤ s.re → DifferentiableAt ℂ analyticZetaInverse s := by
    intro s hs hsre
    have hev : analyticZetaInverse =ᶠ[nhds s] fun w => 1 / riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      simp [analyticZetaInverse, hw]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev)
    exact (differentiableAt_const _).div (differentiableAt_riemannZeta hs)
      (riemannZeta_ne_zero_of_one_le_re hsre)
  rcases eq_or_ne z 1 with rfl | hz1
  · -- the removable singularity at `1`
    have hev1 : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, riemannZeta s ≠ 0 := by
      have := riemannZeta_residue_one.eventually (isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)))
      filter_upwards [this] with s hs
      intro h0
      apply hs
      simp [h0]
    obtain ⟨U, hU, hUz⟩ := (eventually_nhdsWithin_iff.mp hev1).exists_mem
    have hdiff : DifferentiableOn ℂ analyticZetaInverse U := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU]
      refine ⟨fun w hw => ?_, ?_⟩
      · obtain ⟨hwU, hw1⟩ := hw
        have hw1' : w ≠ 1 := hw1
        have hev : analyticZetaInverse =ᶠ[nhds w] fun w => 1 / riemannZeta w := by
          filter_upwards [isOpen_ne.mem_nhds hw1'] with x hx
          simp [analyticZetaInverse, hx]
        refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
        exact (differentiableAt_const _).div (differentiableAt_riemannZeta hw1')
          (hUz w hwU hw1')
      · rw [← continuousWithinAt_compl_self]
        have h0 : analyticZetaInverse 1 = 0 := by simp [analyticZetaInverse]
        unfold ContinuousWithinAt
        rw [h0]
        refine tendsto_inv_riemannZeta_one.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [analyticZetaInverse, show s ≠ 1 from hs]
    exact hdiff.differentiableAt hU
  · exact hne z hz1 hz

/-! ### The local factors of `Z_{2,h}` -/

private lemma norm_natCast_cpow_eq_rpow_re {p : ℕ} (hp : 2 ≤ p) (z : ℂ) :
    ‖(p : ℂ) ^ z‖ = (p : ℝ) ^ z.re := Complex.norm_natCast_cpow_of_pos (by omega) z

private lemma norm_natCast_cpow_neg_lt_one_of_two_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    ‖(p : ℂ) ^ (-z)‖ < 1 := by
  rw [norm_natCast_cpow_eq_rpow_re hp]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < p)) (by simpa using hz)

/-- The inverse symmetric-square local factor is a polynomial in `p^{-z}`: entire, and nonzero on
`Re z > 0`. -/
private lemma symmetricSquareLocalFactor_inv_differentiable_and_ne_zero (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) (p : ℕ) :
    Differentiable ℂ (fun z => (symmetricSquareLocalFactor h p z)⁻¹) ∧
      ∀ z : ℂ, 0 < z.re → (symmetricSquareLocalFactor h p z)⁻¹ ≠ 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set poly : Polynomial ℂ :=
      (formParameter h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p) with hpoly
    have e : ∀ z, (symmetricSquareLocalFactor h p z)⁻¹ = poly.eval ((p : ℂ) ^ (-z)) := by
      intro z
      unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
      rw [dite_eq_left hp, inv_inv]
      rfl
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨?_, fun z hz => ?_⟩
    · simp_rw [e]
      exact fun z => (Polynomial.differentiable poly).differentiableAt.comp z
        ((differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow (Or.inl hp0))
    · rw [e]
      exact hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero h p hp _
          (norm_natCast_cpow_neg_lt_one_of_two_le hp.two_le hz)
  · have e : ∀ z, (symmetricSquareLocalFactor h p z)⁻¹ = 1 := by
      intro z
      unfold symmetricSquareLocalFactor symmetricSquareLocalFactorOf
      rw [dite_eq_right hp, inv_one]
    simp_rw [e]
    exact ⟨differentiable_const _, fun _ _ => one_ne_zero⟩

private lemma differentiableAt_symmetricSquareLocalFactor (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) (p : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (symmetricSquareLocalFactor h p) z := by
  obtain ⟨hd, hne⟩ := symmetricSquareLocalFactor_inv_differentiable_and_ne_zero hRP h p
  have := (hd z).inv (hne z hz)
  convert this using 1
  funext w
  simp

/-- Each local factor of `Z_{2,h}(·,·,·;k₁,1)` is holomorphic (in the three variables) at every
point of Li's region with `η = 1/10`. -/
private lemma differentiableAt_gaussRegularLocalFactor (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    {k1 : ℤ} (hk1 : k1 ≠ 0) {p : ℕ} (hp : p.Prime) {x : ℂ × ℂ × ℂ}
    (hx : x ∈ liNumeratorRegion (1 / 10)) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ × ℂ => gaussRegularLocalFactor g h p x.1 x.2.1 x.2.2 k1 1)
      x := by
  classical
  obtain ⟨h1, h2, h3⟩ := hx
  have hp2 := hp.two_le
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hw : 1 - (p : ℂ) ^ (-(2 * x.2.2)) ≠ 0 := by
    intro h0
    have := norm_natCast_cpow_neg_lt_one_of_two_le hp2 (z := 2 * x.2.2) (by simp; linarith)
    rw [← sub_eq_zero.mp h0] at this
    simp at this
  have hu : (p : ℂ) ^ (-x.2.2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hp0 h.1
  have hab : 1 - (p : ℂ) ^ (-(1 + x.1 + x.2.1)) ≠ 0 := by
    intro h0
    have := norm_natCast_cpow_neg_lt_one_of_two_le hp2 (z := 1 + x.1 + x.2.1) (by simp; linarith)
    rw [← sub_eq_zero.mp h0] at this
    simp at this
  -- the norms entering the Hecke generating functions
  have hnorm : ∀ c : ℂ, -(1 / 20 : ℝ) ≤ c.re →
      ‖(p : ℂ) ^ (-(1 + c)) * ((p : ℂ) * (p : ℂ) ^ (-x.2.2))‖ < 1 ∧
      ‖(p : ℂ) ^ (-(1 + c)) * -((p : ℂ) * (p : ℂ) ^ (-x.2.2))‖ < 1 := by
    intro c hc
    have e1 : ‖(p : ℂ) ^ (-(1 + c)) * ((p : ℂ) * (p : ℂ) ^ (-x.2.2))‖ =
        (p : ℝ) ^ (-(c.re + x.2.2.re)) := by
      rw [norm_mul, norm_mul, norm_natCast_cpow_eq_rpow_re hp2, norm_natCast_cpow_eq_rpow_re hp2,
          Complex.norm_natCast]
      have hpos : (0 : ℝ) < p := by linarith
      rw [show (-(1 + c)).re = -1 + -c.re by simp; ring, show (-x.2.2).re = -x.2.2.re by simp,
        Real.rpow_add hpos, Real.rpow_neg_one]
      rw [show -(c.re + x.2.2.re) = -c.re + -x.2.2.re by ring, Real.rpow_add hpos]
      field_simp
    have hlt : (p : ℝ) ^ (-(c.re + x.2.2.re)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hpR (by norm_num at h3; linarith)
    refine ⟨by rw [e1]; exact hlt, ?_⟩
    rw [mul_neg, norm_neg, e1]; exact hlt
  obtain ⟨hn1, hn2⟩ := hnorm x.1 (by norm_num at h1; linarith)
  obtain ⟨hn3, hn4⟩ := hnorm x.2.1 (by norm_num at h2; linarith)
  have hQ := fun {X : ℂ} (hX : ‖X‖ < 1) =>
    reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp hX
  have hgls : DifferentiableAt ℂ
      (fun x : ℂ × ℂ × ℂ => gaussLocalSeries h p x.1 x.2.1 x.2.2 k1) x := by
    simp only [gaussLocalSeries, ite_eq_right hk1, localPairGenerating, localPairCoeff]
    fun_prop (disch := first | exact Or.inl hp0 | exact Or.inl hu | exact hw |
      (apply mul_ne_zero <;> apply hQ <;> assumption))
  have hL : ∀ (f : ℂ × ℂ × ℂ → ℂ), DifferentiableAt ℂ f x → 0 < (f x).re →
      DifferentiableAt ℂ (fun y => symmetricSquareLocalFactor h p (f y)) x := fun f hf hre =>
    (differentiableAt_symmetricSquareLocalFactor hRP h p hre).comp x hf
  have hp1 : ¬ p ∣ 1 := fun hd => hp.one_lt.ne' (Nat.dvd_one.mp hd)
  by_cases hpS : p ∈ badPrimes g
  · simp only [gaussRegularLocalFactor, ite_eq_left hpS]
    fun_prop (disch := first | exact Or.inl hp0 | exact hw)
  · simp only [gaussRegularLocalFactor, ite_eq_right hpS, ite_eq_right hp1]
    refine ((((((hgls.mul ?_).mul ?_).mul ?_).mul ?_).mul ?_).mul ?_)
    · fun_prop (disch := exact Or.inl hp0)
    · fun_prop (disch := exact Or.inl hp0)
    · fun_prop (disch := first | exact Or.inl hp0 | exact hab)
    · exact hL (fun y => 1 + 2 * y.1) (by fun_prop) (by simp; norm_num at h1; linarith)
    · exact hL (fun y => 1 + y.1 + y.2.1) (by fun_prop) (by simp; norm_num at h1 h2; linarith)
    · exact hL (fun y => 1 + 2 * y.2.1) (by fun_prop) (by simp; norm_num at h2; linarith)

/-- `Z_{2,h}(·,·,·;k₁,1)` is continuous on Li's region (`η = 1/10`). -/
lemma continuousOn_gaussRegularNumerator (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => gaussRegularNumerator g h x.1 x.2.1 x.2.2 k1 1)
      (liNumeratorRegion (1 / 10)) := by
  have hU := hRP.hasProdLocallyUniformlyOn_gaussRegularLocalFactor g h hh (1 / 10) (by norm_num)
    (by norm_num) k1 hsq hk1 1 le_rfl
  refine (hU : TendstoLocallyUniformlyOn _ _ _ _).continuousOn (Filter.Eventually.frequently
    (Filter.Eventually.of_forall fun I => ?_))
  refine continuousOn_finsetProd _ fun p _ => ?_
  intro x hx
  exact (differentiableAt_gaussRegularLocalFactor hRP g h hk1 p.2 hx).continuousAt
    |>.continuousWithinAt

/-- Slices of `Z_{2,h}` along a holomorphic curve inside Li's region are holomorphic. -/
lemma differentiableOn_gaussRegularNumerator_comp (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1)
    {U : Set ℂ} (hU : IsOpen U) (φ : ℂ → ℂ × ℂ × ℂ) (hφ : Differentiable ℂ φ)
    (hmaps : Set.MapsTo φ U (liNumeratorRegion (1 / 10))) :
    DifferentiableOn ℂ (fun w => gaussRegularNumerator g h (φ w).1 (φ w).2.1 (φ w).2.2 k1 1) U := by
  have hL := hRP.hasProdLocallyUniformlyOn_gaussRegularLocalFactor g h hh (1 / 10) (by norm_num)
    (by norm_num) k1 hsq hk1 1 le_rfl
  have h2 := (hL : TendstoLocallyUniformlyOn _ _ _ _).comp φ hmaps hφ.continuous.continuousOn
  refine h2.differentiableOn (Filter.Eventually.of_forall fun I => ?_) hU
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have := DifferentiableAt.finsetProd (𝕜 := ℂ) (u := I) fun p _ =>
    (differentiableAt_gaussRegularLocalFactor hRP g h hk1 p.2 (hmaps hw)).comp w (hφ w)
  convert this using 1
  funext x
  simp [Finset.prod_apply]

/-- The deleted symmetric-square reciprocal is holomorphic on `Re z ≥ 1`. -/
lemma differentiableAt_inv_deletedSymmetricSquareL (hRP : RamanujanPetersson)
    (h : HolomorphicNewform)
    (S : Finset ℕ) {z : ℂ} (hz : 1 ≤ z.re) :
    DifferentiableAt ℂ (fun z => (deletedSymmetricSquareL h S z)⁻¹) z := by
  have hL : Differentiable ℂ (symmetricSquareL h) := by
    have := isSymmetricSquareContinuation_symmetricSquareL hRP h
    unfold IsSymmetricSquareContinuation IsSymmetricSquareContinuationOf at this
    exact this.1
  obtain ⟨b, hb, hnz⟩ := symmetricSquareL_ne_zero_of_ge hRP h
  have hP : Differentiable ℂ (fun z => ∏ p ∈ S, (symmetricSquareLocalFactor h p z)⁻¹) := by
    intro w
    have := DifferentiableAt.finsetProd (𝕜 := ℂ) (u := S)
      (f := fun p z => (symmetricSquareLocalFactor h p z)⁻¹) fun p _ =>
        (symmetricSquareLocalFactor_inv_differentiable_and_ne_zero hRP h p).1 w
    convert this using 1
    funext x
    simp [Finset.prod_apply]
  have hne1 : symmetricSquareL h z ≠ 0 := by
    have hlog : 0 < Real.log (3 + |z.im|) := Real.log_pos (by linarith [abs_nonneg z.im])
    have := hnz z.re z.im (by
      have : 0 ≤ b / Real.log (3 + |z.im|) := div_nonneg hb.le hlog.le
      linarith)
    rwa [Complex.re_add_im] at this
  have hne2 : ∏ p ∈ S, (symmetricSquareLocalFactor h p z)⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ =>
        (symmetricSquareLocalFactor_inv_differentiable_and_ne_zero hRP h p).2 z (by linarith)
  have hD : DifferentiableAt ℂ (deletedSymmetricSquareL h S) z := by
    unfold deletedSymmetricSquareL
    exact (hL z).mul (hP z)
  have hne : deletedSymmetricSquareL h S z ≠ 0 := by
    unfold deletedSymmetricSquareL
    exact mul_ne_zero hne1 hne2
  exact hD.inv hne

/-! ### The residual `Y_h` -/

private lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- `|ζ(z)⁻¹| ≪ log(3+|Im z|)` on the strip `1 ≤ Re z ≤ 5`. -/
private lemma norm_analyticZetaInverse_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 5 →
      ‖analyticZetaInverse z‖ ≤ C * Real.log (3 + |z.im|) := by
  obtain ⟨b, hb, -, C1, hC1, hbd⟩ := exists_riemannZeta_ne_zero_inv_uniformBound
  set K : Set ℂ := (fun x : ℝ × ℝ => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I) ''
    (Set.Icc (1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hcont : ContinuousOn analyticZetaInverse K := by
    rintro _ ⟨x, hx, rfl⟩
    refine (differentiableAt_analyticZetaInverse ?_).continuousAt.continuousWithinAt
    simpa using hx.1.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C1 (max M 0), by positivity, ?_⟩
  intro z hz1 hz5
  have hlog3 : 1 ≤ Real.log (3 + |z.im|) := by
    have := one_lt_log_three
    have : Real.log 3 ≤ Real.log (3 + |z.im|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
    linarith
  by_cases him : 1 ≤ |z.im|
  · have hz1' : z ≠ 1 := by
      intro h; rw [h] at him; simp at him; linarith
    have hlog : 0 < Real.log (3 + |z.im|) := by linarith
    have h1 := hbd (z.re, z.im) ⟨him, by
      have : 0 ≤ b / Real.log (3 + |z.im|) := div_nonneg hb.le hlog.le
      simp only; linarith⟩
    simp only [Complex.re_add_im] at h1
    have e : analyticZetaInverse z = (riemannZeta z)⁻¹ := by
      simp [analyticZetaInverse, hz1']
    rw [e]
    calc ‖(riemannZeta z)⁻¹‖ ≤ C1 * Real.log (3 + |z.im|) := h1
      _ ≤ max C1 (max M 0) * Real.log (3 + |z.im|) := by
          gcongr; exact le_max_left _ _
  · push Not at him
    have hzK : z ∈ K := ⟨(z.re, z.im), ⟨⟨hz1, hz5⟩, ⟨by linarith [neg_abs_le z.im],
      by linarith [le_abs_self z.im]⟩⟩, by simp [Complex.re_add_im]⟩
    calc ‖analyticZetaInverse z‖ ≤ M := hM z hzK
      _ ≤ max C1 (max M 0) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ max C1 (max M 0) * Real.log (3 + |z.im|) := by
          have : 0 ≤ max C1 (max M 0) := by positivity
          nlinarith

/-- The Euler factors at `S` of `ζ` on `Re z ≥ 1`. -/
lemma prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {z : ℂ} (hz : 1 ≤ z.re) :
    (∏ p ∈ S, (1 - (p : ℂ) ^ (-z))) ≠ 0 ∧
      ‖(∏ p ∈ S, (1 - (p : ℂ) ^ (-z)))⁻¹‖ ≤ 2 ^ S.card := by
  have hfac : ∀ p ∈ S, (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-z)‖ := by
    intro p hp
    have hp2 := (hS p hp).two_le
    have h1 : ‖(p : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
      rw [norm_natCast_cpow_eq_rpow_re hp2]
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      calc (p : ℝ) ^ (-z).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
        _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-z))
    rw [norm_one] at this
    linarith
  have hne : (∏ p ∈ S, (1 - (p : ℂ) ^ (-z))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp h0 => by
    have := hfac p hp; rw [h0, norm_zero] at this; linarith
  refine ⟨hne, ?_⟩
  rw [norm_inv, norm_prod]
  have hlow : ((1 / 2 : ℝ)) ^ S.card ≤ ∏ p ∈ S, ‖1 - (p : ℂ) ^ (-z)‖ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => hfac p hp)
  calc (∏ p ∈ S, ‖1 - (p : ℂ) ^ (-z)‖)⁻¹ ≤ ((1 / 2 : ℝ) ^ S.card)⁻¹ :=
        inv_anti₀ (by positivity) hlow
    _ = 2 ^ S.card := by rw [one_div, inv_pow, inv_inv]

/-- `z ↦ ∏_{p ∈ S} (1 - p^{-z})` is entire. -/
lemma differentiableAt_prod_one_sub_prime_cpow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℂ) :
    DifferentiableAt ℂ (fun z => ∏ p ∈ S, (1 - (p : ℂ) ^ (-z))) z := by
  have := DifferentiableAt.finsetProd (𝕜 := ℂ) (u := S) (x := z)
    (f := fun p z => 1 - (p : ℂ) ^ (-z)) fun p hp => by
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
      fun_prop (disch := exact Or.inl hp0)
  convert this using 1
  funext x
  simp [Finset.prod_apply]

/-- The size of `Y_h(α, β, s; k₁, 1)` on the box `0 ≤ Re α, Re β ≤ 2`. -/
lemma norm_gaussEulerResidual_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) {s : ℂ}
    (hs : 3 / 5 ≤ s.re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 2 → 0 ≤ β.re → β.re ≤ 2 →
      ‖gaussEulerResidual g h α β s k1 1‖ ≤ K * (Real.log (3 + |(1 + α + β).im|) *
        (Real.log (3 + |(1 + 2 * α).im|) ^ 2 * Real.log (3 + |(1 + α + β).im|) ^ 2 *
          Real.log (3 + |(1 + 2 * β).im|) ^ 2)) := by
  obtain ⟨CZ, hCZ0, hCZ⟩ := hRP.exists_norm_gaussRegularNumerator_le g h hh (1 / 10) (by norm_num)
    (by norm_num) 1 one_pos
  obtain ⟨Cζ, hCζ0, hζ⟩ := norm_analyticZetaInverse_le
  obtain ⟨b, hb, CL, hCL0, hL⟩ := deletedSymmetricSquareL_inv_uniformBound hRP h (badPrimes g)
  refine ⟨CZ * (Cζ * 2 ^ (badPrimes g).card) * (CL * (CL * CL)), by positivity, ?_⟩
  intro α β ha0 ha2 hb0 hb2
  have hZ : ‖gaussRegularNumerator g h α β s k1 1‖ ≤ CZ := by
    have := hCZ k1 hsq hk1 1 le_rfl (α, β, s) ⟨by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith⟩
    simpa using this
  have hreg : ∀ z : ℂ, 1 ≤ z.re → z ∈ {s : ℂ | 1 - b / Real.log (3 + |s.im|) ≤ s.re} := by
    intro z hz
    have hlog : 0 < Real.log (3 + |z.im|) := Real.log_pos (by linarith [abs_nonneg z.im])
    have : 0 ≤ b / Real.log (3 + |z.im|) := div_nonneg hb.le hlog.le
    change 1 - b / Real.log (3 + |z.im|) ≤ z.re
    linarith
  have hL1 := hL (1 + 2 * α) (hreg _ (by simp; linarith))
  have hL2 := hL (1 + α + β) (hreg _ (by simp; linarith))
  have hL3 := hL (1 + 2 * β) (hreg _ (by simp; linarith))
  simp only at hL1 hL2 hL3
  have hzre1 : 1 ≤ (1 + α + β).re := by simp; linarith
  have hzre5 : (1 + α + β).re ≤ 5 := by simp; linarith
  have hζ1 := hζ (1 + α + β) hzre1 hzre5
  obtain ⟨-, hP⟩ := prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le (badPrimes g)
      (fun _ => g.prime_of_mem_badPrimes) hzre1
  have hA : ‖analyticZetaInverse (1 + α + β) /
      ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + α + β)))‖ ≤
      Cζ * Real.log (3 + |(1 + α + β).im|) * 2 ^ (badPrimes g).card := by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul hζ1 hP (norm_nonneg _) (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 + |(1 + α + β).im| by
        linarith [abs_nonneg (1 + α + β).im])
      positivity)
  unfold gaussEulerResidual
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hl1 : 0 ≤ Real.log (3 + |(1 + α + β).im|) :=
    Real.log_nonneg (by linarith [abs_nonneg (1 + α + β).im])
  calc ‖gaussRegularNumerator g h α β s k1 1‖ *
        ‖analyticZetaInverse (1 + α + β) / ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + α + β)))‖ *
        ‖(deletedSymmetricSquareL h (badPrimes g) (1 + 2 * α))⁻¹‖ *
        ‖(deletedSymmetricSquareL h (badPrimes g) (1 + α + β))⁻¹‖ *
        ‖(deletedSymmetricSquareL h (badPrimes g) (1 + 2 * β))⁻¹‖
      ≤ CZ * (Cζ * Real.log (3 + |(1 + α + β).im|) * 2 ^ (badPrimes g).card) *
        (CL * Real.log (3 + |(1 + 2 * α).im|) ^ 2) *
        (CL * Real.log (3 + |(1 + α + β).im|) ^ 2) *
        (CL * Real.log (3 + |(1 + 2 * β).im|) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- `Y_h(·, β, s)` is holomorphic on `Re α ≥ 0` when `Re β ≥ 0`. -/
lemma differentiableAt_gaussEulerResidual_left (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {k1 : ℤ} (hk1 : k1 ≠ 0) (hsq : Squarefree k1) {s : ℂ}
    (hs : 3 / 5 ≤ s.re) {α β : ℂ} (ha : 0 ≤ α.re) (hb : 0 ≤ β.re) :
    DifferentiableAt ℂ (fun a => gaussEulerResidual g h a β s k1 1) α := by
  have hU : IsOpen {w : ℂ | -(1 / 20 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hZ := differentiableOn_gaussRegularNumerator_comp hRP g h hh hk1 hsq hU (fun w => (w, β, s))
      (by fun_prop)
    (fun w hw => ⟨by norm_num at hw ⊢; linarith, by norm_num; linarith, by norm_num; linarith⟩)
  have hZα : DifferentiableAt ℂ (fun a => gaussRegularNumerator g h a β s k1 1) α :=
    hZ.differentiableAt (hU.mem_nhds (by change -(1 / 20 : ℝ) < α.re; linarith))
  have hre : 1 ≤ (1 + α + β).re := by simp; linarith
  obtain ⟨hPne, -⟩ := prod_one_sub_prime_cpow_ne_zero_and_norm_inv_le (badPrimes g)
      (fun _ => g.prime_of_mem_badPrimes) hre
  unfold gaussEulerResidual
  refine ((((hZα.mul ?_).mul ?_).mul ?_).mul (differentiableAt_const _))
  · refine DifferentiableAt.div ?_ ?_ hPne
    · exact (differentiableAt_analyticZetaInverse hre).comp (f := fun a : ℂ => 1 + a + β) α
        (by fun_prop)
    · exact (differentiableAt_prod_one_sub_prime_cpow _ (fun _ => g.prime_of_mem_badPrimes) _).comp
        (f := fun a : ℂ => 1 + a + β) α (by fun_prop)
  · exact (differentiableAt_inv_deletedSymmetricSquareL hRP h _ (z := 1 + 2 * α)
      (by simp; linarith)).comp
      (f := fun a : ℂ => 1 + 2 * a) α (by fun_prop)
  · exact (differentiableAt_inv_deletedSymmetricSquareL hRP h _ hre).comp
      (f := fun a : ℂ => 1 + a + β) α
      (by fun_prop)

end AnalyticRankExpDecay

end
