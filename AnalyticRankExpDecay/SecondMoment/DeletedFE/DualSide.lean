module

public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.Analysis.Complex.ContourPoleShift
import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.SecondMoment.DeletedFE.ContourShift
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.Bounds
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.RootNumber.RootSign
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The deleted functional equation with dual sums; bounds at zero frequency

The Li polynomial `P_h(m; N, t)` of a fundamental discriminant `m = δ e` is first written, through
the deleted Dirichlet series, as a sum over `a ∣ P_g²` of Mellin integrals of the Li cutoff against
`L(1/2 + it + w, h_δ ⊗ χ_e)` on `Re w = 1`. The two contour shifts and the functional equation of
`DeletedFE.ContourShift` turn each integral into a dual series, and splitting the dual variable
into its `S_g`-smooth and `P_g`-coprime parts gives the functional equation with deleted primes.

The last section bounds the analytic continuation of the square-pair series and the non-polar
part of its residue, near the polar line, as used for the zero-frequency term.

## Main results

* `liPolynomialG_eq_dual_sum`: the functional equation with deleted primes,
  `P_h(m;N,t) = ε C_e^{-2it} ∑_{a ∣ P_g²} E[a] a^{-1/2-it} ∑_b ∑_n … 𝒢_t(b n N / (a C_e²))`.
* `norm_prod_one_sub_prime_cpow_le`: `‖∏_{p ∈ S_g} (1 - p^{-z})‖ ≤ 2^{|S_g|}` for `Re z ≥ 0`.
* `norm_squarePairContinuation_le`: the bound for the continued square-pair series off the polar
  line.
* `norm_squarePairResidue_le`: the bound for the non-polar factor of its residue.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology Set MeasureTheory

/-! ### The dual expansion -/

private lemma norm_natCast_cpow_eq_rpow_re (N : ℕ) (s : ℂ) (hN : 0 < N) :
    ‖(N : ℂ) ^ s‖ = (N : ℝ) ^ s.re := by
  have := Complex.norm_natCast_cpow_of_pos hN s
  exact this

/-- **Expansion on `Re w = -c`.** -/
private theorem verticalIntegral_dualIntegrand_eq_tsum (hRP : RamanujanPetersson)
    {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    (t : ℝ) {X Y c : ℝ} (hX : 0 < X) (hY : 0 < Y) (hc : 1 < c) :
    verticalIntegral (-c) (dualIntegrand (primitiveSeed h δ) e t X Y) =
        primitiveRootNumber (primitiveSeed h δ) e * (X : ℂ) ^ (-(2 * (t : ℂ) * Complex.I)) *
          ∑' N : ℕ, seedCoeff (primitiveSeed h δ) e N *
            (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
            liDualKernel (weight (primitiveSeed h δ)) t (N * Y / X ^ 2) c ∧
      Summable (fun N : ℕ => seedCoeff (primitiveSeed h δ) e N *
            (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
            liDualKernel (weight (primitiveSeed h δ)) t (N * Y / X ^ 2) c) := by
  set H := primitiveSeed h δ with hH
  set k := weight H
  set ε := primitiveRootNumber H e
  set Ec : ℂ := ε * (X : ℂ) ^ (-(2 * (t : ℂ) * Complex.I))
  set κ : ℝ → ℂ := fun y => dualKernelIntegrand k t ((-c : ℂ) + (y : ℂ) * Complex.I)
  have hκ : Integrable κ := dualKernelIntegrand_integrable k H.two_le_k t hc
  set B : ℝ := ∫ y, ‖κ y‖
  have hB0 : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  -- coefficients
  set a : ℕ → ℂ := fun N => seedCoeff H e N * (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I))
  obtain ⟨hsumc, -⟩ := seedCoeff_hasSum_twistL hRP hh hδ he hecop
    (s := ((1 / 2 + c : ℝ) : ℂ)) (by simp; linarith)
  -- the line
  set w : ℝ → ℂ := fun y => (-c : ℂ) + (y : ℂ) * Complex.I
  have hwre : ∀ y, (w y).re = -c := fun y => by simp [w]
  -- the terms
  set T : ℕ → ℝ → ℂ := fun N y => a N * Ec * (κ y * (((N * Y / X ^ 2 : ℝ)) : ℂ) ^ (w y))
  have hxpos : ∀ N : ℕ, 0 < N → 0 < (N : ℝ) * Y / X ^ 2 := fun N hN => by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hnormT : ∀ N y, ‖T N y‖ = ‖seedCoeff H e N * (N : ℂ) ^ (-((1 / 2 + c : ℝ) : ℂ))‖ *
      (‖Ec‖ * (Y / X ^ 2) ^ (-c)) * ‖κ y‖ := by
    intro N y
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [T, a, seedCoeff_zero]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [T, a, norm_mul]
    rw [norm_natCast_cpow_eq_rpow_re N _ hN, norm_natCast_cpow_eq_rpow_re N _ hN,
      norm_ofReal_cpow_eq_rpow_re (hxpos N hN), hwre]
    have h1 : (-(1 / 2 - (t : ℂ) * Complex.I)).re = -(1 / 2) := by simp
    have h2 : (-((1 / 2 + c : ℝ) : ℂ)).re = -(1 / 2 + c) := by simp
    rw [h1, h2]
    rw [show ((N : ℝ) * Y / X ^ 2) = (N : ℝ) * (Y / X ^ 2) by ring,
      Real.mul_rpow hNr.le (by positivity)]
    rw [show -(1 / 2 + c) = -(1 / 2) + -c by ring, Real.rpow_add hNr]
    ring
  have hTint : ∀ N, Integrable (T N) := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have : T N = fun _ => 0 := by
        funext y; subst hN; simp [T, a, seedCoeff_zero]
      rw [this]; exact integrable_zero _ _ _
    refine Integrable.mono' ((hκ.norm.const_mul (‖a N‖ * ‖Ec‖ * ((N * Y / X ^ 2) ^ (-c))))) ?_
      (Eventually.of_forall fun y => ?_)
    · refine (aestronglyMeasurable_const.mul (hκ.aestronglyMeasurable.mul ?_))
      exact (Continuous.aestronglyMeasurable (continuous_const.cpow (by fun_prop)
        (fun _ => Or.inl (by exact_mod_cast (hxpos N hN)))))
    · simp only [T, norm_mul]
      rw [norm_ofReal_cpow_eq_rpow_re (hxpos N hN), hwre]
      apply le_of_eq; ring
  have hTsum : Summable (fun N => ∫ y, ‖T N y‖) := by
    have : (fun N => ∫ y, ‖T N y‖) = fun N =>
        ‖seedCoeff H e N * (N : ℂ) ^ (-((1 / 2 + c : ℝ) : ℂ))‖ *
          (‖Ec‖ * (Y / X ^ 2) ^ (-c)) * B := by
      funext N
      simp only [hnormT]
      rw [integral_const_mul]
    rw [this]
    exact (hsumc.mul_right _).mul_right _
  -- pointwise expansion of the integrand
  have hpt : ∀ y, dualIntegrand H e t X Y (w y) = ∑' N, T N y := by
    intro y
    have hs : 1 < (1 / 2 - ((t : ℂ) * Complex.I + w y)).re := by
      simp [w]; linarith
    obtain ⟨-, hL⟩ := seedCoeff_hasSum_twistL hRP hh hδ he hecop hs
    unfold dualIntegrand
    rw [← hL.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun N => ?_)
    exact dualIntegrand_term_eq H e t hX hY N (w y)
  -- the kernel values
  have hker : ∀ N, (1 / (2 * (Real.pi : ℂ))) * ∫ y, T N y =
      a N * Ec * liDualKernel k t (N * Y / X ^ 2) c := by
    intro N
    rw [← liDualKernel_eq_reflect]
    unfold verticalIntegral
    simp only [T, κ, w, Complex.ofReal_neg]
    rw [integral_const_mul]
    ring
  have hfub : ∫ y, ∑' N, T N y = ∑' N, ∫ y, T N y :=
    (integral_tsum_of_summable_integral_norm hTint hTsum).symm
  -- summability of the result
  have hsumT : Summable (fun N => ∫ y, T N y) :=
    Summable.of_norm_bounded hTsum (fun N => norm_integral_le_integral_norm _)
  have hsum2 : Summable (fun N => a N * Ec * liDualKernel k t (N * Y / X ^ 2) c) := by
    have := hsumT.mul_left (1 / (2 * (Real.pi : ℂ)))
    simpa only [hker] using this
  have hEc : Ec ≠ 0 := by
    have hε : ε ≠ 0 := by
      rcases primitiveRootNumber_eq_one_or_eq_neg_one H e with h1 | h1 <;> simp [ε, h1]
    refine mul_ne_zero hε ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h0; exact absurd (Complex.ofReal_eq_zero.mp h0) hX.ne'
  have hsum3 : Summable (fun N => a N * liDualKernel k t (N * Y / X ^ 2) c) := by
    have := hsum2.mul_right Ec⁻¹
    refine this.congr (fun N => ?_)
    field_simp
  refine ⟨?_, hsum3⟩
  unfold verticalIntegral
  have hint : (fun y : ℝ => dualIntegrand H e t X Y (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      fun y => ∑' N, T N y := by
    funext y
    rw [← hpt y]
    simp [w]
  rw [hint, hfub, ← tsum_mul_left]
  rw [show (∑' N, a N * liDualKernel k t (N * Y / X ^ 2) c) =
    ∑' N, a N * liDualKernel k t (N * Y / X ^ 2) c from rfl]
  rw [← tsum_mul_left]
  congr 1
  funext N
  rw [hker N]
  ring

/-- **The dual identity for one Mellin integral**: for `Y > 0` and `c > 1`,
`𝒱_1(𝔐G(w) Y^w L(1/2+it+w)) = ε X^{-2it} ∑_N λ_{h_δ}(N) χ_e(N) N^{-1/2+it} 𝒢_t(NY/X²)`. -/
private theorem verticalIntegral_twistL_eq_dual_tsum (hRP : RamanujanPetersson)
    {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    (t : ℝ) {Y c : ℝ} (hY : 0 < Y) (hc : 1 < c) :
    verticalIntegral 1 (fun w => mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w * (Y : ℂ) ^ w *
        twistL (primitiveSeed h δ) e (1 / 2 + (t : ℂ) * Complex.I + w)) =
        primitiveRootNumber (primitiveSeed h δ) e *
          (((Real.sqrt (level (primitiveSeed h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) : ℝ) : ℂ) ^
            (-(2 * (t : ℂ) * Complex.I))) *
          ∑' N : ℕ, seedCoeff (primitiveSeed h δ) e N *
            (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
            liDualKernel (weight (primitiveSeed h δ)) t
              (N * Y / (Real.sqrt (level (primitiveSeed h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi)) ^ 2)
              c ∧
      Summable (fun N : ℕ => seedCoeff (primitiveSeed h δ) e N *
            (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
            liDualKernel (weight (primitiveSeed h δ)) t
              (N * Y / (Real.sqrt (level (primitiveSeed h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi)) ^ 2)
              c) := by
  set H := primitiveSeed h δ with hH
  set X : ℝ := Real.sqrt (level H : ℝ) * |(e : ℝ)| / (2 * Real.pi) with hXdef
  have hq : (1 : ℝ) ≤ (level H : ℝ) := by exact_mod_cast H.one_le_q
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne_zero
  have hX : 0 < X := by
    rw [hXdef]; apply div_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (abs_pos.mpr he0))
    positivity
  obtain ⟨hexp, hsum⟩ := verticalIntegral_dualIntegrand_eq_tsum hRP hh hδ he hecop t hX hY hc
  refine ⟨?_, hsum⟩
  rw [verticalIntegral_twistL_one_eq_neg_half hRP H t hY, ← hexp,
    ← verticalIntegral_dualIntegrand_shift_left hRP H t hX hY hc]
  unfold verticalIntegral
  refine congrArg (fun u => (1 / (2 * (Real.pi : ℂ))) * u) ?_
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  unfold dualIntegrand
  have hz : |((t : ℂ) * Complex.I + (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re| < 1 := by
    simp; norm_num [abs_of_neg]
  have hfe := twistL_primitiveSeed_functional_equation hh hδ he hecop hz
  rw [← hXdef] at hfe
  rw [show (1 / 2 + (t : ℂ) * Complex.I + (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
    1 / 2 + ((t : ℂ) * Complex.I + (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) by ring, hfe]

/-- **Mellin side**: `P_h(m;N,t) = ∑_{a ∣ P²} E[a] a^{-1/2-it} 𝒱_1(𝔐G(w) (N/a)^w L(1/2+it+w))`. -/
private theorem liPolynomialG_eq_sum_verticalIntegral (hRP : RamanujanPetersson)
    {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {N : ℝ} (hN : 0 < N) (t : ℝ) {m δ e : ℤ}
    (hm : IsFundamental m) (hδ : δ ∈ fixedDiscriminants g) (he : IsFundamental e)
        (hecop : IsCoprime e (badProduct g : ℤ)) (hsplit : m = δ * e) :
    liPolynomialG g h m N t =
      ∑ a ∈ (badProduct g ^ 2).divisors,
        deletedEulerNumerator g h δ e a * (a : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) *
          verticalIntegral 1 (fun w => mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w *
            ((N / a : ℝ) : ℂ) ^ w *
            twistL (primitiveSeed h δ) e (1 / 2 + (t : ℂ) * Complex.I + w)) := by
  classical
  obtain ⟨hsum32, -⟩ := seedCoeff_hasSum_twistL hRP hh hδ he hecop
    (s := ((3 / 2 : ℝ) : ℂ)) (by simp; norm_num)
  set H := primitiveSeed h δ with hH
  set P := badProduct g
  set MG := mellinTransform (fun y : ℝ => (liCutoff y : ℂ))
  set s0 : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  -- coefficients
  set b : ℕ → ℂ := fun n => if 0 < n ∧ Nat.Coprime n P then
    seedCoeff H e n * (n : ℂ) ^ (-s0) else 0 with hbdef
  -- Step 1: the polynomial as a tsum
  have hstep1 : liPolynomialG g h m N t = ∑' n : ℕ, b n * (liCutoff (n / N) : ℂ) := by
    unfold liPolynomialG liPolynomial
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊4 * N⌋₊)]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hc : Nat.Coprime n P
      · rw [ite_eq_left hc]
        simp only [b, ite_eq_left (show 0 < n ∧ Nat.Coprime n P from ⟨hn1, hc⟩)]
        rw [liCoeff_eq_seedCoeff hh hm hδ he hecop hsplit hn1 hc]
        unfold seedCoeff
        rw [show -(1 / 2 : ℂ) - (t : ℂ) * Complex.I = -s0 by simp [s0]; ring]
      · rw [ite_eq_right hc]
        simp only [b, ite_eq_right (fun h' : 0 < n ∧ Nat.Coprime n P => hc h'.2), zero_mul]
    · intro n hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with hn | hn
      · have : n = 0 := by omega
        simp [b, this]
      · have hlt : 4 * N < n := by
          have := Nat.lt_floor_add_one (4 * N)
          have h2 : ((⌊4 * N⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        have : liCutoff (n / N) = 0 := by
          apply liCutoff_eq_zero_of_ge
          rw [le_div_iff₀ hN]; linarith
        simp [this]
  -- Step 2: Mellin inversion inside and Fubini
  set ψ : ℕ → ℝ → ℂ := fun n y =>
    b n * (MG ((1 : ℂ) + (y : ℂ) * Complex.I) *
      (((n / N : ℝ) : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I))))
  have hMGint : Integrable (fun y : ℝ => MG ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
    have := liCutoff_mellin_verticalIntegrable 1
    simpa [Complex.VerticalIntegrable] using this
  have hb0 : ∀ n, b n ≠ 0 → 0 < n := by
    intro n hn; by_contra h0
    exact hn (by simp only [b]; rw [ite_eq_right (fun h' => h0 h'.1)])
  have hnormψ : ∀ n y, ‖ψ n y‖ = ‖b n‖ * ((n : ℝ) / N) ^ (-1 : ℝ) *
      ‖MG ((1 : ℂ) + (y : ℂ) * Complex.I)‖ := by
    intro n y
    by_cases hbn : b n = 0
    · simp [ψ, hbn]
    have hn := hb0 n hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ψ, norm_mul]
    rw [norm_ofReal_cpow_eq_rpow_re (div_pos hnr hN)]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    ring
  have hψint : ∀ n, Integrable (ψ n) := by
    intro n
    by_cases hbn : b n = 0
    · have : ψ n = fun _ => 0 := by funext y; simp [ψ, hbn]
      rw [this]; exact integrable_zero _ _ _
    have hn := hb0 n hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    refine Integrable.mono' (hMGint.norm.const_mul (‖b n‖ * ((n : ℝ) / N) ^ (-1 : ℝ))) ?_
      (Eventually.of_forall fun y => by rw [hnormψ])
    refine aestronglyMeasurable_const.mul (hMGint.aestronglyMeasurable.mul ?_)
    exact (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by
      exact_mod_cast (div_pos hnr hN)))).aestronglyMeasurable
  have hbsum : Summable (fun n => ‖b n‖ * ((n : ℝ) / N) ^ (-1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((hsum32.mul_left N))
    by_cases hbn : b n = 0
    · rw [hbn, norm_zero, zero_mul]; positivity
    have hn := hb0 n hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < n ∧ Nat.Coprime n P := by
      by_contra hc; exact hbn (by simp only [b]; rw [ite_eq_right hc])
    simp only [b, ite_eq_left hc, norm_mul]
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.norm_natCast_cpow_of_pos hn]
    have h1 : (-s0).re = -(1 / 2) := by simp [s0]
    have h2 : (-(((3 / 2 : ℝ)) : ℂ)).re = -(3 / 2) := by simp
    rw [h1, h2, Real.div_rpow hnr.le hN.le, Real.rpow_neg_one N, Real.rpow_neg_one]
    rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hnr, Real.rpow_neg_one]
    apply le_of_eq; field_simp
  have hψsum : Summable (fun n => ∫ y, ‖ψ n y‖) := by
    have : (fun n => ∫ y, ‖ψ n y‖) = fun n => ‖b n‖ * ((n : ℝ) / N) ^ (-1 : ℝ) *
        ∫ y : ℝ, ‖MG ((1 : ℂ) + (y : ℂ) * Complex.I)‖ := by
      funext n; simp only [hnormψ]; rw [integral_const_mul]
    rw [this]; exact hbsum.mul_right _
  have hstep2 : ∑' n : ℕ, b n * (liCutoff (n / N) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ∑' n, ψ n y := by
    rw [← integral_tsum_of_summable_integral_norm hψint hψsum, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    by_cases hbn : b n = 0
    · simp [ψ, hbn]
    have hn := hb0 n hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← liCutoff_mellin_inversion 1 (div_pos hnr hN)]
    unfold verticalIntegral
    simp only [ψ]
    rw [integral_const_mul]
    push_cast
    ring
  -- Step 3: the tsum inside is the deleted series times `N^w`
  have hinner : ∀ y : ℝ, ∑' n, ψ n y = MG ((1 : ℂ) + (y : ℂ) * Complex.I) *
      (N : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
      (twistL H e (s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)) *
        ∑ a ∈ (P ^ 2).divisors, deletedEulerNumerator g h δ e a *
          (a : ℂ) ^ (-(s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
    intro y
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hs : 1 < (s0 + w).re := by norm_num [s0, w]
    have hD := deletedDirichlet_hasSum hRP hh hδ he hecop hs
    rw [← hD.tsum_eq, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    simp only [ψ, b]
    by_cases hc : 0 < n ∧ Nat.Coprime n P
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hnr : (0 : ℝ) < n := by exact_mod_cast hc.1
      rw [ofReal_div_cpow_neg hnr hN]
      have hnc : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
      rw [hnc, show -(s0 + w) = -s0 + -w by ring,
        Complex.cpow_add (x := (n : ℂ)) (-s0) (-w) (by exact_mod_cast hc.1.ne')]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]; ring
  -- distributing the finite sum
  rw [hstep1, hstep2]
  simp_rw [hinner]
  have hpt : ∀ y : ℝ, MG ((1 : ℂ) + (y : ℂ) * Complex.I) *
      (N : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
      (twistL H e (s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)) *
        ∑ a ∈ (P ^ 2).divisors, deletedEulerNumerator g h δ e a *
          (a : ℂ) ^ (-(s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)))) =
      ∑ a ∈ (P ^ 2).divisors, deletedEulerNumerator g h δ e a * (a : ℂ) ^ (-s0) *
        (MG ((1 : ℂ) + (y : ℂ) * Complex.I) *
          ((N / a : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
          twistL H e (s0 + ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
    intro y
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have har : (0 : ℝ) < a := by exact_mod_cast ha0
    have hac : ((a : ℝ) : ℂ) = (a : ℂ) := by push_cast; rfl
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hdiv : ((N / a : ℝ) : ℂ) ^ w = (N : ℂ) ^ w * (a : ℂ) ^ (-w) := by
      rw [← hac, ofReal_cpow_eq_exp_log_mul (div_pos hN har), ofReal_cpow_eq_exp_log_mul hN,
        ofReal_cpow_eq_exp_log_mul har, ← Complex.exp_add, Real.log_div hN.ne' har.ne']
      congr 1; push_cast; ring
    rw [hdiv, show -(s0 + w) = -s0 + -w by ring,
      Complex.cpow_add (x := (a : ℂ)) (-s0) (-w) (by exact_mod_cast ha0.ne')]
    ring
  simp_rw [hpt]
  have hint : ∀ a ∈ (P ^ 2).divisors, Integrable (fun y : ℝ =>
      deletedEulerNumerator g h δ e a * (a : ℂ) ^ (-s0) *
        (MG ((1 : ℂ) + (y : ℂ) * Complex.I) *
          ((N / a : ℝ) : ℂ) ^ ((1 : ℂ) + (y : ℂ) * Complex.I) *
          twistL H e (s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have har : (0 : ℝ) < a := by exact_mod_cast ha0
    obtain ⟨M, hM0, hM⟩ := twistL_norm_le_of_re_ge hRP H e (σ0 := 3 / 2) (by norm_num)
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (hMGint.norm.mul_const ((N / a) * M)) ?_ (Eventually.of_forall
      fun y => ?_)
    · refine (hMGint.aestronglyMeasurable.mul ?_).mul ?_
      · exact (continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by
          exact_mod_cast (div_pos hN har)))).aestronglyMeasurable
      · exact ((differentiable_twistL H e).continuous.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_ofReal_cpow_eq_rpow_re (div_pos hN har)]
      have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
      rw [hre, Real.rpow_one]
      have hL := hM (s0 + ((1 : ℂ) + (y : ℂ) * Complex.I)) (by simp [s0]; norm_num)
      calc _ ≤ ‖MG ((1 : ℂ) + (y : ℂ) * Complex.I)‖ * (N / a) * M := by gcongr
        _ = _ := by ring
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [integral_const_mul]
  unfold verticalIntegral
  simp only [s0, Complex.ofReal_one, add_assoc]
  ring

/-! ### The functional equation with deleted primes -/

open Classical in
/-- **Functional equation with deleted primes.** Let `N > 0`, `t ∈ ℝ`, `h ∈ ℋ_g`, and let `m` be a
fundamental discriminant with its split `m = δ e`, `δ ∈ 𝒜_g`, `e` an odd fundamental discriminant
coprime to `P_g`. Put `h_δ = (h ⊗ χ_δ)^new` (`primitiveSeed h δ`) and
`C_e = √q_{h_δ} |e| / (2π)`. Then, for any `c > 1` (the kernel `𝒢_t` does not depend on `c`),
`P_h(m;N,t) = ε_{h_δ,e} C_e^{-2it} ∑_{a ∣ P_g²} E_{h,δ,e}[a] a^{-1/2-it}
  ∑_{b ≥ 1, p ∣ b ⇒ p ∈ S_g} λ_{h_δ}(b) χ_e(b) b^{-1/2+it}
  ∑_{(n,P_g)=1} λ_{h_δ}(n) χ_e(n) n^{-1/2+it} 𝒢_t(b n N / (a C_e²))`.
(Identity (19) of *Exponential tails for analytic ranks of quadratic twists*, §5.2, is stated
inside the moment `B_h(M, N, t)` and so names a parameter `M > 0`, which does not occur in the
identity and is omitted here.)
The kernel `𝒢_t` is `liDualKernel k t x c` with `k` the weight of `h_δ`; the `b`- and `n`-sums are
`tsum`s over `ℕ` with the support conditions as indicators. -/
theorem liPolynomialG_eq_dual_sum (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {N : ℝ} (hN : 0 < N) (t : ℝ) {m delta e : ℤ}
    (hm : IsFundamental m) (hdelta : delta ∈ fixedDiscriminants g) (he : IsFundamental e)
    (hecop : IsCoprime e (badProduct g : ℤ)) (hsplit : m = delta * e)
    {c : ℝ} (hc : 1 < c) :
    liPolynomialG g h m N t =
      primitiveRootNumber (primitiveSeed h delta) e *
        (((Real.sqrt (level (primitiveSeed h delta) : ℝ) * |(e : ℝ)| / (2 * Real.pi) : ℝ) : ℂ) ^
          (-(2 * (t : ℂ) * Complex.I))) *
        ∑ a ∈ (badProduct g ^ 2).divisors,
          deletedEulerNumerator g h delta e a / (a : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            ∑' b : ℕ,
              if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
                ((normalizedHeckeCoeff (primitiveSeed h delta) b : ℝ) : ℂ) *
                    quadraticCharacter e (b : ℤ) / (b : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
                  ∑' n : ℕ,
                    if 0 < n ∧ Nat.Coprime n (badProduct g) then
                      ((normalizedHeckeCoeff (primitiveSeed h delta) n : ℝ) : ℂ) *
                          quadraticCharacter e (n : ℤ) /
                          (n : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
                        liDualKernel (weight (primitiveSeed h delta)) t
                          ((b : ℝ) * (n : ℝ) * N /
                            ((a : ℝ) * (Real.sqrt (level (primitiveSeed h delta) : ℝ) * |(e : ℝ)| /
                              (2 * Real.pi)) ^ 2)) c
                    else 0
              else 0 := by
  set H := primitiveSeed h delta with hH
  set X : ℝ := Real.sqrt (level H : ℝ) * |(e : ℝ)| / (2 * Real.pi) with hXdef
  set k := weight H
  set s1 : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  have hSp : ∀ p ∈ badPrimes g, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [liPolynomialG_eq_sum_verticalIntegral hRP hh hN t hm hdelta he hecop hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  have har : (0 : ℝ) < a := by exact_mod_cast ha0
  obtain ⟨hI, hS⟩ := verticalIntegral_twistL_eq_dual_tsum hRP hh hdelta he hecop t
    (Y := N / a) (div_pos hN har) hc
  rw [hI]
  have h0 : seedCoeff H e 0 * ((0 : ℕ) : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
      liDualKernel k t ((0 : ℕ) * (N / a) / X ^ 2) c = 0 := by
    simp [seedCoeff_zero]
  rw [tsum_eq_tsum_smooth_coprime hSp hS h0]
  have hterm : ∀ b : ℕ, (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
      ∑' n : ℕ, (if 0 < n ∧ Nat.Coprime n (∏ p ∈ badPrimes g, p) then
        seedCoeff H e (b * n) * ((b * n : ℕ) : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
          liDualKernel k t (((b * n : ℕ) : ℝ) * (N / a) / X ^ 2) c else 0) else 0) =
      (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
        ((normalizedHeckeCoeff H b : ℝ) : ℂ) * quadraticCharacter e (b : ℤ) / (b : ℂ) ^ s1 *
          ∑' n : ℕ, (if 0 < n ∧ Nat.Coprime n (badProduct g) then
            ((normalizedHeckeCoeff H n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) / (n : ℂ) ^ s1 *
              liDualKernel k t ((b : ℝ) * (n : ℝ) * N / ((a : ℝ) * X ^ 2)) c else 0) else 0) := by
    intro b
    by_cases hb : 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g
    · rw [ite_eq_left hb, ite_eq_left hb, ← tsum_mul_left]
      refine tsum_congr (fun n => ?_)
      by_cases hn : 0 < n ∧ Nat.Coprime n (badProduct g)
      · rw [ite_eq_left (show 0 < n ∧ Nat.Coprime n (∏ p ∈ badPrimes g, p) from hn), ite_eq_left hn]
        have hbn : Nat.Coprime b n := by
          apply Nat.coprime_of_dvd
          intro p hp hpb hpn
          have hpP : p ∣ badProduct g := Finset.dvd_prod_of_mem _ (hb.2 p hp hpb)
          have := Nat.dvd_gcd hpn hpP
          rw [hn.2.gcd_eq_one] at this
          exact hp.one_lt.ne' (Nat.dvd_one.mp this)
        rw [seedCoeff_mul H e hbn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        have harg : ((b : ℝ) * (n : ℝ)) * (N / a) / X ^ 2 =
            (b : ℝ) * (n : ℝ) * N / ((a : ℝ) * X ^ 2) := by
          ring
        push_cast
        rw [harg]
        unfold seedCoeff
        rw [Complex.cpow_neg, Complex.cpow_neg]
        simp only [s1]
        ring
      · rw [ite_eq_right (show ¬ (0 < n ∧ Nat.Coprime n (∏ p ∈ badPrimes g, p)) from hn),
          ite_eq_right hn, mul_zero]
    · rw [ite_eq_right hb, ite_eq_right hb]
  rw [tsum_congr hterm]
  rw [div_eq_mul_inv (deletedEulerNumerator g h delta e a), ← Complex.cpow_neg]
  ring

/-! ### The zero-frequency term: bounds for the continued square-pair series -/

section ZeroFrequency

open Complex Asymptotics

private lemma one_add_abs_two_mul_add_le (a t : ℝ) :
    1 + |2 * a + 2 * t| ≤ 2 * (1 + |a|) * (1 + |t|) := by
  have h1 : |2 * a + 2 * t| ≤ 2 * |a| + 2 * |t| := by
    calc |2 * a + 2 * t| ≤ |2 * a| + |2 * t| := abs_add_le _ _
      _ = 2 * |a| + 2 * |t| := by rw [abs_mul, abs_mul, abs_two]
  nlinarith [abs_nonneg a, abs_nonneg t, mul_nonneg (abs_nonneg a) (abs_nonneg t)]

private lemma rpow_one_div_eight_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 8 : ℝ) ≤ x := by
  calc x ^ (1 / 8 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = x := Real.rpow_one x

/-- `(1 + |2a + 2t|)^{1/8} ≤ 2 (1 + |a|) (1 + |t|)^{1/8}`. -/
private lemma one_add_abs_two_mul_add_rpow_le (a t : ℝ) :
    (1 + |2 * a + 2 * t|) ^ (1 / 8 : ℝ) ≤ 2 * (1 + |a|) * (1 + |t|) ^ (1 / 8 : ℝ) := by
  have ha : (1 : ℝ) ≤ 1 + |a| := by linarith [abs_nonneg a]
  have ht : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc (1 + |2 * a + 2 * t|) ^ (1 / 8 : ℝ) ≤ (2 * (1 + |a|) * (1 + |t|)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (one_add_abs_two_mul_add_le a t) (by norm_num)
    _ = (2 * (1 + |a|)) ^ (1 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 2 * (1 + |a|) * (1 + |t|) ^ (1 / 8 : ℝ) := by
        gcongr
        exact rpow_one_div_eight_le_self (by linarith)

/-- `L^{(S)}(z, sym² h) ≪ (1+|Im z|)^{1/8}` on `1 - 1/16 ≤ Re z ≤ 1 + 1/64`. -/
private lemma norm_deletedSymmetricSquareL_le (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 - 1 / 16 ≤ z.re → z.re ≤ 1 + 1 / 64 →
      ‖deletedSymmetricSquareL h (badPrimes g) z‖ ≤ C * (1 + |z.im|) ^ (1 / 8 : ℝ) := by
  obtain ⟨CL, hCL0, hCL⟩ := SquarePair.symmetricSquareL_strip_growth hRP h
    (r := 1 / 64) (ε := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := SquarePair.prod_symmetricSquareLocalFactor_inv_norm_le hRP h
    (badPrimes g)
  refine ⟨CL * B, by positivity, fun z hz1 hz2 => ?_⟩
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
  have hL := hCL z.re z.im (by linarith) hz2
  rw [← hz] at hL
  have he : (6 * (1 / 64 : ℝ) + 1 / 32) = 1 / 8 := by norm_num
  rw [he] at hL
  unfold deletedSymmetricSquareL
  rw [norm_mul]
  calc ‖symmetricSquareL h z‖ * ‖∏ p ∈ badPrimes g, (symmetricSquareLocalFactor h p z)⁻¹‖
      ≤ (CL * (1 + |z.im|) ^ (1 / 8 : ℝ)) * B :=
        mul_le_mul hL (hB z (by linarith)) (norm_nonneg _) (by positivity)
    _ = CL * B * (1 + |z.im|) ^ (1 / 8 : ℝ) := by ring

/-- `‖1 - p^{-z}‖ ≤ 2` for a prime `p` and `Re z ≥ 0`. -/
private lemma norm_one_sub_prime_cpow_le_two {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := by
  have h1 : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
  calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- The bad Euler factor `∏_{p ∈ S_g} (1 - p^{-z})` is bounded by `2^{|S_g|}` for `Re z ≥ 0`. -/
lemma norm_prod_one_sub_prime_cpow_le (g : HolomorphicNewform) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-z))‖ ≤ 2 ^ (badPrimes g).card := by
  rw [norm_prod]
  calc ∏ p ∈ badPrimes g, ‖1 - (p : ℂ) ^ (-z)‖ ≤ ∏ _p ∈ badPrimes g, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
          norm_one_sub_prime_cpow_le_two (Nat.prime_of_mem_primeFactors hp) hz
    _ = 2 ^ (badPrimes g).card := Finset.prod_const _

/-- `ζ^{(S_g)}(1 + w) ≪ 1 + |Im w|` for `-1/2 ≤ Re w ≤ 2`, `‖w‖ ≥ 1/128`. -/
private lemma norm_deletedZeta_one_add_le (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 2 → 1 / 128 ≤ ‖w‖ →
      ‖deletedZeta g (1 + w)‖ ≤ C * (1 + |w.im|) := by
  refine ⟨(1 + (1 / 128 : ℝ)⁻¹ + 8) * 2 ^ (badPrimes g).card, by positivity,
    fun w hw1 hw2 hw3 => ?_⟩
  have hz := ContourShift.norm_riemannZeta_le_of_dist (δ := 1 / 128) (by norm_num) (1 + w)
    (by simp; linarith) (by simp; linarith) (by simpa using hw3)
  have hb := norm_prod_one_sub_prime_cpow_le g (z := 1 + w) (by simp; linarith)
  have him : (1 + w).im = w.im := by simp
  rw [him] at hz
  unfold deletedZeta
  rw [norm_mul]
  calc ‖riemannZeta (1 + w)‖ * ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + w)))‖
      ≤ ((1 + (1 / 128 : ℝ)⁻¹ + 8) * (1 + |w.im|)) * 2 ^ (badPrimes g).card :=
        mul_le_mul hz hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The rewriting `1 + (u + t i) + (v - t i) = 1 + (u + v)`. -/
private lemma one_add_add_sub_mul_I (u v : ℂ) (t : ℝ) :
    1 + (u + (t : ℂ) * I) + (v - (t : ℂ) * I) = 1 + (u + v) := by ring

/-- **The bound for the continued square-pair series** off the polar line, on
`-1/64 ≤ Re u ≤ 1/128`, `Re v = 1/128`. -/
lemma norm_squarePairContinuation_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ∀ u v : ℂ, -1 / 64 ≤ u.re → u.re ≤ 1 / 128 → v.re = 1 / 128 →
      1 / 128 ≤ ‖u + v‖ →
      ‖squarePairContinuation g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)‖ ≤
        K * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |u.im|) ^ 3 * (1 + |v.im|) ^ 3 := by
  obtain ⟨CZ, hCZ0, hZ⟩ := norm_deletedZeta_one_add_le g
  obtain ⟨CL, hCL0, hL⟩ := norm_deletedSymmetricSquareL_le hRP g h
  obtain ⟨CJ, hCJ0, hJ⟩ := SquarePair.squarePairResidual_norm_le hRP g h
    (fun p hp hpd => mem_badPrimes_of_dvd_level hh hp hpd)
  refine ⟨CZ * CL ^ 3 * 4 * CJ, by positivity, ?_⟩
  intro t u v hu1 hu2 hv huv
  have huv0 : u + (t : ℂ) * I + (v - (t : ℂ) * I) ≠ 0 := by
    have : u + (t : ℂ) * I + (v - (t : ℂ) * I) = u + v := by ring
    rw [this]
    intro h0; rw [h0, norm_zero] at huv; linarith
  set a := u.im
  set b := v.im
  have ha1 : (1 : ℝ) ≤ 1 + |a| := by linarith [abs_nonneg a]
  have hb1 : (1 : ℝ) ≤ 1 + |b| := by linarith [abs_nonneg b]
  have ht1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  -- the five factors
  have hZ' : ‖deletedZeta g (1 + (u + (t : ℂ) * I) + (v - (t : ℂ) * I))‖ ≤
      CZ * ((1 + |a|) * (1 + |b|)) := by
    rw [one_add_add_sub_mul_I]
    refine (hZ (u + v) (by simp; linarith) (by simp; linarith) huv).trans ?_
    gcongr
    have : (u + v).im = a + b := by simp [a, b]
    rw [this]; exact one_add_abs_add_le a b
  have hL1 : ‖deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (u + (t : ℂ) * I))‖ ≤
      CL * (2 * (1 + |a|) * (1 + |t|) ^ (1 / 8 : ℝ)) := by
    have hre : (1 + 2 * (u + (t : ℂ) * I)).re = 1 + 2 * u.re := by simp
    have him : (1 + 2 * (u + (t : ℂ) * I)).im = 2 * a + 2 * t := by simp [a]; ring
    refine (hL _ (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
    gcongr
    exact one_add_abs_two_mul_add_rpow_le a t
  have hL2 : ‖deletedSymmetricSquareL h (badPrimes g) (1 + (u + (t : ℂ) * I) + (v - (t : ℂ) * I))‖ ≤
      CL * ((1 + |a|) * (1 + |b|)) := by
    rw [one_add_add_sub_mul_I]
    have hre : (1 + (u + v)).re = 1 + u.re + v.re := by simp; ring
    have him : (1 + (u + v)).im = a + b := by simp [a, b]
    refine (hL _ (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
    gcongr
    exact (rpow_one_div_eight_le_self (by linarith [abs_nonneg (a + b)])).trans
      (one_add_abs_add_le a b)
  have hL3 : ‖deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (v - (t : ℂ) * I))‖ ≤
      CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ)) := by
    have hre : (1 + 2 * (v - (t : ℂ) * I)).re = 1 + 2 * v.re := by simp
    have him : (1 + 2 * (v - (t : ℂ) * I)).im = 2 * b + 2 * (-t) := by simp [b]; ring
    refine (hL _ (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
    gcongr
    have := one_add_abs_two_mul_add_rpow_le b (-t)
    rwa [abs_neg] at this
  have hJ' : ‖squarePairResidual g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)‖ ≤ CJ :=
    hJ _ _ (by simp; linarith) (by simp; linarith)
  unfold squarePairContinuation
  rw [ite_eq_right huv0, norm_mul, norm_mul, norm_mul, norm_mul]
  have ht8 : (1 + |t|) ^ (1 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ) = (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc _ ≤ (CZ * ((1 + |a|) * (1 + |b|))) * (CL * (2 * (1 + |a|) * (1 + |t|) ^ (1 / 8 : ℝ))) *
        (CL * ((1 + |a|) * (1 + |b|))) * (CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ))) * CJ := by
        gcongr
    _ = CZ * CL ^ 3 * 4 * CJ * ((1 + |t|) ^ (1 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ)) *
        (1 + |a|) ^ 3 * (1 + |b|) ^ 3 := by ring
    _ = _ := by rw [ht8]

/-- The non-polar factor of the residue, `L^S(1-2v+2it) L^S(1) L^S(1+2v-2it) 𝒥(-v+it, v-it)`, is
`≪ (1+|t|)^{1/4} (1+|Im v|)^2` on `Re v = 1/128`. -/
lemma norm_squarePairResidue_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ∀ v : ℂ, v.re = 1 / 128 →
      ‖deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (-v + (t : ℂ) * I)) *
          deletedSymmetricSquareL h (badPrimes g) (1 + (-v + (t : ℂ) * I) + (v - (t : ℂ) * I)) *
          deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (v - (t : ℂ) * I)) *
          squarePairResidual g h (-v + (t : ℂ) * I) (v - (t : ℂ) * I)‖ ≤
        K * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |v.im|) ^ 2 := by
  obtain ⟨CL, hCL0, hL⟩ := norm_deletedSymmetricSquareL_le hRP g h
  obtain ⟨CJ, hCJ0, hJ⟩ := SquarePair.squarePairResidual_norm_le hRP g h
    (fun p hp hpd => mem_badPrimes_of_dvd_level hh hp hpd)
  refine ⟨CL ^ 3 * 4 * CJ, by positivity, ?_⟩
  intro t v hv
  set b := v.im
  have hb1 : (1 : ℝ) ≤ 1 + |b| := by linarith [abs_nonneg b]
  have ht1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hL1 : ‖deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (-v + (t : ℂ) * I))‖ ≤
      CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ)) := by
    have hre : (1 + 2 * (-v + (t : ℂ) * I)).re = 1 - 2 * v.re := by simp; ring
    have him : (1 + 2 * (-v + (t : ℂ) * I)).im = 2 * (-b) + 2 * t := by simp [b]; ring
    refine (hL _ (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
    gcongr
    have := one_add_abs_two_mul_add_rpow_le (-b) t
    rwa [abs_neg] at this
  have hL2 : ‖deletedSymmetricSquareL h (badPrimes g)
      (1 + (-v + (t : ℂ) * I) + (v - (t : ℂ) * I))‖ ≤ CL * 1 := by
    have e : (1 + (-v + (t : ℂ) * I) + (v - (t : ℂ) * I)) = 1 := by ring
    rw [e]
    have := hL 1 (by simp) (by simp)
    simpa using this
  have hL3 : ‖deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (v - (t : ℂ) * I))‖ ≤
      CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ)) := by
    have hre : (1 + 2 * (v - (t : ℂ) * I)).re = 1 + 2 * v.re := by simp
    have him : (1 + 2 * (v - (t : ℂ) * I)).im = 2 * b + 2 * (-t) := by simp [b]; ring
    refine (hL _ (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    rw [him]
    gcongr
    have := one_add_abs_two_mul_add_rpow_le b (-t)
    rwa [abs_neg] at this
  have hJ' : ‖squarePairResidual g h (-v + (t : ℂ) * I) (v - (t : ℂ) * I)‖ ≤ CJ :=
    hJ _ _ (by simp; linarith) (by simp; linarith)
  rw [norm_mul, norm_mul, norm_mul]
  have ht8 : (1 + |t|) ^ (1 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ) = (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc _ ≤ (CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ))) * (CL * 1) *
        (CL * (2 * (1 + |b|) * (1 + |t|) ^ (1 / 8 : ℝ))) * CJ := by
        gcongr
    _ = CL ^ 3 * 4 * CJ * ((1 + |t|) ^ (1 / 8 : ℝ) * (1 + |t|) ^ (1 / 8 : ℝ)) *
        (1 + |b|) ^ 2 := by ring
    _ = _ := by rw [ht8]

end ZeroFrequency

end AnalyticRankExpDecay

end
