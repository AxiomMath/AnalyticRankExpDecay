module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs
import Mathlib.Tactic.TypeStar
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.Count.BandNorm.Profiles
import AnalyticRankExpDecay.DerivativeKernel.BandFourierIntegral
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.EulerRatios.DirichletSeries
import AnalyticRankExpDecay.PrimeModel.MixedNorm
import AnalyticRankExpDecay.PrimeModel.Norms

/-!
# The band norm in the prime model

`detectorBandModelNorm_le` bounds, for an admissible band `(D, J, j, i)`, the integer-model `L²`
norm of `(B_i / G_f(D, j)) ∑_n λ_f(n) ξ(n) n^{-1/2} (W^P_{w_i,j} - W^P_{u_i,j})(c, n)` by
`C j e^{(1/2 + a_ϱ) j} u_i^{j-64} [1 + (j θ_i)⁻¹]⁵`. The profile difference is written through
the Fourier transform of the band kernel (`polynomialProfile_sub_eq_fourier`), which turns the
series into an average over `t` of `B_i(ξ) L(f, 1/2 + α + it, ξ)` against a Gamma transform;
Minkowski's inequality and the mixed-norm bound for `B_i(ξ) L(f, s, ξ)` on vertical lines then
give the estimate. The Dirichlet partial sums approximate `L(f, s, ξ)` in `L²`, uniformly on the
line, which justifies the exchange of sum and integral.

## Main results

* `detectorBandModelNorm_le`: the band norm before arithmetic transfer.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2, the model version of (116).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Partial sums of the model `L`-function -/

section HeckePartialSum

open MeasureTheory

private theorem modelNorm_congr_nu {nu nu' : ℕ → ℝ} (e : nu = nu') {S : Finset ℕ} {eta : ℕ → ℂ}
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (hnu' : ∀ p, Nat.Prime p → p ∉ S → nu' p ∈ Set.Icc (0 : ℝ) 1)
    (heta heta' : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (r : ℝ) (A : (ℕ → ℂ) → ℂ) :
    modelNorm nu S eta hnu heta r A = modelNorm nu' S eta hnu' heta' r A := by
  subst e; rfl

/-- The partial Dirichlet sum `P_N(s, ξ)`. -/
private noncomputable abbrev heckePartialSum (f : HolomorphicNewform) (N : ℕ) (s : ℂ)
    (xi : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
    (n : ℂ) ^ (-s)

private theorem measurable_heckePartialSum (f : HolomorphicNewform) (N : ℕ) (s : ℂ) :
    Measurable fun ω : ℕ → Fin 3 => heckePartialSum f N s (decodePrimeState ω) := by
  unfold heckePartialSum
  exact Finset.measurable_sum _ fun n _ =>
    (measurable_const.mul (measurable_multiplicativeState_decodePrimeState n)).mul measurable_const

private theorem norm_heckePartialSum_le (f : HolomorphicNewform) (N : ℕ) (s : ℂ) (ω : ℕ → Fin 3) :
    ‖heckePartialSum f N s (decodePrimeState ω)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ * ‖(n : ℂ) ^ (-s)‖ := by
  unfold heckePartialSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_multiplicativeState_decodePrimeState_le ω n)

variable (hRP : RamanujanPetersson) (f : HolomorphicNewform) (eta : ℕ → ℂ)
  (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))

include hRP in
private theorem memLp_heckePartialSum_sub_modelL (s : ℂ) (hs : 1 / 2 < s.re) (N : ℕ) :
    MemLp (fun ω => heckePartialSum f N s (decodePrimeState ω) -
        modelL f (badPrimes f) eta (decodePrimeState ω) s) 2
      (primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta) := by
  have h := (modelL_partialSum_tendsto hRP f eta heta s hs 2 (by norm_num) integerZeroMass
     (integerZeroMass_mem_Icc f)).1 N
  rw [memLp_two_iff_integrable_sq_norm]
  · simpa only [Real.rpow_two] using h
  · exact ((measurable_heckePartialSum f N s).sub
      (measurable_modelL_decodePrimeState f _ eta s)).aestronglyMeasurable

include hRP in
private theorem memLp_modelL (s : ℂ) (hs : 1 / 2 < s.re) :
    MemLp (fun ω => modelL f (badPrimes f) eta (decodePrimeState ω) s) 2
      (primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta) := by
  have h0 := memLp_heckePartialSum_sub_modelL hRP f eta heta s hs 0
  have hb : MemLp (fun ω => heckePartialSum f 0 s (decodePrimeState ω)) 2
      (primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta) :=
    memLp_two_of_norm_le (measurable_heckePartialSum f 0 s) _ (norm_heckePartialSum_le f 0 s)
  have := hb.sub h0
  convert this using 1
  funext ω; simp

include hRP in
private theorem memLp_finitePolynomialEval_mul_modelL (k : ℕ →₀ ℂ) (s : ℂ) (hs : 1 / 2 < s.re) :
    MemLp (fun ω => finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
        modelL f (badPrimes f) eta (decodePrimeState ω) s) 2
      (primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta) := by
  refine MemLp.of_le_mul (c := ∑ n ∈ k.support, ‖k n‖) (memLp_modelL hRP f eta heta s hs)
    ((measurable_finitePolynomialEval_decodePrimeState k).mul
        (measurable_modelL_decodePrimeState f _ eta s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_finitePolynomialEval_decodePrimeState_le k ω)
      (norm_nonneg _)

include hRP in
/-- Uniform `L²` approximation of `B L(s)` by `B P_N(s)` on the vertical line `Re s = 1/2 + x`. -/
private theorem exists_eLpNorm_heckePartialSum_sub_le (k : ℕ →₀ ℂ) (x : ℝ) (hx : 0 < x) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ t : ℝ,
      eLpNorm (fun ω => finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
          (heckePartialSum f N (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) (decodePrimeState ω) -
            modelL f (badPrimes f) eta (decodePrimeState ω)
              (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))) 2
        (primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta)
        ≤ 1 := by
  set μ := primeModelMeasure integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta
  set Bm : ℝ := ∑ n ∈ k.support, ‖k n‖
  have hBm : 0 ≤ Bm := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨N₀, hN₀⟩ := modelNorm_coefficientSum_sub_le hRP f (badPrimes f) eta heta k x hx
    (1 / 2) (by norm_num)
  have e : (fun p : ℕ => 1 / (p : ℝ)) = integerZeroMass := by
    funext p; simp [integerZeroMass]
  refine ⟨N₀, fun N hN t => ?_⟩
  set s : ℂ := ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 / 2 < s.re := by simp [s]; linarith
  set B : (ℕ → Fin 3) → ℂ := fun ω =>
      finitePolynomialEval k (multiplicativeState (decodePrimeState ω))
  have hBmeas : Measurable B := measurable_finitePolynomialEval_decodePrimeState k
  have hBle : ∀ ω, ‖B ω‖ ≤ Bm := norm_finitePolynomialEval_decodePrimeState_le k
  -- the tail `P_{N'} - L` tends to zero in `L²`
  have htend := (modelL_partialSum_tendsto hRP f eta heta s hs 2 (by norm_num) integerZeroMass
     (integerZeroMass_mem_Icc f)).2
  have htend' : Filter.Tendsto (fun N' : ℕ => ENNReal.ofReal Bm *
      eLpNorm (fun ω => heckePartialSum f N' s (decodePrimeState ω) -
        modelL f (badPrimes f) eta (decodePrimeState ω) s) 2 μ) Filter.atTop (nhds 0) := by
    have h1 : ∀ N' : ℕ, eLpNorm (fun ω => heckePartialSum f N' s (decodePrimeState ω) -
        modelL f (badPrimes f) eta (decodePrimeState ω) s) 2 μ =
        ENNReal.ofReal (modelNorm integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f)
          heta 2 (fun xi => heckePartialSum f N' s xi - modelL f (badPrimes f) eta xi s)) :=
      fun N' => eLpNorm_two_eq_modelNorm
        (fun xi => heckePartialSum f N' s xi - modelL f (badPrimes f) eta xi s)
        (memLp_heckePartialSum_sub_modelL hRP f eta heta s hs N')
    simp_rw [h1]
    have h2 : Filter.Tendsto (fun N' : ℕ => ENNReal.ofReal
        (modelNorm integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f)
          heta 2 (fun xi => heckePartialSum f N' s xi - modelL f (badPrimes f) eta xi s)))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
  have hev := (htend'.eventually (ge_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (1 / 2) by
    simp))).and (Filter.eventually_ge_atTop N₀)
  obtain ⟨N', hN'1, hN'2⟩ := hev.exists
  -- Cauchy part
  have hcau := hN₀ N N' hN hN'2 t
  rw [modelNorm_congr_nu e _ (integerZeroMass_mem_Icc f) heta heta] at hcau
  have hcau' : modelNorm integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta 2
      (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (heckePartialSum f N s ξ - heckePartialSum f N' s ξ)) ≤ 1 / 2 := hcau
  have hm1 : MemLp (fun ω => B ω * (heckePartialSum f N s (decodePrimeState ω) -
      heckePartialSum f N' s (decodePrimeState ω))) 2 μ := by
    refine memLp_two_of_norm_le (hBmeas.mul ((measurable_heckePartialSum f N s).sub
      (measurable_heckePartialSum f N' s))) (Bm * (
        (∑ n ∈ Finset.Icc 1 N, ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ * ‖(n : ℂ) ^ (-s)‖) +
        (∑ n ∈ Finset.Icc 1 N', ‖((normalizedHeckeCoeff f n : ℝ) : ℂ)‖ * ‖(n : ℂ) ^ (-s)‖)))
      fun ω => ?_
    rw [norm_mul]
    exact mul_le_mul (hBle ω) ((norm_sub_le _ _).trans (add_le_add
      (norm_heckePartialSum_le f N s ω) (norm_heckePartialSum_le f N' s ω))) (norm_nonneg _) hBm
  have hA1 : eLpNorm (fun ω => B ω * (heckePartialSum f N s (decodePrimeState ω) -
      heckePartialSum f N' s (decodePrimeState ω))) 2 μ ≤ ENNReal.ofReal (1 / 2) := by
    rw [eLpNorm_two_eq_modelNorm (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (heckePartialSum f N s ξ - heckePartialSum f N' s ξ)) hm1]
    exact ENNReal.ofReal_le_ofReal hcau'
  have hA2 : eLpNorm (fun ω => B ω * (heckePartialSum f N' s (decodePrimeState ω) -
      modelL f (badPrimes f) eta (decodePrimeState ω) s)) 2 μ ≤ ENNReal.ofReal (1 / 2) := by
    refine le_trans ?_ hN'1
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hBmeas.mul ((measurable_heckePartialSum f N' s).sub
      (measurable_modelL_decodePrimeState f _ eta s))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_) 2
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBle ω) (norm_nonneg _)
  have hsplit : (fun ω => B ω * (heckePartialSum f N s (decodePrimeState ω) -
      modelL f (badPrimes f) eta (decodePrimeState ω) s)) =
      (fun ω => B ω * (heckePartialSum f N s (decodePrimeState ω) -
        heckePartialSum f N' s (decodePrimeState ω))) +
      (fun ω => B ω * (heckePartialSum f N' s (decodePrimeState ω) -
        modelL f (badPrimes f) eta (decodePrimeState ω) s)) := by
    funext ω; simp only [Pi.add_apply]; ring
  change eLpNorm (fun ω => B ω * (heckePartialSum f N s (decodePrimeState ω) -
      modelL f (badPrimes f) eta (decodePrimeState ω) s)) 2 μ ≤ 1
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  calc _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := add_le_add hA1 hA2
    _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

end HeckePartialSum

/-! ### The Gamma transform and the bound at fixed conductor -/

/-- The gamma transform `M(t) = ∫ x^{α+it} dμ_κ`. -/
private noncomputable abbrev gammaTransform (κ α t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((α : ℂ) + Complex.I * (t : ℂ)) * ((Real.log x : ℝ) : ℂ)) ∂(gammaMeasure κ)

private theorem norm_cexp_mul_log (α t x : ℝ) (hx : 0 < x) :
    ‖Complex.exp (((α : ℂ) + Complex.I * (t : ℂ)) * ((Real.log x : ℝ) : ℂ))‖ = x ^ α := by
  rw [Complex.norm_exp]
  have : (((α : ℂ) + Complex.I * (t : ℂ)) * ((Real.log x : ℝ) : ℂ)).re = α * Real.log x := by
    simp
  rw [this, Real.rpow_def_of_pos hx, mul_comm]

private theorem norm_gammaTransform_le {κ α : ℝ} (hκ : 0 < κ) (hα : 0 ≤ α) (t : ℝ) :
    ‖gammaTransform κ α t‖ ≤ Real.Gamma (κ + α) / Real.Gamma κ := by
  unfold gammaTransform
  rw [← gammaMeasure_moment hκ (by linarith : -κ < α)]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards [gammaMeasure_ae_pos κ] with x hx
  exact norm_cexp_mul_log α t x hx

private theorem continuous_gammaTransform {κ α : ℝ} (hκ : 0 < κ) (hα : 0 ≤ α) :
    Continuous (fun t => gammaTransform κ α t) := by
  unfold gammaTransform
  refine continuous_of_dominated (bound := fun x => x ^ α) ?_ ?_
    (integrable_rpow_gammaMeasure hκ (by linarith)) ?_
  · intro t
    exact (by fun_prop : Measurable fun x : ℝ =>
      Complex.exp (((α : ℂ) + Complex.I * (t : ℂ)) * ((Real.log x : ℝ) : ℂ))).aestronglyMeasurable
  · intro t
    filter_upwards [gammaMeasure_ae_pos κ] with x hx
    exact (norm_cexp_mul_log α t x hx).le
  · filter_upwards with x
    fun_prop

private theorem sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (n + 1) = ∑ m ∈ Finset.Icc 1 N, g m := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 N 1]
  rfl

private theorem cexp_mul_sub_log_eq (m : ℕ) (hm : 0 < m) (α t c : ℝ) :
    (((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((α : ℂ) + Complex.I * (t : ℂ)) * ((c - Real.log m : ℝ) : ℂ)) =
      Complex.exp (((α : ℂ) + Complex.I * (t : ℂ)) * (c : ℂ)) *
        (m : ℂ) ^ (-(((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), Real.rpow_def_of_pos hm',
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  have : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hm'.le]
  rw [this]
  congr 1
  push_cast
  ring

/-- The weight function `h(t)` (without the normalizer). -/
private noncomputable abbrev bandFourierWeight (ρ D κ c cmin u w : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * fourierTransform (bandKernel ρ D c cmin u w j) t *
    Complex.exp (((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (c : ℂ)) *
    gammaTransform κ ((j : ℝ) / (2 * logScale D)) t

private theorem modelNorm_profileSeries_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (eta : ℕ → ℂ)
    (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1)
    (k₀ : ℕ →₀ ℂ) (G : ℝ) (hG : 0 < G) (ρ D κ c cmin u w : ℝ) (j : ℕ) (hκ : 0 < κ)
    (hc : 0 < c) (hcmin : 0 < cmin) (hu : 0 < u / 2) (huw : u / 2 ≤ w) (hwu : w < u)
        (hα : 0 < (j : ℝ) / (2 * logScale D))
    (hF : Integrable (fourierTransform (bandKernel ρ D c cmin u w j)))
    (b : ℝ → ℝ) (hb1 : ∀ t, 1 ≤ b t) (hbm : Measurable b)
    (hBL : ∀ t : ℝ, modelNorm integerZeroMass (badPrimes f) eta (integerZeroMass_mem_Icc f) heta 2
      (fun xi => finitePolynomialEval k₀ (multiplicativeState xi) *
        modelL f (badPrimes f) eta xi
          (((1 / 2 + (j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤ b t - 1)
    (hint : Integrable (fun t => ‖(G : ℂ)⁻¹ * bandFourierWeight ρ D κ c cmin u w j t‖ * b t)) :
    modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
      (fun xi =>
        finitePolynomialEval k₀ (multiplicativeState xi) / (G : ℂ) *
          ∑' n : ℕ,
            ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (polynomialProfile ρ D κ c cmin w ((n + 1 : ℕ) : ℝ) j -
                polynomialProfile ρ D κ c cmin u ((n + 1 : ℕ) : ℝ) j))
      ≤ ∫ t, ‖(G : ℂ)⁻¹ * bandFourierWeight ρ D κ c cmin u w j t‖ * b t := by
  set α : ℝ := (j : ℝ) / (2 * logScale D) with hαdef
  set k := bandKernel ρ D c cmin u w j with hkdef
  set μ := primeModelMeasure integerZeroMass (badPrimes f) eta hnu heta with hμ
  set sf : ℝ → ℂ := fun t => ((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I with hsf
  set h : ℝ → ℂ := fun t => (G : ℂ)⁻¹ * bandFourierWeight ρ D κ c cmin u w j t with hhdef
  set B : (ℕ → ℂ) → ℂ := fun xi => finitePolynomialEval k₀ (multiplicativeState xi) with hB
  set term : ℕ → (ℕ → ℂ) → ℂ := fun n xi =>
    ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
      ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (polynomialProfile ρ D κ c cmin w ((n + 1 : ℕ) : ℝ) j -
        polynomialProfile ρ D κ c cmin u ((n + 1 : ℕ) : ℝ) j) with hterm
  set K : ℝ := ∫ t, ‖h t‖ * b t with hK
  have hK0 : 0 ≤ K := integral_nonneg fun t => mul_nonneg (norm_nonneg _) (by linarith [hb1 t])
  -- continuity of `h`
  have hki := integrable_bandKernel ρ D c cmin u w j hcmin hu huw hwu
  have hFc := continuous_fourierTransform k
  have hMc := continuous_gammaTransform hκ hα.le
  have hhc : Continuous h := by
    simp only [hhdef, bandFourierWeight]
    exact continuous_const.mul (((continuous_const.mul hFc).mul (by fun_prop)).mul hMc)
  have hhi : Integrable h := by
    refine hint.mono' hhc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have := hb1 t
    nlinarith [norm_nonneg (h t)]
  -- per-coefficient identity
  have key : ∀ (m : ℕ), 0 < m → ∀ (a : ℂ),
      a * ((((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (polynomialProfile ρ D κ c cmin w ((m : ℕ) : ℝ) j -
          polynomialProfile ρ D κ c cmin u ((m : ℕ) : ℝ) j) =
      (G : ℂ) * ∫ t, h t * (a * (m : ℂ) ^ (-sf t)) := by
    intro m hm a
    rw [polynomialProfile_sub_eq_fourier ρ D κ c cmin u w m j hκ hc hcmin hu huw hwu
        (by exact_mod_cast hm)
      hα.le hF]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    have hs := cexp_mul_sub_log_eq m hm α t c
    simp only [hhdef, bandFourierWeight, hsf]
    rw [← hαdef]
    have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    generalize (m : ℂ) ^ (-(((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = P at hs ⊢
    generalize Complex.exp ((↑α + Complex.I * ↑t) * ↑(c - Real.log ↑m)) = E1 at hs ⊢
    field_simp
    linear_combination (a * fourierTransform k t * gammaTransform κ α t) * hs
  have hcpow_norm : ∀ (m : ℕ), 0 < m → ∀ t, ‖(m : ℂ) ^ (-sf t)‖ = (m : ℝ) ^ (-(1 / 2 + α)) := by
    intro m hm t
    rw [Complex.norm_natCast_cpow_of_pos hm]
    simp [hsf]
  have hcpow_meas : ∀ (m : ℕ), Measurable fun t => (m : ℂ) ^ (-sf t) := by
    intro m
    simp only [hsf]
    fun_prop
  have hint_n : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, Integrable fun t => h t * (a * (m : ℂ) ^ (-sf t)) := by
    intro m hm a
    refine (hhi.norm.mul_const (‖a‖ * (m : ℝ) ^ (-(1 / 2 + α)))).mono'
      (hhi.aestronglyMeasurable.mul ((measurable_const.mul (hcpow_meas m)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [norm_mul, hcpow_norm m hm t, le_refl]
  set S : ℕ → (ℕ → ℂ) → ℂ := fun N xi => B xi / (G : ℂ) * ∑ n ∈ Finset.range N, term n xi
    with hSdef
  have hSid : ∀ N xi, S N xi = ∫ t, h t * (B xi * heckePartialSum f N (sf t) xi) := by
    intro N xi
    have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    have h1 : ∑ n ∈ Finset.range N, term n xi = (G : ℂ) * ∫ t, ∑ n ∈ Finset.range N,
        h t * ((((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1)) *
          ((n + 1 : ℕ) : ℂ) ^ (-sf t)) := by
      rw [integral_finsetSum _ (fun n _ => hint_n (n + 1) (Nat.succ_pos n) _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact key (n + 1) (Nat.succ_pos n) _
    simp only [hSdef]
    rw [h1, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold heckePartialSum
    rw [← sum_range_succ_eq_sum_Icc (fun m => ((normalizedHeckeCoeff f m : ℝ) : ℂ) *
      multiplicativeState xi m * (m : ℂ) ^ (-sf t)) N]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  -- uniform approximation of `B L` by `B P_N`
  obtain ⟨N₀, hN₀⟩ := exists_eLpNorm_heckePartialSum_sub_le hRP f eta heta k₀ α hα
  have hFb : ∀ N, N₀ ≤ N → ∀ t, ∫⁻ ω, ENNReal.ofReal
      (‖B (decodePrimeState ω) * heckePartialSum f N (sf t) (decodePrimeState ω)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (b t ^ 2) := by
    intro N hN t
    have hs : 1 / 2 < (sf t).re := by simp [hsf]; linarith
    have hBm : Measurable fun ω : ℕ → Fin 3 => B (decodePrimeState ω) :=
      measurable_finitePolynomialEval_decodePrimeState k₀
    have hmeasF : Measurable fun ω : ℕ → Fin 3 =>
        B (decodePrimeState ω) * heckePartialSum f N (sf t) (decodePrimeState ω) :=
      hBm.mul (measurable_heckePartialSum f N (sf t))
    rw [lintegral_sq_norm_eq_eLpNorm_sq μ _ hmeasF.aestronglyMeasurable]
    have hsplit : (fun ω : ℕ → Fin 3 =>
        B (decodePrimeState ω) * heckePartialSum f N (sf t) (decodePrimeState ω)) =
        (fun ω => B (decodePrimeState ω) * modelL f (badPrimes f) eta (decodePrimeState ω) (sf t)) +
        (fun ω => B (decodePrimeState ω) * (heckePartialSum f N (sf t) (decodePrimeState ω) -
          modelL f (badPrimes f) eta (decodePrimeState ω) (sf t))) := by
      funext ω; simp only [Pi.add_apply]; ring
    have hL1 : eLpNorm (fun ω => B (decodePrimeState ω) *
        modelL f (badPrimes f) eta (decodePrimeState ω) (sf t)) 2 μ ≤ ENNReal.ofReal (b t - 1) := by
      have hmem := memLp_finitePolynomialEval_mul_modelL hRP f eta heta k₀ (sf t) hs
      rw [eLpNorm_two_eq_modelNorm (fun xi => finitePolynomialEval k₀ (multiplicativeState xi) *
        modelL f (badPrimes f) eta xi (sf t)) hmem]
      exact ENNReal.ofReal_le_ofReal (hBL t)
    have hL2 := hN₀ N hN t
    have htot : eLpNorm (fun ω : ℕ → Fin 3 =>
        B (decodePrimeState ω) * heckePartialSum f N (sf t) (decodePrimeState ω)) 2 μ ≤
        ENNReal.ofReal (b t) := by
      rw [hsplit]
      refine (eLpNorm_add_le (by norm_num)).trans ?_
      calc _ ≤ ENNReal.ofReal (b t - 1) + 1 := add_le_add hL1 hL2
        _ = ENNReal.ofReal (b t) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith [hb1 t]) (by norm_num)]
          ring_nf
    calc _ ≤ ENNReal.ofReal (b t) ^ 2 := by gcongr
      _ = ENNReal.ofReal (b t ^ 2) := by rw [ENNReal.ofReal_pow (by linarith [hb1 t])]
  -- Minkowski for the truncations
  have hSN : ∀ N, N₀ ≤ N → ∫⁻ ω, ENNReal.ofReal (‖S N (decodePrimeState ω)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (K ^ 2) := by
    intro N hN
    simp_rw [hSid N]
    refine lintegral_sq_norm_integral_mul_le μ h b (fun t => by linarith [hb1 t]) hbm
      hhc.measurable hint
      (fun t ω => B (decodePrimeState ω) * heckePartialSum f N (sf t) (decodePrimeState ω)) ?_
      (hFb N hN)
    unfold heckePartialSum
    exact ((measurable_finitePolynomialEval_decodePrimeState k₀).comp measurable_snd).mul
      (Finset.measurable_sum _ fun n _ => (measurable_const.mul
        ((measurable_multiplicativeState_decodePrimeState n).comp measurable_snd)).mul
        ((hcpow_meas n).comp measurable_fst))
  -- Fatou
  have hterm_meas : ∀ n, Measurable fun ω : ℕ → Fin 3 => term n (decodePrimeState ω) := by
    intro n
    simp only [hterm]
    exact ((measurable_const.mul (measurable_multiplicativeState_decodePrimeState (n + 1))).mul
      measurable_const).mul measurable_const
  have hS_meas : ∀ N, Measurable fun ω : ℕ → Fin 3 => S N (decodePrimeState ω) := by
    intro N
    simp only [hSdef]
    exact ((measurable_finitePolynomialEval_decodePrimeState k₀).div_const _).mul
      (Finset.measurable_sum _ fun n _ => hterm_meas n)
  have hpt : ∀ ω : ℕ → Fin 3, ENNReal.ofReal (‖B (decodePrimeState ω) / (G : ℂ) *
      ∑' n, term n (decodePrimeState ω)‖ ^ 2) ≤
      Filter.liminf (fun N => ENNReal.ofReal (‖S N (decodePrimeState ω)‖ ^ 2)) Filter.atTop := by
    intro ω
    by_cases hsum : Summable fun n => term n (decodePrimeState ω)
    · have ht : Filter.Tendsto (fun N => S N (decodePrimeState ω)) Filter.atTop
          (nhds (B (decodePrimeState ω) / (G : ℂ) * ∑' n, term n (decodePrimeState ω))) :=
        (hsum.hasSum.tendsto_sum_nat).const_mul _
      have ht2 := ((ENNReal.continuous_ofReal.comp
        ((continuous_norm.pow 2))).tendsto _).comp ht
      exact (ht2.liminf_eq).symm.le
    · rw [tsum_eq_zero_of_not_summable hsum]
      simp
  have hfatou := lintegral_liminf_le' (μ := μ) (u := Filter.atTop)
    (f := fun N ω => ENNReal.ofReal (‖S N (decodePrimeState ω)‖ ^ 2))
    (fun N => ((ENNReal.measurable_ofReal.comp ((hS_meas N).norm.pow_const 2))).aemeasurable)
  have hlim : Filter.liminf (fun N => ∫⁻ ω, ENNReal.ofReal (‖S N (decodePrimeState ω)‖ ^ 2) ∂μ)
      Filter.atTop ≤ ENNReal.ofReal (K ^ 2) :=
    Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
      (Filter.eventually_atTop.2 ⟨N₀, hSN⟩))
  refine modelNorm_two_le_of_lintegral _ hK0 ?_
  exact (lintegral_mono hpt).trans (hfatou.trans hlim)

/-! ### Assembly -/

private theorem band_constant_le (G CG : ℝ) (hG : 0 < G) (hCG : 0 < CG) (hGlo : CG⁻¹ ≤ G)
    (α c L C3' x : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hcup : c ≤ L + C3') (hαL : α * L = x / 2)
    (hC3' : 0 ≤ C3') (R CR : ℝ) (hR0 : 0 ≤ R) (hRle : R ≤ CR) (C1 E : ℝ) (hC1 : 0 < C1)
    (hE1 : 1 ≤ E) (C2 : ℝ) (hC2 : 0 < C2) (a P : ℝ) (hP : 0 < P) (hx : 0 ≤ x) :
    G⁻¹ * ((2 * Real.pi)⁻¹ * Real.exp (α * c) * R) * (C1 * E + 1) *
        (C2 * (x * Real.exp (a * x) * P)) ≤
      (2 * Real.pi)⁻¹ * CG * CR * (C1 + 1) * Real.exp C3' * C2 * x *
        Real.exp ((1 / 2 + a) * x) * P * E := by
  have hGinv : G⁻¹ ≤ CG := by
    rw [inv_le_comm₀ hG hCG]; exact hGlo
  have hαc : α * c ≤ x / 2 + C3' := by
    have h1 : α * c ≤ α * (L + C3') := mul_le_mul_of_nonneg_left hcup hα0.le
    have h3 : α * C3' ≤ 1 * C3' := mul_le_mul_of_nonneg_right hα1 hC3'
    have h2 : α * (L + C3') = x / 2 + α * C3' := by rw [mul_add, hαL]
    linarith
  have hexp : Real.exp (α * c) ≤ Real.exp (x / 2) * Real.exp C3' := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hαc
  have hE' : C1 * E + 1 ≤ (C1 + 1) * E := by nlinarith
  have hpi := Real.pi_pos
  have hCR0 : 0 ≤ CR := hR0.trans hRle
  have hK₁le : G⁻¹ * ((2 * Real.pi)⁻¹ * Real.exp (α * c) * R) * (C1 * E + 1) ≤
      CG * ((2 * Real.pi)⁻¹ * (Real.exp (x / 2) * Real.exp C3') * CR) * ((C1 + 1) * E) := by
    gcongr
  calc G⁻¹ * ((2 * Real.pi)⁻¹ * Real.exp (α * c) * R) * (C1 * E + 1) *
        (C2 * (x * Real.exp (a * x) * P))
      ≤ CG * ((2 * Real.pi)⁻¹ * (Real.exp (x / 2) * Real.exp C3') * CR) * ((C1 + 1) * E) *
        (C2 * (x * Real.exp (a * x) * P)) :=
        mul_le_mul_of_nonneg_right hK₁le (by positivity)
    _ = _ := by
        rw [show (1 / 2 + a) * x = x / 2 + a * x by ring, Real.exp_add]
        ring

private theorem detectorBandModelNorm_le_aux (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af)
    (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ r₀ p ∈ ({-1, 0, 1} : Set ℂ))
    (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1)
    (J : ℕ) (hJ0 : initialDerivativeOrder f ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ y ∈ Set.Icc ae af,
        modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
          (fun xi =>
            finitePolynomialEval
                (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s₀ r₀) D J j i)
                (multiplicativeState xi) / (gammaNormalizer f D j : ℂ) *
              ∑' n : ℕ,
                ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                  ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  (polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                      (lowerLogScale f D a₀) (bandLower D J i) ((n + 1 : ℕ) : ℝ) j -
                    polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                      (lowerLogScale f D a₀) (bandUpper i) ((n + 1 : ℕ) : ℝ) j))
          ≤ C * j * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
              bandUpper i ^ ((j : ℤ) - 64) *
              (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 := by
  have hρ : 0 < orderFraction := by unfold orderFraction; positivity
  obtain ⟨C1, hC1, D1, h117⟩ := band_model_norm_le hRP f s₀ r₀ J
  obtain ⟨D2, C2, hC2, h150⟩ :=
    integral_norm_fourierTransform_bandKernel_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f orderFraction hρ
        le_rfl
  obtain ⟨D3, C3, h3⟩ := logConductor_sub_logScale_le f (af := af) hae
  obtain ⟨CG, hCG, hGb⟩ := gammaNormalizer_bounds f
  have hκ1 : 1 ≤ halfWeight f := one_le_halfWeight f
  have hκ : 0 < halfWeight f := by linarith
  obtain ⟨CR, hCR, hR⟩ := gammaRatio_uniform hκ (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨D4, h4⟩ := retainedCount_pos_of_large J
  set C3' : ℝ := |C3| with hC3'
  have hC3'0 : 0 ≤ C3' := abs_nonneg _
  set K : ℝ := (2 * Real.pi)⁻¹ * CG * CR * (C1 + 1) * Real.exp C3' * C2 with hKdef
  have hK : 0 < K := by
    have := Real.pi_pos
    positivity
  refine ⟨K, hK, max (max (max D1 D2) (max D3 D4)) (Real.exp (2 * C3' + 4)), ?_⟩
  intro D hD j i hband y hy
  have hDm := hD
  simp only [max_le_iff] at hDm
  obtain ⟨⟨⟨hD1, hD2⟩, hD3, hD4⟩, hDe⟩ := hDm
  -- basic facts
  obtain ⟨hu0, hub, huw, hwu, hvw⟩ := modelBandData_band_bounds D J j i hband
  have hJ256 : 256 ≤ J := le_trans (le_max_left _ _) hband.2.1
  have hjJ : J ≤ j := hband.2.2.1
  have hjL : (j : ℝ) ≤ logScale D / 64 := hband.2.2.2.1
  have hJ0j : initialDerivativeOrder f ≤ j := le_trans hJ0 hjJ
  have hj1 : 1 ≤ j := by omega
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hLbig : 2 * C3' + 4 ≤ logScale D := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hDe)]
    exact hDe
  have hL0 : 0 < logScale D := by linarith
  set L := logScale D with hLdef
  set c := logConductor f D y with hcdef
  set cmin := lowerLogScale f D a₀ with hcmindef
  have hcL : |c - L| ≤ C3' := (h3 D hD3 y hy).trans (le_abs_self _)
  have ha₀mem : a₀ ∈ Set.Icc ae af := ⟨hea₀.le, (ha₀₁.trans ha₁f).le⟩
  have hcminL : |cmin - L| ≤ C3' := (h3 D hD3 a₀ ha₀mem).trans (le_abs_self _)
  have hc : 0 < c := by
    have := (abs_le.mp hcL).1
    linarith
  have hcminlow : L - C3' ≤ cmin := by
    have := (abs_le.mp hcminL).1
    linarith
  have hcmin : 0 < cmin := by linarith
  have hcup : c ≤ L + C3' := by
    have := (abs_le.mp hcL).2
    linarith
  set u := bandUpper i with hudef
  set w := bandLower D J i with hwdef
  have hwc : 1 ≤ w * cmin := by
    refine one_le_mul_lowerScale J hJ256 L C3' cmin w hC3'0 hLbig hcminlow ?_
    have := hvw
    unfold bandBottom at this
    exact this
  -- the shift
  set α : ℝ := (j : ℝ) / (2 * L) with hαdef
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 128 := by
    rw [hαdef, div_le_iff₀ (by positivity)]
    linarith
  set δ : ℝ := modelShift D j with hδdef
  have hδ : δ = (j : ℝ) / L := rfl
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 32 := by
    rw [hδ, div_le_iff₀ hL0]
    linarith
  have hsα : (1 / 2 + modelShift D j / 2 : ℝ) = 1 / 2 + (j : ℝ) / (2 * L) := by
    rw [← hδdef, hδ]
    ring
  -- the normalizer
  set G := gammaNormalizer f D j with hGdef
  obtain ⟨hGlo, hGhi⟩ := hGb D j hδ0.le hδ1
  have hG : 0 < G := lt_of_lt_of_le (inv_pos.mpr hCG) hGlo
  -- the endpoint factor
  set E : ℝ := (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 with hEdef
  have hθ : 0 < endpointExponent D J j i :=
    endpointExponent_pos D J j i hband (h4 D j i hD4 hband)
  have hE1 : 1 ≤ E := by
    rw [hEdef]
    apply one_le_pow₀
    have : 0 < ((j : ℝ) * endpointExponent D J j i)⁻¹ := by positivity
    linarith
  -- the band Fourier integral
  obtain ⟨hFint, hFle⟩ := h150 D hD2 j hJ0j (by linarith) y hy u w huw hwu hub hwc
  set k := bandKernel orderFraction D c cmin u w j with hkdef
  have hu2 : 0 < u / 2 := by positivity
  have hki := integrable_bandKernel orderFraction D c cmin u w j hcmin hu2 huw hwu
  have hFc := continuous_fourierTransform k
  have hFi : Integrable (fourierTransform k) := by
    refine hFint.mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 : 1 ≤ (1 + |t| * L / (j : ℝ)) ^ 64 := one_le_pow₀ (by
      have : 0 ≤ |t| * L / (j : ℝ) := by positivity
      linarith)
    calc ‖fourierTransform k t‖ = ‖fourierTransform k t‖ * 1 := (mul_one _).symm
      _ ≤ ‖fourierTransform k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  -- the Gamma ratio
  set R : ℝ := Real.Gamma (halfWeight f + α) / Real.Gamma (halfWeight f) with hRdef
  have hRle : R ≤ CR := (hR α ⟨hα0.le, by linarith⟩).2
  have hR0 : 0 < R := div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hκ)
  -- the weight
  set b : ℝ → ℝ := fun t => C1 * E * (1 + |t| / δ) ^ 34 + 1 with hbdef
  have hb1 : ∀ t, 1 ≤ b t := by
    intro t
    have : 0 ≤ C1 * E * (1 + |t| / δ) ^ 34 := by positivity
    simp only [hbdef]; linarith
  have hbm : Measurable b := by
    simp only [hbdef]; fun_prop
  have hBL : ∀ t : ℝ, modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
      (integerZeroMass_mem_Icc f) heta 2
      (fun xi => finitePolynomialEval
          (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s₀ r₀) D J j i)
          (multiplicativeState xi) *
        modelL f (badPrimes f) (fixedClassState f s₀ r₀) xi
          (((1 / 2 + (j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤ b t - 1 := by
    intro t
    have := h117 D hD1 j i hband t integerZeroMass (Or.inl rfl) (integerZeroMass_mem_Icc f) heta
    rw [hsα] at this
    simp only [hbdef, add_sub_cancel_right]
    exact this
  -- the pointwise bound on the integrand
  have hw64 : ∀ t : ℝ, b t ≤ (C1 * E + 1) * (1 + |t| * L / (j : ℝ)) ^ 64 := by
    intro t
    have hx : |t| / δ = |t| * L / (j : ℝ) := by rw [hδ]; field_simp
    have hx0 : 0 ≤ |t| * L / (j : ℝ) := by positivity
    have h1 : 1 ≤ 1 + |t| * L / (j : ℝ) := by linarith
    have h34 : (1 + |t| * L / (j : ℝ)) ^ 34 ≤ (1 + |t| * L / (j : ℝ)) ^ 64 :=
      pow_le_pow_right₀ h1 (by norm_num)
    have h64 : 1 ≤ (1 + |t| * L / (j : ℝ)) ^ 64 := one_le_pow₀ h1
    simp only [hbdef, hx]
    have h3 := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ C1 * E)
    calc C1 * E * (1 + |t| * L / (j : ℝ)) ^ 34 + 1
        ≤ C1 * E * (1 + |t| * L / (j : ℝ)) ^ 64 + (1 + |t| * L / (j : ℝ)) ^ 64 :=
          add_le_add h3 h64
      _ = (C1 * E + 1) * (1 + |t| * L / (j : ℝ)) ^ 64 := by ring
  set K₁ : ℝ := G⁻¹ * ((2 * Real.pi)⁻¹ * Real.exp (α * c) * R) * (C1 * E + 1) with hK₁def
  have hK₁0 : 0 ≤ K₁ := by
    have := Real.pi_pos
    positivity
  have hhfun : ∀ t : ℝ, ‖bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t‖ ≤
      (2 * Real.pi)⁻¹ * Real.exp (α * c) * R * ‖fourierTransform k t‖ := by
    intro t
    unfold bandFourierWeight
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (((((j : ℝ) / (2 * logScale D) : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (c : ℂ)).re =
        α * c := by
      change _ = (j : ℝ) / (2 * logScale D) * c
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hM := norm_gammaTransform_le hκ hα0.le t
    have hpi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [hpi]
    have : ‖gammaTransform (halfWeight f) ((j : ℝ) / (2 * logScale D)) t‖ ≤ R := hM
    have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := by have := Real.pi_pos; positivity
    calc (2 * Real.pi)⁻¹ * ‖fourierTransform k t‖ * Real.exp (α * c) *
          ‖gammaTransform (halfWeight f) ((j : ℝ) / (2 * logScale D)) t‖
        ≤ (2 * Real.pi)⁻¹ * ‖fourierTransform k t‖ * Real.exp (α * c) * R :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hpt : ∀ t : ℝ, ‖(G : ℂ)⁻¹ *
      bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t‖ * b t ≤
      K₁ * (‖fourierTransform k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64) := by
    intro t
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
    have h1 := hhfun t
    have h2 := hw64 t
    have hb0 : 0 ≤ b t := by linarith [hb1 t]
    calc G⁻¹ * ‖bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t‖ * b t
        ≤ G⁻¹ * ((2 * Real.pi)⁻¹ * Real.exp (α * c) * R * ‖fourierTransform k t‖) *
            ((C1 * E + 1) * (1 + |t| * L / (j : ℝ)) ^ 64) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 hb0
          have := Real.pi_pos
          positivity
      _ = K₁ * (‖fourierTransform k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64) := by
          rw [hK₁def]; ring
  have hhc : Continuous (fun t =>
      bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t) := by
    unfold bandFourierWeight
    have hMc := continuous_gammaTransform hκ (α := (j : ℝ) / (2 * logScale D)) hα0.le
    fun_prop
  have hint : Integrable (fun t =>
      ‖(G : ℂ)⁻¹ * bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t‖ * b t) := by
    refine (hFint.const_mul K₁).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.mul hhc).norm.aestronglyMeasurable).mul hbm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith [hb1 t]))]
      exact hpt t
  have hmain := modelNorm_profileSeries_le hRP f (fixedClassState f s₀ r₀) heta hnu
    (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s₀ r₀) D J j i) G hG
    orderFraction D (halfWeight f) c cmin u w j hκ hc hcmin hu2 huw hwu hα0 hFi b hb1 hbm
    hBL hint
  refine hmain.trans ?_
  calc ∫ t, ‖(G : ℂ)⁻¹ * bandFourierWeight orderFraction D (halfWeight f) c cmin u w j t‖ * b t
      ≤ ∫ t, K₁ * (‖fourierTransform k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64) :=
        integral_mono hint (hFint.const_mul K₁) hpt
    _ = K₁ * ∫ t, ‖fourierTransform k t‖ * (1 + |t| * L / (j : ℝ)) ^ 64 := integral_const_mul _ _
    _ ≤ K₁ * (C2 * ((j : ℝ) * Real.exp (coefficientCost orderFraction * j) *
          u ^ ((j : ℤ) - 64))) := mul_le_mul_of_nonneg_left hFle hK₁0
    _ ≤ K * j * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
          u ^ ((j : ℤ) - 64) * E :=
        band_constant_le G CG hG hCG hGlo α c L C3' (j : ℝ) hα0 (by linarith) hcup
          (by rw [hαdef]; field_simp) hC3'0 R CR hR0.le hRle C1 E hC1 hE1 C2 hC2
          (coefficientCost orderFraction) (u ^ ((j : ℤ) - 64)) (zpow_pos hu0 _) hjpos.le

/-- **Band norm before arithmetic transfer.** Fix a newform `f`, a local class `(s₀, r₀)`
(`s₀ = ±1`, `(r₀, Q_f) = 1`, `s₀ r₀ ≡ 1 (mod 4)`) and `0 < aₑ < a₀ < a₁ < a_f`.
For every `J ≥ J₀(f)` there is a constant `C > 0` such that, for all sufficiently large `D`,
every admissible band `(D, J, j, i)` (`0 ≤ i < M`) and every `y ∈ I^ext = [aₑ, a_f]`,
with `c = c_f(D, y)` and `ρ = ϱ`, the integer-model `L²` norm of
`(B_i / G_f(D, j)) ∑_{n ≥ 1} λ_f(n) ξ(n) n^{-1/2} (W^P_{w_i,j} - W^P_{u_i,j})(c, n)`
(the norm `‖·‖_{2,ν^int}` for the prescribed class state `η_{f,s₀,r₀}` on the bad primes `S_f`,
the product `B_i(ξ)` being the finite polynomial `auxiliaryPolynomial` evaluated at the
multiplicative state `ξ(n)`) is at most
`C j e^{(1/2 + a_ϱ) j} u_i^{j-64} [1 + (j θ_i)^{-1}]^5`. -/
theorem detectorBandModelNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) :
    ∀ J : ℕ, initialDerivativeOrder f ≤ J → ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∀ j i : ℕ, ModelBandData D J j i →
      ∀ y ∈ Set.Icc ae af,
        modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀)
          (fun p hp _ => by
            unfold integerZeroMass
            exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)⟩)
          (fun p _ => by
            by_cases h : p ∈ badPrimes f
            · rw [fixedClassState, ite_eq_left h,
                quadraticCharacter_prime (Nat.prime_of_mem_primeFactors h)]
              unfold kroneckerLocal
              split_ifs <;> simp
            · rw [fixedClassState, ite_eq_right h]
              simp)
          2
          (fun xi =>
            finitePolynomialEval
                (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s₀ r₀) D J j i)
                (multiplicativeState xi) / (gammaNormalizer f D j : ℂ) *
              ∑' n : ℕ,
                ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * multiplicativeState xi (n + 1) *
                  ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  (polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                      (lowerLogScale f D a₀) (bandLower D J i) ((n + 1 : ℕ) : ℝ) j -
                    polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                      (lowerLogScale f D a₀) (bandUpper i) ((n + 1 : ℕ) : ℝ) j))
          ≤ C * j * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
              bandUpper i ^ ((j : ℤ) - 64) *
              (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 := by
  intro J hJ0
  exact detectorBandModelNorm_le_aux hRP f s₀ r₀ ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f _ _ J hJ0

end AnalyticRankExpDecay

end
