module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.FullSquare.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.DerivativeKernel.CentralError
import AnalyticRankExpDecay.DerivativeKernel.CoefficientIdentity
import AnalyticRankExpDecay.DerivativeKernel.FourierErrorWeighted
import AnalyticRankExpDecay.DerivativeKernel.Interfaces.PolynomialProfile
import AnalyticRankExpDecay.DerivativeKernel.Kernel
import AnalyticRankExpDecay.DerivativeKernel.ProfileSeminorms
import AnalyticRankExpDecay.Detector.ShortMonomial
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.FullSquare.Centering
import AnalyticRankExpDecay.FullSquare.ExponentialCentering
import AnalyticRankExpDecay.PrimeModel.EulerRatios.DirichletSeries
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.Twists.RootNumbers

/-!
# The integer-model centered detector and the shortest polynomial interval norm

In the integer prime model, the centered detector `(M_full(ξ) / G_f(D,j)) ∑_n λ_f(n) ξ(n)
n^{-1/2} W^P_{b,j}(c, n) - 1` is split, with the exact coefficient identity of
`CoefficientIdentity`, into a main Dirichlet series at `1/2 + δ` and a Fourier error integral of
Dirichlet series on the line `1/2 + δ/2`. The main part is controlled by the full-square
centering of the mollifier and the error part by Minkowski's inequality and the weighted Fourier
error bound; the series converge in the model `L²` space, so the norms are handled through
truncations. The second part bounds the weighted norm of the shortest polynomial interval
detector over the family.

## Main results

* `centeredDetector_model_le`: the integer-model centered detector is `O(e^{-ϱ j / 2})`.
* `weightedNorm_polynomialShort_le`: `‖R^P_{v,j}‖_{2,Φ} ≤ C √D L (1 + j)^3 e^{a_ϱ j} v^j`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.1 (the centered derivative
  estimate) and §12.3 (the shortest interval and the single cap event).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### Truncated model Dirichlet series -/

/-- The truncated model Dirichlet series `S_N(s, ξ) = ∑_{n ≤ N} λ_f(n) ξ(n) n^{-s}`. -/
private noncomputable def truncatedModelSeries (f : HolomorphicNewform) (N : ℕ) (s : ℂ)
    (ξ : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
    (n : ℂ) ^ (-s)

/-- The primes on which `S_N` depends. -/
private noncomputable def truncatedModelPrimes (N : ℕ) : Finset ℕ :=
    (Finset.Icc 1 N).biUnion Nat.primeFactors

private theorem truncatedModelSeries_congr (f : HolomorphicNewform) (N : ℕ) (s : ℂ) {ξ ξ' : ℕ → ℂ}
    (h : ∀ p ∈ truncatedModelPrimes N, ξ p = ξ' p) : truncatedModelSeries f N s ξ =
        truncatedModelSeries f N s ξ' := by
  unfold truncatedModelSeries
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [multiplicativeState_congr_primeFactors fun p hp =>
    h p (Finset.mem_biUnion.mpr ⟨n, hn, hp⟩)]

section ModelCentered

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

private theorem modelNorm_nu_congr {nu' : ℕ → ℝ} (h : nu = nu')
    (hnu' : ∀ p, Nat.Prime p → p ∉ S → nu' p ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (A : (ℕ → ℂ) → ℂ) :
    modelNorm nu S eta hnu heta r A = modelNorm nu' S eta hnu' heta r A := by
  subst h
  rfl

/-- Multiplication by a function bounded at decoded states preserves `L²` and is bounded by
the bound times the norm. -/
private theorem memLp_mul_of_bounded {A X : (ℕ → ℂ) → ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hAm : Measurable fun ω => A (decodePrimeState ω))
    (hK : ∀ ω, ‖A (decodePrimeState ω)‖ ≤ K)
    (hX : MemLp (fun ω => X (decodePrimeState ω)) (ENNReal.ofReal 2)
      (primeModelMeasure nu S eta hnu heta)) :
    MemLp (fun ω => A (decodePrimeState ω) * X (decodePrimeState ω)) (ENNReal.ofReal 2)
        (primeModelMeasure nu S eta hnu heta) ∧
      modelNorm nu S eta hnu heta 2 (fun ξ => A ξ * X ξ) ≤
        K * modelNorm nu S eta hnu heta 2 X := by
  have hKX : MemLp (fun ω => (K : ℂ) * X (decodePrimeState ω)) (ENNReal.ofReal 2)
      (primeModelMeasure nu S eta hnu heta) := hX.const_mul _
  have hle : ∀ ω, ‖A (decodePrimeState ω) * X (decodePrimeState ω)‖ ≤
      ‖(K : ℂ) * X (decodePrimeState ω)‖ := by
    intro ω
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)
  refine ⟨hKX.of_le (hAm.aestronglyMeasurable.mul hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall hle), ?_⟩
  have h := modelNorm_mono_of_memLp (nu := nu) (S := S) (eta := eta) (hnu := hnu)
    (heta := heta) (r := 2) (by norm_num) (A := fun ξ => A ξ * X ξ)
    (B := fun ξ => (K : ℂ) * X ξ) hKX (Filter.Eventually.of_forall hle)
  rw [modelNorm_const_mul (by norm_num), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hK0] at h
  exact h

end ModelCentered

section ModelCenteredTail

open Filter Topology

variable (hRP : RamanujanPetersson) (f : HolomorphicNewform) {eta : ℕ → ℂ}
  {heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)}
  {hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1}

include hRP in
private theorem memLp_modelL (s : ℂ) (hs : 1 / 2 < s.re) :
    MemLp (fun ω => modelL f (badPrimes f) eta (decodePrimeState ω) s) (ENNReal.ofReal 2)
      (primeModelMeasure integerZeroMass (badPrimes f) eta hnu heta) := by
  have h := (modelL_partialSum_tendsto hRP f eta heta s hs 2 (by norm_num) integerZeroMass
     hnu).1 0
  have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
  simp only [hI, Finset.sum_empty, zero_sub, norm_neg] at h
  exact (modelNorm_memLp_iff_integrable (A := fun ξ => modelL f (badPrimes f) eta ξ s)
    (by norm_num) (measurable_decode_modelL f _ eta s).aestronglyMeasurable).2 h

include hRP in
/-- The truncations `M (S_N - L)` are small once the Cauchy differences `M (S_N - S_{N'})`
are. -/
private theorem modelNorm_truncation_tail_le (k : ℕ →₀ ℂ) (s : ℂ) (hs : 1 / 2 < s.re) {ε : ℝ}
    {N₀ N : ℕ}
    (hc : ∀ N' : ℕ, N₀ ≤ N' →
      modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          (truncatedModelSeries f N s ξ - truncatedModelSeries f N' s ξ)) ≤ ε) :
    modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          (truncatedModelSeries f N s ξ - modelL f (badPrimes f) eta ξ s)) ≤ ε := by
  have hMc : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ k.support.biUnion Nat.primeFactors, ξ p = ξ' p) →
      finitePolynomialEval k (multiplicativeState ξ) =
        finitePolynomialEval k (multiplicativeState ξ') := fun ξ ξ' h =>
            finitePolynomialEval_multiplicativeState_congr k h
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_decode_of_finiteDependence _ hMc
  have hMm := measurable_decode_of_finiteDependence _ hMc
  have hL := memLp_modelL hRP f (eta := eta) (heta := heta) (hnu := hnu) s hs
  have hSm : ∀ N, MemLp (fun ω => truncatedModelSeries f N s (decodePrimeState ω))
      (ENNReal.ofReal 2)
      (primeModelMeasure integerZeroMass (badPrimes f) eta hnu heta) := fun N =>
    memLp_decode_of_finiteDependence (truncatedModelPrimes N) (A := truncatedModelSeries f N s)
      (fun _ _ h => truncatedModelSeries_congr f N s h) _ _
  have htend := (modelL_partialSum_tendsto hRP f eta heta s hs 2 (by norm_num) integerZeroMass
     hnu).2
  have hbound : ∀ N' : ℕ, N₀ ≤ N' →
      modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N s ξ - modelL f (badPrimes f) eta ξ s)) ≤
        ε + K * modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
          (fun ξ => truncatedModelSeries f N' s ξ - modelL f (badPrimes f) eta ξ s) := by
    intro N' hN'
    have hA := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
        hK0 hMm hK
      (X := fun ξ => truncatedModelSeries f N s ξ - truncatedModelSeries f N' s ξ)
          ((hSm N).sub (hSm N'))
    have hB := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
        hK0 hMm hK
      (X := fun ξ => truncatedModelSeries f N' s ξ - modelL f (badPrimes f) eta ξ s)
          ((hSm N').sub hL)
    have hadd := modelNorm_add_le (nu := integerZeroMass) (S := badPrimes f) (eta := eta)
      (hnu := hnu) (heta := heta) (r := 2) (by norm_num)
      (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (truncatedModelSeries f N s ξ - truncatedModelSeries f N' s ξ))
      (B := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (truncatedModelSeries f N' s ξ - modelL f (badPrimes f) eta ξ s)) hA.1 hB.1
    have heq : (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          (truncatedModelSeries f N s ξ - modelL f (badPrimes f) eta ξ s)) =
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N s ξ - truncatedModelSeries f N' s ξ)) +
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N' s ξ - modelL f (badPrimes f) eta ξ s)) := by
      funext ξ
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact hadd.trans (add_le_add (hc N' hN') hB.2)
  have hlim : Tendsto (fun N' : ℕ => ε + K * modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
      (fun ξ => truncatedModelSeries f N' s ξ - modelL f (badPrimes f) eta ξ s)) atTop (𝓝 ε) := by
    have := (htend.const_mul K).const_add ε
    rw [mul_zero, add_zero] at this
    exact this
  exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨N₀, hbound⟩)

include hRP in
/-- Uniform (in the height `t`) smallness of `M (S_N - L)` on the vertical line
`Re s = 1/2 + x`. -/
private theorem modelNorm_truncation_tail_uniform (k : ℕ →₀ ℂ) (x : ℝ) (hx : 0 < x) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
      modelNorm integerZeroMass (badPrimes f) eta hnu heta 2
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          (truncatedModelSeries f N (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I) ξ -
            modelL f (badPrimes f) eta ξ (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := modelNorm_coefficientSum_sub_le hRP f (badPrimes f) eta heta k x hx ε hε
  refine ⟨N₀, fun N hN t => ?_⟩
  have hs : 1 / 2 < ((((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  refine modelNorm_truncation_tail_le hRP f k _ hs (N₀ := N₀) fun N' hN' => ?_
  have hnueq : integerZeroMass = fun p : ℕ => 1 / (p : ℝ) := by
    funext p
    simp [integerZeroMass]
  rw [modelNorm_nu_congr hnueq (fun p hp _ => ⟨by positivity,
    (div_le_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt.le)⟩)]
  exact hN₀ N N' hN hN' t

end ModelCenteredTail

/-- The exponents of the profile identity combine with `n^{-1/2}`. -/
private theorem natCast_cpow_mul_cpow_main {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    (n : ℂ) ^ (-(1 / 2 : ℂ)) * (n : ℂ) ^ (-((δ : ℝ) : ℂ)) =
      (n : ℂ) ^ (-(((1 / 2 + δ : ℝ)) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← Complex.cpow_add _ _ hn0]
  congr 1
  push_cast
  ring

private theorem natCast_cpow_mul_cpow_error {n : ℕ} (hn : 1 ≤ n) (δ u : ℝ) :
    (n : ℂ) ^ (-(1 / 2 : ℂ)) *
        (n : ℂ) ^ (-((δ : ℝ) : ℂ) / 2 + Complex.I * ((δ : ℝ) : ℂ) * (u : ℂ)) =
      (n : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← Complex.cpow_add _ _ hn0]
  congr 1
  push_cast
  ring

private theorem norm_natCast_cpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
  simp only [Complex.neg_re]
  linarith

private theorem integrable_error_integrand {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) {hh : ℝ → ℂ}
    (hhi : Integrable hh) (a : ℂ) :
    Integrable (fun u : ℝ => hh u *
      (a * (n : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : Continuous fun u : ℝ =>
      a * (n : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)) :=
    continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
  refine (hhi.norm.mul_const ‖a‖).mono' (hhi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_cpow_neg_le_one hn ?_))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  linarith

/-- The finite detector sum splits into the main Dirichlet polynomial and the Fourier error
integral of Dirichlet polynomials. -/
private theorem detectorSum_eq_main_add_error (f : HolomorphicNewform) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (G : ℝ) {hh : ℝ → ℂ} (hhi : Integrable hh) (W : ℕ → ℂ)
    (hW : ∀ n : ℕ, 1 ≤ n → W n = (G : ℂ) * (n : ℂ) ^ (-((δ : ℝ) : ℂ)) +
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ u : ℝ, hh u * (n : ℂ) ^ (-((δ : ℝ) : ℂ) / 2 + Complex.I * ((δ : ℝ) : ℂ) * (u : ℂ)))
    (ξ : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
        (n : ℂ) ^ (-(1 / 2 : ℂ)) * W n =
      (G : ℂ) * truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ +
        (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, hh u *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
              Complex.I) ξ := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
          (n : ℂ) ^ (-(1 / 2 : ℂ)) * W n =
        (G : ℂ) * (((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(((1 / 2 + δ : ℝ)) : ℂ))) +
          (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, hh u *
            (((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
              (n : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rw [hW n hn1, ← natCast_cpow_mul_cpow_main hn1]
    have hint : (∫ u : ℝ, hh u *
          (((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)))) =
        (((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(1 / 2 : ℂ))) *
          ∫ u : ℝ, hh u *
            (n : ℂ) ^ (-((δ : ℝ) : ℂ) / 2 + Complex.I * ((δ : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only
      rw [← natCast_cpow_mul_cpow_error hn1 δ u]
      ring
    rw [hint]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum]
  · unfold truncatedModelSeries
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [Finset.mul_sum]
  · intro n hn
    exact integrable_error_integrand (Finset.mem_Icc.1 hn).1 hδ hhi _

section ModelCenteredError

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

private theorem measurable_multiplicativeState (n : ℕ) :
    Measurable fun ω => multiplicativeState (decodePrimeState ω) n :=
  measurable_decode_of_finiteDependence n.primeFactors (A := fun ξ => multiplicativeState ξ n)
    (fun _ _ h => multiplicativeState_congr_primeFactors h)

/-- Minkowski's integral inequality for the Fourier error term. -/
private theorem modelNorm_error_integral_le (f : HolomorphicNewform) (k : ℕ →₀ ℂ) (N : ℕ) (δ : ℝ)
    {hh : ℝ → ℂ} (hhc : Continuous hh) {m : ℝ → ℝ}
    (hm : ∀ u : ℝ, modelNorm nu S eta hnu heta 2 (fun ξ =>
      finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)
            ξ) ≤ m u)
    (hmi : Integrable (fun u => ‖hh u‖ * m u)) :
    modelNorm nu S eta hnu heta 2 (fun ξ => ∫ u : ℝ, hh u *
        (finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
              Complex.I) ξ)) ≤
      ∫ u : ℝ, ‖hh u‖ * m u := by
  set F : ℝ → (ℕ → ℂ) → ℂ := fun u ξ => hh u *
    (finitePolynomialEval k (multiplicativeState ξ) *
      truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I) ξ)
          with hFdef
  have hMc : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ k.support.biUnion Nat.primeFactors, ξ p = ξ' p) →
      finitePolynomialEval k (multiplicativeState ξ) =
        finitePolynomialEval k (multiplicativeState ξ') := fun ξ ξ' h =>
            finitePolynomialEval_multiplicativeState_congr k h
  have hMm := measurable_decode_of_finiteDependence _ hMc
  have hF : Measurable (fun z : (ℕ → Fin 3) × ℝ => F z.2 (decodePrimeState z.1)) := by
    simp only [hFdef, truncatedModelSeries]
    refine (hhc.measurable.comp measurable_snd).mul ((hMm.comp measurable_fst).mul ?_)
    refine Finset.measurable_sum _ fun n hn => ?_
    refine (measurable_const.mul ((measurable_multiplicativeState n).comp measurable_fst)).mul
      ?_
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.1 hn).1; omega)
    exact ((Continuous.const_cpow (f := fun u : ℝ =>
      -((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)) (by fun_prop)
        (Or.inl hn0)).measurable).comp measurable_snd
  have hmem : ∀ u, MemLp (fun ω => F u (decodePrimeState ω)) (ENNReal.ofReal 2)
      (primeModelMeasure nu S eta hnu heta) := by
    intro u
    refine memLp_decode_of_finiteDependence
        (k.support.biUnion Nat.primeFactors ∪ truncatedModelPrimes N)
      (A := F u) (fun ξ ξ' h => ?_) _ _
    simp only [hFdef]
    rw [hMc ξ ξ' fun p hp => h p (Finset.mem_union_left _ hp),
      truncatedModelSeries_congr f N _ fun p hp => h p (Finset.mem_union_right _ hp)]
  have hnorm : ∀ u, modelNorm nu S eta hnu heta 2 (F u) =
      ‖hh u‖ * modelNorm nu S eta hnu heta 2 (fun ξ =>
        finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
              Complex.I) ξ) :=
    fun u => modelNorm_const_mul (by norm_num) _ _
  have hmeasN : Measurable fun u => modelNorm nu S eta hnu heta 2 (F u) := by
    have hs : StronglyMeasurable (Function.uncurry fun (ω : ℕ → Fin 3) (u : ℝ) =>
        ‖F u (decodePrimeState ω)‖ ^ (2 : ℝ)) :=
      (hF.norm.pow_const (2 : ℝ)).stronglyMeasurable
    have h1 := (StronglyMeasurable.integral_prod_left
      (μ := primeModelMeasure nu S eta hnu heta) hs).measurable
    exact h1.pow_const (1 / (2 : ℝ))
  have hint : Integrable (fun u => modelNorm nu S eta hnu heta 2 (F u)) := by
    refine hmi.mono' hmeasN.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (modelNorm_nonneg _ _), hnorm u]
    exact mul_le_mul_of_nonneg_left (hm u) (norm_nonneg _)
  have h := modelNorm_integral_le (nu := nu) (S := S) (eta := eta) (hnu := hnu) (heta := heta)
    (ν := volume) (r := 2) (by norm_num) (F := F) hF (Filter.Eventually.of_forall hmem) hint
  refine h.trans (integral_mono hint hmi fun u => ?_)
  rw [hnorm u]
  exact mul_le_mul_of_nonneg_left (hm u) (norm_nonneg _)

end ModelCenteredError

/-- Integer-model centered detector.

Fix `f`, an admissible class `(s₀, r₀)` (`s₀ = ±1`, `(r₀, Q_f) = 1`, `s₀ r₀ ≡ 1 mod 4`) and
`0 < a_e < a₀ < a₁ < a_f`; take `ρ = ϱ`, `b = 1/16`, `S = S_f`, `η = η_{f,s₀,r₀}`, and the integer
law `ν_p = 1/p`. There are `D₀` and `C > 0` such that for `D ≥ D₀`, `J₀(f) ≤ j ≤ L/64` and every
`y ∈ [a_e, a_f]` (with `c = c_f(D, y)`, `c_- = c_f(D, a₀)`), the integer-model `L²` norm of
`(M_full(ξ) / G_f(D,j)) ∑_{n ≥ 1} λ_f(n) ξ(n) n^{-1/2} W^P_{b,j}(c, n) - 1` is at most
`C e^{-ϱ j / 2}`. The series converges in the model Hilbert space, not pointwise, so the norm of the
limit is expressed through the truncations `n ≤ N`: for every `ε > 0` the norm of the truncation is
at most `C e^{-ϱ j/2} + ε` for all large `N` (that is, the `limsup` of the truncated norms, which is
the norm of the Hilbert-space limit, is at most `C e^{-ϱ j/2}`). The side conditions on `ν` and `η`
required by `modelNorm` are universally quantified. -/
theorem centeredDetector_model_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀) (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 64 → ∀ y : ℝ, y ∈ Set.Icc ae af →
        ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → integerZeroMass p ∈ Set.Icc (0 : ℝ) 1)
          (heta : ∀ p ∈ badPrimes f, fixedClassState f s₀ r₀ p ∈ ({-1, 0, 1} : Set ℂ)),
          ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
                (fun xi =>
                  (finitePolynomialEval
                        (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                        (multiplicativeState xi) / ((gammaNormalizer f D j : ℝ) : ℂ)) *
                    (∑ n ∈ Finset.Icc 1 N,
                      ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
                        (n : ℂ) ^ (-(1 / 2 : ℂ)) *
                        polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                          (lowerLogScale f D a₀) bandTop (n : ℝ) j) - 1) ≤
              C * Real.exp (-(orderFraction * j / 2)) + ε := by
  classical
  have hJ : 256 ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    have : (256 : ℕ) ≤ 2 ^ 40 := by norm_num
    omega
  obtain ⟨C₁, hC₁, hcent⟩ := full_square_centering_le hRP f s₀ r₀ (initialDerivativeOrder f) hJ
  obtain ⟨C₂, hC₂, hmix⟩ := full_square_mixed_le hRP f s₀ r₀ (initialDerivativeOrder f) hJ
  obtain ⟨CG, hCG, hGb⟩ := gammaNormalizer_bounds f
  have hρ : (0 : ℝ) < orderFraction := by norm_num [orderFraction]
  obtain ⟨Dp, hprof⟩ := polynomialProfile_eq_gammaNormalizer_add_integral f ae a₀ a₁ af hae hea₀
      ha₀₁ ha₁f orderFraction hρ le_rfl
  obtain ⟨Df, hfour⟩ :=
      exists_integral_norm_iteratedDeriv_fourier_detectorError_le f ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f
  obtain ⟨C₃, hC₃, hF3⟩ := hfour orderFraction hρ le_rfl 0 (by norm_num)
  refine ⟨max (max Dp Df) 2, C₁ + CG * C₂ * C₃, by positivity, ?_⟩
  intro D hD j hj hjL y hy hnu heta ε hε
  have hDp : Dp ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hDf : Df ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hD2 : (2 : ℝ) ≤ D := (le_max_right _ _).trans hD
  have hL : 0 < logScale D := by unfold logScale; exact Real.log_pos (by linarith)
  have hjpos : (0 : ℝ) < j := by
    have : 0 < initialDerivativeOrder f := by omega
    exact_mod_cast lt_of_lt_of_le this hj
  have hjL32 : (j : ℝ) ≤ logScale D / 32 := by linarith
  set δ := modelShift D j with hδdef
  have hδpos : 0 < δ := div_pos hjpos hL
  have hδle : δ ≤ 1 / 32 := by
    rw [hδdef, modelShift, div_le_iff₀ hL]
    linarith
  obtain ⟨hG1, hG2⟩ := hGb D j hδpos.le hδle
  set G := gammaNormalizer f D j with hGdef
  have hGpos : 0 < G := lt_of_lt_of_le (inv_pos.2 hCG) hG1
  have hGinv : G⁻¹ ≤ CG := by
    rw [inv_le_comm₀ hGpos hCG]
    exact hG1
  have hbt : (0 : ℝ) < bandTop := by norm_num [bandTop]
  have hbt2 : bandTop ≤ 1 / 2 := by norm_num [bandTop]
  set hh : ℝ → ℂ := fourierTransform
    (detectorError
      (gammaDetector
        (preGammaDetector orderFraction j (conductorDisplacement f D j y)
          (cutoffScaleRatio f D a₀ y) bandTop)
        (halfWeight f) δ) G) with hhdef
  obtain ⟨hI64, hB64⟩ := hF3 D j bandTop y hDf hj hjL32 hbt hbt2 hy
  simp only [iteratedDeriv_zero] at hI64 hB64
  have hhc : Continuous hh := continuous_fourierTransform _
  have hpow : ∀ (a : ℕ) (u : ℝ), a ≤ 64 → ‖hh u‖ * (1 + |u|) ^ a ≤ ‖hh u‖ * (1 + |u|) ^ 64 := by
    intro a u ha
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [abs_nonneg u]) ha) (norm_nonneg _)
  have hhi : Integrable hh := by
    refine hI64.mono' hhc.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    simpa using hpow 0 u (by norm_num)
  have hI36 : Integrable (fun u => ‖hh u‖ * (1 + |u|) ^ 36) := by
    refine hI64.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpow 36 u (by norm_num)
  have hexp : Real.exp (-(orderFraction * j) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ orderFraction * j := by positivity
    linarith
  have hint36 : ∫ u, ‖hh u‖ * (1 + |u|) ^ 36 ≤ C₃ * Real.exp (-(orderFraction * j) / 2) :=
    (integral_mono hI36 hI64 fun u => hpow 36 u (by norm_num)).trans hB64
  have hint0 : ∫ u, ‖hh u‖ ≤ C₃ := by
    refine ((integral_mono hhi.norm hI64 fun u => ?_).trans hB64).trans ?_
    · simpa using hpow 0 u (by norm_num)
    · nlinarith
  -- the profile identity
  have hW : ∀ n : ℕ, 1 ≤ n →
      polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
          (lowerLogScale f D a₀) bandTop (n : ℝ) j =
        (G : ℂ) * (n : ℂ) ^ (-((δ : ℝ) : ℂ)) +
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ u : ℝ, hh u * (n : ℂ) ^ (-((δ : ℝ) : ℂ) / 2 + Complex.I * ((δ : ℝ) : ℂ) * (u : ℂ)) :=
    fun n hn => hprof D hDp j hj hjL32 bandTop hbt hbt2 y hy n hn
  -- uniform tails
  set k := fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j with hkdef
  have hε' : 0 < ε / (1 + CG * C₃) := by positivity
  obtain ⟨N₁, hN₁⟩ := modelNorm_truncation_tail_uniform hRP f (eta := fixedClassState f s₀ r₀)
      (heta := heta)
    (hnu := hnu) k δ hδpos _ hε'
  obtain ⟨N₂, hN₂⟩ := modelNorm_truncation_tail_uniform hRP f (eta := fixedClassState f s₀ r₀)
      (heta := heta)
    (hnu := hnu) k (δ / 2) (half_pos hδpos) _ hε'
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  set ε' := ε / (1 + CG * C₃) with hε'def
  -- finite dependence and bounds
  have hMc : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ k.support.biUnion Nat.primeFactors, ξ p = ξ' p) →
      finitePolynomialEval k (multiplicativeState ξ) =
        finitePolynomialEval k (multiplicativeState ξ') := fun ξ ξ' h =>
            finitePolynomialEval_multiplicativeState_congr k h
  obtain ⟨KM, hKM0, hKM⟩ := exists_norm_le_decode_of_finiteDependence _ hMc
  have hMm := measurable_decode_of_finiteDependence _ hMc
  set P := primeModelMeasure integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta
    with hPdef
  have hSm : ∀ s : ℂ, MemLp (fun ω => truncatedModelSeries f N s (decodePrimeState ω))
      (ENNReal.ofReal 2) P :=
    fun s => memLp_decode_of_finiteDependence (truncatedModelPrimes N)
        (A := truncatedModelSeries f N s)
      (fun _ _ h => truncatedModelSeries_congr f N s h) _ _
  have hLm : ∀ s : ℂ, 1 / 2 < s.re → MemLp (fun ω =>
      modelL f (badPrimes f) (fixedClassState f s₀ r₀) (decodePrimeState ω) s)
      (ENNReal.ofReal 2) P := fun s hs => memLp_modelL hRP f s hs
  -- the triangle inequality `‖M S‖ ≤ ‖M L‖ + ‖M (S - L)‖`
  have htri : ∀ s : ℂ, 1 / 2 < s.re →
      modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) * truncatedModelSeries f N s ξ) ≤
        modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
            (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
              modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s) +
          modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
            (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
              (truncatedModelSeries f N s ξ -
                  modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s)) := by
    intro s hs
    have hA := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
      hKM0 hMm hKM (X := fun ξ => modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s) (hLm s hs)
    have hB := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
      hKM0 hMm hKM
      (X := fun ξ => truncatedModelSeries f N s ξ -
          modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s)
      ((hSm s).sub (hLm s hs))
    have h := modelNorm_add_le (r := 2) (by norm_num)
      (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s)
      (B := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (truncatedModelSeries f N s ξ - modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s))
            hA.1 hB.1
    have heq : (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N s ξ) =
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s) +
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N s ξ -
                modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ s)) := by
      funext ξ
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact h
  -- decomposition of the truncated detector
  set c₀ : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ((G : ℝ) : ℂ)⁻¹ with hc₀def
  have hG0 : ((G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  have hdecomp : (fun xi =>
      (finitePolynomialEval k (multiplicativeState xi) / ((G : ℝ) : ℂ)) *
          (∑ n ∈ Finset.Icc 1 N,
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * multiplicativeState xi n *
              (n : ℂ) ^ (-(1 / 2 : ℂ)) *
              polynomialProfile orderFraction D (halfWeight f) (logConductor f D y)
                (lowerLogScale f D a₀) bandTop (n : ℝ) j) - 1) =
      (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1) +
        (fun ξ => c₀ * ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)
              ξ)) := by
    funext ξ
    simp only [Pi.add_apply]
    rw [detectorSum_eq_main_add_error f N hδpos.le G hhi _ hW ξ]
    have hmul : (∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
              Complex.I) ξ)) =
        finitePolynomialEval k (multiplicativeState ξ) * ∫ u : ℝ, hh u *
          truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
              Complex.I) ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only
      ring
    rw [hmul, hc₀def]
    generalize (∫ u : ℝ, hh u *
      truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
          Complex.I) ξ) = I0
    generalize finitePolynomialEval k (multiplicativeState ξ) = m0
    generalize truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ = S0
    field_simp
    ring
  rw [hdecomp]
  have hAm : MemLp (fun ω => finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
      truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) (decodePrimeState ω) - 1)
          (ENNReal.ofReal 2) P := by
    refine memLp_decode_of_finiteDependence
        (k.support.biUnion Nat.primeFactors ∪ truncatedModelPrimes N)
      (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1) (fun ξ ξ' h => ?_) _ _
    rw [hMc ξ ξ' fun p hp => h p (Finset.mem_union_left _ hp),
      truncatedModelSeries_congr f N _ fun p hp => h p (Finset.mem_union_right _ hp)]
  have hBm : MemLp (fun ω => c₀ * ∫ u : ℝ, hh u *
      (finitePolynomialEval k (multiplicativeState (decodePrimeState ω)) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)
          (decodePrimeState ω))) (ENNReal.ofReal 2) P := by
    refine memLp_decode_of_finiteDependence
        (k.support.biUnion Nat.primeFactors ∪ truncatedModelPrimes N)
      (A := fun ξ => c₀ * ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
            Complex.I) ξ))
      (fun ξ ξ' h => ?_) _ _
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [hMc ξ ξ' fun p hp => h p (Finset.mem_union_left _ hp),
      truncatedModelSeries_congr f N _ fun p hp => h p (Finset.mem_union_right _ hp)]
  have hsplit := modelNorm_add_le (nu := integerZeroMass) (S := badPrimes f)
    (eta := fixedClassState f s₀ r₀) (hnu := hnu) (heta := heta) (r := 2) (by norm_num)
    (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
      truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1)
    (B := fun ξ => c₀ * ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
      truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I)
          ξ)) hAm hBm
  refine hsplit.trans ?_
  -- the main term
  have hσre : 1 / 2 < ((((1 / 2 + δ : ℝ)) : ℂ)).re := by simp; linarith
  have hA1 : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
      (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1) ≤
      modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ) - 1) +
        modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ -
              modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ))) := by
    have hX := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
      hKM0 hMm hKM
      (X := fun ξ => modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ))
      (hLm (((1 / 2 + δ : ℝ)) : ℂ) hσre)
    have hY := memLp_mul_of_bounded (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ))
      hKM0 hMm hKM
      (X := fun ξ => truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ -
        modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ))
      ((hSm (((1 / 2 + δ : ℝ)) : ℂ)).sub (hLm (((1 / 2 + δ : ℝ)) : ℂ) hσre))
    have h := modelNorm_add_le (nu := integerZeroMass) (S := badPrimes f)
      (eta := fixedClassState f s₀ r₀) (hnu := hnu) (heta := heta) (r := 2) (by norm_num)
      (A := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ) - 1)
      (B := fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        (truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ -
          modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ)))
      (hX.1.sub (memLp_const 1)) hY.1
    have heq : (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
          truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1) =
        (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ) - 1) +
          (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
            (truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ -
              modelL f (badPrimes f) (fixedClassState f s₀ r₀) ξ (((1 / 2 + δ : ℝ)) : ℂ))) := by
      funext ξ
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact h
  have hcent' := hcent D (by linarith) j hj hjL integerZeroMass (Or.inl rfl) hnu heta
  have hσ : ((modelSigma D j : ℝ) : ℂ) = (((1 / 2 + δ : ℝ)) : ℂ) := rfl
  rw [hσ] at hcent'
  have htail1 := hN₁ N hN1 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at htail1
  -- the error term
  have hm : ∀ u : ℝ, modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
      (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
            Complex.I) ξ) ≤
      C₂ * (1 + |u|) ^ 36 + ε' := by
    intro u
    have hs : 1 / 2 < ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I).re := by
      simp; linarith
    refine (htri _ hs).trans (add_le_add ?_ (hN₂ N hN2 (-(δ * u))))
    have h := hmix D (by linarith) j hj hjL (-(δ * u)) integerZeroMass (Or.inl rfl) hnu heta
    have habs : |-(δ * u)| / δ = |u| := by
      rw [abs_neg, abs_mul, abs_of_pos hδpos]
      field_simp
    rw [habs] at h
    exact h
  have hmi : Integrable (fun u => ‖hh u‖ * (C₂ * (1 + |u|) ^ 36 + ε')) := by
    refine ((hI36.const_mul C₂).add (hhi.norm.const_mul ε')).congr
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    ring
  have hEI := modelNorm_error_integral_le (nu := integerZeroMass) (S := badPrimes f)
    (eta := fixedClassState f s₀ r₀) (hnu := hnu) (heta := heta) f k N δ hhc
    (m := fun u => C₂ * (1 + |u|) ^ 36 + ε') hm hmi
  have hIval : ∫ u, ‖hh u‖ * (C₂ * (1 + |u|) ^ 36 + ε') =
      C₂ * (∫ u, ‖hh u‖ * (1 + |u|) ^ 36) + ε' * ∫ u, ‖hh u‖ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI36.const_mul _) (hhi.norm.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    ring
  have hc0 : ‖c₀‖ ≤ CG := by
    rw [hc₀def, norm_mul, norm_inv, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hGpos, abs_of_pos Real.pi_pos]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hpi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    calc (2 * Real.pi)⁻¹ * G⁻¹ ≤ 1 * CG :=
          mul_le_mul hpi hGinv (inv_nonneg.2 hGpos.le) zero_le_one
      _ = CG := one_mul _
  -- numerics
  set E := Real.exp (-(orderFraction * j / 2)) with hEdef
  have he : Real.exp (-(orderFraction * j) / 2) = E := by
    rw [hEdef]
    congr 1
    ring
  rw [he] at hint36
  have he1 : Real.exp (-(j : ℝ) / 1024) ≤ E := by
    rw [hEdef]
    apply Real.exp_le_exp.2
    have : orderFraction ≤ 1 / 1024 := by norm_num [orderFraction]
    nlinarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hX0 := modelNorm_nonneg (nu := integerZeroMass) (S := badPrimes f)
    (eta := fixedClassState f s₀ r₀) (hnu := hnu) (heta := heta) 2
    (fun ξ => ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
      truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) * Complex.I) ξ))
  have hε'0 : 0 ≤ ε' := hε'.le
  have hXY : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
      (fun ξ => ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
            Complex.I) ξ)) ≤
      C₂ * (C₃ * E) + ε' * C₃ := by
    refine hEI.trans ?_
    rw [hIval]
    exact add_le_add (mul_le_mul_of_nonneg_left hint36 hC₂.le)
      (mul_le_mul_of_nonneg_left hint0 hε'0)
  have hB : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
      (fun ξ => c₀ * ∫ u : ℝ, hh u * (finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + ((-(δ * u) : ℝ) : ℂ) *
            Complex.I) ξ)) ≤
      CG * (C₂ * (C₃ * E) + ε' * C₃) := by
    rw [modelNorm_const_mul (by norm_num)]
    exact mul_le_mul hc0 hXY hX0 hCG.le
  have hεeq : ε' * (1 + CG * C₃) = ε := by
    rw [hε'def]
    field_simp
  have hA : modelNorm integerZeroMass (badPrimes f) (fixedClassState f s₀ r₀) hnu heta 2
      (fun ξ => finitePolynomialEval k (multiplicativeState ξ) *
        truncatedModelSeries f N (((1 / 2 + δ : ℝ)) : ℂ) ξ - 1) ≤ C₁ * E + ε' :=
    hA1.trans (add_le_add (hcent'.trans (mul_le_mul_of_nonneg_left he1 hC₁.le)) htail1)
  calc _ ≤ (C₁ * E + ε') + CG * (C₂ * (C₃ * E) + ε' * C₃) := add_le_add hA hB
    _ = (C₁ + CG * C₂ * C₃) * E + ε' * (1 + CG * C₃) := by ring
    _ = (C₁ + CG * C₂ * C₃) * E + ε := by rw [hεeq]

/-! ### The shortest polynomial interval norm -/

private theorem weightedNorm_finsetSum_le {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ Φ x) (I : Finset ℤ)
    (D : ℝ) (s : Finset ℕ) (A : ℕ → ℤ → ℂ) :
    weightedNorm I Φ D (fun Δ => ∑ h ∈ s, A h Δ) ≤ ∑ h ∈ s, weightedNorm I Φ D (A h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [weightedNorm_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (fun Δ => ∑ h ∈ insert a s, A h Δ) = A a + fun Δ => ∑ h ∈ s, A h Δ := by
      funext Δ
      simp [Finset.sum_insert ha]
    rw [heq]
    exact (weightedNorm_add_le (fun Δ _ => hΦ0 _) _ _).trans (by linarith)

private theorem weightedNorm_coeff_mul_le {Φ : ℝ → ℝ} (hΦ0 : ∀ x, 0 ≤ Φ x) (I : Finset ℤ)
    (D : ℝ) (b R : ℤ → ℂ) {U : ℝ} (hU : ∀ Δ ∈ I, ‖b Δ‖ ≤ U) :
    weightedNorm I Φ D (fun Δ => b Δ * R Δ) ≤ U * weightedNorm I Φ D R := by
  have hU0 : 0 ≤ U ∨ I = ∅ := by
    by_cases hI : I = ∅
    · exact Or.inr hI
    · obtain ⟨Δ, hΔ⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      exact Or.inl ((norm_nonneg _).trans (hU Δ hΔ))
  rcases hU0 with hU0 | hI
  · have h1 : weightedNorm I Φ D (fun Δ => b Δ * R Δ) ≤ weightedNorm I Φ D ((U : ℂ) • R) := by
      apply weightedNorm_mono (fun Δ _ => hΦ0 _)
      intro Δ hΔ
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hU0]
      exact mul_le_mul_of_nonneg_right (hU Δ hΔ) (norm_nonneg _)
    rw [weightedNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU0] at h1
    exact h1
  · subst hI
    simp [weightedNorm_def]

private theorem logConductor_twist (f : HolomorphicNewform) {D : ℝ} (hD : D ≠ 0) (Δ : ℤ) :
    logConductor f D (|(Δ : ℝ)| / D) = nativeTwistLog f Δ := by
  unfold logConductor nativeTwistLog nativeTwistScale conductorScale
  congr 1
  field_simp

private theorem twistCoeff_le_envelope (f : HolomorphicNewform) {D a₀ a₁ : ℝ} (hD : 0 < D)
    (ha₀ : 0 < a₀) (ρ : ℝ) (j h : ℕ) {Δ : ℤ} (hΔ : |(Δ : ℝ)| / D ∈ Icc a₀ a₁) :
    ‖detectorMonomialCoeff ρ j h ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ)‖ ≤
      coefficientEnvelope f ρ D a₀ a₁ j h 0 := by
  have := norm_iteratedDeriv_detectorMonomialCoeff_le_envelope f hD ha₀ ρ j h 0 hΔ
  rw [iteratedDeriv_zero] at this
  have he : conductorDisplacement f D j (|(Δ : ℝ)| / D) = nativeTwistDisplacement f D j Δ := by
    unfold conductorDisplacement nativeTwistDisplacement
    rw [logConductor_twist f hD.ne']
  rwa [he] at this

open scoped Classical in
private theorem mem_family_ratio {f : HolomorphicNewform} {s₀ r₀ : ℤ} {D a₀ a₁ : ℝ}
    (hD : 0 < D) {Δ : ℤ} (hΔ : Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁) :
    |(Δ : ℝ)| / D ∈ Icc a₀ a₁ := by
  unfold nativeAveragingFamily at hΔ
  rw [Finset.mem_filter] at hΔ
  obtain ⟨_, _, h1, h2⟩ := hΔ
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith

open scoped Classical in
private theorem mem_family_class {f : HolomorphicNewform} {s₀ r₀ : ℤ} {D a₀ a₁ : ℝ}
    {Δ : ℤ} (hΔ : Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁) : Δ ∈ localClass f s₀ r₀ := by
  unfold nativeAveragingFamily at hΔ
  rw [Finset.mem_filter] at hΔ
  exact hΔ.2.1

open scoped Classical in
/-- Shortest polynomial interval norm.

Fix `f`, an admissible class `(s₀, r₀)`, `0 < a₀ < a₁` and a smooth weight `Φ ≥ 0` with support in
`[a₀, a₁]`; take `ρ = ϱ`. There are `D₀` and `C > 0` such that for `D ≥ D₀`, `J₀(f) ≤ j ≤ L/32`,
`0 < v ≤ b` (`b = 1/16`) and `v c_- ≥ 1`, the weighted norm `‖R^P_{v,j}‖_{2,Φ}` over the members `Δ`
of `𝒜_{f,s₀,r₀}(D)` with root number `ε_Δ = (-1)^j` is at most
`C √D L (1 + j)^3 e^{a_ϱ j} v^j`. -/
theorem weightedNorm_polynomialShort_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ r₀ : ℤ)
    (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ)) (hsr : s₀ * r₀ ≡ 1 [ZMOD 4])
    (a₀ a₁ : ℝ) (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦI : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, initialDerivativeOrder f ≤ j →
      (j : ℝ) ≤ logScale D / 32 → ∀ v : ℝ, 0 < v → v ≤ bandTop →
        1 ≤ v * lowerLogScale f D a₀ →
          weightedNorm
              ((nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
                (fun Δ => primitiveRootNumber f Δ = (-1 : ℂ) ^ j))
              Φ D (fun Δ => polynomialShort f orderFraction D a₀ v j Δ) ≤
            C * Real.sqrt D * logScale D * (1 + (j : ℝ)) ^ 3 *
              Real.exp (coefficientCost orderFraction * j) * v ^ j := by
  classical
  obtain ⟨c, hc⟩ := primitiveRootNumber_const_localClass f hs.symm hr hsr
  obtain ⟨D₁, C₁, hC₁, hT⟩ := shortMonomial_weightedNorm_le hRP f hs hr hsr ha₀ Φ hΦ hΦ0 hΦI
  obtain ⟨D₂, hE⟩ := sum_coefficientEnvelope_le f ha₀ ha₀₁.le
  have hρ : (0 : ℝ) < orderFraction := by norm_num [orderFraction]
  have hρ2 : orderFraction ≤ (1 / 2 : ℝ) := by norm_num [orderFraction]
  obtain ⟨C₂, hC₂, hE'⟩ := hE 0 hρ le_rfl
  refine ⟨max (max D₁ D₂) 2, 18 * C₁ * C₂ + 1, by positivity, ?_⟩
  intro D hD j hj hjL v hv hvb hvc
  have hD1 : D₁ ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hD2 : D₂ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hD3 : (2 : ℝ) ≤ D := (le_max_right _ _).trans hD
  have hDpos : 0 < D := by linarith
  have hL : 0 ≤ logScale D := by unfold logScale; exact Real.log_nonneg (by linarith)
  have hRHS0 : 0 ≤ (18 * C₁ * C₂ + 1) * Real.sqrt D * logScale D * (1 + (j : ℝ)) ^ 3 *
      Real.exp (coefficientCost orderFraction * j) * v ^ j := by positivity
  by_cases hcj : c = (-1 : ℂ) ^ j
  swap
  · have hempty : (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
        (fun Δ => primitiveRootNumber f Δ = (-1 : ℂ) ^ j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro Δ hΔ
      rw [hc Δ (mem_family_class hΔ)]
      exact hcj
    rw [hempty]
    simpa [weightedNorm_def] using hRHS0
  have hfilt : (nativeAveragingFamily f s₀ r₀ D a₀ a₁).filter
      (fun Δ => primitiveRootNumber f Δ = (-1 : ℂ) ^ j) =
          nativeAveragingFamily f s₀ r₀ D a₀ a₁ := by
    apply Finset.filter_true_of_mem
    intro Δ hΔ
    rw [hc Δ (mem_family_class hΔ)]
    exact hcj
  rw [hfilt]
  set ρ := orderFraction with hρdef
  set H := degreeCutoff ρ j with hHdef
  obtain ⟨hdeg1, hdeg2⟩ := cast_add_two_mul_degreeCutoff_le (by linarith : (1 : ℝ) < D) hjL
    hρ le_rfl
  have hJ : 268 ≤ initialDerivativeOrder f := by
    unfold initialDerivativeOrder
    have : (268 : ℕ) ≤ 2 ^ 40 := by norm_num
    omega
  have hcpos : 0 < v * lowerLogScale f D a₀ := by linarith
  have hv1 : v ≤ 1 := hvb.trans (by norm_num [bandTop])
  set K : ℝ := 18 * C₁ * Real.sqrt D * logScale D * (1 + (j : ℝ)) ^ 3 * v ^ j with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ h ∈ Finset.range (H + 1),
      weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
          (fun Δ => detectorMonomialCoeff ρ j h ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ) *
            shortMonomial f D a₀ v (j + 2 * h) Δ) ≤
        coefficientEnvelope f ρ D a₀ a₁ j h 0 * K := by
    intro h hh
    refine (weightedNorm_coeff_mul_le hΦ0 _ D _ _ (fun Δ hΔ =>
      twistCoeff_le_envelope f hDpos ha₀ ρ j h (mem_family_ratio hDpos hΔ))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (coefficientEnvelope_nonneg f ρ D a₀ a₁ j h 0)
    have hhH : h ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hm_le : ((j + 2 * h : ℕ) : ℝ) ≤ (1 + 2 * ρ) * j :=
      le_trans (by exact_mod_cast (by omega : j + 2 * h ≤ j + 2 * H)) hdeg1
    have hm268 : 268 ≤ j + 2 * h := by omega
    have hT' := hT D hD1 (j + 2 * h) hm268 (by linarith) v hv hvb hvc (fun Δ hΔ => by
      rw [hc Δ (mem_family_class hΔ), hcj, pow_add, pow_mul]
      norm_num)
    refine hT'.trans ?_
    have hjnn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm1 : 1 + ((j + 2 * h : ℕ) : ℝ) ≤ 2 * (1 + j) := by nlinarith
    have hvm : v ^ (j + 2 * h) ≤ v ^ j := pow_le_pow_of_le_one hv.le hv1 (by omega)
    have hfrac : (1 + ((j + 2 * h : ℕ) : ℝ)) / (v * lowerLogScale f D a₀) ≤
        1 + ((j + 2 * h : ℕ) : ℝ) := div_le_self (by positivity) hvc
    have hX0 : 0 ≤ 1 + (1 + ((j + 2 * h : ℕ) : ℝ)) / (v * lowerLogScale f D a₀) := by positivity
    have hsq : (1 + (1 + ((j + 2 * h : ℕ) : ℝ)) / (v * lowerLogScale f D a₀)) ^ 2 ≤
        9 * (1 + (j : ℝ)) ^ 2 := by
      have : 1 + (1 + ((j + 2 * h : ℕ) : ℝ)) / (v * lowerLogScale f D a₀) ≤ 3 * (1 + j) := by
        linarith
      nlinarith
    calc C₁ * Real.sqrt D * logScale D * (1 + ((j + 2 * h : ℕ) : ℝ)) * v ^ (j + 2 * h) *
          (1 + (1 + ((j + 2 * h : ℕ) : ℝ)) / (v * lowerLogScale f D a₀)) ^ 2
        ≤ C₁ * Real.sqrt D * logScale D * (2 * (1 + j)) * v ^ j * (9 * (1 + (j : ℝ)) ^ 2) := by
          gcongr
      _ = K := by rw [hKdef]; ring
  change weightedNorm _ Φ D (fun Δ => ∑ h ∈ Finset.range (H + 1),
      detectorMonomialCoeff ρ j h ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ) *
        shortMonomial f D a₀ v (j + 2 * h) Δ) ≤ _
  calc _ ≤ ∑ h ∈ Finset.range (H + 1), weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
          (fun Δ => detectorMonomialCoeff ρ j h ((nativeTwistDisplacement f D j Δ : ℝ) : ℂ) *
            shortMonomial f D a₀ v (j + 2 * h) Δ) :=
        weightedNorm_finsetSum_le hΦ0 _ D _ _
    _ ≤ ∑ h ∈ Finset.range (H + 1), coefficientEnvelope f ρ D a₀ a₁ j h 0 * K :=
        Finset.sum_le_sum hterm
    _ = (∑ h ∈ Finset.range (H + 1), coefficientEnvelope f ρ D a₀ a₁ j h 0) * K := by
        rw [Finset.sum_mul]
    _ ≤ (C₂ * Real.exp (coefficientCost ρ * j)) * K :=
        mul_le_mul_of_nonneg_right (hE' D hD2 j hj hjL) hK0
    _ ≤ (18 * C₁ * C₂ + 1) * Real.sqrt D * logScale D * (1 + (j : ℝ)) ^ 3 *
          Real.exp (coefficientCost ρ * j) * v ^ j := by
        rw [hKdef]
        have hX : 0 ≤ Real.sqrt D * logScale D * (1 + (j : ℝ)) ^ 3 *
            Real.exp (coefficientCost ρ * j) * v ^ j := by positivity
        nlinarith

end AnalyticRankExpDecay

end
