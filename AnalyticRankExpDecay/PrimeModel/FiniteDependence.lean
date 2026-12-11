module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.SatakeSeries

/-!
# Functions of finitely many prime-model coordinates

A function `A` of the prime state that depends only on the coordinates in a finite set `T`
gives, after decoding `ω ↦ ξ_ω`, a measurable bounded integrand, hence one in every `L^q` of a
finite measure. This applies to the finite polynomial evaluations `𝒫(a, ξ)` at the
multiplicative state, and to the finite Euler products and their half powers. We also record
the measurability of the model `L`-function `ω ↦ L(s, f; ξ_ω)` (a pointwise limit of finite
products), and the half-power identities `(L_H(σ)^{1/2})^2 = L_H(σ)` at allowed states.

## Main results

* `memLp_decode_of_finiteDependence`: an integrand depending on finitely many coordinates is in
  every `L^q` of a finite measure.
* `finitePolynomialEval_multiplicativeState_congr`, `finiteEuler_congr_states`: the finite model
  objects depend only on the coordinates they mention.
* `measurable_decode_modelL`: the model `L`-function is a measurable function of the state.
* `finiteEulerHalf_sq_eq`: the half power of the finite Euler product squares to the product.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Finite dependence -/

/-- Factorisation of an integrand depending on the coordinates in `T` through `ω|_T`. -/
private theorem decode_eq_comp_restrict (T : Finset ℕ) {A : (ℕ → ℂ) → ℂ}
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → A ξ = A ξ') :
    ∃ G : (T → Fin 3) → ℂ, (fun ω => A (decodePrimeState ω)) = G ∘ (fun ω t => ω t) := by
  classical
  refine ⟨fun v => A (decodePrimeState (fun p => if h : p ∈ T then v ⟨p, h⟩ else 0)), ?_⟩
  funext ω
  apply hA
  intro p hp
  simp [decodePrimeState, hp]

/-- An integrand depending on finitely many coordinates is measurable. -/
theorem measurable_decode_of_finiteDependence (T : Finset ℕ) {A : (ℕ → ℂ) → ℂ}
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → A ξ = A ξ') :
    Measurable (fun ω => A (decodePrimeState ω)) := by
  obtain ⟨G, hG⟩ := decode_eq_comp_restrict T hA
  rw [hG]
  exact (measurable_of_finite G).comp (measurable_pi_iff.mpr fun t => measurable_pi_apply _)

/-- An integrand depending on finitely many coordinates is bounded. -/
theorem exists_norm_le_decode_of_finiteDependence (T : Finset ℕ) {A : (ℕ → ℂ) → ℂ}
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → A ξ = A ξ') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, ‖A (decodePrimeState ω)‖ ≤ K := by
  classical
  obtain ⟨G, hG⟩ := decode_eq_comp_restrict T hA
  refine ⟨∑ v, ‖G v‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ω => ?_⟩
  have h := congrFun hG ω
  simp only [Function.comp] at h
  rw [h]
  exact Finset.single_le_sum (f := fun v => ‖G v‖) (fun v _ => norm_nonneg _)
    (Finset.mem_univ _)

/-- An integrand depending on finitely many coordinates lies in every `L^q` of a finite
measure. -/
theorem memLp_decode_of_finiteDependence (T : Finset ℕ) {A : (ℕ → ℂ) → ℂ}
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ T, ξ p = ξ' p) → A ξ = A ξ') (μ : Measure (ℕ → Fin 3))
    [IsFiniteMeasure μ] (q : ENNReal) :
    MemLp (fun ω => A (decodePrimeState ω)) q μ := by
  obtain ⟨K, -, hK⟩ := exists_norm_le_decode_of_finiteDependence T hA
  have htop : MemLp (fun ω => A (decodePrimeState ω)) ⊤ μ :=
    memLp_top_of_bound (measurable_decode_of_finiteDependence T hA).aestronglyMeasurable K
      (.of_forall hK)
  exact htop.mono_exponent le_top

/-- The model norm only sees the values of `A` at decoded states. -/
theorem modelNorm_congr_decode {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
    {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
    {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)} {r : ℝ} {A B : (ℕ → ℂ) → ℂ}
    (h : ∀ ω, A (decodePrimeState ω) = B (decodePrimeState ω)) :
    modelNorm nu S eta hnu heta r A = modelNorm nu S eta hnu heta r B := by
  rw [modelNorm_def, modelNorm_def]
  simp_rw [h]

/-! ### Dependence of the model objects -/

/-- `𝒫(a, ξ)` depends only on the coordinates at the prime factors of the support of `a`. -/
theorem finitePolynomialEval_multiplicativeState_congr (a : ℕ →₀ ℂ) {ξ ξ' : ℕ → ℂ}
    (h : ∀ p ∈ a.support.biUnion Nat.primeFactors, ξ p = ξ' p) :
    finitePolynomialEval a (multiplicativeState ξ) =
      finitePolynomialEval a (multiplicativeState ξ') := by
  unfold finitePolynomialEval
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [multiplicativeState_congr_primeFactors fun p hp => h p (Finset.mem_biUnion.mpr ⟨n, hn, hp⟩)]

theorem goodEulerLog_congr_states (f : HolomorphicNewform) (H : Finset ℕ) {ξ ξ' : ℕ → ℂ}
    (h : ∀ p ∈ H, ξ p = ξ' p) (s : ℂ) : goodEulerLog f H ξ s = goodEulerLog f H ξ' s :=
  Finset.sum_congr rfl fun p hp => by rw [h p hp]

theorem finiteEulerHalf_congr_states (f : HolomorphicNewform) (S H : Finset ℕ) (eta : ℕ → ℂ)
    {ξ ξ' : ℕ → ℂ} (h : ∀ p ∈ H, ξ p = ξ' p) (s : ℂ) :
    finiteEulerHalf f S H eta ξ s = finiteEulerHalf f S H eta ξ' s := by
  unfold finiteEulerHalf eulerHalfPower
  rw [goodEulerLog_congr_states f H h s]

theorem finiteEuler_congr_states (f : HolomorphicNewform) (S H : Finset ℕ) (eta : ℕ → ℂ)
    {ξ ξ' : ℕ → ℂ} (h : ∀ p ∈ H, ξ p = ξ' p) (s : ℂ) :
    finiteEuler f S H eta ξ s = finiteEuler f S H eta ξ' s := by
  unfold finiteEuler finiteGoodEuler
  congr 1
  exact Finset.prod_congr rfl fun p hp => by rw [h p hp]

/-- The model `L`-function at decoded states is a measurable function of `ω`. -/
theorem measurable_decode_modelL (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (s : ℂ) : Measurable (fun ω => modelL f S eta (decodePrimeState ω) s) := by
  classical
  let F : ℕ → (ℕ → Fin 3) → ℂ := fun T ω =>
    prefixEuler f S eta (decodePrimeState ω) (T : ℝ) s
  have hF : ∀ T, Measurable (F T) := fun T =>
    measurable_decode_of_finiteDependence (goodPrimePrefix S (T : ℝ))
      (A := fun ξ => prefixEuler f S eta ξ (T : ℝ) s)
      (fun ξ ξ' h => finiteEuler_congr_states f S _ eta h s)
  let E : Set (ℕ → Fin 3) := {ω | ∃ l, Tendsto (fun T => F T ω) atTop (𝓝 l)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hF
  have hlim : Tendsto (fun T => E.indicator (F T)) atTop
      (𝓝 (fun ω => modelL f S eta (decodePrimeState ω) s)) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω]
      have : modelL f S eta (decodePrimeState ω) s = limUnder atTop (fun T => F T ω) := by
        unfold modelL
        exact ite_eq_left hω
      rw [this]
      exact tendsto_nhds_limUnder hω
    · simp only [Set.indicator_of_notMem hω]
      have : modelL f S eta (decodePrimeState ω) s = 0 := by
        unfold modelL
        exact ite_eq_right hω
      rw [this]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable (fun T => (hF T).indicator hE) hlim

/-! ### Half powers at allowed states -/

section HalfSquare

variable (hRP : RamanujanPetersson) (f : HolomorphicNewform)

include hRP in
/-- `(L_S(σ)_E^{1/2})^2 = L_S(σ)` for prime `S`, states `η ∈ {-1, 0, 1}` and `σ > 0`. -/
theorem fixedEulerHalf_sq_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    fixedEulerHalf f S eta (σ : ℂ) ^ 2 = fixedEulerFactor f S eta (σ : ℂ) := by
  unfold fixedEulerHalf fixedEulerFactor
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) *
      ∑ p ∈ S, localEulerLogSeries f p (eta p) (σ : ℂ)) =
      ∑ p ∈ S, localEulerLogSeries f p (eta p) (σ : ℂ) by push_cast; ring, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p hp =>
    exp_localEulerLogSeries_state hRP f (hS p hp) (heta p hp) hσ

include hRP in
/-- `((L_H^∘(σ))_E^{1/2})^2 = L_H^∘(σ)` for prime `H`, states in `{-1, 0, 1}` and `σ > 0`. -/
theorem eulerHalfPower_sq_eq {H : Finset ℕ} (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ}
    (hξ : ∀ p ∈ H, ξ p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    eulerHalfPower f H ξ (σ : ℂ) ^ 2 = finiteGoodEuler f H ξ (σ : ℂ) := by
  unfold eulerHalfPower goodEulerLog finiteGoodEuler
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) *
      ∑ p ∈ H, localEulerLogSeries f p (ξ p) (σ : ℂ)) =
      ∑ p ∈ H, localEulerLogSeries f p (ξ p) (σ : ℂ) by push_cast; ring, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p hp =>
    exp_localEulerLogSeries_state hRP f (hH p hp) (hξ p hp) hσ

include hRP in
/-- `(L_H(σ)_E^{1/2})^2 = L_H(σ)`. -/
theorem finiteEulerHalf_sq_eq {S H : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ}
    (hξ : ∀ p ∈ H, ξ p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    finiteEulerHalf f S H eta ξ (σ : ℂ) ^ 2 = finiteEuler f S H eta ξ (σ : ℂ) := by
  unfold finiteEulerHalf finiteEuler
  rw [mul_pow, fixedEulerHalf_sq_eq hRP f hS heta hσ, eulerHalfPower_sq_eq hRP f hH hξ hσ]

include hRP in
/-- `L_H(σ) ≠ 0` at allowed states. -/
theorem finiteEuler_ne_zero_of_states {S H : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {eta : ℕ → ℂ}
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (hH : ∀ p ∈ H, p.Prime) {ξ : ℕ → ℂ}
    (hξ : ∀ p ∈ H, ξ p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    finiteEuler f S H eta ξ (σ : ℂ) ≠ 0 := by
  rw [← finiteEulerHalf_sq_eq hRP f hS heta hH hξ hσ]
  exact pow_ne_zero _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))


end HalfSquare


end AnalyticRankExpDecay
