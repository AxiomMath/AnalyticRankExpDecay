module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.TypeStar

/-!
# Norms on the prime model

The model norm `‖A‖_{r} = (∫ ‖A(ξ_ω)‖^r dℙ_{ν,S,η})^{1/r}` of a function of the prime-model state,
and the weighted norm `‖A‖_{2,Φ;I,D}` of a sequence on a finite set of shifts, satisfy the usual
inequalities. For the model norm we prove the bridge to Mathlib's `eLpNorm`, nonnegativity,
constants, homogeneity, Minkowski (binary and finite sums), Hölder, monotonicity, Minkowski's
integral inequality (from the `ℝ≥0∞` form `lintegral_lintegral_rpow_le`) and multiplicativity for
factors depending on disjoint sets of coordinates. For the weighted norm: nonnegativity,
homogeneity, Minkowski, weighted Cauchy–Schwarz and domination.

Throughout, `ℙ_{ν,S,η} = primeModelMeasure nu S eta hnu heta` is a probability measure, and the
integrand of `A` is `ω ↦ A (decodePrimeState ω)` on `ℕ → Fin 3`.

## Main results

* `isProbabilityMeasure_primeModelMeasure`: the prime-model measure is a probability measure.
* `modelNorm_eq_toReal_eLpNorm`: the model norm is the `L^r` norm of the decoded integrand.
* `modelNorm_add_le`, `modelNorm_sum_le`: Minkowski's inequality for `1 ≤ r`.
* `modelNorm_mul_le`: Hölder's inequality `‖AB‖_r ≤ ‖A‖_p ‖B‖_q`, `1/r = 1/p + 1/q`.
* `modelNorm_mul_eq_of_dependsOn`: the norm of a product of factors depending on disjoint sets of
  primes is the product of the norms.
* `modelNorm_integral_le`: Minkowski's integral inequality for the model norm.
* `weightedNorm_add_le`, `weightedNorm_sum_mul_le`: Minkowski and Cauchy–Schwarz for the
  weighted norm.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

section Minkowski

open scoped ENNReal

/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued functions, over a finite measure `μ`:
for `1 ≤ r` and jointly measurable `g`,
`(∫⁻ ω, (∫⁻ t, g ω t ∂ν)^r ∂μ)^{1/r} ≤ ∫⁻ t, (∫⁻ ω, g ω t ^ r ∂μ)^{1/r} ∂ν`. -/
theorem lintegral_lintegral_rpow_le {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure T} [SFinite ν] {r : ℝ} (hr : 1 ≤ r)
    {g : Ω → T → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    (∫⁻ ω, (∫⁻ t, g ω t ∂ν) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ t, (∫⁻ ω, g ω t ^ r ∂μ) ^ (1 / r) ∂ν := by
  set C := ∫⁻ t, (∫⁻ ω, g ω t ^ r ∂μ) ^ (1 / r) ∂ν
  set H : Ω → ℝ≥0∞ := fun ω => ∫⁻ t, g ω t ∂ν with hHdef
  have hH : Measurable H := Measurable.lintegral_prod_right' (ν := ν) hg
  have hr0 : 0 < r := by linarith
  rcases hr.eq_or_lt with h1 | h1
  · subst h1
    simp only [C, div_one, ENNReal.rpow_one]
    exact (lintegral_lintegral_swap (hg.aemeasurable (μ := μ.prod ν))).le
  set s := r / (r - 1) with hsdef
  have hrs : r.HolderConjugate s := Real.HolderConjugate.conjExponent h1
  have hs0 : 0 < s := hrs.symm.pos
  have hrs' : (r - 1) * s = r := by
    rw [hsdef]
    field_simp [(sub_pos.2 h1).ne']
  have hsinv : 1 / s + 1 / r = 1 := by
    have := hrs.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have htrunc : ∀ n : ℕ, ∫⁻ ω, (min (H ω) n) ^ r ∂μ ≤ C ^ r := by
    intro n
    set K : Ω → ℝ≥0∞ := fun ω => min (H ω) n with hKdef
    have hK : Measurable K := hH.min measurable_const
    set I := ∫⁻ ω, K ω ^ r ∂μ with hIdef
    have hKn : ∀ ω, K ω ≤ n := fun ω => min_le_right _ _
    have hItop : I ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, (n : ℝ≥0∞) ^ r ∂μ) ?_
        (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hKn ω) hr0.le)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (by simp))
        (measure_ne_top _ _)
    have hpt : ∀ ω, K ω ^ r ≤ K ω ^ (r - 1) * H ω := by
      intro ω
      by_cases hK0 : K ω = 0
      · rw [hK0, ENNReal.zero_rpow_of_pos hr0]
        exact zero_le
      have hKt : K ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hKn ω)
      calc K ω ^ r = K ω ^ ((r - 1) + 1) := by ring_nf
        _ = K ω ^ (r - 1) * K ω := by rw [ENNReal.rpow_add _ _ hK0 hKt, ENNReal.rpow_one]
        _ ≤ K ω ^ (r - 1) * H ω := by gcongr; exact min_le_left _ _
    have hstep : I ≤ I ^ (1 / s) * C := by
      calc I ≤ ∫⁻ ω, K ω ^ (r - 1) * H ω ∂μ := lintegral_mono hpt
        _ = ∫⁻ ω, ∫⁻ t, K ω ^ (r - 1) * g ω t ∂ν ∂μ := by
          refine lintegral_congr fun ω => ?_
          exact (lintegral_const_mul _ (f := fun t => g ω t)
            (hg.comp measurable_prodMk_left)).symm
        _ = ∫⁻ t, ∫⁻ ω, K ω ^ (r - 1) * g ω t ∂μ ∂ν :=
          lintegral_lintegral_swap
            ((((hK.pow_const _).comp measurable_fst).mul hg).aemeasurable)
        _ ≤ ∫⁻ t, I ^ (1 / s) * (∫⁻ ω, g ω t ^ r ∂μ) ^ (1 / r) ∂ν := by
          refine lintegral_mono fun t => ?_
          have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrs.symm
            (f := fun ω => K ω ^ (r - 1)) (g := fun ω => g ω t)
            (hK.pow_const _).aemeasurable (hg.comp measurable_prodMk_right).aemeasurable
          have hKs : ∀ ω, (K ω ^ (r - 1)) ^ s = K ω ^ r := fun ω => by
            rw [← ENNReal.rpow_mul, hrs']
          simp only [Pi.mul_apply, hKs] at this
          exact this
        _ = I ^ (1 / s) * C :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop)
    by_cases hI0 : I = 0
    · rw [hI0]; exact zero_le
    have hsplit : I = I ^ (1 / s) * I ^ (1 / r) := by
      rw [← ENNReal.rpow_add _ _ hI0 hItop, hsinv, ENNReal.rpow_one]
    have hroot : I ^ (1 / r) ≤ C := by
      have h' : I ^ (1 / s) * I ^ (1 / r) ≤ I ^ (1 / s) * C := hsplit ▸ hstep
      have hne0 : I ^ (1 / s) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, hI0, hItop, hs0]
      have hnetop : I ^ (1 / s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop
      exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).1 h'
    calc I = (I ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
      _ ≤ C ^ r := ENNReal.rpow_le_rpow hroot hr0.le
  have hsup : ∀ ω, ⨆ n : ℕ, min (H ω) (n : ℝ≥0∞) = H ω := by
    intro ω
    refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc)
    exact (lt_min hc hn).trans_le (le_iSup (fun n : ℕ => min (H ω) (n : ℝ≥0∞)) n)
  have hpow : ∀ ω, H ω ^ r = ⨆ n : ℕ, (min (H ω) (n : ℝ≥0∞)) ^ r := by
    intro ω
    conv_lhs => rw [← hsup ω]
    exact Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ r)
      (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.monotone_rpow_of_nonneg hr0.le)
      (by simp [ENNReal.zero_rpow_of_pos hr0])
  have hint : ∫⁻ ω, H ω ^ r ∂μ ≤ C ^ r := by
    simp_rw [hpow]
    rw [lintegral_iSup (fun n => (hH.min measurable_const).pow_const r)]
    · exact iSup_le htrunc
    · intro m n hmn ω
      exact ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.2 hmn)) hr0.le
  calc (∫⁻ ω, H ω ^ r ∂μ) ^ (1 / r) ≤ (C ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]


end Minkowski

section ModelNorm

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

/-- Every coordinate law of the prime model is a probability measure. -/
theorem isProbabilityMeasure_primeModelCoordinate (nu : ℕ → ℝ) (S : Finset ℕ) (eta : ℕ → ℂ)
    (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1) (p : ℕ) :
    IsProbabilityMeasure (primeModelCoordinate nu S eta p) := by
  unfold primeModelCoordinate
  by_cases hS : p ∈ S
  · simp only [hS, ite_true]; infer_instance
  · by_cases hp : p.Prime
    · simp only [hS, hp, ite_true, ite_false]
      exact isProbabilityMeasure_primeStateMeasure nu p (hnu p hp hS)
    · simp only [hS, hp, ite_false]; infer_instance

/-- The prime model measure `ℙ_{ν,S,η}` is a probability measure. -/
instance isProbabilityMeasure_primeModelMeasure :
    IsProbabilityMeasure (primeModelMeasure nu S eta hnu heta) := by
  have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  unfold primeModelMeasure
  infer_instance

/-- The decoding map `ω ↦ ξ_ω` is measurable for the product σ-algebras. -/
theorem measurable_decodePrimeState : Measurable decodePrimeState := by
  rw [measurable_pi_iff]
  intro p
  exact (measurable_of_finite (fun i : Fin 3 => ((i : ℕ) : ℂ) - 1)).comp (measurable_pi_apply p)

/-- Unfolding lemma for `modelNorm`. -/
theorem modelNorm_def (r : ℝ) (A : (ℕ → ℂ) → ℂ) :
    modelNorm nu S eta hnu heta r A =
      (∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta)) ^ (1 / r) :=
  rfl

/-- The model norm is nonnegative (for every exponent and every `A`). -/
theorem modelNorm_nonneg (r : ℝ) (A : (ℕ → ℂ) → ℂ) : 0 ≤ modelNorm nu S eta hnu heta r A :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- **Bridge to `eLpNorm`.** For `0 < r` and an a.e.-strongly measurable integrand,
`‖A‖_{r,ν} = ‖A ∘ ξ‖_{L^r(ℙ)}` (as a real number). When `A ∘ ξ ∉ L^r` both sides are `0`:
the Bochner integral of a non-integrable function is `0`, and `(⊤ : ℝ≥0∞).toReal = 0`. -/
theorem modelNorm_eq_toReal_eLpNorm {r : ℝ} (hr : 0 < r) {A : (ℕ → ℂ) → ℂ}
    (hA : AEStronglyMeasurable (fun ω => A (decodePrimeState ω))
      (primeModelMeasure nu S eta hnu heta)) :
    modelNorm nu S eta hnu heta r A =
      (eLpNorm (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal r)
        (primeModelMeasure nu S eta hnu heta)).toReal := by
  have h0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  by_cases hm : MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta)
  · rw [hm.eLpNorm_eq_integral_rpow_norm h0 htop, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hr.le, modelNorm_def, one_div]
  · have hninf : eLpNorm (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal r)
        (primeModelMeasure nu S eta hnu heta) = ⊤ := by
      by_contra h
      exact hm (lt_top_iff_ne_top.2 h)
    have hni : ¬ Integrable (fun ω => ‖A (decodePrimeState ω)‖ ^ r)
        (primeModelMeasure nu S eta hnu heta) := by
      intro hi
      apply hm
      rw [← integrable_norm_rpow_iff hA h0 htop, ENNReal.toReal_ofReal hr.le]
      exact hi
    rw [hninf, modelNorm_def, integral_undef hni, ENNReal.toReal_top,
      Real.zero_rpow (by positivity)]

/-- `memLp` form of the hypotheses used below: `A ∘ ξ ∈ L^r(ℙ)` iff `‖A ∘ ξ‖^r` is integrable
(for `0 < r` and a.e.-strongly measurable `A ∘ ξ`). -/
theorem modelNorm_memLp_iff_integrable {r : ℝ} (hr : 0 < r) {A : (ℕ → ℂ) → ℂ}
    (hA : AEStronglyMeasurable (fun ω => A (decodePrimeState ω))
      (primeModelMeasure nu S eta hnu heta)) :
    MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal r)
        (primeModelMeasure nu S eta hnu heta) ↔
      Integrable (fun ω => ‖A (decodePrimeState ω)‖ ^ r)
        (primeModelMeasure nu S eta hnu heta) := by
  rw [← integrable_norm_rpow_iff hA (by simp [hr]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]

/-- The model norm of a constant is its norm (for `r ≠ 0`; `ℙ` is a probability measure). -/
theorem modelNorm_const {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    modelNorm nu S eta hnu heta r (fun _ => c) = ‖c‖ := by
  rw [modelNorm_def, integral_const, probReal_univ, one_smul, one_div,
    Real.rpow_rpow_inv (norm_nonneg _) hr]

/-- **Homogeneity.** `‖c • A‖_{r,ν} = ‖c‖ ‖A‖_{r,ν}` for `r ≠ 0`, with no integrability needed. -/
theorem modelNorm_smul {r : ℝ} (hr : r ≠ 0) (c : ℂ) (A : (ℕ → ℂ) → ℂ) :
    modelNorm nu S eta hnu heta r (c • A) = ‖c‖ * modelNorm nu S eta hnu heta r A := by
  simp only [modelNorm_def, Pi.smul_apply, smul_eq_mul, norm_mul]
  simp_rw [Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _), one_div,
    Real.rpow_rpow_inv (norm_nonneg _) hr]

/-- **Homogeneity**, written with the multiplication `fun ξ => c * A ξ`. -/
theorem modelNorm_const_mul {r : ℝ} (hr : r ≠ 0) (c : ℂ) (A : (ℕ → ℂ) → ℂ) :
    modelNorm nu S eta hnu heta r (fun ξ => c * A ξ) = ‖c‖ * modelNorm nu S eta hnu heta r A :=
  modelNorm_smul hr c A

/-- **Pointwise domination (a.e. form).** If `‖A(ξ_ω)‖ ≤ ‖B(ξ_ω)‖` for `ℙ`-a.e. `ω`, `0 ≤ r`, and
`‖B ∘ ξ‖^r` is integrable, then `‖A‖_{r,ν} ≤ ‖B‖_{r,ν}`. -/
theorem modelNorm_mono_ae {r : ℝ} (hr : 0 ≤ r) {A B : (ℕ → ℂ) → ℂ}
    (hB : Integrable (fun ω => ‖B (decodePrimeState ω)‖ ^ r)
      (primeModelMeasure nu S eta hnu heta))
    (hAB : ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta),
      ‖A (decodePrimeState ω)‖ ≤ ‖B (decodePrimeState ω)‖) :
    modelNorm nu S eta hnu heta r A ≤ modelNorm nu S eta hnu heta r B := by
  rw [modelNorm_def, modelNorm_def]
  refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
    (by positivity)
  refine integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hB ?_
  filter_upwards [hAB] with ω hω
  exact Real.rpow_le_rpow (norm_nonneg _) hω hr

/-- **Pointwise domination, `L^r` form.** As `modelNorm_mono_ae`, with the hypothesis
`B ∘ ξ ∈ L^r` instead of integrability of `‖B ∘ ξ‖^r`. -/
theorem modelNorm_mono_of_memLp {r : ℝ} (hr : 0 < r) {A B : (ℕ → ℂ) → ℂ}
    (hB : MemLp (fun ω => B (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta))
    (hAB : ∀ᵐ ω ∂(primeModelMeasure nu S eta hnu heta),
      ‖A (decodePrimeState ω)‖ ≤ ‖B (decodePrimeState ω)‖) :
    modelNorm nu S eta hnu heta r A ≤ modelNorm nu S eta hnu heta r B :=
  modelNorm_mono_ae hr.le ((modelNorm_memLp_iff_integrable hr hB.aestronglyMeasurable).1 hB) hAB

/-- **Minkowski.** For `1 ≤ r` and `A ∘ ξ, B ∘ ξ ∈ L^r(ℙ)`,
`‖A + B‖_{r,ν} ≤ ‖A‖_{r,ν} + ‖B‖_{r,ν}`. -/
theorem modelNorm_add_le {r : ℝ} (hr : 1 ≤ r) {A B : (ℕ → ℂ) → ℂ}
    (hA : MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta))
    (hB : MemLp (fun ω => B (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta)) :
    modelNorm nu S eta hnu heta r (A + B) ≤
      modelNorm nu S eta hnu heta r A + modelNorm nu S eta hnu heta r B := by
  have hr0 : 0 < r := by linarith
  have hAB : AEStronglyMeasurable (fun ω => (A + B) (decodePrimeState ω))
      (primeModelMeasure nu S eta hnu heta) := hA.aestronglyMeasurable.add hB.aestronglyMeasurable
  rw [modelNorm_eq_toReal_eLpNorm hr0 hAB, modelNorm_eq_toReal_eLpNorm hr0 hA.aestronglyMeasurable,
    modelNorm_eq_toReal_eLpNorm hr0 hB.aestronglyMeasurable,
    ← ENNReal.toReal_add hA.eLpNorm_ne_top hB.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA.eLpNorm_ne_top, hB.eLpNorm_ne_top⟩) ?_
  exact eLpNorm_add_le (f := fun ω => A (decodePrimeState ω))
    (g := fun ω => B (decodePrimeState ω)) (by simpa using hr)

/-- **Minkowski for finite sums.** For `1 ≤ r` and every `A i ∘ ξ ∈ L^r(ℙ)`,
`‖∑ i ∈ s, A i‖_{r,ν} ≤ ∑ i ∈ s, ‖A i‖_{r,ν}`. -/
theorem modelNorm_sum_le {ι : Type*} {r : ℝ} (hr : 1 ≤ r) (s : Finset ι)
    {A : ι → (ℕ → ℂ) → ℂ}
    (hA : ∀ i ∈ s, MemLp (fun ω => A i (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta)) :
    modelNorm nu S eta hnu heta r (∑ i ∈ s, A i) ≤
      ∑ i ∈ s, modelNorm nu S eta hnu heta r (A i) := by
  have hr0 : 0 < r := by linarith
  have hfun : (fun ω => (∑ i ∈ s, A i) (decodePrimeState ω)) =
      ∑ i ∈ s, (fun ω => A i (decodePrimeState ω)) := by
    ext ω; simp [Finset.sum_apply]
  have hmeas : AEStronglyMeasurable (fun ω => (∑ i ∈ s, A i) (decodePrimeState ω))
      (primeModelMeasure nu S eta hnu heta) := by
    rw [hfun]; exact Finset.aestronglyMeasurable_sum s fun i hi => (hA i hi).aestronglyMeasurable
  rw [modelNorm_eq_toReal_eLpNorm hr0 hmeas,
    Finset.sum_congr rfl fun i hi => modelNorm_eq_toReal_eLpNorm hr0 (hA i hi).aestronglyMeasurable,
    ← ENNReal.toReal_sum fun i hi => (hA i hi).eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hA i hi).eLpNorm_ne_top) ?_
  rw [hfun]
  exact eLpNorm_sum_le (by simpa using hr)

/-- **Hölder.** For `0 < p, q, r` with `1/r = 1/p + 1/q` and `A ∘ ξ ∈ L^p`, `B ∘ ξ ∈ L^q`,
`‖A B‖_{r,ν} ≤ ‖A‖_{p,ν} ‖B‖_{q,ν}`. -/
theorem modelNorm_mul_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / r = 1 / p + 1 / q) {A B : (ℕ → ℂ) → ℂ}
    (hA : MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal p)
      (primeModelMeasure nu S eta hnu heta))
    (hB : MemLp (fun ω => B (decodePrimeState ω)) (ENNReal.ofReal q)
      (primeModelMeasure nu S eta hnu heta)) :
    modelNorm nu S eta hnu heta r (A * B) ≤
      modelNorm nu S eta hnu heta p A * modelNorm nu S eta hnu heta q B := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simpa [one_div] using hpqr.symm
  have hAB : AEStronglyMeasurable (fun ω => (A * B) (decodePrimeState ω))
      (primeModelMeasure nu S eta hnu heta) := hA.aestronglyMeasurable.mul hB.aestronglyMeasurable
  rw [modelNorm_eq_toReal_eLpNorm hr hAB, modelNorm_eq_toReal_eLpNorm hp hA.aestronglyMeasurable,
    modelNorm_eq_toReal_eLpNorm hq hB.aestronglyMeasurable, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hA.eLpNorm_ne_top hB.eLpNorm_ne_top) ?_
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := primeModelMeasure nu S eta hnu heta)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := ENNReal.ofReal r)
    (fun x y : ℂ => x * y) 1 continuous_mul hA.aestronglyMeasurable hB.aestronglyMeasurable
    (.of_forall fun ω => by simp)
  simpa using this

/-- **Cauchy–Schwarz at exponent 2.** `‖A B‖_{2,ν} ≤ ‖A‖_{4,ν} ‖B‖_{4,ν}`. -/
theorem modelNorm_mul_le_four {A B : (ℕ → ℂ) → ℂ}
    (hA : MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal 4)
      (primeModelMeasure nu S eta hnu heta))
    (hB : MemLp (fun ω => B (decodePrimeState ω)) (ENNReal.ofReal 4)
      (primeModelMeasure nu S eta hnu heta)) :
    modelNorm nu S eta hnu heta 2 (A * B) ≤
      modelNorm nu S eta hnu heta 4 A * modelNorm nu S eta hnu heta 4 B :=
  modelNorm_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB

open ProbabilityTheory in
/-- **Product structure.** If `A` depends only on the coordinates in `P` and `B` only on the
coordinates outside `P` (and both integrands are measurable), then the integrands `A ∘ ξ` and
`B ∘ ξ` are independent under the product measure `ℙ`, so
`∫ ‖A B‖^r dℙ = ∫ ‖A‖^r dℙ · ∫ ‖B‖^r dℙ` (for every real `r`). -/
theorem modelNorm_integral_mul_eq_of_dependsOn (P : Set ℕ) {A B : (ℕ → ℂ) → ℂ}
    (hAm : Measurable (fun ω => A (decodePrimeState ω)))
    (hBm : Measurable (fun ω => B (decodePrimeState ω)))
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → A ξ = A ξ')
    (hB : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∉ P, ξ p = ξ' p) → B ξ = B ξ') (r : ℝ) :
    ∫ ω, ‖(A * B) (decodePrimeState ω)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta) =
      (∫ ω, ‖A (decodePrimeState ω)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta)) *
        ∫ ω, ‖B (decodePrimeState ω)‖ ^ r ∂(primeModelMeasure nu S eta hnu heta) := by
  classical
  let m : ℕ → MeasurableSpace (ℕ → Fin 3) := fun i =>
    MeasurableSpace.comap (fun ω => ω i) inferInstance
  have hind : iIndep m (primeModelMeasure nu S eta hnu heta) := by
    have := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
    have := iIndepFun_infinitePi (P := primeModelCoordinate nu S eta)
      (X := fun _ => (id : Fin 3 → Fin 3)) (fun _ => measurable_id)
    rw [iIndepFun_iff_iIndep] at this
    exact this
  have hle : ∀ i, m i ≤ MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hPQ : Indep (⨆ i ∈ P, m i) (⨆ i ∈ Pᶜ, m i) (primeModelMeasure nu S eta hnu heta) :=
    indep_iSup_of_disjoint hle hind disjoint_compl_right
  have key : ∀ (Q : Set ℕ) (F : (ℕ → ℂ) → ℂ), Measurable (fun ω => F (decodePrimeState ω)) →
      (∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ Q, ξ p = ξ' p) → F ξ = F ξ') →
      Measurable[⨆ i ∈ Q, m i] (fun ω => ‖F (decodePrimeState ω)‖ ^ r) := by
    intro Q F hFm hF
    let φ : (ℕ → Fin 3) → (ℕ → Fin 3) := fun ω i => if i ∈ Q then ω i else 1
    have hφ : Measurable[⨆ i ∈ Q, m i, MeasurableSpace.pi] φ := by
      rw [@measurable_pi_iff]
      intro i
      by_cases hi : i ∈ Q
      · simp only [φ, hi, ite_true]
        exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Q) => m i) i hi)
      · simp only [φ, hi, ite_false]
        exact measurable_const
    have heq : (fun ω => ‖F (decodePrimeState ω)‖ ^ r) =
        (fun ω => ‖F (decodePrimeState (φ ω))‖ ^ r) := by
      funext ω
      congr 2
      apply hF
      intro p hp
      simp [φ, decodePrimeState, hp]
    rw [heq]
    exact (hFm.norm.pow_const r).comp hφ
  have hIndep : IndepFun (fun ω => ‖A (decodePrimeState ω)‖ ^ r)
      (fun ω => ‖B (decodePrimeState ω)‖ ^ r) (primeModelMeasure nu S eta hnu heta) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hPQ (key P A hAm hA).comap_le)
      (key Pᶜ B hBm (fun ξ ξ' h => hB ξ ξ' fun p hp => h p hp)).comap_le
  have hfun : (fun ω => ‖(A * B) (decodePrimeState ω)‖ ^ r) =
      fun ω => ‖A (decodePrimeState ω)‖ ^ r * ‖B (decodePrimeState ω)‖ ^ r := by
    funext ω
    simp only [Pi.mul_apply, norm_mul]
    exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  rw [hfun]
  exact hIndep.integral_fun_mul_eq_mul_integral
    (hAm.norm.pow_const r).aestronglyMeasurable (hBm.norm.pow_const r).aestronglyMeasurable

/-- **Multiplicativity for independent factors.** If `A` depends only on the coordinates in `P`
and `B` only on the coordinates outside `P` (measurable integrands), then
`‖A B‖_{r,ν} = ‖A‖_{r,ν} ‖B‖_{r,ν}` for every real `r`. -/
theorem modelNorm_mul_eq_of_dependsOn (P : Set ℕ) {A B : (ℕ → ℂ) → ℂ}
    (hAm : Measurable (fun ω => A (decodePrimeState ω)))
    (hBm : Measurable (fun ω => B (decodePrimeState ω)))
    (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → A ξ = A ξ')
    (hB : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∉ P, ξ p = ξ' p) → B ξ = B ξ') (r : ℝ) :
    modelNorm nu S eta hnu heta r (A * B) =
      modelNorm nu S eta hnu heta r A * modelNorm nu S eta hnu heta r B := by
  rw [modelNorm_def, modelNorm_integral_mul_eq_of_dependsOn P hAm hBm hA hB r,
    Real.mul_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rfl

/-- **Minkowski's integral inequality for the model norm.** For `1 ≤ r`, a jointly measurable
family `(ω, t) ↦ F t ξ_ω`, with `F t ∘ ξ ∈ L^r(ℙ)` for `ν`-a.e. `t` and
`t ↦ ‖F t‖_{r,ν}` integrable,
`‖∫ F t dν(t)‖_{r,ν} ≤ ∫ ‖F t‖_{r,ν} dν(t)`. This moves a Fourier/Mellin integral inside the
model norm. -/
theorem modelNorm_integral_le {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {r : ℝ} (hr : 1 ≤ r) {F : T → (ℕ → ℂ) → ℂ}
    (hF : Measurable (fun z : (ℕ → Fin 3) × T => F z.2 (decodePrimeState z.1)))
    (hmem : ∀ᵐ t ∂ν, MemLp (fun ω => F t (decodePrimeState ω)) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta))
    (hint : Integrable (fun t => modelNorm nu S eta hnu heta r (F t)) ν) :
    modelNorm nu S eta hnu heta r (fun ξ => ∫ t, F t ξ ∂ν) ≤
      ∫ t, modelNorm nu S eta hnu heta r (F t) ∂ν := by
  have hr0 : 0 < r := by linarith
  have h0 : ENNReal.ofReal r ≠ 0 := by simp [hr0]
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfm : AEStronglyMeasurable (fun ω => ∫ t, F t (decodePrimeState ω) ∂ν)
      (primeModelMeasure nu S eta hnu heta) :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun z : (ℕ → Fin 3) × T => F z.2 (decodePrimeState z.1)) hF.aestronglyMeasurable
  rw [modelNorm_eq_toReal_eLpNorm hr0 hfm]
  have hg : Measurable (Function.uncurry fun (ω : ℕ → Fin 3) (t : T) =>
      ‖F t (decodePrimeState ω)‖ₑ) := hF.eNorm
  have h1 : eLpNorm (fun ω => ∫ t, F t (decodePrimeState ω) ∂ν) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta) ≤
      (∫⁻ ω, (∫⁻ t, ‖F t (decodePrimeState ω)‖ₑ ∂ν) ^ r
        ∂(primeModelMeasure nu S eta hnu heta)) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop hfm, ENNReal.toReal_ofReal hr0.le]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hr0.le) (by positivity)
  have h2 := lintegral_lintegral_rpow_le (μ := primeModelMeasure nu S eta hnu heta) (ν := ν)
    hr hg
  have h3 : ∀ᵐ t ∂ν, (∫⁻ ω, ‖F t (decodePrimeState ω)‖ₑ ^ r
      ∂(primeModelMeasure nu S eta hnu heta)) ^ (1 / r) =
      ENNReal.ofReal (modelNorm nu S eta hnu heta r (F t)) := by
    filter_upwards [hmem] with t ht
    rw [modelNorm_eq_toReal_eLpNorm hr0 ht.aestronglyMeasurable,
      ENNReal.ofReal_toReal ht.eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop ht.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le]
  rw [lintegral_congr_ae h3] at h2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun t => modelNorm_nonneg _ _)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_mono hint.lintegral_lt_top.ne (h1.trans h2)


end ModelNorm

section WeightedNorm

variable {I : Finset ℤ} {Phi : ℝ → ℝ} {D : ℝ}

/-- Unfolding lemma for `weightedNorm`. -/
theorem weightedNorm_def (I : Finset ℤ) (Phi : ℝ → ℝ) (D : ℝ) (A : ℤ → ℂ) :
    weightedNorm I Phi D A = √(∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2) :=
  rfl

/-- The weighted norm is nonnegative. -/
theorem weightedNorm_nonneg (I : Finset ℤ) (Phi : ℝ → ℝ) (D : ℝ) (A : ℤ → ℂ) :
    0 ≤ weightedNorm I Phi D A :=
  Real.sqrt_nonneg _

/-- For a nonnegative weight, the square of the weighted norm is the weighted sum of squares. -/
theorem weightedNorm_sq (hPhi : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D)) (A : ℤ → ℂ) :
    weightedNorm I Phi D A ^ 2 = ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun Δ hΔ => mul_nonneg (hPhi Δ hΔ) (sq_nonneg _))

/-- **Homogeneity.** `‖c • A‖_{2,Φ} = ‖c‖ ‖A‖_{2,Φ}`. -/
theorem weightedNorm_smul (c : ℂ) (A : ℤ → ℂ) :
    weightedNorm I Phi D (c • A) = ‖c‖ * weightedNorm I Phi D A := by
  simp only [weightedNorm_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have : ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * (‖c‖ ^ 2 * ‖A Δ‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Weighted Cauchy–Schwarz.** For `Φ ≥ 0` on `I`,
`∑ Φ(|Δ|/D) ‖A Δ‖ ‖B Δ‖ ≤ ‖A‖_{2,Φ} ‖B‖_{2,Φ}`. -/
theorem weightedNorm_sum_mul_le (hPhi : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D)) (A B : ℤ → ℂ) :
    ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * (‖A Δ‖ * ‖B Δ‖) ≤
      weightedNorm I Phi D A * weightedNorm I Phi D B := by
  have h1 : ∀ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * (‖A Δ‖ * ‖B Δ‖) =
      (√(Phi (|(Δ : ℝ)| / D)) * ‖A Δ‖) * (√(Phi (|(Δ : ℝ)| / D)) * ‖B Δ‖) := by
    intro Δ hΔ
    rw [show √(Phi (|(Δ : ℝ)| / D)) * ‖A Δ‖ * (√(Phi (|(Δ : ℝ)| / D)) * ‖B Δ‖) =
        (√(Phi (|(Δ : ℝ)| / D)) * √(Phi (|(Δ : ℝ)| / D))) * (‖A Δ‖ * ‖B Δ‖) by ring,
      Real.mul_self_sqrt (hPhi Δ hΔ)]
  have h2 : ∀ C : ℤ → ℂ, ∀ Δ ∈ I, (√(Phi (|(Δ : ℝ)| / D)) * ‖C Δ‖) ^ 2 =
      Phi (|(Δ : ℝ)| / D) * ‖C Δ‖ ^ 2 := by
    intro C Δ hΔ
    rw [mul_pow, Real.sq_sqrt (hPhi Δ hΔ)]
  rw [Finset.sum_congr rfl h1, weightedNorm_def, weightedNorm_def,
    ← Finset.sum_congr rfl (h2 A), ← Finset.sum_congr rfl (h2 B)]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Minkowski.** For `Φ ≥ 0` on `I`, `‖A + B‖_{2,Φ} ≤ ‖A‖_{2,Φ} + ‖B‖_{2,Φ}`. -/
theorem weightedNorm_add_le (hPhi : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D)) (A B : ℤ → ℂ) :
    weightedNorm I Phi D (A + B) ≤ weightedNorm I Phi D A + weightedNorm I Phi D B := by
  rw [weightedNorm_def (A := A + B), Real.sqrt_le_iff]
  refine ⟨add_nonneg (weightedNorm_nonneg _ _ _ _) (weightedNorm_nonneg _ _ _ _), ?_⟩
  calc ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖(A + B) Δ‖ ^ 2
      ≤ ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * (‖A Δ‖ + ‖B Δ‖) ^ 2 :=
        Finset.sum_le_sum fun Δ hΔ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (hPhi Δ hΔ)
    _ = ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2 +
          2 * ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * (‖A Δ‖ * ‖B Δ‖) +
          ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖B Δ‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ weightedNorm I Phi D A ^ 2 + 2 * (weightedNorm I Phi D A * weightedNorm I Phi D B) +
          weightedNorm I Phi D B ^ 2 := by
        rw [weightedNorm_sq hPhi A, weightedNorm_sq hPhi B]
        linarith [weightedNorm_sum_mul_le hPhi A B]
    _ = (weightedNorm I Phi D A + weightedNorm I Phi D B) ^ 2 := by ring

/-- **Domination.** For `Φ ≥ 0` on `I` and `‖A Δ‖ ≤ ‖B Δ‖` on `I`,
`‖A‖_{2,Φ} ≤ ‖B‖_{2,Φ}`. -/
theorem weightedNorm_mono (hPhi : ∀ Δ ∈ I, 0 ≤ Phi (|(Δ : ℝ)| / D)) {A B : ℤ → ℂ}
    (hAB : ∀ Δ ∈ I, ‖A Δ‖ ≤ ‖B Δ‖) :
    weightedNorm I Phi D A ≤ weightedNorm I Phi D B :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun Δ hΔ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hAB Δ hΔ) 2) (hPhi Δ hΔ))


end WeightedNorm


end AnalyticRankExpDecay
