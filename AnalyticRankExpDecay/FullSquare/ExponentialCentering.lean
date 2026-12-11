module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.FullSquare.Centering
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.PrimeModel.BlockMoments.EulerLimit
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Exponential centering of the full square

For `σ = 1/2 + j / log D`, the product of the full square `M_full = P_X(σ)²` with the model
`L`-value `L(σ, f; ξ)` is exponentially close to `1` in the second moment, for both laws
`ν ∈ {ν^int, ν^sf}`.

For a finite set of good primes `H ⊇ ℋ(D^{1/256})` put `Z = P_X(σ) L_H(σ)_E^{1/2}`. The
half-product centering (`finite_half_center_le`) gives `‖Z - 1‖_4 ≤ C e^{-j/1024}`; since
`Z² = M_full L_H(σ)` pointwise (the Dirichlet-convolution identity for the polynomial and the
Euler-log identity for the half power), Cauchy–Schwarz applied to `(Z - 1)(Z + 1)` bounds
`‖M_full L_H(σ) - 1‖_2`, and the convergence of the Euler prefixes `L_H(σ) → L(σ, f; ξ)` passes the
bound to the limit.

## Main results

* `full_square_centering_le`: `‖M_full L(σ, f; ξ) - 1‖_{2,ν} ≤ C e^{-j/1024}` for
  `J ≤ j ≤ log D / 64`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Filter Topology

/-! ### Auxiliary facts -/

/-- The good-prime prefixes increase with the endpoint. -/
lemma goodPrimePrefix_mono (S : Finset ℕ) {x y : ℝ} (hxy : x ≤ y) :
    goodPrimePrefix S x ⊆ goodPrimePrefix S y := by
  intro p hp
  simp only [goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxy)⟩, hp.2⟩

/-- The elements of a good-prime prefix are good primes. -/
lemma goodPrimePrefix_mem {S : Finset ℕ} {x : ℝ} {p : ℕ}
    (hp : p ∈ goodPrimePrefix S x) : p.Prime ∧ p ∉ S := by
  simp only [goodPrimePrefix, Finset.mem_filter] at hp
  exact hp.2

/-- `M_full(ξ) = P_X(σ)(ξ)^2` at every state. -/
private lemma finitePolynomialEval_fullSquare (f : HolomorphicNewform) (S : Finset ℕ) (eta : ℕ → ℂ)
    (D : ℝ) (j : ℕ) (ξ : ℕ → ℂ) :
    finitePolynomialEval (fullSquare f S eta D j) (multiplicativeState ξ) =
      finitePolynomialEval (halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D))
        (multiplicativeState ξ) ^ 2 := by
  set P := halfReciprocalPolynomial f S eta (modelSigma D j) (fullLength D)
  have hP0 : P 0 = 0 := by
    by_contra h
    exact lt_irrefl 0 (halfReciprocalPolynomial_support_lt f S eta _ _ 0
      (Finsupp.mem_support_iff.mpr h)).1
  rw [sq]
  exact finitePolynomialEval_dirichletConvolution P P hP0 hP0 _
    (fun m n hm hn => multiplicativeState_mul ξ hm hn)

/-- **Full-square exponential centering.** Fix a newform `f`, a class `(s₀, a)` and `J ≥ 256`.
There is a constant `C` such that for every `D > 0`, every `J ≤ j ≤ log D / 64` and either law
`ν ∈ {ν^int, ν^sf}`, `‖M_full L(σ, f; ξ) - 1‖_{2,ν} ≤ C e^{-j/1024}`, where
`σ = 1/2 + j / log D`. -/
theorem full_square_centering_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ)
    (J : ℕ) (hJ : 256 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ logScale D / 64 →
      ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
          (heta : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s0 a) hnu heta 2
            (fun xi =>
              finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s0 a) D j)
                  (multiplicativeState xi) *
                modelL f (badPrimes f) (fixedClassState f s0 a) xi ((modelSigma D j : ℝ) : ℂ) -
                1) ≤
          C * Real.exp (-(j : ℝ) / 1024) := by
  classical
  obtain ⟨C0, hC0, hC0b⟩ := finite_half_center_le hRP f s0 a J hJ
  refine ⟨C0 * (C0 + 2), by positivity, ?_⟩
  intro D hD j hJj hjL nu hnulaw hnu heta
  set S := badPrimes f with hSdef
  set η := fixedClassState f s0 a with hηdef
  set σ := modelSigma D j with hσdef
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  set e := Real.exp (-(j : ℝ) / 1024) with hedef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hj256 : (256 : ℝ) ≤ j := by exact_mod_cast le_trans hJ hJj
  have hL : 0 < logScale D := by linarith
  have hσ0 : 0 < σ := by
    have : 0 < (j : ℝ) / logScale D := div_pos (by linarith) hL
    simp only [hσdef, modelSigma, modelShift]
    linarith
  have hσ : 1 / 2 < ((σ : ℂ)).re := by
    have : 0 < (j : ℝ) / logScale D := div_pos (by linarith) hL
    simp only [Complex.ofReal_re, hσdef, modelSigma, modelShift]
    linarith
  have he1 : e ≤ 1 := by
    rw [hedef, Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set P := halfReciprocalPolynomial f S η σ (fullLength D) with hPdef
  set Mf : (ℕ → ℂ) → ℂ := fun ξ =>
    finitePolynomialEval (fullSquare f S η D j) (multiplicativeState ξ) with hMfdef
  set Lf : (ℕ → ℂ) → ℂ := fun ξ => modelL f S η ξ (σ : ℂ) with hLfdef
  set LT : ℕ → (ℕ → ℂ) → ℂ := fun T ξ => prefixEuler f S η ξ (T : ℝ) (σ : ℂ) with hLTdef
  set TP : Finset ℕ := P.support.biUnion Nat.primeFactors with hTPdef
  have hPdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ TP, ξ p = ξ' p) →
      finitePolynomialEval P (multiplicativeState ξ) =
        finitePolynomialEval P (multiplicativeState ξ') :=
    fun ξ ξ' h => finitePolynomialEval_multiplicativeState_congr P h
  have hMdep : ∀ ξ ξ' : ℕ → ℂ,
      (∀ p ∈ (fullSquare f S η D j).support.biUnion Nat.primeFactors, ξ p = ξ' p) →
      Mf ξ = Mf ξ' :=
    fun ξ ξ' h => finitePolynomialEval_multiplicativeState_congr _ h
  /- the finite-`H` step -/
  have hfinite : ∀ T : ℕ, fullLength D ≤ (T : ℝ) →
      modelNorm nu S η hnu heta 2 (fun ξ => Mf ξ * LT T ξ - 1) ≤ C0 * (C0 + 2) * e := by
    intro T hT
    set H := goodPrimePrefix S (T : ℝ) with hHdef
    have hHmem : ∀ p ∈ H, p.Prime ∧ p ∉ S := fun p hp => goodPrimePrefix_mem hp
    have hXH : goodPrimePrefix S (fullLength D) ⊆ H := goodPrimePrefix_mono S hT
    set Z : (ℕ → ℂ) → ℂ := fun ξ =>
      finitePolynomialEval P (multiplicativeState ξ) * finiteEulerHalf f S H η ξ (σ : ℂ)
      with hZdef
    have hZdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ TP ∪ H, ξ p = ξ' p) → Z ξ = Z ξ' := by
      intro ξ ξ' h
      simp only [hZdef]
      rw [hPdep ξ ξ' fun p hp => h p (Finset.mem_union_left _ hp),
        finiteEulerHalf_congr_states f S H η (fun p hp => h p (Finset.mem_union_right _ hp))]
    set A : (ℕ → ℂ) → ℂ := fun ξ => Z ξ - 1 with hAdef
    set B : (ℕ → ℂ) → ℂ := fun ξ => Z ξ + 1 with hBdef
    have hAm : ∀ q, MemLp (fun ω => A (decodePrimeState ω)) q μ := fun q =>
      memLp_decode_of_finiteDependence (TP ∪ H) (A := A)
        (fun ξ ξ' h => by simp only [hAdef]; rw [hZdep ξ ξ' h]) μ q
    have hBm : ∀ q, MemLp (fun ω => B (decodePrimeState ω)) q μ := fun q =>
      memLp_decode_of_finiteDependence (TP ∪ H) (A := B)
        (fun ξ ξ' h => by simp only [hBdef]; rw [hZdep ξ ξ' h]) μ q
    have hcm : ∀ q, MemLp (fun _ : ℕ → Fin 3 => (2 : ℂ)) q μ := fun q => memLp_const _
    have hA4 : modelNorm nu S η hnu heta 4 A ≤ C0 * e :=
      hC0b D hD j hJj hjL H hHmem hXH nu hnulaw hnu heta
    have hB4 : modelNorm nu S η hnu heta 4 B ≤ C0 * e + 2 := by
      have hBeq : B = A + fun _ => (2 : ℂ) := by
        funext ξ; simp only [hAdef, hBdef, Pi.add_apply]; ring
      rw [hBeq]
      refine (modelNorm_add_le (by norm_num) (hAm _) (hcm _)).trans ?_
      rw [modelNorm_const (by norm_num)]
      norm_num
      exact hA4
    have hpt : ∀ ω, Mf (decodePrimeState ω) * LT T (decodePrimeState ω) - 1 =
        (A * B) (decodePrimeState ω) := by
      intro ω
      have hsq := finiteEulerHalf_sq_eq hRP f hSprime heta (fun p hp => (hHmem p hp).1)
        (fun p _ => decodePrimeState_mem_states ω p) hσ0
      simp only [hMfdef, hLTdef, hAdef, hBdef, hZdef, Pi.mul_apply, prefixEuler]
      rw [finitePolynomialEval_fullSquare, ← hsq]
      ring
    rw [modelNorm_congr_decode (B := A * B) hpt]
    refine (modelNorm_mul_le_four (hAm _) (hBm _)).trans ?_
    calc modelNorm nu S η hnu heta 4 A * modelNorm nu S η hnu heta 4 B
        ≤ (C0 * e) * (C0 * e + 2) :=
          mul_le_mul hA4 hB4 (modelNorm_nonneg _ _) (by positivity)
      _ ≤ (C0 * e) * (C0 + 2) := by
          gcongr
          nlinarith
      _ = C0 * (C0 + 2) * e := by ring
  /- the limit step -/
  have hlim := prefixEuler_tendsto_modelL hRP f hσ (r := 2) (by norm_num) nu η hnu heta
  have hLTm : ∀ T : ℕ, Measurable (fun ω => LT T (decodePrimeState ω)) := fun T =>
    measurable_decode_of_finiteDependence (goodPrimePrefix S (T : ℝ)) (A := LT T)
      (fun ξ ξ' h => finiteEuler_congr_states f S _ η h _)
  have hLm : Measurable (fun ω => Lf (decodePrimeState ω)) :=
    measurable_decode_modelL f S η _
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_decode_of_finiteDependence _ hMdep
  set g : ℕ → ℝ := fun T => (eLpNorm (fun ω => LT T (decodePrimeState ω) -
      Lf (decodePrimeState ω)) (ENNReal.ofReal 2) μ).toReal with hgdef
  have hg : Tendsto g atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at this
    exact this
  have hbound : ∀ᶠ T : ℕ in atTop,
      modelNorm nu S η hnu heta 2 (fun ξ => Mf ξ * Lf ξ - 1) ≤ C0 * (C0 + 2) * e + K * g T := by
    filter_upwards [eventually_ge_atTop ⌈fullLength D⌉₊,
      hlim.eventually (gt_mem_nhds zero_lt_one)] with T hT hfin
    have hT' : fullLength D ≤ (T : ℝ) := Nat.ceil_le.mp hT
    have hdiff : MemLp (fun ω => LT T (decodePrimeState ω) - Lf (decodePrimeState ω))
        (ENNReal.ofReal 2) μ :=
      by
        have hfin' : eLpNorm (fun ω => LT T (decodePrimeState ω) - Lf (decodePrimeState ω))
            (ENNReal.ofReal 2) μ < ⊤ := lt_of_lt_of_le hfin le_top
        exact memLp_iff.mpr hfin'
    set A : (ℕ → ℂ) → ℂ := fun ξ => Mf ξ * LT T ξ - 1 with hAdef
    set B : (ℕ → ℂ) → ℂ := fun ξ => Mf ξ * (Lf ξ - LT T ξ) with hBdef
    set B' : (ℕ → ℂ) → ℂ := fun ξ => (K : ℂ) * (LT T ξ - Lf ξ) with hB'def
    have hAm : MemLp (fun ω => A (decodePrimeState ω)) (ENNReal.ofReal 2) μ :=
      memLp_decode_of_finiteDependence
        ((fullSquare f S η D j).support.biUnion Nat.primeFactors ∪ goodPrimePrefix S (T : ℝ))
        (A := A) (fun ξ ξ' h => by
          simp only [hAdef]
          rw [hMdep ξ ξ' fun p hp => h p (Finset.mem_union_left _ hp),
            show LT T ξ = LT T ξ' from finiteEuler_congr_states f S _ η
              (fun p hp => h p (Finset.mem_union_right _ hp)) _]) μ _
    have hB'm : MemLp (fun ω => B' (decodePrimeState ω)) (ENNReal.ofReal 2) μ :=
      hdiff.const_mul (K : ℂ)
    have hBB' : ∀ ω, ‖B (decodePrimeState ω)‖ ≤ ‖B' (decodePrimeState ω)‖ := by
      intro ω
      simp only [hBdef, hB'def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0]
      rw [norm_sub_rev (Lf _)]
      exact mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)
    have hBm : MemLp (fun ω => B (decodePrimeState ω)) (ENNReal.ofReal 2) μ := by
      refine hB'm.of_le ?_ (.of_forall hBB')
      have hMm : Measurable (fun ω => Mf (decodePrimeState ω)) :=
        measurable_decode_of_finiteDependence _ hMdep
      exact (hMm.mul (hLm.sub (hLTm T))).aestronglyMeasurable
    have hsplit : (fun ξ => Mf ξ * Lf ξ - 1) = A + B := by
      funext ξ; simp only [hAdef, hBdef, Pi.add_apply]; ring
    rw [hsplit]
    refine (modelNorm_add_le (by norm_num) hAm hBm).trans (add_le_add (hfinite T hT') ?_)
    have h1 : modelNorm nu S η hnu heta 2 B ≤ modelNorm nu S η hnu heta 2 B' :=
      modelNorm_mono_of_memLp (by norm_num) hB'm (.of_forall hBB')
    have h2 : modelNorm nu S η hnu heta 2 B' = K * g T := by
      rw [hB'def, modelNorm_const_mul (by norm_num), Complex.norm_real, Real.norm_of_nonneg hK0,
        modelNorm_eq_toReal_eLpNorm (by norm_num) hdiff.aestronglyMeasurable]
    rw [← h2]
    exact h1
  have hlimit : Tendsto (fun T => C0 * (C0 + 2) * e + K * g T) atTop
      (𝓝 (C0 * (C0 + 2) * e)) := by
    have := (hg.const_mul K).const_add (C0 * (C0 + 2) * e)
    simpa using this
  exact ge_of_tendsto hlimit hbound



end AnalyticRankExpDecay

end
