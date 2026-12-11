module

public import AnalyticRankExpDecay.FullSquare.Defs
public import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation

import AnalyticRankExpDecay.Companion.HalfTail
import AnalyticRankExpDecay.Companion.PrefixNorm
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.Progressions.CharacterAverage
import Mathlib.Tactic.Lemma

/-!
# The companion norm: prime model and weighted local class

For a newform `f`, a class `(s₀, a)` and admissible band data `(D, J, j, i)`, this file bounds the
full-square companion `M_full V_i`, the product of the full half reciprocal polynomial and the
companion polynomial `V_i`, in two norms.

In the prime model (`companionModel_norm_le`), `M_full V_i = (M_full L_{≤ Z_i}^{1/2}) ·
(V_i / L_{≤ Z_i}^{1/2})`; Cauchy–Schwarz in the state splits the two factors, which are bounded by
`companion_prefix_norm_le` and `companion_relative_fourth_norm`, giving `C (W_i^*)^16`.

On the weighted local class `ℐ_{f,s₀,a}(D, c)` (`companionNorm_actual_le`), the square of the norm
is a quadratic form in the coefficients of the literal convolution of the two polynomials, with
entries the weighted class sums of `χ_Δ(u v)`. The class is a squarefree progression, so the
character average `squarefree_character_average` replaces these sums by `D` times the
expectations of the squarefree prime model, up to an error controlled by the coefficient bound
`exists_norm_dirichletConvolution_fullSquare_companionPolynomial_le`; the main term is the model
norm, and the total is `C √D (W_i^*)^16`.

## Main results

* `companionLaw_mem_Icc`: the zero masses of `ν^int` and `ν^sf` lie in `[0, 1]`.
* `companionModel_norm_le`: `‖M_full V_i‖_{2,ν} ≤ C (W_i^*)^16` for `ν ∈ {ν^int, ν^sf}`.
* `companionNorm_actual_le`: `‖M_full V_i‖_{2,Φ} ≤ C √D (W_i^*)^16` on the weighted local class.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §8.3 (pairing with the full square)
  and §8.4 (the actual short-polynomial norm).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory

/-- Either of the two laws `ν^int(p) = 1/p`, `ν^sf(p) = 1/(p+1)` has all its zero masses in
`[0, 1]` at every prime (the range hypothesis of the product model measure). -/
theorem companionLaw_mem_Icc (S : Finset ℕ) {nu : ℕ → ℝ}
    (h : nu = integerZeroMass ∨ nu = squarefreeZeroMass) :
    ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1 := by
  intro p hp _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  rcases h with rfl | rfl
  · exact ⟨by simp [integerZeroMass], inv_le_one_of_one_le₀ hp1⟩
  · refine ⟨by simp only [squarefreeZeroMass]; positivity, ?_⟩
    simp only [squarefreeZeroMass]
    exact inv_le_one_of_one_le₀ (by linarith)

/-- The algebra of `M_full V_i = (M_full L_{≤Z_i}) (V_i / L_{≤Z_i})`. -/
private lemma mul_mul_eq_mul_mul_div_of_sq_eq {a b v E : ℂ} (hsq : b ^ 2 = E) (hne : E ≠ 0) :
    (a * a) * v = (a * b) * (a * b) * (v / E) := by
  rw [show (a * b) * (a * b) * (v / E) = a * a * v * (b ^ 2 / E) by ring, hsq, div_self hne,
    mul_one]

/-- Full-square companion model norm. Fix a newform `f`, a class `(s₀, a)` (`s₀ = ±1`,
`(a, Q_f) = 1`, `s₀ a ≡ 1 mod 4`) and the integer `J`. Then there are a threshold `D₀` and a
constant `C` (depending on `f`, the class and `J`, not on `D, j, i`) such that for every
admissible band datum `Band(D, J, j, i)` with `D ≥ D₀` and either law `ν ∈ {ν^int, ν^sf}`,
`‖M_full V_i‖_{2,ν} ≤ C (W_i^*)^16`, where `W_i^* = 1 + (j θ_i)⁻¹` (`tailLoss`), the model uses
`S = S_f` and the prescribed class state `η_{f,s₀,a}`, and `M_full V_i` is the pointwise product
of the values of the two polynomials at the multiplicative state of the model coordinates. -/
theorem companionModel_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (sgn a : ℤ)
    (J : ℕ)
    (hsgn : sgn = -1 ∨ sgn = 1) (ha : IsCoprime a (classModulus f : ℤ)) :
    ∃ D₀ C : ℝ, ∀ (D : ℝ) (j i : ℕ), D₀ ≤ D → ModelBandData D J j i →
      ∀ (nu : ℕ → ℝ) (hlaw : nu = integerZeroMass ∨ nu = squarefreeZeroMass),
        modelNorm nu (badPrimes f) (fixedClassState f sgn a)
            (companionLaw_mem_Icc (badPrimes f) hlaw) (fixedClassState_mem f sgn a) 2
          (fun xi =>
            finitePolynomialEval
                (fullSquare f (badPrimes f) (fixedClassState f sgn a) D j)
                (multiplicativeState xi) *
              finitePolynomialEval
                (companionPolynomial f (badPrimes f) (fixedClassState f sgn a) D J j i)
                (multiplicativeState xi)) ≤
          C * tailLoss D J j i ^ 16 := by
  classical
  have hs' : sgn = 1 ∨ sgn = -1 := hsgn.symm
  have ha' : Int.gcd a (classModulus f : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp ha
  obtain ⟨C1, hC1, D1, hP⟩ := companion_prefix_norm_le hRP f sgn a J
  obtain ⟨C2, D2, hR⟩ := companion_relative_fourth_norm hRP f sgn a J
  refine ⟨max (max D1 D2) 2, C1 ^ 2 * C2, ?_⟩
  intro D j i hD hband nu hlaw
  have hD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD3 : (2 : ℝ) ≤ D := le_trans (le_max_right _ _) hD
  set S := badPrimes f with hSdef
  set η := fixedClassState f sgn a with hηdef
  set hnu := companionLaw_mem_Icc S hlaw
  set heta := fixedClassState_mem f sgn a
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  set σ := modelSigma D j with hσdef
  set Z := finalEndpoint D J j i with hZdef
  set H := goodPrimePrefix S Z with hHdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hHprime : ∀ p ∈ H, p.Prime := by
    intro p hp
    simp only [hHdef, goodPrimePrefix, Finset.mem_filter] at hp
    exact hp.2.1
  have hL : 0 < logScale D := Real.log_pos (by linarith)
  have hσ0 : 0 < σ := by
    have : 0 ≤ (j : ℝ) / logScale D := div_nonneg (Nat.cast_nonneg j) hL.le
    simp only [hσdef, modelSigma, modelShift]
    linarith
  set P := halfReciprocalPolynomial f S η σ (fullLength D) with hPdef
  set V := companionPolynomial f S η D J j i with hVdef
  set Y : (ℕ → ℂ) → ℂ := fun ξ =>
    finitePolynomialEval P (multiplicativeState ξ) * finiteEulerHalf f S H η ξ (σ : ℂ) with hYdef
  set Q : (ℕ → ℂ) → ℂ := companionOverPrefixAt f S η D J j i with hQdef
  have hYdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P.support.biUnion Nat.primeFactors ∪ H, ξ p = ξ' p) →
      Y ξ = Y ξ' := by
    intro ξ ξ' h
    simp only [hYdef]
    rw [finitePolynomialEval_multiplicativeState_congr P
        (fun p hp => h p (Finset.mem_union_left _ hp)),
      finiteEulerHalf_congr_states f S H η (fun p hp => h p (Finset.mem_union_right _ hp))]
  have hQdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ V.support.biUnion Nat.primeFactors ∪ H, ξ p = ξ' p) →
      Q ξ = Q ξ' := by
    intro ξ ξ' h
    simp only [hQdef, companionOverPrefixAt, prefixEuler]
    rw [finitePolynomialEval_multiplicativeState_congr V
        (fun p hp => h p (Finset.mem_union_left _ hp)),
      finiteEuler_congr_states f S _ η (fun p hp => h p (Finset.mem_union_right _ hp))]
  have hYm : ∀ q, MemLp (fun ω => Y (decodePrimeState ω)) q μ := fun q =>
    memLp_decode_of_finiteDependence _ hYdep μ q
  have hYYm : ∀ q, MemLp (fun ω => (Y * Y) (decodePrimeState ω)) q μ := fun q =>
    memLp_decode_of_finiteDependence (P.support.biUnion Nat.primeFactors ∪ H) (A := Y * Y)
      (fun ξ ξ' h => by simp only [Pi.mul_apply]; rw [hYdep ξ ξ' h]) μ q
  have hQm : ∀ q, MemLp (fun ω => Q (decodePrimeState ω)) q μ := fun q =>
    memLp_decode_of_finiteDependence _ hQdep μ q
  have hpt : ∀ ω,
      finitePolynomialEval (fullSquare f S η D j) (multiplicativeState (decodePrimeState ω)) *
        finitePolynomialEval V (multiplicativeState (decodePrimeState ω)) =
      ((Y * Y) * Q) (decodePrimeState ω) := by
    intro ω
    have hsq := finiteEulerHalf_sq_eq hRP f hSprime heta hHprime
      (fun p _ => decodePrimeState_mem_states ω p) hσ0
    have hne := finiteEuler_ne_zero_of_states hRP f hSprime heta hHprime
      (fun p _ => decodePrimeState_mem_states ω p) hσ0
    have hP0 : P 0 = 0 := by
      by_contra h
      exact lt_irrefl 0 (halfReciprocalPolynomial_support_lt f S η _ _ 0
        (Finsupp.mem_support_iff.mpr h)).1
    have hM : finitePolynomialEval (fullSquare f S η D j)
        (multiplicativeState (decodePrimeState ω)) =
        finitePolynomialEval P (multiplicativeState (decodePrimeState ω)) *
          finitePolynomialEval P (multiplicativeState (decodePrimeState ω)) :=
      finitePolynomialEval_dirichletConvolution P P hP0 hP0 _
        (fun m n hm hn => multiplicativeState_mul _ hm hn)
    simp only [hYdef, hQdef, Pi.mul_apply, companionOverPrefixAt, prefixEuler]
    rw [hM]
    exact mul_mul_eq_mul_mul_div_of_sq_eq hsq hne
  rw [modelNorm_congr_decode (B := (Y * Y) * Q) hpt]
  have hYb : modelNorm nu S η hnu heta 8 Y ≤ C1 * tailLoss D J j i ^ 8 :=
    hP D hD1 j i hband nu hlaw hnu heta
  have hQb : modelNorm nu S η hnu heta 4 Q ≤ C2 :=
    hR D hD2 j i hband nu hlaw hnu heta
  have hYY : modelNorm nu S η hnu heta 4 (Y * Y) ≤
      modelNorm nu S η hnu heta 8 Y * modelNorm nu S η hnu heta 8 Y :=
    modelNorm_mul_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hYm _) (hYm _)
  have hW : 0 ≤ C1 * tailLoss D J j i ^ 8 :=
    mul_nonneg hC1.le (by positivity)
  calc modelNorm nu S η hnu heta 2 ((Y * Y) * Q)
      ≤ modelNorm nu S η hnu heta 4 (Y * Y) * modelNorm nu S η hnu heta 4 Q :=
        modelNorm_mul_le_four (hYYm _) (hQm _)
    _ ≤ ((C1 * tailLoss D J j i ^ 8) * (C1 * tailLoss D J j i ^ 8)) * C2 := by
        refine mul_le_mul (hYY.trans (mul_le_mul hYb hYb (modelNorm_nonneg _ _) hW)) hQb
          (modelNorm_nonneg _ _) (mul_nonneg hW hW)
    _ = C1 ^ 2 * C2 * tailLoss D J j i ^ 16 := by ring




/-! ### Literal convolution and evaluation -/

private lemma finitePolynomialEval_mul_conj (a : ℕ →₀ ℂ) (χ : ℕ → ℂ) (ha : a 0 = 0)
    (hmul : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n)
    (hconj : ∀ n, starRingEnd ℂ (χ n) = χ n) :
    finitePolynomialEval a χ * starRingEnd ℂ (finitePolynomialEval a χ) =
      ∑ m ∈ a.support, ∑ n ∈ a.support, (a m * starRingEnd ℂ (a n)) * χ (m * n) := by
  have ha' : ∀ m ∈ a.support, m ≠ 0 := fun m hm h => by
    subst h; exact (Finsupp.mem_support_iff.mp hm) ha
  simp only [finitePolynomialEval, map_sum, map_mul, hconj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [hmul m n (ha' m hm) (ha' n hn)]
  ring

private lemma norm_sq_finitePolynomialEval (a : ℕ →₀ ℂ) (χ : ℕ → ℂ) (ha : a 0 = 0)
    (hmul : ∀ m n, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n)
    (hconj : ∀ n, starRingEnd ℂ (χ n) = χ n) :
    ((‖finitePolynomialEval a χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ a.support, ∑ n ∈ a.support, (a m * starRingEnd ℂ (a n)) * χ (m * n) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  exact finitePolynomialEval_mul_conj a χ ha hmul hconj

/-! ### States and characters -/

private lemma conj_multiplicativeState (ξ : ℕ → ℂ) (hξ : ∀ p, starRingEnd ℂ (ξ p) = ξ p) (n : ℕ) :
    starRingEnd ℂ (multiplicativeState ξ n) = multiplicativeState ξ n := by
  simp [multiplicativeState, Finsupp.prod, map_prod, hξ]

private lemma conj_decodePrimeState (ω : ℕ → Fin 3) (p : ℕ) :
    starRingEnd ℂ (decodePrimeState ω p) = decodePrimeState ω p := by
  simp [decodePrimeState]

private lemma conj_kroneckerLocal (Δ : ℤ) (p : ℕ) :
    starRingEnd ℂ (kroneckerLocal Δ p) = kroneckerLocal Δ p := by
  unfold kroneckerLocal; split_ifs <;> simp

private lemma conj_quadraticCharacter (Δ n : ℤ) :
    starRingEnd ℂ (quadraticCharacter Δ n) = quadraticCharacter Δ n := by
  unfold quadraticCharacter
  split_ifs <;> simp [Finsupp.prod, map_prod, conj_kroneckerLocal]

/-! ### The weighted class as a squarefree progression sum -/

private lemma eq_zero_of_le_of_tsupport_subset_Ioo {c : ℝ} {Phi : ℝ → ℝ}
    (hPhi_supp : tsupport Phi ⊆ Set.Ioo 0 c)
    {x : ℝ} (hx : c ≤ x) : Phi x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have := (hPhi_supp h).2
  linarith

private lemma abs_sgn_mul_natCast (sgn : ℤ) (hsgn : sgn = -1 ∨ sgn = 1) (r : ℕ) :
    |((sgn * (r : ℤ) : ℤ) : ℝ)| = (r : ℝ) := by
  push_cast
  rw [abs_mul]
  rcases hsgn with rfl | rfl <;> simp

private lemma sum_fixedWeightedClass_eq_tsum (f : HolomorphicNewform) (sgn a : ℤ)
    (hsgn : sgn = -1 ∨ sgn = 1)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) {Phi : ℝ → ℝ} (hPhi_supp : tsupport Phi ⊆ Set.Ioo 0 c)
    (n : ℕ) :
    ∑ Δ ∈ fixedWeightedClass f sgn a D c,
        ((Phi (|(Δ : ℝ)| / D) : ℝ) : ℂ) * quadraticCharacter Δ (n : ℤ) =
      ∑' r : ℕ, if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)] then
        quadraticCharacter (sgn * (r : ℤ)) (n : ℤ) * ((Phi ((r : ℝ) / D) : ℝ) : ℂ) else 0 := by
  classical
  have hzero : ∀ r : ℕ, ⌊c * D⌋₊ < r → Phi ((r : ℝ) / D) = 0 := by
    intro r hr
    apply eq_zero_of_le_of_tsupport_subset_Ioo hPhi_supp
    have : c * D < r := (Nat.floor_lt (by positivity)).mp hr
    rw [le_div_iff₀ hD]; linarith
  rw [tsum_eq_sum (s := Finset.range (⌊c * D⌋₊ + 1)) (fun r hr => by
      have : ⌊c * D⌋₊ < r := by simp at hr; omega
      rw [hzero r this]; simp)]
  have hterm : ∀ r : ℕ, (0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)]) →
      (if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)] then
        quadraticCharacter (sgn * (r : ℤ)) (n : ℤ) * ((Phi ((r : ℝ) / D) : ℝ) : ℂ) else 0) =
      ((Phi (|((sgn * (r : ℤ) : ℤ) : ℝ)| / D) : ℝ) : ℂ) *
        quadraticCharacter (sgn * (r : ℤ)) (n : ℤ) := by
    intro r hr
    rw [ite_eq_left hr, abs_sgn_mul_natCast sgn hsgn r, mul_comm]
  symm
  apply Finset.sum_bij_ne_zero (fun (r : ℕ) _ _ => sgn * (r : ℤ))
  · intro r hr hne
    have hcond : 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)] := by
      by_contra h; exact hne (by rw [ite_eq_right h])
    rw [ite_eq_left hcond] at hne
    have hPhi : Phi ((r : ℝ) / D) ≠ 0 := fun h => hne (by rw [h]; simp)
    have hlt : (r : ℝ) < c * D := by
      by_contra h
      push Not at h
      exact hPhi (eq_zero_of_le_of_tsupport_subset_Ioo hPhi_supp (by rw [le_div_iff₀ hD]; linarith))
    unfold fixedWeightedClass
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hrfloor : (r : ℤ) ≤ ⌊c * D⌋ := Int.le_floor.mpr (by exact_mod_cast hlt.le)
    refine ⟨?_, ⟨r, hcond.1, hcond.2.1, hcond.2.2, rfl⟩⟩
    rcases hsgn with rfl | rfl <;> constructor <;> omega
  · intro r₁ _ _ r₂ _ _ h
    have hs : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    exact_mod_cast mul_left_cancel₀ hs h
  · intro Δ hΔ hne
    have hΔ' := hΔ
    unfold fixedWeightedClass at hΔ'
    rw [Finset.mem_filter, Finset.mem_Icc] at hΔ'
    obtain ⟨⟨hlo, hhi⟩, r, hr0, hrsf, hrmod, rfl⟩ := hΔ'
    have hrange : r ∈ Finset.range (⌊c * D⌋₊ + 1) := by
      rw [Finset.mem_range]
      have h1 : (r : ℤ) ≤ ⌊c * D⌋ := by rcases hsgn with rfl | rfl <;> omega
      have h2 : ((r : ℤ) : ℝ) ≤ c * D := Int.le_floor.mp h1
      have := Nat.le_floor (show (r : ℝ) ≤ c * D by exact_mod_cast h2)
      omega
    refine ⟨r, hrange, ?_, rfl⟩
    rw [hterm r ⟨hr0, hrsf, hrmod⟩]
    exact hne
  · intro r hr hne
    have hcond : 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)] := by
      by_contra h; exact hne (by rw [ite_eq_right h])
    exact hterm r hcond

/-! ### The prime model -/

private lemma badPrimes_eq_primeFactors_classModulus (f : HolomorphicNewform) :
    badPrimes f = (classModulus f).primeFactors := by
  have hq : 1 ≤ level f := f.one_le_q
  have hprod : (∏ p ∈ (level f).primeFactors.filter (2 < ·), p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hQ0 : classModulus f ≠ 0 := by
    unfold classModulus; exact mul_ne_zero (by norm_num) hprod
  ext p
  simp only [badPrimes, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    refine ⟨hp, ?_, hQ0⟩
    by_cases hp2 : p = 2
    · subst hp2; unfold classModulus; exact Dvd.dvd.mul_right (by norm_num) _
    · rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | hl
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
      · unfold classModulus
        apply Dvd.dvd.mul_left
        apply Finset.dvd_prod_of_mem
        rw [Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp, hl, by omega⟩, by have := hp.two_le; omega⟩
  · rintro ⟨hp, hd, _⟩
    refine ⟨hp, ?_, by omega⟩
    unfold classModulus at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h8 | hprod'
    · have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact h8)
      exact Dvd.dvd.mul_right this _
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprod'
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      rw [(Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq]
      exact Dvd.dvd.mul_left hq.1.2.1 _

private lemma squarefreePrimeExpectation_eq_finitePrimeExpectation (f : HolomorphicNewform)
    (sgn a : ℤ) (P : Finset ℕ)
    (A : (ℕ → ℂ) → ℂ) :
    squarefreePrimeExpectation (classModulus f).primeFactors P
        (progressionState (classModulus f) sgn a) A =
      finitePrimeExpectation squarefreeZeroMass (badPrimes f) (fixedClassState f sgn a) P A := by
  unfold squarefreePrimeExpectation
  rw [← badPrimes_eq_primeFactors_classModulus]
  have hν : (fun p : ℕ => 1 / ((p : ℝ) + 1)) = squarefreeZeroMass := by
    funext p; simp [squarefreeZeroMass]
  rw [hν]
  have hext : ∀ s, finitePrimeExtension (badPrimes f)
      (progressionState (classModulus f) sgn a) P s =
      finitePrimeExtension (badPrimes f) (fixedClassState f sgn a) P s := by
    intro s
    funext p
    unfold finitePrimeExtension
    split_ifs with h1 h2
    · rfl
    · unfold progressionState fixedClassState
      have hpQ : p ∣ classModulus f := by
        rw [badPrimes_eq_primeFactors_classModulus] at h2; exact Nat.dvd_of_mem_primeFactors h2
      rw [ite_eq_left h2, ite_eq_left hpQ]
    · rfl
  unfold finitePrimeExpectation
  simp_rw [hext]

private lemma finitePrimeExpectation_sum_sum (I : Finset ℕ) (ν : ℕ → ℝ) (S P : Finset ℕ) (η : ℕ → ℂ)
    (k : ℕ → ℕ → ℂ) (B : ℕ → ℕ → (ℕ → ℂ) → ℂ) :
    finitePrimeExpectation ν S η P (fun ξ => ∑ u ∈ I, ∑ v ∈ I, k u v * B u v ξ) =
      ∑ u ∈ I, ∑ v ∈ I, k u v * finitePrimeExpectation ν S η P (B u v) := by
  classical
  simp only [finitePrimeExpectation, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- The squarefree model measure `ℙ_{sf, S_f, η_{f,s₀,a}}`. -/
private noncomputable abbrev classModelMeasure (f : HolomorphicNewform) (sgn a : ℤ) : Measure
    (ℕ → Fin 3) :=
  primeModelMeasure squarefreeZeroMass (badPrimes f) (fixedClassState f sgn a)
    (companionLaw_mem_Icc (badPrimes f) (Or.inr rfl)) (fixedClassState_mem f sgn a)

private lemma squarefreePrimeExpectation_multiplicativeState_eq_integral (f : HolomorphicNewform)
    (sgn a : ℤ) (n : ℕ) :
    squarefreePrimeExpectation (classModulus f).primeFactors n.primeFactors
        (progressionState (classModulus f) sgn a) (fun ξ => multiplicativeState ξ n) =
      ∫ ω, multiplicativeState (decodePrimeState ω) n ∂(classModelMeasure f sgn a) := by
  rw [squarefreePrimeExpectation_eq_finitePrimeExpectation]
  exact (integral_primeModelMeasure_eq_finitePrimeExpectation _ _ _ _ _ n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun ξ => multiplicativeState ξ n)
    (fun ξ ξ' h => multiplicativeState_congr_primeFactors h)).symm

private lemma integral_norm_sq_finitePolynomialEval (f : HolomorphicNewform) (sgn a : ℤ)
    (c : ℕ →₀ ℂ) (hc0 : c 0 = 0) :
    ((∫ ω, ‖finitePolynomialEval c (multiplicativeState (decodePrimeState ω))‖ ^ 2
        ∂(classModelMeasure f sgn a) : ℝ) : ℂ) =
      ∑ u ∈ c.support, ∑ v ∈ c.support, (c u * starRingEnd ℂ (c v)) *
        ∫ ω, multiplicativeState (decodePrimeState ω) (u * v) ∂(classModelMeasure f sgn a) := by
  classical
  have ha : ∀ u ∈ c.support, u ≠ 0 := fun u hu h => by
    subst h; exact (Finsupp.mem_support_iff.mp hu) hc0
  set P : Finset ℕ := c.support.biUnion Nat.primeFactors with hP
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hpu
  have hdep : ∀ u ∈ c.support, ∀ v ∈ c.support, ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) →
      multiplicativeState ξ (u * v) = multiplicativeState ξ' (u * v) := by
    intro u hu v hv ξ ξ' h
    apply multiplicativeState_congr_primeFactors
    intro p hp
    apply h
    rw [Nat.primeFactors_mul (ha u hu) (ha v hv), Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Finset.mem_biUnion.mpr ⟨u, hu, hp⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hp⟩
  let H : (ℕ → ℂ) → ℂ := fun ξ => ∑ u ∈ c.support, ∑ v ∈ c.support,
    (c u * starRingEnd ℂ (c v)) * multiplicativeState ξ (u * v)
  have hHdep : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → H ξ = H ξ' := by
    intro ξ ξ' h
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hdep u hu v hv ξ ξ' h]
  have hpt : ∀ ω : ℕ → Fin 3,
      ((‖finitePolynomialEval c (multiplicativeState (decodePrimeState ω))‖ ^ 2 : ℝ) : ℂ) =
        H (decodePrimeState ω) :=
    fun ω => norm_sq_finitePolynomialEval c _ hc0 (fun m n hm hn => multiplicativeState_mul _ hm hn)
      (conj_multiplicativeState _ (conj_decodePrimeState ω))
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_primeModelMeasure_eq_finitePrimeExpectation _ _ _ _ _ P hPprime H hHdep]
  rw [finitePrimeExpectation_sum_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  exact (integral_primeModelMeasure_eq_finitePrimeExpectation _ _ _ _ _ P hPprime
    (fun ξ => multiplicativeState ξ (u * v)) (hdep u hu v hv)).symm

private lemma modelNorm_two_sq_eq_integral (f : HolomorphicNewform) (sgn a : ℤ) (M V : ℕ →₀ ℂ)
    (hM : M 0 = 0) (hV : V 0 = 0) :
    modelNorm squarefreeZeroMass (badPrimes f) (fixedClassState f sgn a)
        (companionLaw_mem_Icc (badPrimes f) (Or.inr rfl)) (fixedClassState_mem f sgn a) 2
        (fun ξ => finitePolynomialEval M (multiplicativeState ξ) *
          finitePolynomialEval V (multiplicativeState ξ)) ^ 2 =
      ∫ ω, ‖finitePolynomialEval (dirichletConvolution M V)
        (multiplicativeState (decodePrimeState ω))‖ ^ 2 ∂(classModelMeasure f sgn a) := by
  unfold modelNorm
  have h : ∀ ω : ℕ → Fin 3,
      ‖finitePolynomialEval M (multiplicativeState (decodePrimeState ω)) *
          finitePolynomialEval V (multiplicativeState (decodePrimeState ω))‖ ^ (2 : ℝ) =
        ‖finitePolynomialEval (dirichletConvolution M V)
          (multiplicativeState (decodePrimeState ω))‖ ^ 2 := by
    intro ω
    rw [finitePolynomialEval_dirichletConvolution M V hM hV _
      (fun m n hm hn => multiplicativeState_mul _ hm hn), Real.rpow_two]
  simp_rw [h]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun ω => by positivity))]

/-! ### The error term -/

private lemma norm_quadraticForm_sub_le (c : ℕ →₀ ℂ) (U Vf : ℕ → ℂ) (T : ℂ) (E : ℕ → ℝ)
    (h : ∀ m ∈ c.support, ∀ n ∈ c.support, ‖U (m * n) - T * Vf (m * n)‖ ≤ E (m * n)) :
    ‖(∑ m ∈ c.support, ∑ n ∈ c.support, (c m * starRingEnd ℂ (c n)) * U (m * n)) -
      T * (∑ m ∈ c.support, ∑ n ∈ c.support, (c m * starRingEnd ℂ (c n)) * Vf (m * n))‖ ≤
      ∑ m ∈ c.support, ∑ n ∈ c.support, ‖c m‖ * ‖c n‖ * E (m * n) := by
  have he :
      (∑ m ∈ c.support, ∑ n ∈ c.support, (c m * starRingEnd ℂ (c n)) * U (m * n)) -
        T * (∑ m ∈ c.support, ∑ n ∈ c.support, (c m * starRingEnd ℂ (c n)) * Vf (m * n)) =
      ∑ m ∈ c.support, ∑ n ∈ c.support,
        (c m * starRingEnd ℂ (c n)) * (U (m * n) - T * Vf (m * n)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (h m hm n hn) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The error `K D^{1/2} V^{13}` with `V = D^{9/1024}` is at most `D` for large `D`. -/
private lemma exists_large_threshold (K : ℝ) : ∃ D₅ : ℝ, ∀ D : ℝ, D₅ ≤ D →
    1 ≤ D ∧ 2 ≤ D ^ (9 / 1024 : ℝ) ∧ K * D ^ (1 / 2 : ℝ) * (D ^ (9 / 1024 : ℝ)) ^ 13 ≤ D := by
  refine ⟨max (max ((2 : ℝ) ^ (1024 / 9 : ℝ)) ((max K 1) ^ (1024 / 395 : ℝ))) 1, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := le_trans (le_max_right _ _) hD
  have hD0 : 0 ≤ D := by linarith
  have hDa : (2 : ℝ) ^ (1024 / 9 : ℝ) ≤ D := le_trans
      (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDb : (max K 1) ^ (1024 / 395 : ℝ) ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  refine ⟨hD1, ?_, ?_⟩
  · calc (2 : ℝ) = ((2 : ℝ) ^ (1024 / 9 : ℝ)) ^ (9 / 1024 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ D ^ (9 / 1024 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hDa (by norm_num)
  · have hK : K ≤ D ^ (395 / 1024 : ℝ) := by
      calc K ≤ max K 1 := le_max_left _ _
        _ = ((max K 1) ^ (1024 / 395 : ℝ)) ^ (395 / 1024 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ D ^ (395 / 1024 : ℝ) := Real.rpow_le_rpow (by positivity) hDb (by norm_num)
    have e1 : (D ^ (9 / 1024 : ℝ)) ^ 13 = D ^ (117 / 1024 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]; norm_num
    have e2 : D ^ (1 / 2 : ℝ) * D ^ (117 / 1024 : ℝ) = D ^ (629 / 1024 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have e3 : D ^ (395 / 1024 : ℝ) * D ^ (629 / 1024 : ℝ) = D := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [e1, mul_assoc, e2]
    calc K * D ^ (629 / 1024 : ℝ) ≤ D ^ (395 / 1024 : ℝ) * D ^ (629 / 1024 : ℝ) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = D := e3

/-- Actual companion norm. Fix a newform `f`, a class `(s₀, a)` (`s₀ = ±1`, `(a, Q_f) = 1`,
`s₀ a ≡ 1 mod 4`), `c > 0`, a nonnegative weight `Φ ∈ C_c^∞((0,c))` (extended by zero) and the
integer `J`. Then there are a threshold `D₀` and a constant `C` (depending on all of these, not on
`D, j, i`) such that for every admissible band datum `Band(D, J, j, i)` with `D ≥ D₀`,
`‖M_full V_i‖_{2,Φ} ≤ C √D [1 + (j θ_i)⁻¹]^16` (`tailLoss D J j i = 1 + (j θ_i)⁻¹`), the norm being
taken over the weighted local class `ℐ_{f,s₀,a}(D,c)` (`fixedWeightedClass`) with `S = S_f` and
`η = η_{f,s₀,a}`, and every finite
polynomial being evaluated at `χ_Δ`. -/
theorem companionNorm_actual_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (sgn a : ℤ)
    (J : ℕ)
    (hsgn : sgn = -1 ∨ sgn = 1) (ha : IsCoprime a (classModulus f : ℤ))
    (hsa : sgn * a ≡ 1 [ZMOD 4]) (c : ℝ) (hc : 0 < c) (Phi : ℝ → ℝ)
    (hPhi_nonneg : ∀ x, 0 ≤ Phi x) (hPhi_smooth : ContDiff ℝ (⊤ : ℕ∞) Phi)
    (hPhi_compact : HasCompactSupport Phi) (hPhi_supp : tsupport Phi ⊆ Set.Ioo 0 c) :
    ∃ D₀ C : ℝ, ∀ (D : ℝ) (j i : ℕ), D₀ ≤ D → ModelBandData D J j i →
      weightedNorm (fixedWeightedClass f sgn a D c) Phi D
          (fun Delta : ℤ =>
            finitePolynomialEval
                (fullSquare f (badPrimes f) (fixedClassState f sgn a) D j)
                (fun n : ℕ => quadraticCharacter Delta (n : ℤ)) *
              finitePolynomialEval
                (companionPolynomial f (badPrimes f) (fixedClassState f sgn a) D J j i)
                (fun n : ℕ => quadraticCharacter Delta (n : ℤ))) ≤
        C * Real.sqrt D * tailLoss D J j i ^ 16 := by
  classical
  have hQpos : 1 ≤ classModulus f := by
    unfold classModulus
    have : (∏ p ∈ (level f).primeFactors.filter (2 < ·), p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
    omega
  have hQ8 : 8 ∣ classModulus f := Dvd.intro _ rfl
  have hs' : sgn = 1 ∨ sgn = -1 := hsgn.symm
  have hgcd : Int.gcd a (classModulus f : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp ha
  obtain ⟨Csf, hCsf0, hsf⟩ := squarefree_character_average (classModulus f) hQpos hQ8 Phi
    hPhi_smooth hPhi_compact (hPhi_supp.trans Set.Ioo_subset_Ioi_self)
  obtain ⟨D₁, Cm, hm⟩ := companionModel_norm_le hRP f sgn a J hsgn ha
  obtain ⟨D₂, hsupp⟩ := product_polynomial_support f sgn a J
  obtain ⟨Cc, D₃, hcoef⟩ :=
      exists_norm_dirichletConvolution_fullSquare_companionPolynomial_le hRP f sgn a J
  obtain ⟨Cw, hw⟩ := exists_sum_divisorFunction_six_mul_rpow_le
  obtain ⟨D₄, hret⟩ := retainedCount_pos_of_large J
  set Cc' : ℝ := max Cc 0 with hCc'
  set Cw' : ℝ := max Cw 0 with hCw'
  set K : ℝ := Csf * Real.sqrt 2 * (32 * Cc' * Cw') ^ 2 with hK
  obtain ⟨D₅, hD₅⟩ := exists_large_threshold K
  set d : ℝ := squarefreeProgressionDensity (classModulus f) with hd
  set I0 : ℝ := ∫ x, Phi x with hI0
  refine ⟨max (max (max D₁ D₂) (max D₃ D₄)) D₅, Real.sqrt (|d| * |I0| * Cm ^ 2 + 1), ?_⟩
  intro D j i hD hband
  have hD1' : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hD
  have hD2' : D₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hD
  have hD3' : D₃ ≤ D := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hD
  have hD4' : D₄ ≤ D := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hD
  have hD5' : D₅ ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨hDge1, hV2, hasymp⟩ := hD₅ D hD5'
  have hDpos : 0 < D := by linarith
  set V : ℝ := D ^ (9 / 1024 : ℝ) with hV
  have hV1 : 1 ≤ V := by linarith
  -- the polynomials
  set M := fullSquare f (badPrimes f) (fixedClassState f sgn a) D j with hMdef
  set Vp := companionPolynomial f (badPrimes f) (fixedClassState f sgn a) D J j i with hVpdef
  set cv := dirichletConvolution M Vp with hcdef
  have hM0 : M 0 = 0 := dirichletConvolution_zero _ _
  have hV0 : Vp 0 = 0 := by
    rw [hVpdef]; unfold companionPolynomial
    rw [Finsupp.smul_apply, dirichletConvolution_zero, smul_zero]
  have hc0 : cv 0 = 0 := dirichletConvolution_zero _ _
  have hcpos : ∀ u ∈ cv.support, u ≠ 0 := fun u hu h => by
    subst h; exact (Finsupp.mem_support_iff.mp hu) hc0
  -- the tail loss
  set W := tailLoss D J j i with hWdef
  have hθ := endpointExponent_pos D J j i hband (hret D j i hD4' hband)
  have hj : (0 : ℝ) < j := by
    have h1 := hband.2.1
    have h2 := hband.2.2.1
    have : 0 < j := by
      have : 256 ≤ J := le_trans (le_max_left _ _) h1
      omega
    exact_mod_cast this
  have hW1 : 1 ≤ W := by
    rw [hWdef]; unfold tailLoss
    have : 0 < ((j : ℝ) * endpointExponent D J j i)⁻¹ := inv_pos.mpr (mul_pos hj hθ)
    linarith
  -- the model norm
  have hmn := hm D j i hD1' hband squarefreeZeroMass (Or.inr rfl)
  set X : ℝ := ∫ ω, ‖finitePolynomialEval cv (multiplicativeState (decodePrimeState ω))‖ ^ 2
    ∂(classModelMeasure f sgn a) with hX
  have hX0 : 0 ≤ X := integral_nonneg (fun ω => by positivity)
  have hXle : X ≤ Cm ^ 2 * W ^ 32 := by
    have hsq := modelNorm_two_sq_eq_integral f sgn a M Vp hM0 hV0
    have hnn : 0 ≤ modelNorm squarefreeZeroMass (badPrimes f) (fixedClassState f sgn a)
        (companionLaw_mem_Icc (badPrimes f) (Or.inr rfl)) (fixedClassState_mem f sgn a) 2
        (fun ξ => finitePolynomialEval M (multiplicativeState ξ) *
          finitePolynomialEval Vp (multiplicativeState ξ)) := by
      unfold modelNorm
      exact Real.rpow_nonneg (integral_nonneg (fun ω => by positivity)) _
    rw [hX, ← hsq]
    calc _ ≤ (Cm * W ^ 16) ^ 2 := pow_le_pow_left₀ hnn hmn 2
      _ = Cm ^ 2 * W ^ 32 := by ring
  -- the actual quadratic form
  set Sig : ℕ → ℂ := fun n => ∑' r : ℕ,
    if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD (classModulus f : ℤ)] then
      quadraticCharacter (sgn * (r : ℤ)) (n : ℤ) * ((Phi ((r : ℝ) / D) : ℝ) : ℂ) else 0 with hSig
  set E : ℕ → ℂ := fun n => squarefreePrimeExpectation (classModulus f).primeFactors
    n.primeFactors (progressionState (classModulus f) sgn a)
      (fun xi => multiplicativeState xi n) with hE
  set T : ℝ := ∑ Δ ∈ fixedWeightedClass f sgn a D c,
    Phi (|(Δ : ℝ)| / D) * ‖finitePolynomialEval cv (fun n : ℕ => quadraticCharacter Δ (n : ℤ))‖ ^ 2
    with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun Δ _ => mul_nonneg (hPhi_nonneg _) (by positivity))
  have hnorm_eq : weightedNorm (fixedWeightedClass f sgn a D c) Phi D
      (fun Delta : ℤ =>
        finitePolynomialEval M (fun n : ℕ => quadraticCharacter Delta (n : ℤ)) *
          finitePolynomialEval Vp (fun n : ℕ => quadraticCharacter Delta (n : ℤ))) =
      Real.sqrt T := by
    unfold weightedNorm
    congr 1
    apply Finset.sum_congr rfl
    intro Δ _
    rw [finitePolynomialEval_dirichletConvolution M Vp hM0 hV0 _ 
      (fun m n hm hn => quadraticCharacter_natCast_mul Δ hm hn)]
  have hTc : (T : ℂ) = ∑ u ∈ cv.support, ∑ v ∈ cv.support,
      (cv u * starRingEnd ℂ (cv v)) * Sig (u * v) := by
    rw [hT]
    push_cast
    have h1 : ∀ Δ : ℤ, ((‖finitePolynomialEval cv (fun n : ℕ => quadraticCharacter Δ (n : ℤ))‖ ^ 2
        : ℝ) : ℂ) = ∑ u ∈ cv.support, ∑ v ∈ cv.support, (cv u * starRingEnd ℂ (cv v)) *
          quadraticCharacter Δ ((u * v : ℕ) : ℤ) :=
      fun Δ => norm_sq_finitePolynomialEval cv _ hc0
        (fun m n hm hn => quadraticCharacter_natCast_mul Δ hm hn)
        (fun n => conj_quadraticCharacter Δ n)
    simp_rw [← Complex.ofReal_pow, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [hSig]
    simp only
    rw [← sum_fixedWeightedClass_eq_tsum f sgn a hsgn hc hDpos hPhi_supp (u * v), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Δ _
    ring
  have hMain : ((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * (X : ℂ) =
      ((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * ∑ u ∈ cv.support, ∑ v ∈ cv.support,
        (cv u * starRingEnd ℂ (cv v)) * E (u * v) := by
    rw [hX, integral_norm_sq_finitePolynomialEval f sgn a cv hc0]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hE]
    simp only
    rw [squarefreePrimeExpectation_multiplicativeState_eq_integral]
  -- the error estimate
  have hsuppV : ∀ n ∈ cv.support, 1 ≤ n ∧ (n : ℝ) ≤ V := hsupp D hD2' j i hband
  have hσ : 1 / 2 ≤ modelSigma D j := by
    unfold modelSigma modelShift logScale
    have : 0 ≤ (j : ℝ) / Real.log D := div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hDge1)
    linarith
  have hterm : ∀ n ∈ cv.support, ‖cv n‖ * (n : ℝ) ^ (1 / 4 : ℝ) ≤
      Cc' * ((divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hsuppV n hn).1
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 := hcoef D hD3' j i hband n
    have h2 : (n : ℝ) ^ (-modelSigma D j) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h3 : (n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hd6 : (0 : ℝ) ≤ divisorFunction 6 n := Nat.cast_nonneg _
    calc ‖cv n‖ * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ (Cc * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-modelSigma D j)) *
            (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (Cc' * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ)) *
            (n : ℝ) ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc Cc * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-modelSigma D j)
              ≤ Cc' * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-modelSigma D j) := by
                gcongr; exact le_max_left _ _
            _ ≤ Cc' * (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_max_right _ _) hd6)
      _ = Cc' * ((divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ)) := by
          rw [← h3]; ring
  have hsumA : ∑ n ∈ cv.support, ‖cv n‖ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ 32 * Cc' * Cw' * V ^ 6 := by
    have hsub : cv.support ⊆ Finset.Icc 1 ⌊V⌋₊ := by
      intro n hn
      rw [Finset.mem_Icc]
      exact ⟨(hsuppV n hn).1, Nat.le_floor (hsuppV n hn).2⟩
    have hlog : 0 ≤ Real.log (2 * V) := Real.log_nonneg (by linarith)
    have hlogle : Real.log (2 * V) ≤ 2 * V := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 * V by linarith); linarith
    have hV34 : V ^ (3 / 4 : ℝ) ≤ V := by
      calc V ^ (3 / 4 : ℝ) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
        _ = V := Real.rpow_one V
    calc ∑ n ∈ cv.support, ‖cv n‖ * (n : ℝ) ^ (1 / 4 : ℝ)
        ≤ ∑ n ∈ cv.support, Cc' * ((divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = Cc' * ∑ n ∈ cv.support, (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Cc' * ∑ n ∈ Finset.Icc 1 ⌊V⌋₊, (divisorFunction 6 n : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
      _ ≤ Cc' * (Cw' * V ^ (3 / 4 : ℝ) * (Real.log (2 * V)) ^ 5) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          calc _ ≤ Cw * V ^ (3 / 4 : ℝ) * (Real.log (2 * V)) ^ 5 := hw V hV2
            _ ≤ Cw' * V ^ (3 / 4 : ℝ) * (Real.log (2 * V)) ^ 5 := by
                gcongr; exact le_max_left _ _
      _ ≤ Cc' * (Cw' * V * (2 * V) ^ 5) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          have hCw0 : 0 ≤ Cw' := le_max_right _ _
          gcongr
      _ = 32 * Cc' * Cw' * V ^ 6 := by ring
  have hpair : ∀ m ∈ cv.support, ∀ n ∈ cv.support,
      ‖Sig (m * n) - ((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * E (m * n)‖ ≤
        Csf * D ^ (1 / 2 : ℝ) * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ))) := by
    intro m hm n hn
    have hmn1 : 1 ≤ m * n := Nat.mul_pos (Nat.pos_of_ne_zero (hcpos m hm))
      (Nat.pos_of_ne_zero (hcpos n hn))
    have := hsf sgn a D (m * n) hs' hgcd hsa hDge1 hmn1
    rw [hSig, hE]
    simpa [mul_assoc] using this
  have herr : ‖(T : ℂ) - ((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * (X : ℂ)‖ ≤ D := by
    rw [hTc, hMain]
    refine (norm_quadraticForm_sub_le cv Sig E _ (fun k : ℕ => Csf * D ^ (1 / 2 : ℝ) * (k : ℝ) ^
        (1 / 4 : ℝ) *
      Real.sqrt (Real.log (2 * (k : ℝ)))) hpair).trans ?_
    set a' : ℕ → ℝ := fun n => ‖cv n‖ * (n : ℝ) ^ (1 / 4 : ℝ) with ha'
    have hstep : ∀ m ∈ cv.support, ∀ n ∈ cv.support,
        ‖cv m‖ * ‖cv n‖ * (Csf * D ^ (1 / 2 : ℝ) * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ)))) ≤
        a' m * a' n * (Csf * D ^ (1 / 2 : ℝ) * (Real.sqrt 2 * V)) := by
      intro m hm n hn
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (hsuppV m hm).1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hsuppV n hn).1
      have hmV := (hsuppV m hm).2
      have hnV := (hsuppV n hn).2
      have hlog : Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ))) ≤ Real.sqrt 2 * V := by
        rw [show Real.sqrt 2 * V = Real.sqrt (2 * V ^ 2) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
        apply Real.sqrt_le_sqrt
        have hpos : 0 < 2 * ((m * n : ℕ) : ℝ) := by push_cast; positivity
        have := Real.log_le_sub_one_of_pos hpos
        have hmn : ((m * n : ℕ) : ℝ) ≤ V ^ 2 := by
          push_cast; rw [sq]; exact mul_le_mul hmV hnV (by linarith) (by linarith)
        linarith
      have hsplit : ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
          (m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        push_cast; exact Real.mul_rpow (by linarith) (by linarith)
      rw [hsplit]
      have hA : 0 ≤ ‖cv m‖ * ‖cv n‖ * (Csf * D ^ (1 / 2 : ℝ) *
          ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) := by positivity
      calc ‖cv m‖ * ‖cv n‖ * (Csf * D ^ (1 / 2 : ℝ) *
            ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) *
            Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ))))
          = (‖cv m‖ * ‖cv n‖ * (Csf * D ^ (1 / 2 : ℝ) *
            ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)))) *
            Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ))) := by ring
        _ ≤ (‖cv m‖ * ‖cv n‖ * (Csf * D ^ (1 / 2 : ℝ) *
            ((m : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)))) * (Real.sqrt 2 * V) :=
          mul_le_mul_of_nonneg_left hlog hA
        _ = _ := by rw [ha']; ring
    calc ∑ m ∈ cv.support, ∑ n ∈ cv.support, ‖cv m‖ * ‖cv n‖ *
          (Csf * D ^ (1 / 2 : ℝ) * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
            Real.sqrt (Real.log (2 * ((m * n : ℕ) : ℝ))))
        ≤ ∑ m ∈ cv.support, ∑ n ∈ cv.support,
            a' m * a' n * (Csf * D ^ (1 / 2 : ℝ) * (Real.sqrt 2 * V)) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hstep m hm n hn))
      _ = (∑ n ∈ cv.support, a' n) ^ 2 * (Csf * D ^ (1 / 2 : ℝ) * (Real.sqrt 2 * V)) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_mul]
      _ ≤ (32 * Cc' * Cw' * V ^ 6) ^ 2 * (Csf * D ^ (1 / 2 : ℝ) * (Real.sqrt 2 * V)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => by positivity))
            hsumA 2
      _ = K * D ^ (1 / 2 : ℝ) * V ^ 13 := by rw [hK]; ring
      _ ≤ D := hasymp
  -- assembly
  have hMainNorm : ‖((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * (X : ℂ)‖ = |d| * D * |I0| * X := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDpos, abs_of_nonneg hX0]
  have hTle : T ≤ (|d| * |I0| * Cm ^ 2 + 1) * D * W ^ 32 := by
    have h1 : T ≤ D + |d| * D * |I0| * X := by
      have := norm_sub_norm_le (T : ℂ) (((d : ℂ) * (D : ℂ) * ((I0 : ℝ) : ℂ)) * (X : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0, hMainNorm] at this
      linarith
    have hW32 : 1 ≤ W ^ 32 := one_le_pow₀ hW1
    have h2 : |d| * D * |I0| * X ≤ |d| * |I0| * Cm ^ 2 * D * W ^ 32 := by
      have : |d| * D * |I0| * X = (|d| * |I0| * D) * X := by ring
      rw [this]
      calc (|d| * |I0| * D) * X ≤ (|d| * |I0| * D) * (Cm ^ 2 * W ^ 32) :=
            mul_le_mul_of_nonneg_left hXle (by positivity)
        _ = _ := by ring
    nlinarith
  rw [hnorm_eq]
  calc Real.sqrt T ≤ Real.sqrt ((|d| * |I0| * Cm ^ 2 + 1) * D * W ^ 32) := Real.sqrt_le_sqrt hTle
    _ = Real.sqrt (|d| * |I0| * Cm ^ 2 + 1) * Real.sqrt D * W ^ 16 := by
        have hW0 : 0 ≤ W ^ 16 := by positivity
        rw [show W ^ 32 = (W ^ 16) ^ 2 by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hW0]


end AnalyticRankExpDecay
