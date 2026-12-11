module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.Companion.ActualNorm
import AnalyticRankExpDecay.Count.BandNorm.Actual
import AnalyticRankExpDecay.Count.QuadraticState
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.CompanionProduct
import Mathlib.Tactic.Lemma

/-!
# The first moment of one band

`detectorBandFirstMoment_le` bounds the weighted first moment over the native family of
`(M_full / G_f(D, j)) (R^P_{u_i,j} - R^P_{w_i,j})` for one admissible band. The full-square
polynomial `M_full` is not small, but at a quadratic character it factors through the auxiliary
and companion polynomials, `B_i V_i = r ≥ 1`, so that pointwise
`|M_full R / G| ≤ |M_full V_i| |B_i R / G|`. Cauchy–Schwarz then splits the moment into the
companion second moment and the actual band norm `detectorBandActualNorm_le`.

## Main results

* `detectorBandFirstMoment_le`: the first moment of one band.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §12.2 (the first moment of one
  band) and §8.3 (pairing with the full square).
-/

@[expose] public section

namespace AnalyticRankExpDecay

/-! ### Weighted Cauchy–Schwarz and the pointwise companion inequality -/

/-- Weighted Cauchy-Schwarz: `∑ w·‖A‖·‖B‖ ≤ (∑ w‖A‖²)^{1/2} (∑ w‖B‖²)^{1/2}` for `w ≥ 0`. -/
private lemma weighted_sum_mul_le (Phi : ℝ → ℝ) (hPhi : ∀ x, 0 ≤ Phi x) (D : ℝ) (F : Finset ℤ)
    (A B : ℤ → ℂ) :
    ∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ * ‖B Δ‖ ≤
      Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2) *
      Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖B Δ‖ ^ 2) := by
  let w : ℤ → ℝ := fun Δ => Phi (|(Δ : ℝ)| / D)
  have hw : ∀ Δ, 0 ≤ w Δ := by intro Δ; exact hPhi _
  calc
    ∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ * ‖B Δ‖
        = ∑ Δ ∈ F, (Real.sqrt (w Δ) * ‖A Δ‖) * (Real.sqrt (w Δ) * ‖B Δ‖) := by
            apply Finset.sum_congr rfl
            intro Δ hΔ
            calc
              Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ * ‖B Δ‖ = w Δ * (‖A Δ‖ * ‖B Δ‖) := by simp [w]; ring
              _ = (Real.sqrt (w Δ) * Real.sqrt (w Δ)) * (‖A Δ‖ * ‖B Δ‖) := by
                  conv_lhs => rw [← Real.sq_sqrt (hw Δ), sq]
              _ = (Real.sqrt (w Δ) * ‖A Δ‖) * (Real.sqrt (w Δ) * ‖B Δ‖) := by ring
    _ ≤ Real.sqrt (∑ Δ ∈ F, (Real.sqrt (w Δ) * ‖A Δ‖) ^ 2) *
        Real.sqrt (∑ Δ ∈ F, (Real.sqrt (w Δ) * ‖B Δ‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt F (fun Δ => Real.sqrt (w Δ) * ‖A Δ‖)
          (fun Δ => Real.sqrt (w Δ) * ‖B Δ‖)
    _ = Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2) *
        Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖B Δ‖ ^ 2) := by
            have hA : Real.sqrt (∑ Δ ∈ F, (Real.sqrt (w Δ) * ‖A Δ‖) ^ 2) =
                Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2) := by
              apply congrArg Real.sqrt
              apply Finset.sum_congr rfl
              intro Δ hΔ
              rw [mul_pow, Real.sq_sqrt (hw Δ)]
            have hB : Real.sqrt (∑ Δ ∈ F, (Real.sqrt (w Δ) * ‖B Δ‖) ^ 2) =
                Real.sqrt (∑ Δ ∈ F, Phi (|(Δ : ℝ)| / D) * ‖B Δ‖ ^ 2) := by
              apply congrArg Real.sqrt
              apply Finset.sum_congr rfl
              intro Δ hΔ
              rw [mul_pow, Real.sq_sqrt (hw Δ)]
            rw [hA, hB]

/-- Pointwise companion inequality: if `B_i V_i = r ≥ 1` (real), then
`‖(M/G)R‖ ≤ ‖M V‖·‖(B/G)R‖`. -/
private lemma pointwise_companion_bound {M V B R G : ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hBV : B * V = (r : ℂ)) :
    ‖(M / G) * R‖ ≤ ‖M * V‖ * ‖(B / G) * R‖ := by
  have hrpos : 0 < r := by linarith
  have hBVne : B * V ≠ 0 := by
    rw [hBV]
    exact_mod_cast (ne_of_gt hrpos)
  have hcalc : (M / G) * R = (M * V) * ((B / G) * R) * (B * V)⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      M * G⁻¹ * R = (M * G⁻¹ * R) * 1 := by ring
      _ = (M * G⁻¹ * R) * ((V * B) * (B * V)⁻¹) := by
          have hc : V * B = B * V := by ring
          rw [hc, mul_inv_cancel₀ hBVne]
      _ = (M * G⁻¹ * R) * (V * B) * (B * V)⁻¹ := by ring
      _ = (M * V) * (B * G⁻¹ * R) * (B * V)⁻¹ := by ring
  have hnorm : ‖(M / G) * R‖ = ‖M * V‖ * ‖(B / G) * R‖ * r⁻¹ := by
    rw [hcalc]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hBV]
    congr 1
    rw [norm_inv]
    exact congrArg Inv.inv (RCLike.norm_of_nonneg hrpos.le)
  calc
    ‖(M / G) * R‖ = ‖M * V‖ * ‖(B / G) * R‖ * r⁻¹ := hnorm
    _ ≤ ‖M * V‖ * ‖(B / G) * R‖ := by
        have hX : 0 ≤ ‖M * V‖ * ‖(B / G) * R‖ := by positivity
        have hrle : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
        exact mul_le_of_le_one_right hX hrle

/-! ### The native family inside the fixed weighted class -/

/-- The native averaging family is contained in the fixed weighted class at scale `af`. -/
private lemma nativeAveragingFamily_subset_fixedWeightedClass (f : HolomorphicNewform)
    (s₀ r₀ : ℤ) (D a₀ a₁ af : ℝ) (hD : 0 < D) (ha₁f : a₁ < af) :
    nativeAveragingFamily f s₀ r₀ D a₀ a₁ ⊆ fixedWeightedClass f s₀ r₀ D af := by
  intro Δ hΔ
  simp only [nativeAveragingFamily, Finset.mem_filter, Finset.mem_Icc] at hΔ
  rcases hΔ with ⟨_hI, hloc, hb₀, hb₁⟩
  simp only [fixedWeightedClass, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact ⟨by
        have h₁' : a₁ * D < af * D := mul_lt_mul_of_pos_right ha₁f hD
        have h₂ : |(Δ : ℝ)| < af * D := lt_of_le_of_lt hb₁ h₁'
        have hle : (Δ : ℝ) ≤ af * D := le_trans (le_abs_self (Δ : ℝ)) h₂.le
        have hle' : ((-Δ : ℤ) : ℝ) ≤ af * D := by
          simpa using (le_trans (neg_le_abs (Δ : ℝ)) h₂.le)
        linarith [Int.le_floor.mpr hle'],
      by
        have h₁' : a₁ * D < af * D := mul_lt_mul_of_pos_right ha₁f hD
        have h₂ : |(Δ : ℝ)| < af * D := lt_of_le_of_lt hb₁ h₁'
        have hle : (Δ : ℝ) ≤ af * D := le_trans (le_abs_self (Δ : ℝ)) h₂.le
        exact Int.le_floor.mpr hle⟩
  · exact hloc

/-- The weighted norm is monotone in the family for nonnegative weights. -/
private lemma weightedNorm_mono_of_subset {Phi : ℝ → ℝ} (hPhi : ∀ x, 0 ≤ Phi x) {D : ℝ}
    {A : ℤ → ℂ} {F G : Finset ℤ} (hFG : F ⊆ G) :
    weightedNorm F Phi D A ≤ weightedNorm G Phi D A := by
  unfold weightedNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg hFG
  intro Δ hΔG hΔF
  exact mul_nonneg (hPhi (|(Δ : ℝ)| / D)) (sq_nonneg _)

/-- **One band first moment.** Fix a newform `f`, a local class `(s₀, r₀)`, `0 < aₑ < a₀ < a₁ < a_f`
and a smooth nonnegative weight `Φ` with support in `[a₀, a₁]`. There is `C > 0` such that, for
every `J`, for all sufficiently large `D` and every admissible band `(D, J, j, i)`, with `ρ = ϱ`,
`∑_{Δ ∈ 𝒜_{f,s₀,r₀}(D)} Φ(|Δ|/D) |(M_full / G_f(D, j)) (R^P_{u_i,j} - R^P_{w_i,j})|
  ≤ C D j e^{(1/2 + a_ϱ) j} u_i^{j-64} [1 + (j θ_i)^{-1}]^{21}`,
where `M_full` is evaluated at the character values `χ_Δ(n)`. -/
theorem detectorBandFirstMoment_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s₀ r₀ : ℤ)
    (hs₀ : s₀ = 1 ∨ s₀ = -1) (hr₀ : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) (ae a₀ a₁ af : ℝ) (hae : 0 < ae) (hea₀ : ae < a₀)
    (ha₀₁ : a₀ < a₁) (ha₁f : a₁ < af) (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦn : ∀ x, 0 ≤ Φ x) (hΦt : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∀ J : ℕ, initialDerivativeOrder f ≤ J → ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∀ j i : ℕ, ModelBandData D J j i →
      ∑ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          Φ (|(Δ : ℝ)| / D) *
            ‖(finitePolynomialEval (fullSquare f (badPrimes f) (fixedClassState f s₀ r₀) D j)
                (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) / (gammaNormalizer f D j : ℂ)) *
              (polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
                polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ)‖
        ≤ C * D * j * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
            bandUpper i ^ ((j : ℤ) - 64) *
            (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 21 := by
  intro J hJ0
  -- basic facts about the fixed data
  have haf_pos : 0 < af := by linarith
  have hΦcomp : HasCompactSupport Φ := by
    unfold HasCompactSupport
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hΦt
  have hΦsupp : tsupport Φ ⊆ Set.Ioo 0 af := by
    intro x hx
    have hxI : a₀ ≤ x ∧ x ≤ a₁ := hΦt hx
    exact ⟨by linarith, by linarith⟩
  -- the companion norm (over the fixed weighted class at scale af)
  have hcomp := companionNorm_actual_le hRP f s₀ r₀ J (Or.symm hs₀) hr₀ hsr af haf_pos Φ hΦn hΦs
    hΦcomp hΦsupp
  rcases hcomp with ⟨D₀₁, C₁, hcomp'⟩
  -- the actual band norm
  rcases (detectorBandActualNorm_le hRP f s₀ r₀ hs₀ hr₀ hsr ae a₀ a₁ af hae hea₀ ha₀₁ ha₁f Φ hΦs
      hΦn hΦt J hJ0) with ⟨C₂, hC₂pos, D₀₂, hband'⟩
  -- the pointwise companion product and the literal supports
  rcases (auxiliary_mul_companion_ge_one hRP f (fixedClassState f s₀ r₀)
      (fixedClassState_mem f s₀ r₀) J) with
    ⟨D₀₃, hprod'⟩
  rcases (auxiliaryPolynomial_support_subset f (fixedClassState f s₀ r₀) J) with ⟨D₀₄, hsupA'⟩
  rcases (companionPolynomial_support_subset f (fixedClassState f s₀ r₀) J) with ⟨D₀₅, hsupC'⟩
  let D₀₁₂ : ℝ := max D₀₁ D₀₂
  let D₀₃₄₅ : ℝ := max D₀₃ (max D₀₄ (max D₀₅ (Real.exp (Real.exp 1) + 1)))
  let D₀ : ℝ := max D₀₁₂ D₀₃₄₅
  refine ⟨(max C₁ 1) * C₂, ?_, D₀, ?_⟩
  · exact mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right C₁ 1)) hC₂pos
  · intro D hD j i hbd
    have hD₁ : D₀₁ ≤ D :=
      le_trans (le_max_left D₀₁ D₀₂) (le_trans (le_max_left D₀₁₂ D₀₃₄₅) hD)
    have hD₂ : D₀₂ ≤ D :=
      le_trans (le_max_right D₀₁ D₀₂) (le_trans (le_max_left D₀₁₂ D₀₃₄₅) hD)
    have hD₃ : D₀₃ ≤ D :=
      le_trans (le_max_left D₀₃ (max D₀₄ (max D₀₅ (Real.exp (Real.exp 1) + 1))))
        (le_trans (le_max_right D₀₁₂ D₀₃₄₅) hD)
    have hD₄ : D₀₄ ≤ D :=
      le_trans (le_max_left D₀₄ (max D₀₅ (Real.exp (Real.exp 1) + 1)))
        (le_trans (le_max_right D₀₃ _) (le_trans (le_max_right D₀₁₂ D₀₃₄₅) hD))
    have hD₅ : D₀₅ ≤ D :=
      le_trans (le_max_left D₀₅ (Real.exp (Real.exp 1) + 1))
        (le_trans (le_max_right D₀₄ _) (le_trans (le_max_right D₀₃ _)
          (le_trans (le_max_right D₀₁₂ D₀₃₄₅) hD)))
    have hDexp : Real.exp (Real.exp 1) + 1 ≤ D :=
      le_trans (le_max_right D₀₅ _) (le_trans (le_max_right D₀₄ _)
        (le_trans (le_max_right D₀₃ _) (le_trans (le_max_right D₀₁₂ D₀₃₄₅) hD)))
    have hDgt1 : 1 < D := by
      nlinarith [Real.exp_pos (Real.exp 1), hDexp]
    have hDpos : 0 < D := lt_trans (by norm_num : (0 : ℝ) < 1) hDgt1
    -- the objects attached to the band datum
    let S : Finset ℕ := badPrimes f
    let eta : ℕ → ℂ := fixedClassState f s₀ r₀
    let chi : ℤ → ℕ → ℂ := fun Δ n => quadraticCharacter Δ (n : ℤ)
    let Mfull : ℕ →₀ ℂ := fullSquare f S eta D j
    let aux : ℕ →₀ ℂ := auxiliaryPolynomial f S eta D J j i
    let comp : ℕ →₀ ℂ := companionPolynomial f S eta D J j i
    let G : ℝ := gammaNormalizer f D j
    let F : Finset ℤ := nativeAveragingFamily f s₀ r₀ D a₀ a₁
    let MΔ : ℤ → ℂ := fun Δ => finitePolynomialEval Mfull (chi Δ)
    let VΔ : ℤ → ℂ := fun Δ => finitePolynomialEval comp (chi Δ)
    let BΔ : ℤ → ℂ := fun Δ => finitePolynomialEval aux (chi Δ)
    let RΔ : ℤ → ℂ := fun Δ =>
      polynomialShort f orderFraction D a₀ (bandUpper i) j Δ -
        polynomialShort f orderFraction D a₀ (bandLower D J i) j Δ
    let t : ℝ := tailLoss D J j i
    let e : ℝ := Real.exp ((1 / 2 + coefficientCost orderFraction) * j)
    let u : ℝ := bandUpper i
    let n : ℤ := (j : ℤ) - 64
    -- the literal supports lie in {1, 2, ...}
    have hsupM : ∀ n ∈ Mfull.support, 1 ≤ n := by
      intro n hn
      exact (fullSquare_support_subset f S eta D j hDgt1 n hn).1
    have hsupA : ∀ n ∈ aux.support, 1 ≤ n := by
      intro n hn
      exact (hsupA' D hD₄ j i hbd n hn).1
    have hsupC : ∀ n ∈ comp.support, 1 ≤ n := by
      intro n hn
      exact (hsupC' D hD₅ j i hbd n hn).1
    -- evaluations at the character agree with evaluations at the multiplicative state
    have hevalM : ∀ Δ : ℤ,
        finitePolynomialEval Mfull
            (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) =
          MΔ Δ := by
      intro Δ
      exact finitePolynomialEval_multiplicativeState_quadraticCharacter Mfull
        (fun n hn => Nat.one_le_iff_ne_zero.mp (hsupM n hn)) Δ
    have hevalA : ∀ Δ : ℤ,
        finitePolynomialEval aux (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) =
          BΔ Δ := by
      intro Δ
      exact finitePolynomialEval_multiplicativeState_quadraticCharacter aux
        (fun n hn => Nat.one_le_iff_ne_zero.mp (hsupA n hn)) Δ
    have hevalC : ∀ Δ : ℤ,
        finitePolynomialEval comp (multiplicativeState
            (fun p : ℕ => quadraticCharacter Δ (p : ℤ))) =
          VΔ Δ := by
      intro Δ
      exact finitePolynomialEval_multiplicativeState_quadraticCharacter comp
        (fun n hn => Nat.one_le_iff_ne_zero.mp (hsupC n hn)) Δ
    -- pointwise bound: |(M_full/G)R| ≤ |M_full V_i| · |(B_i/G)R|
    have hpointwise : ∀ Δ ∈ F,
        ‖(MΔ Δ / (G : ℂ)) * RΔ Δ‖ ≤ ‖MΔ Δ * VΔ Δ‖ * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖ := by
      intro Δ hΔ
      have hMfull : ∃ s : ℝ, 0 ≤ s ∧ MΔ Δ = (s : ℂ) := by
        have hpos := fullSquare_eval_nonneg f S eta D j
            (fun p : ℕ => quadraticCharacter Δ (p : ℤ))
          (by intro p; exact im_quadraticCharacter_natCast Δ p)
        refine ⟨(finitePolynomialEval Mfull
            (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ)))).re, hpos.2, ?_⟩
        rw [← hevalM Δ]
        apply Complex.ext
        · rfl
        · change (finitePolynomialEval (fullSquare f S eta D j)
            (multiplicativeState (fun p : ℕ => quadraticCharacter Δ (p : ℤ)))).im = 0
          exact hpos.1
      have hBV : ∃ r : ℝ, 1 ≤ r ∧ BΔ Δ * VΔ Δ = (r : ℂ) := by
        have hprod := hprod' D hD₃ j i hbd (fun p : ℕ => quadraticCharacter Δ (p : ℤ)) (by
          intro p hp hpn
          rw [quadraticCharacter_prime_eq Δ hp]
          exact kroneckerLocal_mem_neg_one_zero_one Δ p)
        rcases hprod with ⟨r, hr, heq⟩
        refine ⟨r, hr, ?_⟩
        rw [← hevalA Δ, ← hevalC Δ]
        exact heq
      rcases hBV with ⟨r, hr, hBVal⟩
      exact pointwise_companion_bound hr hBVal
    calc
      ∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖(MΔ Δ / (G : ℂ)) * RΔ Δ‖
          ≤ ∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * (‖MΔ Δ * VΔ Δ‖ * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖) := by
              apply Finset.sum_le_sum
              intro Δ hΔ
              exact mul_le_mul_of_nonneg_left (hpointwise Δ hΔ) (hΦn (|(Δ : ℝ)| / D))
      _ ≤ Real.sqrt (∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖MΔ Δ * VΔ Δ‖ ^ 2) *
          Real.sqrt (∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖ ^ 2) := by
          calc
            ∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * (‖MΔ Δ * VΔ Δ‖ * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖)
                = ∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖MΔ Δ * VΔ Δ‖ * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖ := by
                    apply Finset.sum_congr rfl
                    intro Δ hΔ
                    ring
            _ ≤ Real.sqrt (∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖MΔ Δ * VΔ Δ‖ ^ 2) *
                Real.sqrt (∑ Δ ∈ F, Φ (|(Δ : ℝ)| / D) * ‖(BΔ Δ / (G : ℂ)) * RΔ Δ‖ ^ 2) :=
                weighted_sum_mul_le Φ hΦn D F (fun Δ => MΔ Δ * VΔ Δ)
                  (fun Δ => (BΔ Δ / (G : ℂ)) * RΔ Δ)
      _ = weightedNorm F Φ D (fun Δ => MΔ Δ * VΔ Δ) *
          weightedNorm F Φ D (fun Δ => (BΔ Δ / (G : ℂ)) * RΔ Δ) := by
          unfold weightedNorm
          rfl
      _ ≤ (max C₁ 1) * Real.sqrt D * t ^ 16 *
          (C₂ * Real.sqrt D * (j : ℝ) * e * u ^ n * t ^ 5) := by
          have hnn16 : 0 ≤ tailLoss D J j i ^ 16 := by
            have h : tailLoss D J j i ^ 16 = (tailLoss D J j i ^ 8) ^ 2 := by
              rw [← pow_mul]
            rw [h]
            exact sq_nonneg _
          have hnnT16 : 0 ≤ t ^ 16 := by simpa [t] using hnn16
          have hRt : 0 ≤ Real.sqrt D * t ^ 16 := by
            exact mul_nonneg (Real.sqrt_nonneg D) (by simpa [t] using hnn16)
          have hcompF : weightedNorm F Φ D (fun Δ => MΔ Δ * VΔ Δ) ≤
              (max C₁ 1) * Real.sqrt D * t ^ 16 := by
            have hsub : F ⊆ fixedWeightedClass f s₀ r₀ D af :=
              nativeAveragingFamily_subset_fixedWeightedClass f s₀ r₀ D a₀ a₁ af hDpos ha₁f
            have hmono := weightedNorm_mono_of_subset hΦn (D := D) (A := fun Δ => MΔ Δ * VΔ Δ) hsub
            have h2 : weightedNorm (fixedWeightedClass f s₀ r₀ D af) Φ D (fun Δ => MΔ Δ * VΔ Δ) ≤
                C₁ * Real.sqrt D * t ^ 16 := hcomp' D j i hD₁ hbd
            exact le_trans hmono (le_trans h2 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (Real.sqrt_nonneg D)) hnnT16))
          have hbandF : weightedNorm F Φ D (fun Δ => (BΔ Δ / (G : ℂ)) * RΔ Δ) ≤
              C₂ * Real.sqrt D * (j : ℝ) * e * u ^ n * t ^ 5 := hband' D hD₂ j i hbd
          have hnn2 : 0 ≤ weightedNorm F Φ D (fun Δ => (BΔ Δ / (G : ℂ)) * RΔ Δ) := by
            unfold weightedNorm
            exact Real.sqrt_nonneg _
          have hnn3 : 0 ≤ (max C₁ 1) * Real.sqrt D * t ^ 16 := by
            simpa [mul_assoc] using (mul_nonneg (zero_le_one.trans (le_max_right C₁ 1)) hRt)
          exact mul_le_mul hcompF hbandF hnn2 hnn3
      _ ≤ (max C₁ 1) * C₂ * D * (j : ℝ) * e * u ^ n * t ^ 21 := by
          have hDnn : 0 ≤ D := hDpos.le
          have hsq : (max C₁ 1 * Real.sqrt D * t ^ 16) *
                (C₂ * Real.sqrt D * (j : ℝ) * e * u ^ n * t ^ 5) =
              (max C₁ 1) * C₂ * D * (j : ℝ) * e * u ^ n * t ^ 21 := by
            calc
              (max C₁ 1 * Real.sqrt D * t ^ 16) * (C₂ * Real.sqrt D * (j : ℝ) * e * u ^ n * t ^ 5)
                  = (max C₁ 1 * C₂) * (Real.sqrt D * Real.sqrt D) * (j : ℝ) * e * u ^ n *
                      (t ^ 16 * t ^ 5) := by ring
              _ = (max C₁ 1) * C₂ * D * (j : ℝ) * e * u ^ n * t ^ 21 := by
                  rw [← sq, Real.sq_sqrt hDnn, ← pow_add]
          exact hsq.le
      _ ≤ (max C₁ 1) * C₂ * D * (j : ℝ) * Real.exp ((1 / 2 + coefficientCost orderFraction) * j) *
            bandUpper i ^ ((j : ℤ) - 64) * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 21 := by
          simp [t, e, u, n, tailLoss]

end AnalyticRankExpDecay

end
