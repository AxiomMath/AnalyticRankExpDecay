module

public import AnalyticRankExpDecay.FullSquare.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.FullSquare.CharacterValues
import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.FullSquare.HalfPower.ModelNorm
import AnalyticRankExpDecay.FullSquare.MixedHalfNorm
import AnalyticRankExpDecay.NewForms.Basic
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.FiniteEuler
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.PrimeSums
import AnalyticRankExpDecay.Progressions.CharacterAverage
import AnalyticRankExpDecay.Twists.LocalClasses
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The actual full-square second moment and the shifted contour identity

For an admissible class `(s₀, a)` and a smooth compactly supported weight `Φ ≥ 0` on `(0, ∞)`,
the weighted second moment of the full square over the fixed weighted class is `O(D (log D)^6)`.
The proof expands `M_full(χ_Δ)²` into a fourfold sum of character values, averages each term over
the class with `squarefree_character_average`, and bounds the main term by the fourth moment of
the cutoff polynomial in the squarefree model (`FullSquare.HalfPower.ModelNorm`).

The second part proves the exact shifted contour identity: for `δ > 0`, `σ = 1/2 + δ` and a set
`H` of good primes containing all good primes up to `X`, `P_X(σ) L_H(σ)^{1/2} - 1` is
`(1/2π) ∫ 𝒦_X(-δ/2 + it) L_H°(σ)^{1/2} / L_H°(σ - δ/2 + it)^{1/2} dt`; it follows from
`neg_contour_integral_eq` and the anchor `sqrt_fixedReciprocal_mul_fixedEulerHalf`.

## Main results

* `full_actual_second_moment`: `∑_Δ Φ(|Δ|/D) M_full(χ_Δ)² ≤ C D (log D)^6`.
* `shifted_finite_contour_identity`: the exact shifted finite-contour identity.
-/

@[expose] public section

open scoped ContDiff

namespace AnalyticRankExpDecay

open MeasureTheory Set

/-! ### The actual full-square second moment -/

private lemma classModulus_ne_zero (g : HolomorphicNewform) : classModulus g ≠ 0 := by
  unfold classModulus
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

private lemma classModulus_primeFactors_eq (g : HolomorphicNewform) :
    (classModulus g).primeFactors = badPrimes g := by
  have hlevel : level g ≠ 0 := by
    unfold level
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 1) g.one_le_q)
  ext p
  simp only [badPrimes, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpQ, -⟩
    refine ⟨hp, ?_, mul_ne_zero two_ne_zero hlevel⟩
    unfold classModulus at hpQ
    rcases (Nat.Prime.dvd_mul hp).mp hpQ with h | h
    · have h8 : p ∣ 2 ^ 3 := by norm_num; exact h
      exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h8) _
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      have hq1 := (Finset.mem_filter.mp hq).1
      have hqp := Nat.prime_of_mem_primeFactors hq1
      have hpqe : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      subst hpqe
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq1) _
  · rintro ⟨hp, hpd, -⟩
    exact ⟨hp, prime_dvd_classModulus_of_dvd_level hp hpd, classModulus_ne_zero g⟩

private lemma quadraticCharacter_eq_multiplicativeState (Δ : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadraticCharacter Δ (n : ℤ) =
      multiplicativeState (fun p => quadraticCharacter Δ (p : ℤ)) n := by
  have hpos : ∀ k : ℕ, k ≠ 0 → quadraticCharacter Δ (k : ℤ) =
      k.factorization.prod (fun p e => kroneckerLocal Δ p ^ e) := by
    intro k hk
    unfold quadraticCharacter
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk
    have hneg : ¬ ((k : ℤ) < 0 ∧ Δ < 0) := fun h => by omega
    rw [ite_eq_right hk0, ite_eq_right hneg, one_mul, Int.natAbs_natCast]
  rw [hpos n hn, multiplicativeState]
  apply Finsupp.prod_congr
  intro p hp
  rw [Nat.support_factorization] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [hpos p hpp.ne_zero, hpp.factorization, Finsupp.prod_single_index (by simp), pow_one]

private lemma conj_multiplicativeState {ξ : ℕ → ℂ} (hξ : ∀ p, (starRingEnd ℂ) (ξ p) = ξ p)
    (n : ℕ) : (starRingEnd ℂ) (multiplicativeState ξ n) = multiplicativeState ξ n := by
  unfold multiplicativeState Finsupp.prod
  rw [map_prod]
  exact Finset.prod_congr rfl fun p _ => by rw [map_pow, hξ]

private lemma conj_quadraticCharacter_prime (Δ : ℤ) (p : ℕ) :
    (starRingEnd ℂ) (quadraticCharacter Δ (p : ℤ)) = quadraticCharacter Δ (p : ℤ) := by
  rcases quadraticCharacter_mem_neg_one_zero_one Δ p with h | h | h <;> rw [h] <;> simp

private lemma conj_decodePrimeState (ϖ : ℕ → Fin 3) (p : ℕ) :
    (starRingEnd ℂ) (decodePrimeState ϖ p) = decodePrimeState ϖ p := by
  simp [decodePrimeState]

/-- The coefficient of a four-fold product. -/
private noncomputable def quadCoeff (a : ℕ →₀ ℂ) (t : ℕ × ℕ × ℕ × ℕ) : ℂ :=
  a t.1 * a t.2.1 * (starRingEnd ℂ) (a t.2.2.1) * (starRingEnd ℂ) (a t.2.2.2)

/-- The index of a four-fold product. -/
private def quadIndex (t : ℕ × ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2.1 * t.2.2.2

private lemma sum_mul_sum_product {β : Type*} (s : Finset ℕ) (t : Finset β) (f : ℕ → ℂ)
    (g : β → ℂ) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ q ∈ s ×ˢ t, f q.1 * g q.2 := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

private lemma norm_eval_pow_four (a : ℕ →₀ ℂ) (ha : ∀ n ∈ a.support, n ≠ 0) {ξ : ℕ → ℂ}
    (hξ : ∀ p, (starRingEnd ℂ) (ξ p) = ξ p) :
    ((‖finitePolynomialEval a (multiplicativeState ξ)‖ ^ 4 : ℝ) : ℂ) =
      ∑ t ∈ a.support ×ˢ (a.support ×ˢ (a.support ×ˢ a.support)),
        quadCoeff a t * multiplicativeState ξ (quadIndex t) := by
  set z := finitePolynomialEval a (multiplicativeState ξ) with hzdef
  have hz : z = ∑ n ∈ a.support, a n * multiplicativeState ξ n := rfl
  have hw : (starRingEnd ℂ) z =
      ∑ n ∈ a.support, (starRingEnd ℂ) (a n) * multiplicativeState ξ n := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul, conj_multiplicativeState hξ]
  have h4 : ((‖z‖ ^ 4 : ℝ) : ℂ) = z * (z * ((starRingEnd ℂ) z * (starRingEnd ℂ) z)) := by
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      ← Complex.mul_conj]
    ring
  rw [h4, hw, hz, sum_mul_sum_product, sum_mul_sum_product, sum_mul_sum_product]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_product] at ht
  have h1 := ha _ ht.1
  have h2 := ha _ ht.2.1
  have h3 := ha _ ht.2.2.1
  have h5 := ha _ ht.2.2.2
  simp only [quadCoeff, quadIndex]
  rw [multiplicativeState_mul _ (mul_ne_zero (mul_ne_zero h1 h2) h3) h5,
    multiplicativeState_mul _ (mul_ne_zero h1 h2) h3, multiplicativeState_mul _ h1 h2]
  ring

private lemma halfReciprocalPolynomial_norm_le_const (hRP : RamanujanPetersson)
    (f : HolomorphicNewform)
    (eta : ℕ → ℂ) (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) {σ : ℝ}
    (hσ : 0 ≤ σ) (X : ℝ) (u : ℕ) :
    ‖halfReciprocalPolynomial f (badPrimes f) eta σ X u‖ ≤
      Real.sqrt (4 ^ (badPrimes f).card) := by
  classical
  unfold halfReciprocalPolynomial
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have hu : 0 < u := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (logCutoff_nonneg _)]
    have h1 := halfReciprocalCoeff_norm_le_one hRP f (badPrimes f) u
    have h2 := logCutoff_le_one (Real.log u / Real.log X)
    have h3 := sqrt_fixedReciprocal_le hRP f eta heta hσ
    have h4 : 0 ≤ (u : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h4' : (u : ℝ) ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hu) (by linarith)
    have h5 := logCutoff_nonneg (Real.log u / Real.log X)
    calc Real.sqrt (fixedReciprocal f (badPrimes f) eta σ) *
          ‖halfReciprocalCoeff f (badPrimes f) u‖ *
          (u : ℝ) ^ (-σ) * logCutoff (Real.log u / Real.log X)
        ≤ Real.sqrt (4 ^ (badPrimes f).card) * 1 * 1 * 1 := by
          gcongr
      _ = _ := by ring
  · simp only [norm_zero]
    exact Real.sqrt_nonneg _

private lemma integrable_multiplicativeState_decode {μ : Measure (ℕ → Fin 3)} [IsFiniteMeasure μ]
    (n : ℕ) : Integrable (fun ϖ : ℕ → Fin 3 => multiplicativeState (decodePrimeState ϖ) n) μ :=
  Integrable.of_bound (measurable_multiplicativeState_decode n).aestronglyMeasurable 1
    (ae_of_all _ fun ϖ => norm_multiplicativeState_le_one (norm_decodePrimeState_le_one ϖ) n)

private lemma multiplicativeState_congr_of_primeFactors (n : ℕ) (ξ ξ' : ℕ → ℂ)
    (h : ∀ p ∈ n.primeFactors, ξ p = ξ' p) :
    multiplicativeState ξ n = multiplicativeState ξ' n := by
  unfold multiplicativeState
  apply Finsupp.prod_congr
  intro p hp
  rw [Nat.support_factorization] at hp
  rw [h p hp]

private lemma finitePrimeExpectation_congr_eta (nu : ℕ → ℝ) (S : Finset ℕ) (eta eta' : ℕ → ℂ)
    (h : ∀ p ∈ S, eta p = eta' p) (P : Finset ℕ) (A : (ℕ → ℂ) → ℂ) :
    finitePrimeExpectation nu S eta P A = finitePrimeExpectation nu S eta' P A := by
  unfold finitePrimeExpectation
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  funext p
  unfold finitePrimeExtension
  split_ifs with h1 h2
  · rfl
  · exact h p h2
  · rfl

/-- **Actual full-square second moment.** Fix a newform `f`, an admissible class `(s₀, a)`, a
constant `c > 0` and a nonnegative smooth weight `Φ` with compact support in `(0, ∞)` (for
instance the fixed weight `Φ₀ = averagingWeight`). There are constants `C` and `D₀` such that
for every `D ≥ D₀` and every integer `j ≤ L / 64` (`L = log D`; no lower bound on `j` is
needed),
`∑_{Δ ∈ ℐ_{f,s₀,a}(D,c)} Φ(|Δ|/D) M_full(χ_Δ)² ≤ C D L⁶`. -/
theorem full_actual_second_moment (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) (hs : s₀ = 1 ∨ s₀ = -1) (ha : Int.gcd a (classModulus f : ℤ) = 1)
    (h4 : s₀ * a ≡ 1 [ZMOD 4]) (c : ℝ) (Φ : ℝ → ℝ)
    (hΦnn : ∀ x, 0 ≤ Φ x) (hΦsm : ContDiff ℝ ∞ Φ) (hΦcs : HasCompactSupport Φ)
    (hΦpos : tsupport Φ ⊆ Set.Ioi 0) :
    ∃ C D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j : ℕ, (j : ℝ) ≤ logScale D / 64 →
      ∑ Δ ∈ fixedWeightedClass f s₀ a D c,
          Φ (|(Δ : ℝ)| / D) *
            (fullSquareCharacterValue f (badPrimes f) (fixedClassState f s₀ a) D j Δ) ^ 2 ≤
        C * D * (logScale D) ^ 6 := by
  classical
  set S := badPrimes f with hSdef
  set η := fixedClassState f s₀ a with hηdef
  set Q := classModulus f with hQdef
  have hSprime : ∀ p ∈ S, p.Prime := fun _ => f.prime_of_mem_badPrimes
  have hη : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ) := fun p hp =>
    fixedClassState_mem_neg_one_zero_one f s₀ a hp
  have hnu : ∀ p, Nat.Prime p → p ∉ S → squarefreeZeroMass p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp _
    have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by have := (Nat.cast_nonneg p : (0 : ℝ) ≤ p); linarith
    exact ⟨by unfold squarefreeZeroMass; positivity,
        by unfold squarefreeZeroMass; exact inv_le_one_of_one_le₀ hp1⟩
  obtain ⟨Ch, hCh0, hCh⟩ := halfReciprocalPolynomial_modelNorm_le hRP f η hη hnu
  have hQ8 : 8 ∣ Q := by rw [hQdef]; unfold classModulus; exact dvd_mul_right 8 _
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (classModulus_ne_zero f)
  obtain ⟨C1, hC10, hC1⟩ := squarefree_character_average Q hQ1 hQ8 Φ hΦsm hΦcs hΦpos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x, Φ x ≠ 0 → x ≤ K := by
    obtain ⟨K, hK⟩ := hΦcs.isCompact.isBounded.subset_closedBall 0
    refine ⟨K, fun x hx => ?_⟩
    have := hK (subset_tsupport Φ hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    exact le_trans (le_abs_self x) this
  set B0 : ℝ := Real.sqrt (4 ^ S.card) with hB0def
  have hB00 : 0 ≤ B0 := Real.sqrt_nonneg _
  set d : ℝ := squarefreeProgressionDensity Q with hddef
  set I : ℝ := ∫ x, Φ x with hIdef
  refine ⟨|d| * |I| * Ch ^ 4 + 2 * B0 ^ 4 * C1, (3 : ℝ) ^ 256, ?_⟩
  intro D hD j hjL
  -- basic facts about the scale
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ 256 := one_le_pow₀ (by norm_num)
  have hD1 : 1 ≤ D := le_trans h3 hD
  have hD0 : 0 < D := by linarith
  have hLdef : logScale D = Real.log D := rfl
  have hL1 : 1 ≤ logScale D := by
    rw [hLdef]
    have : Real.log ((3 : ℝ) ^ 256) ≤ Real.log D := Real.log_le_log (by positivity) hD
    rw [Real.log_pow] at this
    have hl3 : 1 < Real.log 3 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h27 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      linarith
    push_cast at this
    linarith
  set L := logScale D with hL
  set X := fullLength D with hXdef
  have hXrpow : X = D ^ (1 / 256 : ℝ) := rfl
  have hX0 : 0 < X := by rw [hXrpow]; positivity
  have hX3 : 3 ≤ X := by
    rw [hXrpow]
    calc (3 : ℝ) = ((3 : ℝ) ^ 256) ^ (1 / 256 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ D ^ (1 / 256 : ℝ) := Real.rpow_le_rpow (by positivity) hD (by norm_num)
  have hlogX : Real.log X = L / 256 := by
    rw [hXrpow, Real.log_rpow hD0, hL]; unfold logScale; ring
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogXL : Real.log X ≤ L := by rw [hlogX]; linarith
  set σ := modelSigma D j with hσdef
  have hσ : 1 / 2 ≤ σ := by
    have : 0 ≤ modelShift D j := div_nonneg (Nat.cast_nonneg _) (by linarith)
    simp only [hσdef, modelSigma]; linarith
  set P := halfReciprocalPolynomial f S η σ X with hPdef
  have hPsupp : ∀ n ∈ P.support, 0 < n ∧ (n : ℝ) < X :=
    halfReciprocalPolynomial_support_lt f S η σ X
  have hPne : ∀ n ∈ P.support, n ≠ 0 := fun n hn => (hPsupp n hn).1.ne'
  have hP0 : P 0 = 0 := by
    by_contra h
    exact lt_irrefl 0 (hPsupp 0 (Finsupp.mem_support_iff.mpr h)).1
  have hPb : ∀ n, ‖P n‖ ≤ B0 := fun n =>
    halfReciprocalPolynomial_norm_le_const hRP f η hη (by linarith) X n
  have hcard : (P.support.card : ℝ) ≤ X := by
    have hsub : P.support ⊆ Finset.Ico 1 ⌈X⌉₊ := by
      intro n hn
      obtain ⟨h1, h2⟩ := hPsupp n hn
      exact Finset.mem_Ico.mpr ⟨h1, Nat.lt_ceil.mpr h2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    have hc1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0.le
    have : (P.support.card : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast this
    have hceil1 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    push_cast [hceil1] at this
    linarith
  -- the characters as multiplicative states
  let xiΔ : ℤ → ℕ → ℂ := fun Δ p => quadraticCharacter Δ (p : ℤ)
  let Pev : (ℕ → ℂ) → ℂ := fun ξ => finitePolynomialEval P (multiplicativeState ξ)
  have hstep1 : ∀ Δ : ℤ,
      (fullSquareCharacterValue f S η D j Δ) ^ 2 ≤ ‖Pev (xiΔ Δ)‖ ^ 4 := by
    intro Δ
    have hmul : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
        (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) (m * n) =
          (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) m *
            (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) n :=
      fun m n hm hn => quadraticCharacter_natCast_mul Δ hm hn
    have hev : finitePolynomialEval P (fun n : ℕ => quadraticCharacter Δ (n : ℤ)) =
        Pev (xiΔ Δ) := by
      simp only [Pev, finitePolynomialEval]
      exact Finset.sum_congr rfl fun n hn => by
        rw [quadraticCharacter_eq_multiplicativeState Δ (hPne n hn)]
    have hval : fullSquareCharacterValue f S η D j Δ = (Pev (xiΔ Δ) * Pev (xiΔ Δ)).re := by
      unfold fullSquareCharacterValue fullSquare
      rw [finitePolynomialEval_dirichletConvolution P P hP0 hP0 _ hmul, hev]
    rw [hval]
    set w := Pev (xiΔ Δ) * Pev (xiΔ Δ)
    have h1 : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      have := Complex.re_sq_le_normSq w
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith
    have h2 : ‖w‖ ^ 2 = ‖Pev (xiΔ Δ)‖ ^ 4 := by
      simp only [w, norm_mul]; ring
    linarith
  -- the summation range
  set B' : ℕ := (Int.floor (c * D)).toNat + ⌊K * D⌋₊ with hB'def
  let cond : ℕ → Prop := fun r => 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD Q]
  set R : Finset ℕ := (Finset.range (B' + 1)).filter cond with hRdef
  let F : ℕ → ℝ := fun r => Φ ((r : ℝ) / D) * ‖Pev (xiΔ (s₀ * r))‖ ^ 4
  have hF0 : ∀ r, 0 ≤ F r := fun r => mul_nonneg (hΦnn _) (by positivity)
  have hs₀abs : ∀ r : ℕ, (s₀ * (r : ℤ)).natAbs = r := by
    intro r
    rcases hs with h | h <;> subst h <;> simp
  have hstep3 : ∑ Δ ∈ fixedWeightedClass f s₀ a D c,
      Φ (|(Δ : ℝ)| / D) * ‖Pev (xiΔ Δ)‖ ^ 4 ≤ ∑ r ∈ R, F r := by
    have hW : ∀ Δ ∈ fixedWeightedClass f s₀ a D c, ∃ r : ℕ, cond r ∧ Δ = s₀ * r ∧
        (r : ℤ) ≤ Int.floor (c * D) := by
      intro Δ hΔ
      unfold fixedWeightedClass at hΔ
      rw [Finset.mem_filter, Finset.mem_Icc] at hΔ
      obtain ⟨⟨hlo, hhi⟩, r, hr0, hrsq, hrmod, hΔr⟩ := hΔ
      refine ⟨r, ⟨hr0, hrsq, hrmod⟩, hΔr, ?_⟩
      rcases hs with h | h <;> subst h <;> simp at hΔr <;> omega
    have himg : ∑ Δ ∈ fixedWeightedClass f s₀ a D c, Φ (|(Δ : ℝ)| / D) * ‖Pev (xiΔ Δ)‖ ^ 4 =
        ∑ r ∈ (fixedWeightedClass f s₀ a D c).image Int.natAbs, F r := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun Δ hΔ => ?_
        obtain ⟨r, _, hΔr, _⟩ := hW Δ hΔ
        subst hΔr
        simp only [F, hs₀abs]
        congr 3
        rcases hs with h | h <;> subst h <;> simp
      · intro x hx y hy hxy
        obtain ⟨r, _, hxr, _⟩ := hW x hx
        obtain ⟨r', _, hyr, _⟩ := hW y hy
        subst hxr hyr
        rw [hs₀abs, hs₀abs] at hxy
        rw [hxy]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hF0 r)
    intro r hr
    obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨r, hcond, hΔr, hle⟩ := hW Δ hΔ
    subst hΔr
    rw [hs₀abs]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hcond⟩
    have : r ≤ (Int.floor (c * D)).toNat := by omega
    omega
  -- the four-fold expansion
  set T := P.support ×ˢ (P.support ×ˢ (P.support ×ˢ P.support)) with hTdef
  have hexp : ∀ ξ : ℕ → ℂ, (∀ p, (starRingEnd ℂ) (ξ p) = ξ p) →
      ((‖Pev ξ‖ ^ 4 : ℝ) : ℂ) = ∑ t ∈ T, quadCoeff P t * multiplicativeState ξ (quadIndex t) :=
    fun ξ hξ => norm_eval_pow_four P hPne hξ
  have hNne : ∀ t ∈ T, quadIndex t ≠ 0 := by
    intro t ht
    simp only [hTdef, Finset.mem_product] at ht
    simp only [quadIndex]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hPne _ ht.1) (hPne _ ht.2.1))
      (hPne _ ht.2.2.1)) (hPne _ ht.2.2.2)
  -- the character sums over the progression
  let G : ℕ → ℂ := fun N => ∑ r ∈ R, quadraticCharacter (s₀ * (r : ℤ)) (N : ℤ) *
    ((Φ ((r : ℝ) / D) : ℝ) : ℂ)
  have hstep4 : ((∑ r ∈ R, F r : ℝ) : ℂ) = ∑ t ∈ T, quadCoeff P t * G (quadIndex t) := by
    push_cast
    simp only [F, Complex.ofReal_mul]
    have : ∀ r ∈ R, ((Φ ((r : ℝ) / D) : ℝ) : ℂ) * ((‖Pev (xiΔ (s₀ * r))‖ ^ 4 : ℝ) : ℂ) =
        ∑ t ∈ T, quadCoeff P t * (quadraticCharacter (s₀ * (r : ℤ)) (quadIndex t : ℤ) *
          ((Φ ((r : ℝ) / D) : ℝ) : ℂ)) := by
      intro r _
      rw [hexp _ (fun p => conj_quadraticCharacter_prime _ p), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [quadraticCharacter_eq_multiplicativeState _ (hNne t ht)]
      ring
    rw [Finset.sum_congr rfl (fun r hr => this r hr), Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [G]
    rw [Finset.mul_sum]
  -- `G` is the progression sum of the squarefree character average
  have hGt : ∀ N : ℕ, G N = ∑' r : ℕ, if 0 < r ∧ Squarefree r ∧ (r : ℤ) ≡ a [ZMOD Q] then
      quadraticCharacter (s₀ * (r : ℤ)) (N : ℤ) * ((Φ ((r : ℝ) / D) : ℝ) : ℂ) else 0 := by
    intro N
    rw [tsum_eq_sum (s := Finset.range (B' + 1))]
    · simp only [G, hRdef, Finset.sum_filter]
      rfl
    · intro r hr
      rw [Finset.mem_range, not_lt] at hr
      split_ifs
      · have hΦr : Φ ((r : ℝ) / D) = 0 := by
          by_contra hne
          have hle := hK _ hne
          have hKD : K * D < (r : ℝ) := by
            have h1 : (⌊K * D⌋₊ : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : ⌊K * D⌋₊ + 1 ≤ r)
            by_cases hKD0 : 0 ≤ K * D
            · have := Nat.lt_floor_add_one (K * D); linarith
            · have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
          rw [div_le_iff₀ hD0] at hle
          linarith
        rw [hΦr]; simp
      · rfl
  -- the main term
  set μ := primeModelMeasure squarefreeZeroMass S η hnu hη with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  set Y : ℝ := ∫ ϖ, ‖Pev (decodePrimeState ϖ)‖ ^ 4 ∂μ with hYdef
  have hEN : ∀ N : ℕ, N ≠ 0 →
      squarefreePrimeExpectation Q.primeFactors N.primeFactors (progressionState Q s₀ a)
        (fun xi => multiplicativeState xi N) =
      ∫ ϖ, multiplicativeState (decodePrimeState ϖ) N ∂μ := by
    intro N _
    unfold squarefreePrimeExpectation
    rw [hQdef, classModulus_primeFactors_eq f, ← hSdef]
    rw [finitePrimeExpectation_congr_eta _ S (progressionState (classModulus f) s₀ a) η ?_]
    · have hnuEq : (fun p : ℕ => 1 / ((p : ℝ) + 1)) = squarefreeZeroMass := by
        funext p; unfold squarefreeZeroMass; rw [one_div]
      rw [hnuEq]
      exact (integral_primeModelMeasure_eq_finitePrimeExpectation squarefreeZeroMass S η hnu hη
        N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) _
        (fun ξ ξ' h => multiplicativeState_congr_of_primeFactors N ξ ξ' h)).symm
    · intro p hp
      rw [hSdef] at hp
      have hpQ : p ∣ classModulus f := by
        have hp' : p ∈ (classModulus f).primeFactors := by
          rw [classModulus_primeFactors_eq f]; exact hp
        exact Nat.dvd_of_mem_primeFactors hp'
      simp only [progressionState, hηdef, fixedClassState, ite_eq_left hpQ, ite_eq_left hp]
  have hmain : ∑ t ∈ T, quadCoeff P t *
        ((d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) *
          squarefreePrimeExpectation Q.primeFactors (quadIndex t).primeFactors
            (progressionState Q s₀ a) (fun xi => multiplicativeState xi (quadIndex t))) =
      (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) * (Y : ℂ) := by
    have h1 : ∑ t ∈ T, quadCoeff P t *
          ((d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) *
            squarefreePrimeExpectation Q.primeFactors (quadIndex t).primeFactors
              (progressionState Q s₀ a) (fun xi => multiplicativeState xi (quadIndex t))) =
        (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) *
          ∑ t ∈ T, quadCoeff P t * ∫ ϖ, multiplicativeState (decodePrimeState ϖ)
              (quadIndex t) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hEN _ (hNne t ht)]
      ring
    rw [h1]
    congr 1
    have h2 : ∑ t ∈ T, quadCoeff P t * ∫ ϖ, multiplicativeState (decodePrimeState ϖ)
        (quadIndex t) ∂μ =
        ∫ ϖ, ∑ t ∈ T, quadCoeff P t * multiplicativeState (decodePrimeState ϖ)
            (quadIndex t) ∂μ := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun t _ => (integral_const_mul _ _).symm
      · intro t _
        exact (integrable_multiplicativeState_decode (quadIndex t)).const_mul _
    rw [h2, hYdef, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ϖ => ?_)
    exact (hexp _ (conj_decodePrimeState ϖ)).symm
  have hY : Y ≤ Ch ^ 4 * L ^ 6 := by
    have hn := hCh X σ hX3 hσ
    unfold modelNorm at hn
    have hY0 : 0 ≤ ∫ ϖ, ‖Pev (decodePrimeState ϖ)‖ ^ (4 : ℝ) ∂μ :=
      integral_nonneg fun _ => by positivity
    have hYeq : Y = ∫ ϖ, ‖Pev (decodePrimeState ϖ)‖ ^ (4 : ℝ) ∂μ := by
      rw [hYdef]
      refine integral_congr_ae (ae_of_all _ fun ϖ => ?_)
      simp only
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hYeq]
    have hb : 0 ≤ Ch * Real.log X ^ (3 / 2 : ℝ) := by positivity
    have hle := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul hY0, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at hle
    calc _ ≤ (Ch * Real.log X ^ (3 / 2 : ℝ)) ^ (4 : ℝ) := hle
      _ = Ch ^ 4 * Real.log X ^ 6 := by
          rw [Real.mul_rpow hCh0.le (by positivity), ← Real.rpow_mul hlogX0]
          norm_num
      _ ≤ Ch ^ 4 * L ^ 6 := by gcongr
  -- the error term
  have hDhalf : D ^ (1 / 2 : ℝ) * X ^ 5 ≤ D := by
    rw [hXrpow, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_add hD0]
    calc D ^ (1 / 2 + 1 / 256 * ((5 : ℕ) : ℝ) : ℝ) ≤ D ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = D := Real.rpow_one D
  have herr : ∀ t ∈ T,
      ‖G (quadIndex t) - (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) *
          squarefreePrimeExpectation Q.primeFactors (quadIndex t).primeFactors
            (progressionState Q s₀ a) (fun xi => multiplicativeState xi (quadIndex t))‖ ≤
        C1 * D ^ (1 / 2 : ℝ) * X * (2 * L) := by
    intro t ht
    have hN1 : 1 ≤ quadIndex t := Nat.one_le_iff_ne_zero.mpr (hNne t ht)
    have h := hC1 s₀ a D (quadIndex t) hs ha h4 hD1 hN1
    rw [← hGt] at h
    simp only [hTdef, Finset.mem_product] at ht
    have hb : ∀ n ∈ P.support, (n : ℝ) < X := fun n hn => (hPsupp n hn).2
    have hN : (quadIndex t : ℝ) ≤ X ^ 4 := by
      simp only [quadIndex]
      push_cast
      have := hb _ ht.1; have := hb _ ht.2.1; have := hb _ ht.2.2.1; have := hb _ ht.2.2.2
      have h0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
      calc (t.1 : ℝ) * t.2.1 * t.2.2.1 * t.2.2.2 ≤ X * X * X * X := by
            gcongr
        _ = X ^ 4 := by ring
    have hN0 : (0 : ℝ) < quadIndex t := by exact_mod_cast hN1
    have hq : (quadIndex t : ℝ) ^ (1 / 4 : ℝ) ≤ X := by
      calc (quadIndex t : ℝ) ^ (1 / 4 : ℝ) ≤ (X ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hN0.le hN (by norm_num)
        _ = X := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have hlg : Real.sqrt (Real.log (2 * quadIndex t)) ≤ 2 * L := by
      have hl1 : Real.log (2 * quadIndex t) ≤ 2 * L := by
        calc Real.log (2 * quadIndex t) ≤ Real.log (2 * X ^ 4) :=
              Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + 4 * Real.log X := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
          _ ≤ 1 + 4 * (L / 256) := by
              rw [hlogX]
              have := Real.log_two_lt_d9
              linarith
          _ ≤ 2 * L := by linarith
      have hl0 : 0 ≤ Real.log (2 * quadIndex t) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ quadIndex t := by exact_mod_cast hN1
          linarith)
      calc Real.sqrt (Real.log (2 * quadIndex t)) ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt hl1
        _ ≤ 2 * L := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
    calc _ ≤ C1 * D ^ (1 / 2 : ℝ) * (quadIndex t : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log (2 * quadIndex t)) := h
      _ ≤ C1 * D ^ (1 / 2 : ℝ) * X * (2 * L) := by gcongr
  have hcoef : ∀ t, ‖quadCoeff P t‖ ≤ B0 ^ 4 := by
    intro t
    simp only [quadCoeff, norm_mul, Complex.norm_conj]
    have := hPb t.1; have := hPb t.2.1; have := hPb t.2.2.1; have := hPb t.2.2.2
    calc ‖P t.1‖ * ‖P t.2.1‖ * ‖P t.2.2.1‖ * ‖P t.2.2.2‖ ≤ B0 * B0 * B0 * B0 := by gcongr
      _ = B0 ^ 4 := by ring
  have hTcard : (T.card : ℝ) ≤ X ^ 4 := by
    have hTc : T.card = P.support.card ^ 4 := by
      rw [hTdef, Finset.card_product, Finset.card_product, Finset.card_product]; ring
    rw [hTc, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 4
  -- assembly
  set Mt : ℕ → ℂ := fun N => (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) *
    squarefreePrimeExpectation Q.primeFactors N.primeFactors (progressionState Q s₀ a)
      (fun xi => multiplicativeState xi N) with hMt
  have hsplit : ∑ t ∈ T, quadCoeff P t * G (quadIndex t) =
      ∑ t ∈ T, quadCoeff P t * Mt (quadIndex t) +
        ∑ t ∈ T, quadCoeff P t * (G (quadIndex t) - Mt (quadIndex t)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hErrSum : ‖∑ t ∈ T, quadCoeff P t * (G (quadIndex t) - Mt (quadIndex t))‖ ≤
      2 * B0 ^ 4 * C1 * D * L ^ 6 := by
    calc _ ≤ ∑ t ∈ T, ‖quadCoeff P t * (G (quadIndex t) - Mt (quadIndex t))‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ T, B0 ^ 4 * (C1 * D ^ (1 / 2 : ℝ) * X * (2 * L)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul]
          exact mul_le_mul (hcoef t) (herr t ht) (norm_nonneg _) (by positivity)
      _ = T.card * (B0 ^ 4 * (C1 * D ^ (1 / 2 : ℝ) * X * (2 * L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X ^ 4 * (B0 ^ 4 * (C1 * D ^ (1 / 2 : ℝ) * X * (2 * L))) := by
          gcongr
      _ = 2 * B0 ^ 4 * C1 * (D ^ (1 / 2 : ℝ) * X ^ 5) * L := by ring
      _ ≤ 2 * B0 ^ 4 * C1 * D * L := by gcongr
      _ ≤ 2 * B0 ^ 4 * C1 * D * L ^ 6 := by
          have : L ≤ L ^ 6 := le_self_pow₀ hL1 (by norm_num)
          gcongr
  have hmainRe : (∑ t ∈ T,
      quadCoeff P t * Mt (quadIndex t)).re ≤ |d| * |I| * Ch ^ 4 * D * L ^ 6 := by
    rw [show ∑ t ∈ T, quadCoeff P t * Mt (quadIndex t) =
        (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) * (Y : ℂ) from hmain]
    have : (d : ℂ) * (D : ℂ) * ((I : ℝ) : ℂ) * (Y : ℂ) =
        ((d * D * I * Y : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
    calc d * D * I * Y ≤ |d| * D * |I| * Y := by
          have h1 : d * D * I * Y ≤ |d * D * I * Y| := le_abs_self _
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hD0, abs_of_nonneg hY0] at h1
          exact h1
      _ ≤ |d| * D * |I| * (Ch ^ 4 * L ^ 6) := by gcongr
      _ = |d| * |I| * Ch ^ 4 * D * L ^ 6 := by ring
  calc ∑ Δ ∈ fixedWeightedClass f s₀ a D c,
        Φ (|(Δ : ℝ)| / D) * (fullSquareCharacterValue f S η D j Δ) ^ 2
      ≤ ∑ Δ ∈ fixedWeightedClass f s₀ a D c, Φ (|(Δ : ℝ)| / D) * ‖Pev (xiΔ Δ)‖ ^ 4 :=
        Finset.sum_le_sum fun Δ _ => mul_le_mul_of_nonneg_left (hstep1 Δ) (hΦnn _)
    _ ≤ ∑ r ∈ R, F r := hstep3
    _ = (∑ t ∈ T, quadCoeff P t * G (quadIndex t)).re := by
        rw [← hstep4, Complex.ofReal_re]
    _ ≤ (∑ t ∈ T, quadCoeff P t * Mt (quadIndex t)).re +
          ‖∑ t ∈ T, quadCoeff P t * (G (quadIndex t) - Mt (quadIndex t))‖ := by
        rw [hsplit, Complex.add_re]
        gcongr
        exact Complex.re_le_norm _
    _ ≤ |d| * |I| * Ch ^ 4 * D * L ^ 6 + 2 * B0 ^ 4 * C1 * D * L ^ 6 :=
        add_le_add hmainRe hErrSum
    _ = (|d| * |I| * Ch ^ 4 + 2 * B0 ^ 4 * C1) * D * L ^ 6 := by ring

/-! ### The shifted contour identity -/

/-- **Exact shifted finite-contour identity.** Fix a newform `f` and an admissible class
`(s₀, a)` (states `η = fixedClassState f s₀ a` on `S = S_f`). For `δ > 0`, `σ = 1/2 + δ`,
`X > 1`, a finite set `H` of good primes (primes outside `S_f`) containing every good prime at
most `X`, and every prime state `ξ` with `ξ_p ∈ {-1, 0, 1}` on `H`,
`P_X(σ) L_H(σ)_E^{1/2} - 1 = (1/2π) ∫_ℝ 𝒦_X(-δ/2 + it) (L_H°(σ) / L_H°(σ - δ/2 + it))_E^{1/2} dt`,
where the `E`-half power of the ratio is the ratio of the `E`-half powers. -/
theorem shifted_finite_contour_identity (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (s₀ a : ℤ) (δ X : ℝ) (hδ : 0 < δ) (hX : 1 < X)
    (H : Finset ℕ) (hH : ∀ p ∈ H, Nat.Prime p ∧ p ∉ badPrimes f)
    (hHX : ∀ p : ℕ, Nat.Prime p → p ∉ badPrimes f → (p : ℝ) ≤ X → p ∈ H)
    (xi : ℕ → ℂ) (hxi : ∀ p ∈ H, xi p ∈ ({-1, 0, 1} : Set ℂ)) :
    finitePolynomialEval
          (halfReciprocalPolynomial f (badPrimes f) (fixedClassState f s₀ a) (1 / 2 + δ) X)
          (multiplicativeState xi) *
        finiteEulerHalf f (badPrimes f) H (fixedClassState f s₀ a) xi (((1 / 2 + δ : ℝ)) : ℂ) -
      1 =
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, cutoffKernel X (-((δ : ℂ) / 2) + (t : ℂ) * Complex.I) *
        (eulerHalfPower f H xi (((1 / 2 + δ : ℝ)) : ℂ) /
          eulerHalfPower f H xi
            ((((1 / 2 + δ : ℝ)) : ℂ) - (δ : ℂ) / 2 + (t : ℂ) * Complex.I)) := by
  set σ : ℝ := 1 / 2 + δ with hσdef
  set η := fixedClassState f s₀ a with hη
  set S := badPrimes f with hSdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  have hS : ∀ q ∈ S, q.Prime := fun _ => f.prime_of_mem_badPrimes
  have hxi' : ∀ p ∈ H, ‖xi p‖ ≤ 1 := fun p hp => norm_le_one_of_mem_states (hxi p hp)
  have hXH : ∀ p ∈ goodPrimePrefix S X, p ∈ H := by
    intro p hp
    unfold goodPrimePrefix at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hpX⟩, hpp, hpS⟩ := hp
    refine hHX p hpp hpS ?_
    have hX0 : 0 ≤ X := by linarith
    exact le_trans (by exact_mod_cast hpX) (Nat.floor_le hX0)
  have heta : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ) := fun p hp =>
    fixedClassState_mem_neg_one_zero_one f s₀ a hp
  have hanchor := sqrt_fixedReciprocal_mul_fixedEulerHalf hRP f S hS η heta hσ
  -- the right-hand side
  set c : ℝ := -(δ / 2) with hcdef
  have hc : c < 0 := by rw [hcdef]; linarith
  have hσc : 0 < σ + c := by rw [hσdef, hcdef]; linarith
  have hneg := neg_contour_integral_eq hRP f hS hH xi hxi' hX hc hσc
  have hint : (fun t : ℝ => cutoffKernel X (-((δ : ℂ) / 2) + (t : ℂ) * Complex.I) *
      (eulerHalfPower f H xi ((σ : ℝ) : ℂ) /
        eulerHalfPower f H xi (((σ : ℝ) : ℂ) - (δ : ℂ) / 2 + (t : ℂ) * Complex.I))) =
      fun t : ℝ => eulerHalfPower f H xi ((σ : ℝ) : ℂ) *
        (cutoffKernel X ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (-(1 / 2 : ℂ) *
            goodEulerLog f H xi ((σ : ℂ) + (c : ℂ) + (t : ℂ) * Complex.I))) := by
    funext t
    have hc' : (c : ℂ) = -((δ : ℂ) / 2) := by rw [hcdef]; push_cast; ring
    have hsc : ((σ : ℝ) : ℂ) - (δ : ℂ) / 2 + (t : ℂ) * Complex.I =
        (σ : ℂ) + (c : ℂ) + (t : ℂ) * Complex.I := by rw [hc']; ring
    rw [hsc, hc', eulerHalfPower, eulerHalfPower, div_eq_mul_inv (Complex.exp _) (Complex.exp _),
      ← Complex.exp_neg, neg_mul]
    ring
  rw [hint, integral_const_mul]
  have hR : (1 / (2 * (Real.pi : ℂ))) * (eulerHalfPower f H xi ((σ : ℝ) : ℂ) *
      ∫ t : ℝ, cutoffKernel X ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (-(1 / 2 : ℂ) *
            goodEulerLog f H xi ((σ : ℂ) + (c : ℂ) + (t : ℂ) * Complex.I))) =
      eulerHalfPower f H xi ((σ : ℝ) : ℂ) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, cutoffKernel X ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (-(1 / 2 : ℂ) *
            goodEulerLog f H xi ((σ : ℂ) + (c : ℂ) + (t : ℂ) * Complex.I))) := by
    push_cast; ring
  rw [hR, hneg]
  have hone : eulerHalfPower f H xi ((σ : ℝ) : ℂ) *
      Complex.exp (-(1 / 2 : ℂ) * goodEulerLog f H xi (σ : ℂ)) = 1 := by
    rw [eulerHalfPower, ← Complex.exp_add]
    simp
  -- the left-hand side
  rw [finitePolynomialEval_halfReciprocalPolynomial, finiteEulerHalf]
  have hsum : ∑ n ∈ halfIndex X, ((Real.sqrt (fixedReciprocal f S η σ) : ℝ) : ℂ) *
        halfReciprocalCoeff f S n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) * multiplicativeState xi n =
      ((Real.sqrt (fixedReciprocal f S η σ) : ℝ) : ℂ) *
        ∑ n ∈ halfIndex X, contourCoeff f S H xi n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnX : (n : ℝ) < X := (Finset.mem_filter.mp hn).2
    rw [← halfReciprocalCoeff_mul_multiplicativeState_eq f hXH xi hnX]
    ring
  rw [hsum]
  linear_combination
    (∑ n ∈ halfIndex X, contourCoeff f S H xi n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ((logCutoff (Real.log n / Real.log X) : ℝ) : ℂ)) *
      eulerHalfPower f H xi ((σ : ℝ) : ℂ) * hanchor + hone

end AnalyticRankExpDecay

end
