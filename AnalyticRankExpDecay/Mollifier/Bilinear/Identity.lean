module

public import AnalyticRankExpDecay.Mollifier.Defs

import AnalyticRankExpDecay.Mollifier.AveragingWeight
import AnalyticRankExpDecay.Mollifier.Bilinear.Expansion
import AnalyticRankExpDecay.Mollifier.Expectations
import AnalyticRankExpDecay.Mollifier.NonzeroFrequencies
import AnalyticRankExpDecay.Mollifier.PoissonSeminorm
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The bilinear finite-mollifier identity

For two admissible pairs `(kᵢ, Hᵢ)` (`TransferAdmissible`), the discrete average over odd `r` of
`Φ(r/D) K_{1,r} T_r(H₁) conj (K_{2,r} T_r(H₂))` equals `(D/2) ∫ Φ(t) 𝔼_int[K₁ T(t,·;H₁)
conj (K₂ T(t,·;H₂))] dt` up to `≪ 𝓔(D,U,N,ε) 𝓜(H₁) 𝓜(H₂)`. The proof expands both sides bilinearly
(`bilinear_expand`), applies the odd Poisson formula to the sum over `r` for each modulus
`v n₁ n₂`, identifies the zero frequency with the expectation side through Fourier inversion in the
averaging variable (`zero_mode_integral`, `averagingFourier_decay`), and bounds the nonzero
frequencies by `norm_transferNonzero_le`, integrated against the oscillatory weight.

## Main results

* `transfer_bilinear`: the bilinear finite-mollifier identity.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set

open scoped ComplexConjugate

open MeasureTheory

/-! ## The expectation side -/

private lemma integerPrimeExpectation_sum {ι : Type*} (S P : Finset ℕ) (η : ℕ → ℂ)
    (s : Finset ι) (f : ι → (ℕ → ℂ) → ℂ) :
    integerPrimeExpectation S P η (fun ξ => ∑ i ∈ s, f i ξ) =
      ∑ i ∈ s, integerPrimeExpectation S P η (f i) := by
  unfold integerPrimeExpectation finitePrimeExpectation
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma integerPrimeExpectation_const_mul (S P : Finset ℕ) (η : ℕ → ℂ) (c : ℂ)
    (f : (ℕ → ℂ) → ℂ) :
    integerPrimeExpectation S P η (fun ξ => c * f ξ) = c * integerPrimeExpectation S P η f := by
  unfold integerPrimeExpectation finitePrimeExpectation
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]

private lemma integerPrimeExpectation_congr (P : Finset ℕ) {A B : (ℕ → ℂ) → ℂ}
    (h : ∀ s, A (finitePrimeExtension ∅ (fun _ => 0) P s) =
      B (finitePrimeExtension ∅ (fun _ => 0) P s)) :
    integerPrimeExpectation ∅ P (fun _ => 0) A = integerPrimeExpectation ∅ P (fun _ => 0) B := by
  unfold integerPrimeExpectation finitePrimeExpectation
  exact Finset.sum_congr rfl (fun s _ => by rw [h s])

/-- A nonzero product coefficient comes from a factorization `v = u₁ u₂` in the supports. -/
private lemma mollifierProduct_ne_zero {k₁ k₂ : ℕ →₀ ℂ} {v : ℕ}
    (h : mollifierProductCoefficients k₁ k₂ v ≠ 0) :
    ∃ u1 ∈ k₁.support, ∃ u2 ∈ k₂.support, u1 * u2 = v := by
  classical
  by_contra hne
  push Not at hne
  apply h
  unfold mollifierProductCoefficients
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun u1 hu1 => Finset.sum_eq_zero (fun u2 hu2 => ?_))
  split_ifs
  · rw [Finsupp.single_apply, ite_eq_right (hne u1 hu1 u2 hu2)]
  · rfl

/-- The zero mode's arithmetic factor equals the integer-law expectation of the monomial. -/
private lemma gauss_zero_eq_expectation (P : Finset ℕ) {m : ℕ}
    (hm : Odd m)
    (hP : ∀ p ∈ m.primeFactors, p ∈ P) :
    integerPrimeExpectation ∅ P (fun _ => 0) (fun ξ => multiplicativeState ξ m) =
      quadraticGauss 0 m / (m : ℂ) := by
  rw [integerPrimeExpectation_multiplicativeState ∅ P _ m hm (fun p _ => Finset.notMem_empty p) hP,
    quadraticGauss_zero_eq m hm]
  split_ifs with hsq
  · have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
    have hq := Nat.totient_eq_mul_prod_factors m
    have hc : ((m.totient : ℚ) : ℂ) =
        (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℂ) := by
      rw [hq]
    push_cast at hc
    rw [hc]
    field_simp
  · simp

/-- The primes `p ≤ max U (2N)`. -/
private noncomputable def primeSet (U N : ℝ) : Finset ℕ :=
  (Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime

private lemma mem_primeSet {U N : ℝ} {p : ℕ} (hp : p.Prime) (h : (p : ℝ) ≤ max U (2 * N)) :
    p ∈ primeSet U N := by
  unfold primeSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor h), hp⟩

/-- The expectation side, expanded. -/
private lemma integerPrimeExpectation_bilinear_expand (g : HolomorphicNewform) {U : ℝ} (N : ℝ)
    (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (h₁ h₂ : ℕ → ℂ) (T₁ T₂ : (ℕ → ℂ) → ℂ)
    (hT₁ : ∀ ξ, T₁ ξ = ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        (if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff g n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(1 / 2 : ℂ)) * h₁ n else 0))
    (hT₂ : ∀ ξ, T₂ ξ = ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
        (if Nat.Coprime n (badProduct g) then
          ((normalizedHeckeCoeff g n : ℝ) : ℂ) * multiplicativeState ξ n *
            (n : ℂ) ^ (-(1 / 2 : ℂ)) * h₂ n else 0)) :
    integerPrimeExpectation ∅ (primeSet U N) (fun _ => 0)
        (fun ξ => finitePolynomialEval k₁ (multiplicativeState ξ) * T₁ ξ *
          conj (finitePolynomialEval k₂ (multiplicativeState ξ) * T₂ ξ)) =
      ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
        ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
            (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
          (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
              h₁ n1 * conj (h₂ n2) / (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
            (quadraticGauss 0 (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) := by
  classical
  rw [integerPrimeExpectation_congr (primeSet U N) (B := fun ξ =>
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        (((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) *
            h₁ n1 * conj (h₂ n2) / (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)) *
          multiplicativeState ξ (v * n1 * n2))]
  swap
  · intro s
    simp only [hT₁, hT₂]
    exact bilinear_expand g N k₁ k₂ hk₁ hk₂ _
      (fun n _ => multiplicativeState_conj _ (finitePrimeExtension_conj _ s) n)
      (fun a b ha hb => multiplicativeState_mul _ ha.ne' hb.ne') h₁ h₂
  rw [integerPrimeExpectation_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [integerPrimeExpectation_const_mul]
  by_cases hw : mollifierProductCoefficients k₁ k₂ v = 0
  · rw [hw, zero_mul, zero_mul]
  congr 1
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mollifierProduct_ne_zero hw
  rw [integerPrimeExpectation_sum]
  refine Finset.sum_congr rfl (fun n1 hn1 => ?_)
  rw [integerPrimeExpectation_sum]
  refine Finset.sum_congr rfl (fun n2 hn2 => ?_)
  rw [integerPrimeExpectation_const_mul]
  congr 1
  obtain ⟨hn2I, hc⟩ := Finset.mem_filter.mp hn2
  have hn1p : 0 < n1 := (Finset.mem_Icc.mp hn1).1
  have hn2p : 0 < n2 := (Finset.mem_Icc.mp hn2I).1
  have hc1 : Nat.Coprime n1 (badProduct g) := Nat.Coprime.coprime_mul_right hc
  have hc2 : Nat.Coprime n2 (badProduct g) := Nat.Coprime.coprime_mul_left hc
  obtain ⟨h1p, h1U, h1c⟩ := hk₁ u1 hu1
  obtain ⟨h2p, h2U, h2c⟩ := hk₂ u2 hu2
  have hodd : Odd (u1 * u2 * n1 * n2) :=
    (((odd_of_coprime_badProduct h1c).mul (odd_of_coprime_badProduct h2c)).mul
      (odd_of_coprime_badProduct hc1)).mul (odd_of_coprime_badProduct hc2)
  apply gauss_zero_eq_expectation _ hodd
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ u1 * u2 * n1 * n2 := Nat.dvd_of_mem_primeFactors hp
  have hNn (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊2 * N⌋₊) : (n : ℝ) ≤ max U (2 * N) := by
    have h := (Finset.mem_Icc.mp hn).2
    have hN : 0 ≤ 2 * N := by
      by_contra hneg
      have : ⌊2 * N⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := (Finset.mem_Icc.mp hn).1
      omega
    exact (Nat.cast_le.mpr h |>.trans (Nat.floor_le hN)).trans (le_max_right _ _)
  apply mem_primeSet hpp
  rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h4
  · rcases (Nat.Prime.dvd_mul hpp).mp h with h | h3
    · rcases (Nat.Prime.dvd_mul hpp).mp h with h1 | h2
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd h1p h1)).trans (h1U.trans (le_max_left _ _))
      · exact (Nat.cast_le.mpr (Nat.le_of_dvd h2p h2)).trans (h2U.trans (le_max_left _ _))
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd hn1p h3)).trans (hNn n1 hn1)
  · exact (Nat.cast_le.mpr (Nat.le_of_dvd hn2p h4)).trans (hNn n2 hn2I)

/-! ## One frequency product -/

/-- The oscillatory averaging weight `Φ(t) e^{2π i t η}`. -/
private noncomputable def oscWeight (Φ : ℝ → ℝ) (η : ℝ) (t : ℝ) : ℂ :=
  ((Φ t : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (η : ℂ))

private lemma oscWeight_contDiff {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (η : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (oscWeight Φ η) := by
  unfold oscWeight
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.comp hΦ).mul
    (Complex.contDiff_exp.comp ((contDiff_const.mul hc).mul contDiff_const))

private lemma oscWeight_support {Φ : ℝ → ℝ} (hΦc : HasCompactSupport Φ) (η : ℝ) :
    HasCompactSupport (oscWeight Φ η) := by
  unfold oscWeight
  exact (hΦc.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)).mul_right

/-- `Φ(r/D)` vanishes off a finite set of integers `r`. -/
lemma exists_finset_weight_eq_zero {Φ : ℝ → ℝ} (hΦc : HasCompactSupport Φ) {D : ℝ}
    (hD : 0 < D) :
    ∃ F : Finset ℤ, ∀ r : ℤ, r ∉ F → Φ ((r : ℝ) / D) = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hΦc.isCompact.isBounded
  refine ⟨Finset.Icc (-⌈R * D⌉) ⌈R * D⌉, fun r hr => ?_⟩
  by_contra h
  have hmem : (r : ℝ) / D ∈ tsupport Φ := subset_tsupport _ h
  have h1 := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hD,
    div_le_iff₀ hD] at h1
  apply hr
  rw [Finset.mem_Icc]
  have hc := Int.le_ceil (R * D)
  have h2 : ((-⌈R * D⌉ : ℤ) : ℝ) ≤ r := by
    push_cast
    linarith [neg_abs_le (r : ℝ)]
  have h3 : (r : ℝ) ≤ ((⌈R * D⌉ : ℤ) : ℝ) := by linarith [le_abs_self (r : ℝ)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- The nonzero-frequency series of the odd Poisson formula for the weight `F` at modulus `m`. -/
private noncomputable def nonzeroSeries (D : ℝ) (m : ℕ) (F : ℝ → ℂ) : ℂ :=
  ∑' k : ℤ, (if k = 0 then 0 else
    ((-1 : ℂ) ^ k * quadraticGauss k m / (m : ℂ)) *
      quadraticPoissonTransform F ((k : ℝ) * D / (2 * (m : ℝ))))

/-- The identity for one frequency product. -/
private lemma frequencyProduct_identity {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    {G₁ G₂ : ℝ → ℂ}
    (hG₁ : ∀ t : ℝ, G₁ t = ∫ ξ,
        f₁ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)))
    (hG₂ : ∀ t : ℝ, G₂ t = ∫ ξ,
        f₂ ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ) {D : ℝ} (hD : 0 < D)
    (m : ℕ) (hm : Odd m) :
    Integrable (fun p : ℝ × ℝ => f₁ p.1 * conj (f₂ p.2) *
        (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2)))) ∧
    ∫ p : ℝ × ℝ, f₁ p.1 * conj (f₂ p.2) *
        (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2))) =
      (∑' r : ℤ, if Odd r then quadraticCharacter (8 * r) (m : ℤ) *
          (((Φ ((r : ℝ) / D) : ℝ) : ℂ) * (G₁ ((r : ℝ) / D) * conj (G₂ ((r : ℝ) / D)))) else 0) -
        ((D / 2 : ℝ) : ℂ) * (quadraticGauss 0 m / (m : ℂ)) *
          ∫ t, ((Φ t : ℝ) : ℂ) * (G₁ t * conj (G₂ t)) := by
  classical
  obtain ⟨R, hR⟩ := exists_finset_weight_eq_zero hΦc hD
  set φ : ℝ → ℂ := fun t => ((Φ t : ℝ) : ℂ) with hφ
  have hφc : Continuous φ := Complex.continuous_ofReal.comp hΦ.continuous
  have hφs : HasCompactSupport φ := hΦc.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
  set c : ℤ → ℂ := fun r => if Odd r then quadraticCharacter (8 * r) (m : ℤ) * φ ((r : ℝ) / D)
    else 0 with hcdef
  set K : ℝ → ℝ × ℝ → ℂ := fun τ p => f₁ p.1 * conj (f₂ p.2) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) with hKdef
  set Z : ℝ × ℝ → ℂ := fun p => f₁ p.1 * conj (f₂ p.2) *
    ∫ t, φ t * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))
    with hZdef
  -- pointwise
  have hpt : ∀ p : ℝ × ℝ, f₁ p.1 * conj (f₂ p.2) *
      (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2))) =
      ∑ r ∈ R, c r * K ((r : ℝ) / D) p -
        ((D / 2 : ℝ) : ℂ) * (quadraticGauss 0 m / (m : ℂ)) * Z p := by
    intro p
    unfold nonzeroSeries
    rw [oddPoisson_nonzero_frequencies m hm hD _ (oscWeight_contDiff hΦ _)
        (oscWeight_support hΦc _),
      quadraticPoissonTransform_zero]
    rw [tsum_eq_sum (s := R)]
    · simp only [hcdef, hKdef, hZdef, oscWeight, hφ]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs <;> ring
      · ring
    · intro r hr
      simp [oscWeight, hR r hr]
  have hKi : ∀ τ, Integrable (K τ) := fun τ => integrable_prod_kernel hf₁ hf₂ τ
  have hZi : Integrable Z := by
    refine (hf₁.mul_prod (integrable_conj hf₂)).mul_bdd (c := ∫ t, ‖φ t‖) ?_
      (Filter.Eventually.of_forall (fun p => ?_))
    · have hcont : Continuous (fun η : ℝ => ∫ t, φ t *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (η : ℂ))) := by
        have := continuous_arithmeticFourier φ hφc hφs
        have heq : (fun η : ℝ => ∫ t, φ t *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (η : ℂ))) =
            fun η => arithmeticFourier φ (-η) := by
          funext η
          unfold arithmeticFourier
          congr 1; funext t; congr 2; push_cast; ring
        rw [heq]
        exact this.comp continuous_neg
      exact (hcont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; funext t
      rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((t * (p.1 - p.2) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I, mul_one]
  have hsumi : Integrable (fun p => ∑ r ∈ R, c r * K ((r : ℝ) / D) p) :=
    integrable_finsetSum _ (fun r _ => (hKi _).const_mul _)
  have hint : Integrable (fun p : ℝ × ℝ => f₁ p.1 * conj (f₂ p.2) *
      (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2)))) := by
    rw [show (fun p : ℝ × ℝ => f₁ p.1 * conj (f₂ p.2) *
      (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2)))) = fun p =>
        ∑ r ∈ R, c r * K ((r : ℝ) / D) p - ((D / 2 : ℝ) : ℂ) * (quadraticGauss 0 m / (m : ℂ)) * Z p
      from funext hpt]
    exact hsumi.sub (hZi.const_mul _)
  refine ⟨hint, ?_⟩
  rw [show (fun p : ℝ × ℝ => f₁ p.1 * conj (f₂ p.2) *
      (((D / 2 : ℝ) : ℂ) * nonzeroSeries D m (oscWeight Φ (p.1 - p.2)))) = fun p =>
        ∑ r ∈ R, c r * K ((r : ℝ) / D) p - ((D / 2 : ℝ) : ℂ) * (quadraticGauss 0 m / (m : ℂ)) * Z p
      from funext hpt]
  rw [integral_sub hsumi (hZi.const_mul _), integral_finsetSum _ (fun r _ => (hKi _).const_mul _),
    integral_const_mul]
  congr 1
  · rw [tsum_eq_sum (s := R)]
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [integral_const_mul, hKdef]
      simp only
      rw [prod_inversion, ← hG₁, ← hG₂, hcdef]
      simp only
      split_ifs <;> ring
    · intro r hr
      simp [hR r hr]
  · congr 1
    rw [hZdef]
    simp only
    rw [zero_mode_integral hf₁ hf₂ hφi]
    congr 1; funext t
    rw [← hG₁, ← hG₂]

/-! ## The three sides -/

/-- The coefficient `λ_g(n₁) λ_g(n₂) / √(n₁ n₂)`. -/
private noncomputable def pairCoeff (g : HolomorphicNewform) (n1 n2 : ℕ) : ℂ :=
  ((normalizedHeckeCoeff g n1 * normalizedHeckeCoeff g n2 : ℝ) : ℂ) /
    (((Real.sqrt ((n1 : ℝ) * n2) : ℝ)) : ℂ)

/-- One transfer term, expanded. -/
private lemma transferTerm_bilinear_expand (g : HolomorphicNewform) {U : ℝ} (D N : ℝ)
    (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (H₁ H₂ : ℝ → ℝ → ℂ) (r : ℤ) :
    transferMollifier k₁ r * transferNumerator g D N H₁ r *
        conj (transferMollifier k₂ r * transferNumerator g D N H₂ r) =
      ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
        ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
            (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
          pairCoeff g n1 n2 * (H₁ ((r : ℝ) / D) n1 * conj (H₂ ((r : ℝ) / D) n2)) *
            quadraticCharacter (8 * r) ((v * n1 * n2 : ℕ) : ℤ) := by
  classical
  set χ : ℕ → ℂ := fun u => if 0 < u then quadraticCharacter (8 * r) (u : ℤ) else 0 with hχ
  have hT (H : ℝ → ℝ → ℂ) : transferNumerator g D N H r = ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      (if Nat.Coprime n (badProduct g) then
        ((normalizedHeckeCoeff g n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
          H ((r : ℝ) / D) n else 0) := by
    unfold transferNumerator
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [hχ]
    simp only [ite_eq_left hn0]
  rw [hT, hT, show transferMollifier k₁ r = finitePolynomialEval k₁ χ from rfl,
    show transferMollifier k₂ r = finitePolynomialEval k₂ χ from rfl]
  rw [bilinear_expand g N k₁ k₂ hk₁ hk₂ χ
    (fun n hn => by rw [hχ]; simp only [ite_eq_left hn]; exact quadraticCharacter_conj _ _)
    (fun a b ha hb => by
      rw [hχ]; simp only [ite_eq_left (Nat.mul_pos ha hb), ite_eq_left ha, ite_eq_left hb]
      exact quadraticCharacter_natCast_mul _ ha.ne' hb.ne')]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun n1 hn1 => ?_)
  refine Finset.sum_congr rfl (fun n2 hn2 => ?_)
  have hvp : 0 < v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
  have hn1p : 0 < n1 := (Finset.mem_Icc.mp hn1).1
  have hn2p : 0 < n2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1
  rw [hχ]
  simp only [ite_eq_left (Nat.mul_pos (Nat.mul_pos hvp hn1p) hn2p)]
  unfold pairCoeff
  ring

/-- The transfer side, regrouped by frequency products. -/
private lemma transferSide_eq_sum (g : HolomorphicNewform) {U : ℝ} {D : ℝ} (hD : 0 < D) (N : ℝ)
    (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (H₁ H₂ : ℝ → ℝ → ℂ) {Φ : ℝ → ℝ} (hΦc : HasCompactSupport Φ) :
    (∑' r : ℤ, if Odd r then
        ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
          (transferMollifier k₁ r * transferNumerator g D N H₁ r *
            (starRingEnd ℂ) (transferMollifier k₂ r * transferNumerator g D N H₂ r))
      else 0) =
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        pairCoeff g n1 n2 *
          ∑' r : ℤ, (if Odd r then quadraticCharacter (8 * r) ((v * n1 * n2 : ℕ) : ℤ) *
            (((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              (H₁ ((r : ℝ) / D) n1 * conj (H₂ ((r : ℝ) / D) n2))) else 0) := by
  classical
  obtain ⟨R, hR⟩ := exists_finset_weight_eq_zero hΦc hD
  set V := (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd
  set A := Finset.Icc 1 ⌊2 * N⌋₊
  set B : ℕ → Finset ℕ := fun n1 => A.filter (fun n2 => Nat.Coprime (n1 * n2) (badProduct g))
  set w := mollifierProductCoefficients k₁ k₂
  set o : ℤ → ℂ := fun r => if Odd r then 1 else 0
  set T : ℤ → ℕ → ℕ → ℕ → ℂ := fun r v n1 n2 => o r * w v * pairCoeff g n1 n2 *
    (quadraticCharacter (8 * r) ((v * n1 * n2 : ℕ) : ℤ) *
      (((Φ ((r : ℝ) / D) : ℝ) : ℂ) * (H₁ ((r : ℝ) / D) n1 * conj (H₂ ((r : ℝ) / D) n2))))
  have hl : ∀ r : ℤ, (if Odd r then
        ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
          (transferMollifier k₁ r * transferNumerator g D N H₁ r *
            (starRingEnd ℂ) (transferMollifier k₂ r * transferNumerator g D N H₂ r))
      else 0) = ∑ v ∈ V, ∑ n1 ∈ A, ∑ n2 ∈ B n1, T r v n1 n2 := by
    intro r
    rw [transferTerm_bilinear_expand g D N k₁ k₂ hk₁ hk₂ H₁ H₂ r]
    simp only [Finset.mul_sum]
    by_cases ho : Odd r
    · simp only [ite_eq_left ho, T, o]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl
        (fun n1 _ => Finset.sum_congr rfl (fun n2 _ => ?_)))
      ring
    · simp [ho, T, o]
  rw [tsum_eq_sum (s := R) (fun r hr => by rw [hR r hr]; simp)]
  simp_rw [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n1 _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n2 _ => ?_)
  rw [tsum_eq_sum (s := R) (fun r hr => by rw [hR r hr]; simp), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [T, o]
  split_ifs <;> ring

/-- The expectation side, regrouped by frequency products. -/
private lemma expectationSide_eq_sum (g : HolomorphicNewform) {U : ℝ} (D N : ℝ)
    (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (H₁ H₂ : ℝ → ℝ → ℂ) (hc₁ : ∀ x, Continuous (fun t => H₁ t x))
    (hc₂ : ∀ x, Continuous (fun t => H₂ t x)) {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦc : HasCompactSupport Φ) :
    ((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime) (fun _ => 0)
            (fun ξ =>
              finitePolynomialEval k₁ (multiplicativeState ξ) * modelNumerator g N t H₁ ξ *
                (starRingEnd ℂ)
                  (finitePolynomialEval k₂ (multiplicativeState ξ) * modelNumerator g N t H₂ ξ)) =
    ∑ v ∈ (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd, mollifierProductCoefficients k₁ k₂ v *
      ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n2 ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter
          (fun n2 => Nat.Coprime (n1 * n2) (badProduct g)),
        pairCoeff g n1 n2 * (((D / 2 : ℝ) : ℂ) *
          (quadraticGauss 0 (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ)) *
            ∫ t, ((Φ t : ℝ) : ℂ) * (H₁ t n1 * conj (H₂ t n2))) := by
  classical
  set V := (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd
  set A := Finset.Icc 1 ⌊2 * N⌋₊
  set B : ℕ → Finset ℕ := fun n1 => A.filter (fun n2 => Nat.Coprime (n1 * n2) (badProduct g))
  set w := mollifierProductCoefficients k₁ k₂
  set gfun : ℕ → ℕ → ℝ → ℂ := fun n1 n2 t => ((Φ t : ℝ) : ℂ) * (H₁ t n1 * conj (H₂ t n2))
  have hgi : ∀ n1 n2, Integrable (gfun n1 n2) := by
    intro n1 n2
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hΦ).mul ((hc₁ _).mul
        (Complex.continuous_conj.comp (hc₂ _)))
    · exact (hΦc.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)).mul_right
  set c : ℕ → ℕ → ℕ → ℂ := fun v n1 n2 => w v * pairCoeff g n1 n2 *
    (quadraticGauss 0 (v * n1 * n2) / ((v * n1 * n2 : ℕ) : ℂ))
  have hpt : ∀ t : ℝ, ((Φ t : ℝ) : ℂ) *
      integerPrimeExpectation ∅ ((Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime)
        (fun _ => 0) (fun ξ =>
          finitePolynomialEval k₁ (multiplicativeState ξ) * modelNumerator g N t H₁ ξ *
            (starRingEnd ℂ)
              (finitePolynomialEval k₂ (multiplicativeState ξ) * modelNumerator g N t H₂ ξ)) =
      ∑ v ∈ V, ∑ n1 ∈ A, ∑ n2 ∈ B n1, c v n1 n2 * gfun n1 n2 t := by
    intro t
    rw [show ((Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime) = primeSet U N from rfl,
      integerPrimeExpectation_bilinear_expand g N k₁ k₂ hk₁ hk₂ (fun n => H₁ t n) (fun n => H₂ t n)
        (fun ξ => modelNumerator g N t H₁ ξ) (fun ξ => modelNumerator g N t H₂ ξ)
        (fun ξ => rfl) (fun ξ => rfl)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl
      (fun n1 _ => Finset.sum_congr rfl (fun n2 _ => ?_)))
    simp only [c, gfun, pairCoeff]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun n1 _ =>
    integrable_finsetSum _ (fun n2 _ => (hgi n1 n2).const_mul _))), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [integral_finsetSum _ (fun n1 _ =>
    integrable_finsetSum _ (fun n2 _ => (hgi n1 n2).const_mul _)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n1 _ => ?_)
  rw [integral_finsetSum _ (fun n2 _ => (hgi n1 n2).const_mul _), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n2 _ => ?_)
  rw [integral_const_mul]
  simp only [c, gfun]
  ring

/-- The bilinear identity with an exact error term. -/
private lemma transfer_bilinear_eq_add_error (g : HolomorphicNewform) {I : Set ℝ}
    {U N D : ℝ} (hD : 0 < D) (k₁ k₂ : ℕ →₀ ℂ)
    (hk₁ : ∀ u ∈ k₁.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    (hk₂ : ∀ u ∈ k₂.support, 0 < u ∧ (u : ℝ) ≤ U ∧ Nat.Coprime u (badProduct g))
    {H₁ H₂ : ℝ → ℝ → ℂ} (hH₁ : AdmissibleWeight I N H₁) (hH₂ : AdmissibleWeight I N H₂)
    (inv₁ : ∀ t x : ℝ, H₁ t x =
      ∫ ξ : ℝ, averagingFourier H₁ ξ x * Complex.exp (2 * Real.pi * Complex.I * t * ξ))
    (inv₂ : ∀ t x : ℝ, H₂ t x =
      ∫ ξ : ℝ, averagingFourier H₂ ξ x * Complex.exp (2 * Real.pi * Complex.I * t * ξ))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ) :
    (∑' r : ℤ, if Odd r then
        ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
          (transferMollifier k₁ r * transferNumerator g D N H₁ r *
            (starRingEnd ℂ) (transferMollifier k₂ r * transferNumerator g D N H₂ r))
      else 0) -
      ((D / 2 : ℝ) : ℂ) *
        ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
          integerPrimeExpectation ∅
            ((Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime) (fun _ => 0)
            (fun ξ =>
              finitePolynomialEval k₁ (multiplicativeState ξ) * modelNumerator g N t H₁ ξ *
                (starRingEnd ℂ)
                  (finitePolynomialEval k₂ (multiplicativeState ξ) * modelNumerator g N t H₂ ξ)) =
    ∫ p : ℝ × ℝ, transferNonzero g D U N (mollifierProductCoefficients k₁ k₂)
      (fun x => averagingFourier H₁ p.1 x) (fun x => averagingFourier H₂ p.2 x)
      (oscWeight Φ (p.1 - p.2)) := by
  classical
  set V := (Finset.Icc 1 ⌊U ^ 2⌋₊).filter Odd
  set A := Finset.Icc 1 ⌊2 * N⌋₊
  set B : ℕ → Finset ℕ := fun n1 => A.filter (fun n2 => Nat.Coprime (n1 * n2) (badProduct g))
  set w := mollifierProductCoefficients k₁ k₂
  set L : ℕ → ℕ → ℕ → ℝ × ℝ → ℂ := fun v n1 n2 p =>
    averagingFourier H₁ p.1 n1 * conj (averagingFourier H₂ p.2 n2) *
      (((D / 2 : ℝ) : ℂ) * nonzeroSeries D (v * n1 * n2) (oscWeight Φ (p.1 - p.2)))
  have hodd : ∀ v ∈ V, ∀ n1 ∈ A, ∀ n2 ∈ B n1, Odd (v * n1 * n2) := by
    intro v hv n1 _ n2 hn2
    rw [mul_assoc]
    exact (Finset.mem_filter.mp hv).2.mul
      (odd_of_coprime_badProduct (Finset.mem_filter.mp hn2).2)
  have hTI := fun (v : ℕ) (hv : v ∈ V) (n1 : ℕ) (hn1 : n1 ∈ A) (n2 : ℕ) (hn2 : n2 ∈ B n1) =>
    frequencyProduct_identity (f₁ := fun ξ => averagingFourier H₁ ξ (n1 : ℝ))
    (f₂ := fun ξ => averagingFourier H₂ ξ (n2 : ℝ)) (hH₁.fourier_integrable n1)
    (hH₂.fourier_integrable n2) (G₁ := fun t => H₁ t (n1 : ℝ)) (G₂ := fun t => H₂ t (n2 : ℝ))
    (fun t => inv₁ t n1) (fun t => inv₂ t n2) hΦ hΦc hD (v * n1 * n2) (hodd v hv n1 hn1 n2 hn2)
  have hB : ∀ p : ℝ × ℝ, transferNonzero g D U N w
      (fun x => averagingFourier H₁ p.1 x) (fun x => averagingFourier H₂ p.2 x)
      (oscWeight Φ (p.1 - p.2)) =
      ∑ v ∈ V, ∑ n1 ∈ A, ∑ n2 ∈ B n1, w v * (pairCoeff g n1 n2 * L v n1 n2 p) := by
    intro p
    unfold transferNonzero
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl
      (fun n1 _ => Finset.sum_congr rfl (fun n2 _ => ?_)))
    simp only [L, pairCoeff, nonzeroSeries]
    ring
  rw [transferSide_eq_sum g hD N k₁ k₂ hk₁ hk₂ H₁ H₂ hΦc,
    expectationSide_eq_sum g D N k₁ k₂ hk₁ hk₂ H₁ H₂ (fun x => (hH₁.slice_contDiff x).continuous)
      (fun x => (hH₂.slice_contDiff x).continuous) hΦ.continuous hΦc]
  simp_rw [hB]
  rw [integral_finsetSum _ (fun v hv => integrable_finsetSum _ (fun n1 hn1 =>
    integrable_finsetSum _ (fun n2 hn2 => ((hTI v hv n1 hn1 n2 hn2).1.const_mul _).const_mul _))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [integral_finsetSum _ (fun n1 hn1 =>
    integrable_finsetSum _ (fun n2 hn2 => ((hTI v hv n1 hn1 n2 hn2).1.const_mul _).const_mul _)),
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n1 hn1 => ?_)
  rw [integral_finsetSum _ (fun n2 hn2 => ((hTI v hv n1 hn1 n2 hn2).1.const_mul _).const_mul _),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n2 hn2 => ?_)
  rw [integral_const_mul, integral_const_mul]
  rw [(hTI v hv n1 hn1 n2 hn2).2]
  ring

/-! ## The error integral -/

private lemma one_add_abs_sub_pow_mul_zpow_le (p1 p2 : ℝ) :
    (1 + |p1 - p2|) ^ 16 * (1 + |p1|) ^ (-(32 : ℤ)) * (1 + |p2|) ^ (-(32 : ℤ)) ≤
      ((1 + |p1|) ^ 16)⁻¹ * ((1 + |p2|) ^ 16)⁻¹ := by
  set x1 := 1 + |p1|
  set x2 := 1 + |p2|
  have hx1 : 0 < x1 := by positivity
  have hx2 : 0 < x2 := by positivity
  have hdiff : 1 + |p1 - p2| ≤ x1 * x2 := by
    have := abs_sub p1 p2
    nlinarith [abs_nonneg p1, abs_nonneg p2]
  have hpow : (1 + |p1 - p2|) ^ 16 ≤ x1 ^ 16 * x2 ^ 16 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdiff 16
  simp only [zpow_neg]
  calc (1 + |p1 - p2|) ^ 16 * (x1 ^ 32)⁻¹ * (x2 ^ 32)⁻¹
      ≤ x1 ^ 16 * x2 ^ 16 * (x1 ^ 32)⁻¹ * (x2 ^ 32)⁻¹ := by gcongr
    _ = (x1 ^ 16)⁻¹ * (x2 ^ 16)⁻¹ := by field_simp

private lemma mul_le_abs_mul_of_le {Kn a b c E A B Cc : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hE : 0 ≤ E) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ Cc) :
    Kn * a * b * c * E ≤ |Kn| * A * B * Cc * E := by
  have e1 : Kn * a * b * c * E ≤ |Kn| * a * b * c * E := by
    have : 0 ≤ a * b * c * E := by positivity
    have h := mul_le_mul_of_nonneg_right (le_abs_self Kn) this
    linarith [show Kn * a * b * c * E = Kn * (a * b * c * E) by ring,
      show |Kn| * a * b * c * E = |Kn| * (a * b * c * E) by ring]
  have h1 : a * b ≤ A * B := mul_le_mul ha hb hb0 (ha0.trans ha)
  have hAB : 0 ≤ A * B := mul_nonneg (ha0.trans ha) (hb0.trans hb)
  have h2 : a * b * c ≤ A * B * Cc := mul_le_mul h1 hc hc0 hAB
  have h3 : |Kn| * (a * b * c) ≤ |Kn| * (A * B * Cc) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h3 hE
  refine e1.trans ?_
  linarith [show |Kn| * a * b * c * E = |Kn| * (a * b * c) * E by ring,
    show |Kn| * A * B * Cc * E = |Kn| * (A * B * Cc) * E by ring]

/-- The integrable weight `(1 + |x|)^{-16}`. -/
private noncomputable def weight16 (x : ℝ) : ℝ := ((1 + |x|) ^ 16)⁻¹

private lemma weight16_integrable : Integrable weight16 := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 16) (by simp)
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [weight16, Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- The error integral is bounded by the decay of the two Fourier transforms against the growth of
the oscillatory weight. -/
private lemma norm_integral_error_le {Kn Cosc C87 M₁ M₂ E : ℝ} (hCosc : 0 ≤ Cosc)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE : 0 ≤ E) {B : ℝ × ℝ → ℂ} {a b c : ℝ × ℝ → ℝ}
    (hB : ∀ p, ‖B p‖ ≤ Kn * a p * b p * c p * E)
    (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ p, 0 ≤ b p) (hc0 : ∀ p, 0 ≤ c p)
    (ha : ∀ p : ℝ × ℝ, a p ≤ Cosc * (1 + |p.1 - p.2|) ^ 16)
    (hb : ∀ p : ℝ × ℝ, b p ≤ C87 * M₁ * (1 + |p.1|) ^ (-(32 : ℤ)))
    (hc : ∀ p : ℝ × ℝ, c p ≤ C87 * M₂ * (1 + |p.2|) ^ (-(32 : ℤ))) :
    ‖∫ p, B p‖ ≤ |Kn| * Cosc * C87 ^ 2 * (∫ x, weight16 x) ^ 2 * E * M₁ * M₂ := by
  set G : ℝ × ℝ → ℝ := fun p => (|Kn| * Cosc * C87 ^ 2 * M₁ * M₂ * E) *
    (weight16 p.1 * weight16 p.2) with hG
  have hGi : Integrable G := (weight16_integrable.mul_prod weight16_integrable).const_mul _
  have hbound : ∀ p, ‖B p‖ ≤ G p := by
    intro p
    have hw := one_add_abs_sub_pow_mul_zpow_le p.1 p.2
    calc ‖B p‖ ≤ Kn * a p * b p * c p * E := hB p
      _ ≤ |Kn| * (Cosc * (1 + |p.1 - p.2|) ^ 16) * (C87 * M₁ * (1 + |p.1|) ^ (-(32 : ℤ))) *
          (C87 * M₂ * (1 + |p.2|) ^ (-(32 : ℤ))) * E :=
          mul_le_abs_mul_of_le (ha0 p) (hb0 p) (hc0 p) hE (ha p) (hb p) (hc p)
      _ = (|Kn| * Cosc * C87 ^ 2 * M₁ * M₂ * E) *
          ((1 + |p.1 - p.2|) ^ 16 * (1 + |p.1|) ^ (-(32 : ℤ)) * (1 + |p.2|) ^ (-(32 : ℤ))) := by
          ring
      _ ≤ G p := by
          simp only [hG, weight16]
          have : 0 ≤ |Kn| * Cosc * C87 ^ 2 * M₁ * M₂ * E := by positivity
          exact mul_le_mul_of_nonneg_left hw this
  have hGint : ∫ p, G p = (|Kn| * Cosc * C87 ^ 2 * M₁ * M₂ * E) * (∫ x, weight16 x) ^ 2 := by
    simp only [hG]
    rw [integral_const_mul]
    congr 1
    rw [Measure.volume_eq_prod, integral_prod_mul (μ := volume) (ν := volume) weight16 weight16,
      sq]
  calc ‖∫ p, B p‖ ≤ ∫ p, ‖B p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, G p := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        hGi (Filter.Eventually.of_forall hbound)
    _ = _ := by rw [hGint]; ring

/-- **Bilinear finite-mollifier identity.** Fix a newform `g`, `C > 0`, a set `I` and a smooth
weight `Φ` with compact support in `I`. There is a constant `K` (depending only on
`g, C, I, Φ`) such that whenever `𝖠_{g,C,I}(D,U,N,ε; k_i, H_i)` holds for `i = 1, 2`,
`∑_{r odd} Φ(r/D) K_{1,r} T_r(H₁) conj (K_{2,r} T_r(H₂))` differs from
`(D/2) ∫ Φ(t) 𝔼_int[K₁(ξ) T(t,ξ;H₁) conj (K₂(ξ) T(t,ξ;H₂))] dt` by at most
`K · 𝓔(D,U,N,ε) · 𝓜(H₁) · 𝓜(H₂)`.

The expectation `𝔼_int` is `integerPrimeExpectation` with no fixed primes (`S = ∅`) over the
finite prime set `P` of all primes `≤ max U (2N)`, which contains every coordinate on which
the integrand depends. `K_i(ξ) = 𝒫(k_i, ξ)` is `finitePolynomialEval k_i (multiplicativeState ξ)`.
The sum over odd `r ∈ ℤ` is a `tsum` with finitely many nonzero terms. -/
theorem transfer_bilinear (hRP : RamanujanPetersson) (g : HolomorphicNewform) (C : ℝ) (I : Set ℝ)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦc : HasCompactSupport Φ) :
    ∃ K : ℝ, ∀ (D U N ε : ℝ) (k₁ k₂ : ℕ →₀ ℂ) (H₁ H₂ : ℝ → ℝ → ℂ),
      TransferAdmissible g C I D U N ε k₁ H₁ → TransferAdmissible g C I D U N ε k₂ H₂ →
      ‖(∑' r : ℤ, if Odd r then
            ((Φ ((r : ℝ) / D) : ℝ) : ℂ) *
              (transferMollifier k₁ r * transferNumerator g D N H₁ r *
                (starRingEnd ℂ) (transferMollifier k₂ r * transferNumerator g D N H₂ r))
          else 0) -
        ((D / 2 : ℝ) : ℂ) *
          ∫ t : ℝ, ((Φ t : ℝ) : ℂ) *
            integerPrimeExpectation ∅
              ((Finset.range (⌊max U (2 * N)⌋₊ + 1)).filter Nat.Prime) (fun _ => 0)
              (fun ξ =>
                finitePolynomialEval k₁ (multiplicativeState ξ) * modelNumerator g N t H₁ ξ *
                  (starRingEnd ℂ)
                    (finitePolynomialEval k₂ (multiplicativeState ξ) *
                      modelNumerator g N t H₂ ξ))‖ ≤
        K * transferError D U N ε * transferSeminorm H₁ * transferSeminorm H₂ := by
  classical
  by_cases hIC : IsCompact I ∧ 0 < C
  swap
  · exact ⟨0, fun D U N ε k₁ k₂ H₁ H₂ h₁ _ => absurd ⟨h₁.1, h₁.2.2.1⟩ hIC⟩
  obtain ⟨hI, hC0⟩ := hIC
  obtain ⟨C87, hC87, h87⟩ := averagingFourier_decay I hI
  have hΦcs : ContDiff ℝ (⊤ : ℕ∞) (fun t => ((Φ t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hΦ
  have hΦcc : HasCompactSupport (fun t => ((Φ t : ℝ) : ℂ)) :=
    hΦc.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)
  obtain ⟨Cosc, hCosc, hosc⟩ := Mollifier.poissonSeminorm_modulated_le hΦcs hΦcc
  replace hCosc := hCosc.le
  obtain ⟨Kn, hKn⟩ := norm_transferNonzero_le hRP g C hC0
  refine ⟨|Kn| * Cosc * C87 ^ 2 * (∫ x, weight16 x) ^ 2, ?_⟩
  intro D U N ε k₁ k₂ H₁ H₂ h₁ h₂
  obtain ⟨_, _, _, hD16, hU1, hN1, hUD, hND, hUN, hε0, hε, hεD, hk₁s, hk₁b, hH₁s, hH₁v, hH₁b⟩ :=
    h₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk₂s, hk₂b, hH₂s, hH₂v, hH₂b⟩ := h₂
  have hD : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD16
  have aw₁ : AdmissibleWeight I N H₁ := ⟨hI, hH₁s, hH₁v, hH₁b⟩
  have aw₂ : AdmissibleWeight I N H₂ := ⟨hI, hH₂s, hH₂v, hH₂b⟩
  obtain ⟨inv₁, dec₁⟩ := h87 H₁ hH₁s aw₁.eq_zero_of_not_mem hH₁b
  obtain ⟨inv₂, dec₂⟩ := h87 H₂ hH₂s aw₂.eq_zero_of_not_mem hH₂b
  rw [transfer_bilinear_eq_add_error g hD k₁ k₂ hk₁s hk₂s aw₁ aw₂ inv₁ inv₂ hΦ hΦc]
  have hlogD : 0 < Real.log D := by
    have := Real.log_le_log (Real.exp_pos 16) hD16
    rw [Real.log_exp] at this
    linarith
  have hE : 0 ≤ transferError D U N ε := by
    unfold transferError
    have : 0 ≤ U * N := by nlinarith
    positivity
  have hM : ∀ H : ℝ → ℝ → ℂ, 0 ≤ transferSeminorm H := fun H => Real.sSup_nonneg (by
    rintro a ⟨_, _, _, _, _, _, rfl⟩; exact norm_nonneg _)
  have hnum : ∀ h : ℝ → ℂ, 0 ≤ numeratorSeminorm h := fun h => Real.sSup_nonneg (by
    rintro x ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)
  have hpois : ∀ F : ℝ → ℂ, 0 ≤ poissonSeminorm F := fun F => Real.sSup_nonneg (by
    rintro x ⟨_, _, _, rfl⟩; positivity)
  have key := norm_integral_error_le (Kn := Kn) hCosc (hM H₁) (hM H₂) hE
    (B := fun p : ℝ × ℝ => transferNonzero g D U N (mollifierProductCoefficients k₁ k₂)
      (fun x => averagingFourier H₁ p.1 x) (fun x => averagingFourier H₂ p.2 x)
      (oscWeight Φ (p.1 - p.2)))
    (a := fun p => poissonSeminorm (oscWeight Φ (p.1 - p.2)))
    (b := fun p => numeratorSeminorm (fun x => averagingFourier H₁ p.1 x))
    (c := fun p => numeratorSeminorm (fun x => averagingFourier H₂ p.2 x))
    (fun p => hKn D U N ε hD16 hU1 hN1 hUD hND hUN hε0 hε hεD k₁ k₂ hk₁s hk₂s hk₁b hk₂b
      (fun x => averagingFourier H₁ p.1 x) (fun x => averagingFourier H₂ p.2 x)
      (oscWeight Φ (p.1 - p.2)) (aw₁.fourier_contDiff p.1) (aw₁.fourier_vanish p.1)
      (aw₂.fourier_contDiff p.2) (aw₂.fourier_vanish p.2) (oscWeight_contDiff hΦ _)
      (oscWeight_support hΦc _))
    (fun p => hpois _) (fun p => hnum _) (fun p => hnum _)
    (fun p => hosc (p.1 - p.2)) (fun p => dec₁ p.1) (fun p => dec₂ p.2)
  exact key

end AnalyticRankExpDecay

end
