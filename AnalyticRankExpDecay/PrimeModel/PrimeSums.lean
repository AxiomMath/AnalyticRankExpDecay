module

public import AnalyticRankExpDecay.Mollifier.Defs


import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.NumberTheory.Mertens.First
import AnalyticRankExpDecay.NumberTheory.Primes.ChebyshevPoisson
import AnalyticRankExpDecay.PrimeModel.Norms
import Aesop.Main
import Mathlib.Tactic.Lemma

/-!
# Prime sums and finite expectations in the prime model

The prime model `ℙ_{ν,S,η}` is the product over the primes of the laws on `{-1, 0, 1}` given by
`ν` (at `p ∉ S`) and the point masses at the prescribed states `η_p` (at `p ∈ S`). A function
of finitely many coordinates therefore has the same integral as the finite expectation
`𝔼_{ν,S,η;P}`. The file also proves the elementary prime-sum estimates used in the model section
(Mertens' first theorem in the form `∑_{p ≤ x} log p / p = log x + O(1)`, and a weighted version
by partial summation), and the positivity of the real local factors `Q_{f,p}(ξ p^{-s})`. Sums over
primes `p ≤ x` are sums over `(Finset.Iic ⌊x⌋₊).filter Nat.Prime`.

## Main results

* `integral_primeModelMeasure_eq_finitePrimeExpectation`: finite expectations agree with the
  product model.
* `log_prime_harmonic_sub_log_le`: `|∑_{p ≤ x} log p / p - log x| ≤ C` for `x ≥ 2`.
* `prime_sum_weighted_sub_integral_le`: `∑_{x < p ≤ z} g(log p / A) / p` is
  `∫ g(u)/u du + O(B + V)`.
* `reciprocalLocalPolynomial_eval_pos`: `Q_{f,p}(ξ p^{-s})` is a positive real for real `s > 0`
  and `ξ ∈ {-1, 0, 1}`.

## References

* F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. 78 (1874),
  46–62.
-/

@[expose] public section

open MeasureTheory

namespace AnalyticRankExpDecay

/-! ### Finite expectations in the product model -/

private lemma natCast_encodePrimeState_sub_one {z : ℂ} (hz : z ∈ ({-1, 0, 1} : Set ℂ)) :
    (((encodePrimeState z : Fin 3) : ℕ) : ℂ) - 1 = z := by
  rcases hz with rfl | rfl | rfl
  · simp [encodePrimeState]
  · simp [encodePrimeState]
  · have h1 : (1 : ℂ) ≠ -1 := by norm_num
    simp [encodePrimeState, h1]; norm_num

private lemma primeStateMeasure_singleton (nu : ℕ → ℝ) (p : ℕ) (j : Fin 3) :
    primeStateMeasure nu p {j} = ENNReal.ofReal (primeStateLaw nu p j) := by
  fin_cases j <;> simp [primeStateMeasure, Fin.sum_univ_three, Measure.dirac_apply']

/-- Finite expectations agree with the product model: let `ν` have `ν_p ∈ [0,1]` at the primes
`p ∉ S`, let the prescribed states `η_p` on `S` lie in `{-1,0,1}`, and let `A` be a function of
the states depending only on the coordinates in a finite set `P` of primes. Then
`∫ A(ξ_ω) dℙ_{ν,S,η}(ω) = 𝔼_{ν,S,η;P}[A]`. This covers `ν = ν^int` and `ν = ν^sf`. -/
theorem integral_primeModelMeasure_eq_finitePrimeExpectation (nu : ℕ → ℝ) (S : Finset ℕ)
    (eta : ℕ → ℂ) (hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : (ℕ → ℂ) → ℂ) (hA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → A ξ = A ξ') :
    ∫ ω, A (decodePrimeState ω) ∂(primeModelMeasure nu S eta hnu heta) =
      finitePrimeExpectation nu S eta P A := by
  have hprob := isProbabilityMeasure_primeModelCoordinate nu S eta hnu
  set μ := primeModelCoordinate nu S eta with hμ
  change ∫ ω, A (decodePrimeState ω) ∂(Measure.infinitePi μ) = _
  set Q : Finset ℕ := P \ S with hQ
  set G : ((i : Q) → Fin 3) → ℂ := fun y => A (finitePrimeExtension S eta P y) with hG
  -- Step 1
  have hae : ∀ᵐ ω ∂(Measure.infinitePi μ), A (decodePrimeState ω) = G (Q.restrict ω) := by
    have h1 : ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ p ∈ S, ω p = encodePrimeState (eta p) := by
      rw [Filter.eventually_all_finset]
      intro p hp
      have hm : AEMeasurable (fun ω : ℕ → Fin 3 => ω p) (Measure.infinitePi μ) :=
        (measurable_pi_apply p).aemeasurable
      refine ae_of_ae_map (p := fun x => x = encodePrimeState (eta p)) hm ?_
      rw [Measure.infinitePi_map_eval]
      simp only [hμ, primeModelCoordinate, hp, ite_true]
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [h1] with ω hω
    apply hA
    intro p hp
    simp only [finitePrimeExtension, decodePrimeState]
    by_cases hpQ : p ∈ P \ S
    · rw [dite_eq_left hpQ]; rfl
    · rw [dite_eq_right hpQ]
      have hpS : p ∈ S := by
        by_contra h; exact hpQ (Finset.mem_sdiff.2 ⟨hp, h⟩)
      rw [ite_eq_left hpS, hω p hpS]
      exact natCast_encodePrimeState_sub_one (heta p hpS)
  rw [integral_congr_ae hae]
  -- Step 2
  have hmr : Measurable (Q.restrict : (ℕ → Fin 3) → ((i : Q) → Fin 3)) := by fun_prop
  have hGm : Measurable G := measurable_of_countable G
  rw [← integral_map hmr.aemeasurable hGm.aestronglyMeasurable, Measure.infinitePi_map_restrict]
  rw [integral_fintype (hf := Integrable.of_finite)]
  unfold finitePrimeExpectation
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.real_smul, mul_comm]
  congr 1
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hiS : (i : ℕ) ∉ S := (Finset.mem_sdiff.1 i.2).2
  have hip : (i : ℕ).Prime := hP i (Finset.mem_sdiff.1 i.2).1
  simp only [hμ, primeModelCoordinate, hiS, hip, ite_false, ite_true]
  rw [primeStateMeasure_singleton, ENNReal.toReal_ofReal]
  obtain ⟨h0, h1⟩ := hnu i hip hiS
  generalize y i = j
  fin_cases j <;> simp [primeStateLaw] <;> linarith

/-! ### Prime sums -/

/-- The logarithmically weighted prime harmonic sum: there is an absolute `C > 0` such that
`|∑_{p ≤ x} (log p)/p - log x| ≤ C` for every real `x ≥ 2`. -/
theorem log_prime_harmonic_sub_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p) - Real.log x| ≤ C := by
  refine ⟨2, by norm_num, fun x hx => ?_⟩
  have h := AnalyticRankExpDecay.Mertens.abs_sum_log_div_sub_log_le_two hx
  rw [AnalyticRankExpDecay.Mertens.primeLogDivSum] at h
  rwa [filter_prime_Iic_eq_Ioc]

/-- Integrating an indicator of `[c, ∞)` over `[a, b]`, for `a < c ≤ b`. -/
private lemma integral_indicator_Ici {f : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b) :
    ∫ u in a..b, (Set.Ici c).indicator f u = ∫ u in c..b, f u := by
  rw [intervalIntegral.integral_of_le (hac.le.trans hcb), intervalIntegral.integral_of_le hcb,
    setIntegral_indicator measurableSet_Ici]
  have hset : Set.Ioc a b ∩ Set.Ici c = Set.Icc c b := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hset, integral_Icc_eq_integral_Ioc]

/-- Facts about a `C¹` function on `[a, b]`: derivative in the interior and integrability of
`deriv g` on `[a, b]`. -/
private lemma hasDerivAt_and_intervalIntegrable_deriv {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    (∀ u ∈ Set.Ioo a b, HasDerivAt g (deriv g u) u) ∧
      IntegrableOn (deriv g) (Set.Icc a b) := by
  have hdiff : DifferentiableOn ℝ g (Set.Icc a b) := hg.differentiableOn (by norm_num)
  have hD : ∀ u ∈ Set.Ioo a b, HasDerivAt g (deriv g u) u := fun u hu =>
    ((hdiff u (Set.Ioo_subset_Icc_self hu)).differentiableAt (Icc_mem_nhds hu.1 hu.2)).hasDerivAt
  refine ⟨hD, ?_⟩
  have hc : ContinuousOn (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hI : IntegrableOn (derivWithin g (Set.Icc a b)) (Set.Ioo a b) :=
    (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hI' : IntegrableOn (deriv g) (Set.Ioo a b) := by
    refine hI.congr_fun (fun u hu => ?_) measurableSet_Ioo
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
  exact (integrableOn_Icc_iff_integrableOn_Ioo).2 hI'

/-- Integration by parts against `log u - log a`. -/
private lemma integral_deriv_mul_log {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    ∫ u in a..b, deriv g u * (Real.log u - Real.log a) =
      g b * (Real.log b - Real.log a) - ∫ u in a..b, g u / u := by
  obtain ⟨hD, hI⟩ := hasDerivAt_and_intervalIntegrable_deriv hab hg
  have hpos : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu => lt_of_lt_of_le ha hu.1
  have hlogc : ContinuousOn (fun u => Real.log u - Real.log a) (Set.Icc a b) :=
    (Real.continuousOn_log.mono (fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact ne_of_gt (hpos u hu))).sub
      continuousOn_const
  have h1 : IntervalIntegrable (fun u => deriv g u * (Real.log u - Real.log a)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hI.mul_continuousOn hlogc isCompact_Icc
  have h2 : IntervalIntegrable (fun u => g u / u) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    exact hg.continuousOn.div continuousOn_id (fun u hu => ne_of_gt (hpos u hu))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (f := fun u => g u * (Real.log u - Real.log a))
    (f' := fun u => deriv g u * (Real.log u - Real.log a) + g u / u)
    (hg.continuousOn.mul hlogc) (fun u hu => by
      have hu0 : u ≠ 0 := ne_of_gt (hpos u (Set.Ioo_subset_Icc_self hu))
      convert (hD u hu).mul ((Real.hasDerivAt_log hu0).sub_const (Real.log a)) using 1
      rw [div_eq_mul_inv]) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hFTC
  simp only [sub_self, mul_zero, sub_zero] at hFTC
  linarith

/-- Weighted prime harmonic summation: there is an absolute constant `C` such that, for every
`A > 0`, `2 ≤ x < z` and every real `g` that is continuously differentiable on
`[log x / A, log z / A]` with `|g| ≤ B` there and `∫_{log x/A}^{log z/A} |g'| ≤ V`,
`|∑_{x < p ≤ z} g(log p / A)/p - ∫_{log x/A}^{log z/A} g(u)/u du| ≤ C (B + V)`. -/
theorem prime_sum_weighted_sub_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (A x z : ℝ) (g : ℝ → ℝ) (B V : ℝ), 0 < A → 2 ≤ x → x < z →
      ContDiffOn ℝ 1 g (Set.Icc (Real.log x / A) (Real.log z / A)) →
      (∀ u ∈ Set.Icc (Real.log x / A) (Real.log z / A), |g u| ≤ B) →
      (∫ u in (Real.log x / A)..(Real.log z / A), |deriv g u|) ≤ V →
      |(∑ p ∈ (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)),
          g (Real.log p / A) / p) -
        ∫ u in (Real.log x / A)..(Real.log z / A), g u / u| ≤ C * (B + V) := by
  obtain ⟨C₀, hC₀, hM⟩ := mertens_prime_harmonic
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro A x z g B V hA hx hxz hg hB hV
  set a := Real.log x / A with ha_def
  set b := Real.log z / A with hb_def
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have ha : 0 < a := div_pos hlogx hA
  have hab : a < b := div_lt_div_of_pos_right (Real.log_lt_log hx0 hxz) hA
  have hAa : A * a = Real.log x := by rw [ha_def]; field_simp
  have hAb : A * b = Real.log z := by rw [hb_def]; field_simp
  obtain ⟨hD, hI⟩ := hasDerivAt_and_intervalIntegrable_deriv hab hg
  have hIi : IntervalIntegrable (deriv g) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hI
  set P := (Finset.Iic ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ x < (p : ℝ)) with hP_def
  have hPmem : ∀ p ∈ P, a < Real.log p / A ∧ Real.log p / A ≤ b := by
    intro p hp
    simp only [hP_def, Finset.mem_filter, Finset.mem_Iic] at hp
    have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).1 hp.1
    have hp0 : (0 : ℝ) < p := by linarith [hp.2.2]
    exact ⟨div_lt_div_of_pos_right (Real.log_lt_log hx0 hp.2.2) hA,
      div_le_div_of_nonneg_right (Real.log_le_log hp0 hpz) hA.le⟩
  have hFTC : ∀ p ∈ P, g (Real.log p / A) = g b - ∫ u in (Real.log p / A)..b, deriv g u := by
    intro p hp
    obtain ⟨h1, h2⟩ := hPmem p hp
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
      (hg.continuousOn.mono (Set.Icc_subset_Icc h1.le le_rfl))
      (fun u hu => hD u ⟨lt_trans h1 hu.1, hu.2⟩)
      (hIi.mono_set (by
        rw [Set.uIcc_of_le h2, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc h1.le le_rfl))
    linarith
  have hIndInt : ∀ c : ℝ, IntervalIntegrable ((Set.Ici c).indicator (deriv g)) volume a b := by
    intro c
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hI.indicator measurableSet_Ici
  set F : ℝ → ℝ := fun u =>
    ∑ p ∈ P, (1 / (p : ℝ)) * (Set.Ici (Real.log p / A)).indicator (deriv g) u with hF
  have hFint : IntervalIntegrable F volume a b := by
    have h := IntervalIntegrable.sum P
      (f := fun p u => (1 / (p : ℝ)) * (Set.Ici (Real.log p / A)).indicator (deriv g) u)
      (fun p _ => (hIndInt _).const_mul _)
    convert h using 1
    funext u
    simp [hF, Finset.sum_apply]
  have hFval : ∫ u in a..b, F u =
      ∑ p ∈ P, (1 / (p : ℝ)) * ∫ u in (Real.log p / A)..b, deriv g u := by
    rw [hF, intervalIntegral.integral_finsetSum (fun p _ => (hIndInt _).const_mul _)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [intervalIntegral.integral_const_mul,
      integral_indicator_Ici (hPmem p hp).1 (hPmem p hp).2]
  have hSum : ∑ p ∈ P, g (Real.log p / A) / p =
      g b * (∑ p ∈ P, 1 / (p : ℝ)) - ∫ u in a..b, F u := by
    rw [hFval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hFTC p hp]; ring
  have hIBP := integral_deriv_mul_log ha hab hg
  have hpos : ∀ u ∈ Set.Icc a b, 0 < u := fun u hu => lt_of_lt_of_le ha hu.1
  have hlogc : ContinuousOn (fun u => Real.log u - Real.log a) (Set.Icc a b) :=
    (Real.continuousOn_log.mono (fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact ne_of_gt (hpos u hu))).sub
      continuousOn_const
  set G2 : ℝ → ℝ := fun u => deriv g u * (Real.log u - Real.log a) with hG2
  have hG2int : IntervalIntegrable G2 volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hI.mul_continuousOn hlogc isCompact_Icc
  set T : ℝ → ℝ := fun u => ∑ p ∈ P, if Real.log p / A ≤ u then 1 / (p : ℝ) else 0 with hT
  have hFT : ∀ u, F u - G2 u = deriv g u * (T u - (Real.log u - Real.log a)) := by
    intro u
    simp only [hF, hG2, hT, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : Real.log p / A ≤ u
    · simp [Set.indicator, Set.mem_Ici, h, mul_comm]
    · simp [Set.indicator, Set.mem_Ici, h]
  have hTb : T b = ∑ p ∈ P, 1 / (p : ℝ) :=
    Finset.sum_congr rfl fun p hp => ite_eq_left (hPmem p hp).2
  have hEbound : ∀ u ∈ Set.Icc a b, |T u - (Real.log u - Real.log a)| ≤ 2 * C₀ := by
    intro u hu
    set y := Real.exp (A * u) with hy
    have hxy : x ≤ y := by
      rw [hy, ← Real.exp_log hx0, ← hAa]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1 hA.le)
    have hyz : y ≤ z := by
      rw [hy, ← Real.exp_log (by linarith : (0 : ℝ) < z), ← hAb]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hA.le)
    have hy0 : 0 < y := Real.exp_pos _
    have hTu : T u = (∑ p ∈ (Finset.Iic ⌊y⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
        ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ) := by
      rw [eq_sub_iff_add_eq]
      have hsub : (Finset.Iic ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Iic ⌊y⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.2 (Nat.floor_le_floor hxy))
      rw [← Finset.sum_sdiff hsub]
      congr 1
      rw [hT]
      dsimp only
      rw [← Finset.sum_filter]
      apply Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [hP_def, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Iic]
      constructor
      · rintro ⟨⟨_, hpr, hxp⟩, hpu⟩
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hpy : (p : ℝ) ≤ y := by
          rw [hy, ← Real.log_le_iff_le_exp hp0]
          rw [div_le_iff₀ hA] at hpu; linarith
        refine ⟨⟨Nat.le_floor hpy, hpr⟩, fun h => ?_⟩
        have : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 h.1
        linarith
      · rintro ⟨⟨hpy, hpr⟩, hnot⟩
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).1 hpy
        have hxp : x < (p : ℝ) := by
          by_contra h
          exact hnot ⟨Nat.le_floor (not_lt.1 h), hpr⟩
        refine ⟨⟨Nat.le_floor (hpy'.trans hyz), hpr, hxp⟩, ?_⟩
        rw [div_le_iff₀ hA]
        have := Real.log_le_log hp0 hpy'
        rw [hy, Real.log_exp] at this
        linarith
    have hu0 : 0 < u := hpos u hu
    have hyy : Real.log (Real.log y) = Real.log A + Real.log u := by
      rw [hy, Real.log_exp, Real.log_mul hA.ne' hu0.ne']
    have hxx : Real.log (Real.log x) = Real.log A + Real.log a := by
      rw [← hAa, Real.log_mul hA.ne' ha.ne']
    have h1 := hM y (by linarith)
    have h2 := hM x hx
    rw [hTu]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdiff : (∑ p ∈ P, g (Real.log p / A) / p) - ∫ u in a..b, g u / u =
      g b * (T b - (Real.log b - Real.log a)) - ∫ u in a..b, (F u - G2 u) := by
    rw [intervalIntegral.integral_sub hFint hG2int, hSum, hTb]
    have : ∫ u in a..b, G2 u = g b * (Real.log b - Real.log a) - ∫ u in a..b, g u / u := hIBP
    rw [this]; ring
  rw [hdiff]
  have hB0 : |g b| ≤ B := hB b ⟨hab.le, le_rfl⟩
  have hterm1 : |g b * (T b - (Real.log b - Real.log a))| ≤ B * (2 * C₀) := by
    rw [abs_mul]
    exact mul_le_mul hB0 (hEbound b ⟨hab.le, le_rfl⟩) (abs_nonneg _) ((abs_nonneg _).trans hB0)
  have hterm2 : |∫ u in a..b, (F u - G2 u)| ≤ 2 * C₀ * V := by
    calc |∫ u in a..b, (F u - G2 u)| ≤ ∫ u in a..b, |F u - G2 u| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ u in a..b, 2 * C₀ * |deriv g u| := by
          apply intervalIntegral.integral_mono_on hab.le ((hFint.sub hG2int).abs)
            (hIi.abs.const_mul _)
          intro u hu
          rw [hFT, abs_mul, mul_comm (2 * C₀)]
          exact mul_le_mul_of_nonneg_left (hEbound u hu) (abs_nonneg _)
      _ = 2 * C₀ * ∫ u in a..b, |deriv g u| := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * C₀ * V := mul_le_mul_of_nonneg_left hV (by positivity)
  calc _ ≤ |g b * (T b - (Real.log b - Real.log a))| + |∫ u in a..b, (F u - G2 u)| :=
        abs_sub _ _
    _ ≤ B * (2 * C₀) + 2 * C₀ * V := add_le_add hterm1 hterm2
    _ = 2 * C₀ * (B + V) := by ring

/-! ### Positivity of the real local factors -/

/-- For a prime `p` with Satake parameters of modulus at most one, the reciprocal local
polynomial is a positive real number at any real argument of modulus `< 1`. (The polynomial has
real coefficients, so it is real-valued on the real line; its roots have modulus `≥ 1`, and it
equals `1` at `0`, so continuity fixes a positive sign on the segment to `x₀`.) -/
private lemma localPolyReal_pos (f : HolomorphicNewform) {p : ℕ}
    (hα : ‖satakeAlpha f p‖ ≤ 1) (hβ : ‖satakeBeta f p‖ ≤ 1) {x0 : ℝ} (hx0 : |x0| < 1) :
    ∃ r : ℝ, 0 < r ∧ (reciprocalLocalPolynomial f p).eval (x0 : ℂ) = (r : ℂ) := by
  let Q : Polynomial ℂ := reciprocalLocalPolynomial f p
  let L : ℝ := normalizedHeckeCoeff f p
  let e : ℝ := if p ∣ level f then 0 else 1
  have hEval (t : ℝ) : Q.eval ((t : ℂ)) = ((1 - L * t + e * t ^ 2 : ℝ) : ℂ) := by
    dsimp [Q, L, e]
    by_cases hpdiv : p ∣ level f <;> simp [reciprocalLocalPolynomial, hpdiv]
  -- For a real input of modulus `< 1`, the factorization `(1 - α X)(1 - β X)` is nonzero.
  have hcnorm (c : ℂ) (hc : ‖c‖ ≤ 1) (r : ℝ) (hr : |r| < 1) : ‖c * (r : ℂ)‖ < 1 := by
    have hle : ‖c * (r : ℂ)‖ ≤ |r| := by
      calc
        ‖c * (r : ℂ)‖ = ‖c‖ * ‖(r : ℂ)‖ := norm_mul _ _
        _ ≤ 1 * ‖(r : ℂ)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ = |r| := by simp
    exact lt_of_le_of_lt hle hr
  -- The real path function `F t = Q.eval (t · x0)` stays nonzero on `[0, 1]`.
  let F : ℝ → ℝ := fun t => 1 - L * (t * x0) + e * (t * x0) ^ 2
  have hF_ne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t ≠ 0 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have habs : |t * x0| < 1 := by
      calc
        |t * x0| = |t| * |x0| := abs_mul _ _
        _ = t * |x0| := by rw [abs_of_nonneg ht0]
        _ ≤ 1 * |x0| := (mul_le_mul_of_nonneg_right ht1 (abs_nonneg x0))
        _ = |x0| := by ring
        _ < 1 := hx0
    have hQ : Q.eval ((t * x0 : ℝ) : ℂ) ≠ 0 := by
      rw [reciprocalLocalPolynomial_eval_eq f p ((t * x0 : ℝ) : ℂ)]
      have h1 := hcnorm (satakeAlpha f p) hα (t * x0) habs
      have h2 := hcnorm (satakeBeta f p) hβ (t * x0) habs
      have hf1 : (1 - satakeAlpha f p * ((t * x0 : ℝ) : ℂ)) ≠ 0 := by
        intro h0
        have hone : (1 : ℂ) = satakeAlpha f p * ((t * x0 : ℝ) : ℂ) := by
          exact sub_eq_zero.mp h0
        have : ‖satakeAlpha f p * ((t * x0 : ℝ) : ℂ)‖ = 1 := by rw [← hone]; norm_num
        linarith
      have hf2 : (1 - satakeBeta f p * ((t * x0 : ℝ) : ℂ)) ≠ 0 := by
        intro h0
        have hone : (1 : ℂ) = satakeBeta f p * ((t * x0 : ℝ) : ℂ) := by
          exact sub_eq_zero.mp h0
        have : ‖satakeBeta f p * ((t * x0 : ℝ) : ℂ)‖ = 1 := by rw [← hone]; norm_num
        linarith
      exact mul_ne_zero hf1 hf2
    intro hF
    have hEq : Q.eval ((t * x0 : ℝ) : ℂ) = (F t : ℂ) := by
      rw [hEval (t * x0)]
    have : Q.eval ((t * x0 : ℝ) : ℂ) = 0 := by simpa [hF] using hEq
    exact hQ this
  have hF0 : F 0 = 1 := by simp [F]
  have hFpos1 : 0 < F 1 := by
    by_contra hnot
    have hF1le : F 1 ≤ 0 := le_of_not_gt hnot
    have hF1ne : F 1 ≠ 0 := by exact hF_ne 1 (by norm_num)
    have hF1lt : F 1 < 0 := lt_of_le_of_ne hF1le hF1ne
    have hF0gt : 0 < F 0 := by rw [hF0]; norm_num
    have hcontOn : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
      dsimp [F]
      fun_prop
    have hin : (0 : ℝ) ∈ Set.Icc (F 1) (F 0) := ⟨hF1lt.le, hF0gt.le⟩
    have hiv := (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcontOn) hin
    rcases hiv with ⟨c, hc, hfc⟩
    exact hF_ne c hc hfc
  refine ⟨F 1, hFpos1, ?_⟩
  have : Q.eval ((x0 : ℂ)) = (F 1 : ℂ) := by
    rw [hEval x0]
    simp [F]
  exact this

/-- Positive real local factors: for a prime `p`, a real `s > 0` and an allowed real state
`ξ ∈ {-1, 0, 1}`, `Q_{f,p}(ξ p^{-s})` is a positive real number. -/
theorem reciprocalLocalPolynomial_eval_pos (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) {ξ : ℂ} (hξ : ξ ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧
      (reciprocalLocalPolynomial f p).eval (ξ * (p : ℂ) ^ (-(s : ℂ))) = (r : ℂ) := by
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hse_neg : -(s : ℂ) = ((-s : ℝ) : ℂ) := (Complex.ofReal_neg s).symm
  have hpge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.Prime.two_le hp)
  have hp1 : 1 < (p : ℝ) := by linarith
  have hpow1 : 1 < (p : ℝ) ^ s := Real.one_lt_rpow hp1 hs
  have hneg : (p : ℝ) ^ (-s) = (((p : ℝ) ^ s)⁻¹) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ (p : ℝ)) s]
  have hx0lt1 : (p : ℝ) ^ (-s) < 1 := by
    rw [hneg]
    exact inv_lt_one_of_one_lt₀ hpow1
  have hx0pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by positivity : 0 < (p : ℝ)) (-s)
  rcases hξ with rfl | rfl | rfl
  · -- ξ = -1 : arg = -((p:ℝ)^(-s))
    have habs : |-(p : ℝ) ^ (-s)| = (p : ℝ) ^ (-s) := by
      rw [abs_neg]
      exact abs_of_nonneg (le_of_lt hx0pos)
    have hx0 : |-(p : ℝ) ^ (-s)| < 1 := by rw [habs]; exact hx0lt1
    rcases localPolyReal_pos f hα hβ (x0 := -(p : ℝ) ^ (-s)) hx0 with ⟨r, hr, heq⟩
    refine ⟨r, hr, ?_⟩
    rw [hse_neg, ← Complex.ofReal_natCast p]
    rw [← Complex.ofReal_cpow (by positivity : 0 ≤ (p : ℝ)) (-s)]
    rw [show (-1 : ℂ) * ((((p : ℝ) ^ (-s)) : ℝ) : ℂ) = (((-(p : ℝ) ^ (-s)) : ℝ) : ℂ) by norm_num]
    exact heq
  · -- ξ = 0
    refine ⟨1, by norm_num, ?_⟩
    rw [zero_mul]
    by_cases hpdiv : p ∣ level f <;> simp [reciprocalLocalPolynomial, hpdiv]
  · -- ξ = 1
    have ha : |(p : ℝ) ^ (-s)| = (p : ℝ) ^ (-s) := abs_of_nonneg (le_of_lt hx0pos)
    have hx0 : |(p : ℝ) ^ (-s)| < 1 := by rw [ha]; exact hx0lt1
    rcases localPolyReal_pos f hα hβ (x0 := (p : ℝ) ^ (-s)) hx0 with ⟨r, hr, heq⟩
    refine ⟨r, hr, ?_⟩
    rw [hse_neg, ← Complex.ofReal_natCast p]
    rw [← Complex.ofReal_cpow (by positivity : 0 ≤ (p : ℝ)) (-s)]
    norm_num
    exact heq


end AnalyticRankExpDecay
