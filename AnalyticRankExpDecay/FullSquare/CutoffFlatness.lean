module

public import AnalyticRankExpDecay.FullSquare.Defs

import AnalyticRankExpDecay.FullSquare.CutoffDensity
import AnalyticRankExpDecay.NewForms.HeckeCoefficients
import Mathlib.Tactic.Lemma

/-!
# Flatness of the cutoff density, the full-square coefficient bound, and decay of the cutoff
transform

Three consequences of the definitions of `FullSquare.Defs`.

* The cutoff density `ρ₀` is flat at the endpoints of its support: a smooth function vanishing
  on a half-line has all its derivatives zero at the endpoint.
* The coefficients of the full square satisfy `|M_full(n)| ≤ C d₂(n) n^{-σ}`, from the bound
  `|P_X(σ)(u)| ≤ √K u^{-σ}`, where `K` bounds the fixed reciprocal factor over the bad primes.
* The cutoff transform `F(z) = ∫_{1/2}^1 ρ₀(u) e^{uz} du` decays faster than any power of `|z|`
  in vertical strips: integrating by parts `m` times (the boundary terms vanish by flatness)
  gives `|z|^m |F(z)| ≤ C_m e^{max(Re z / 2, Re z)}`.

## Main results

* `cutoffDensity_iteratedDeriv_endpoint`: `ρ₀^{(m)}(1/2) = ρ₀^{(m)}(1) = 0`.
* `exists_norm_fullSquare_le`: `|M_full(n)| ≤ C d₂(n) n^{-σ}` uniformly in `D` and `j`.
* `cutoffTransform_decay`: `|F(z)| ≤ C_m e^{max(Re z / 2, Re z)} (1 + |z|)^{-m}`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter

open scoped Topology ContDiff BigOperators

/-! ### Flatness of the cutoff density at the two endpoints -/

/-- The empty set is not a left neighborhood filter of any point. -/
private lemma not_mem_nhdsWithin_empty_Iio {x : ℝ} : (∅ : Set ℝ) ∉ 𝓝[<] x := by
  intro h
  rw [show 𝓝[<] x = 𝓝 x ⊓ 𝓟 (Set.Iio x) from rfl] at h
  rw [Filter.mem_inf_iff] at h
  rcases h with ⟨t₁, ht₁, t₂, ht₂, hs_eq⟩
  rcases Metric.mem_nhds_iff.mp ht₁ with ⟨ε, hε, hball⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hy : x - ε / 2 ∈ t₁ ∩ t₂ := by
    refine ⟨hball ?_, ht₂ (by change x - ε / 2 < x; linarith [hε2])⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h01 : x - ε / 2 - x = -(ε / 2) := by ring
    rw [h01, abs_neg, abs_of_pos hε2]
    linarith
  rw [← hs_eq] at hy
  exact hy

/-- The empty set is not a right neighborhood filter of any point. -/
private lemma not_mem_nhdsWithin_empty_Ioi {x : ℝ} : (∅ : Set ℝ) ∉ 𝓝[>] x := by
  intro h
  rw [show 𝓝[>] x = 𝓝 x ⊓ 𝓟 (Set.Ioi x) from rfl] at h
  rw [Filter.mem_inf_iff] at h
  rcases h with ⟨t₁, ht₁, t₂, ht₂, hs_eq⟩
  rcases Metric.mem_nhds_iff.mp ht₁ with ⟨ε, hε, hball⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hy : x + ε / 2 ∈ t₁ ∩ t₂ := by
    refine ⟨hball ?_, ht₂ (by change x < x + ε / 2; linarith [hε2])⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h01 : x + ε / 2 - x = ε / 2 := by ring
    rw [h01, abs_of_pos hε2]
    linarith
  rw [← hs_eq] at hy
  exact hy

/-- A `C^∞` function that vanishes on the closed left half-line below `x` has every iterated
derivative vanishing on that half-line, hence in particular at `x`. -/
private lemma iteratedDeriv_zero_Iic (f : ℝ → ℝ) (x : ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ y, y ≤ x → f y = 0) : ∀ m y, y ≤ x → iteratedDeriv m f y = 0 := by
  intro m
  induction m with
  | zero =>
      intro y hy
      simpa [iteratedDeriv_zero] using hf0 y hy
  | succ m ih =>
      intro y hy
      by_cases hyx : y < x
      · calc
          iteratedDeriv (m + 1) f y =
              iteratedDerivWithin (m + 1) f (Set.Iio x) y := by
            exact (iteratedDerivWithin_of_isOpen (s := Set.Iio x) (n := m + 1) isOpen_Iio hyx).symm
          _ = iteratedDerivWithin (m + 1) (fun _ : ℝ => 0) (Set.Iio x) y := by
            exact iteratedDerivWithin_congr (s := Set.Iio x) (n := m + 1) (f := f)
              (g := fun _ : ℝ => 0) (by intro z hz; exact hf0 z (le_of_lt hz)) hyx
          _ = 0 := by simp
      · have hyx' : y = x := le_antisymm hy (le_of_not_gt hyx)
        subst y
        let g : ℝ → ℝ := fun z => iteratedDeriv m f z
        have hg0 : ∀ z, z ≤ x → g z = 0 := by
          intro z hz
          exact ih z hz
        have hgdiff : DifferentiableAt ℝ g x := by
          have hf' : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) f :=
            hf.of_le (by exact_mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞)))
          exact (hf'.differentiable_iteratedDeriv' m).differentiableAt
        have hG : HasDerivAt g (deriv g x) x := hgdiff.hasDerivAt
        have hlim : Tendsto (fun z : ℝ => slope g x z) (𝓝[≠] x) (𝓝 (deriv g x)) :=
          hG.tendsto_slope
        have hz0 : ∀ᶠ z in 𝓝[<] x, slope g x z = 0 := by
          refine eventually_of_mem self_mem_nhdsWithin ?_
          intro z hz
          have hgz : g z = 0 := hg0 z (le_of_lt hz)
          have hgx : g x = 0 := hg0 x le_rfl
          simp [slope, hgz, hgx]
        have ht0 : Tendsto (fun z : ℝ => slope g x z) (𝓝[<] x) (𝓝 0) := by
          exact (tendsto_congr' hz0).mpr (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<]
              x) (𝓝 0))
        have htlim : Tendsto (fun z : ℝ => slope g x z) (𝓝[<] x) (𝓝 (deriv g x)) := by
          refine hlim.mono_left ?_
          exact nhdsWithin_mono (x := x) (s := Set.Iio x) (t := {z : ℝ | z ≠ x})
            (by intro z hz; exact ne_of_lt hz)
        have : NeBot (𝓝[<] x) := by
          rw [Filter.neBot_iff]
          intro hbot
          exact not_mem_nhdsWithin_empty_Iio (by rw [hbot]; simp)
        have hv : deriv g x = 0 := (tendsto_nhds_unique (a := (0 : ℝ)) (b := deriv g x) ht0
            htlim).symm
        calc
          iteratedDeriv (m + 1) f x = deriv (iteratedDeriv m f) x := by rw [iteratedDeriv_succ]
          _ = deriv g x := rfl
          _ = 0 := hv

/-- A `C^∞` function that vanishes on the closed right half-line above `x` has every iterated
derivative vanishing on that half-line, hence in particular at `x`. -/
private lemma iteratedDeriv_zero_Ici (f : ℝ → ℝ) (x : ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ y, x ≤ y → f y = 0) : ∀ m y, x ≤ y → iteratedDeriv m f y = 0 := by
  intro m
  induction m with
  | zero =>
      intro y hy
      simpa [iteratedDeriv_zero] using hf0 y hy
  | succ m ih =>
      intro y hy
      by_cases hyx : x < y
      · calc
          iteratedDeriv (m + 1) f y =
              iteratedDerivWithin (m + 1) f (Set.Ioi x) y := by
            exact (iteratedDerivWithin_of_isOpen (s := Set.Ioi x) (n := m + 1) isOpen_Ioi hyx).symm
          _ = iteratedDerivWithin (m + 1) (fun _ : ℝ => 0) (Set.Ioi x) y := by
            exact iteratedDerivWithin_congr (s := Set.Ioi x) (n := m + 1) (f := f)
              (g := fun _ : ℝ => 0) (by intro z hz; exact hf0 z (le_of_lt hz)) hyx
          _ = 0 := by simp
      · have hyx' : y = x := le_antisymm (le_of_not_gt hyx) hy
        subst y
        let g : ℝ → ℝ := fun z => iteratedDeriv m f z
        have hg0 : ∀ z, x ≤ z → g z = 0 := by
          intro z hz
          exact ih z hz
        have hgdiff : DifferentiableAt ℝ g x := by
          have hf' : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) f :=
            hf.of_le (by exact_mod_cast (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞)))
          exact (hf'.differentiable_iteratedDeriv' m).differentiableAt
        have hG : HasDerivAt g (deriv g x) x := hgdiff.hasDerivAt
        have hlim : Tendsto (fun z : ℝ => slope g x z) (𝓝[≠] x) (𝓝 (deriv g x)) :=
          hG.tendsto_slope
        have hz0 : ∀ᶠ z in 𝓝[>] x, slope g x z = 0 := by
          refine eventually_of_mem self_mem_nhdsWithin ?_
          intro z hz
          have hgz : g z = 0 := hg0 z (le_of_lt hz)
          have hgx : g x = 0 := hg0 x le_rfl
          simp [slope, hgz, hgx]
        have ht0 : Tendsto (fun z : ℝ => slope g x z) (𝓝[>] x) (𝓝 0) := by
          exact (tendsto_congr' hz0).mpr (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>]
              x) (𝓝 0))
        have htlim : Tendsto (fun z : ℝ => slope g x z) (𝓝[>] x) (𝓝 (deriv g x)) := by
          refine hlim.mono_left ?_
          exact nhdsWithin_mono (x := x) (s := Set.Ioi x) (t := {z : ℝ | z ≠ x})
            (by intro z hz; exact ne_of_gt hz)
        have : NeBot (𝓝[>] x) := by
          rw [Filter.neBot_iff]
          intro hbot
          exact not_mem_nhdsWithin_empty_Ioi (by rw [hbot]; simp)
        have hv : deriv g x = 0 := (tendsto_nhds_unique (a := (0 : ℝ)) (b := deriv g x) ht0
            htlim).symm
        calc
          iteratedDeriv (m + 1) f x = deriv (iteratedDeriv m f) x := by rw [iteratedDeriv_succ]
          _ = deriv g x := rfl
          _ = 0 := hv

/-- Every derivative `ρ₀^{(m)}` of the cutoff density vanishes at the two endpoints `1/2` and `1`
of its support. -/
theorem cutoffDensity_iteratedDeriv_endpoint (m : ℕ) (u : ℝ) (hu : u = 1 / 2 ∨ u = 1) :
    iteratedDeriv m cutoffDensity u = 0 := by
  rcases hu with rfl | rfl
  · exact iteratedDeriv_zero_Iic cutoffDensity (1 / 2) cutoffDensity_contDiff
      (fun y hy => cutoffDensity_eq_zero_of_le_half hy) m (1 / 2) (le_rfl)
  · exact iteratedDeriv_zero_Ici cutoffDensity 1 cutoffDensity_contDiff
      (fun y hy => cutoffDensity_eq_zero_of_one_le hy) m 1 (le_rfl)

/-! ### Coefficient bound for the full square -/

/-- The constant bounding the fixed reciprocal factor. -/
private noncomputable def fixedReciprocalBound (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) : ℝ :=
  ∏ p ∈ S, (1 + |normalizedHeckeCoeff f p| * ‖eta p‖ + ‖eta p‖ ^ 2)

private lemma fixedReciprocalBound_nonneg (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) : 0 ≤ fixedReciprocalBound f S eta :=
  Finset.prod_nonneg fun _ _ => by positivity

private lemma fixedReciprocal_le_fixedReciprocalBound (f : HolomorphicNewform) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    fixedReciprocal f S eta σ ≤ fixedReciprocalBound f S eta := by
  unfold fixedReciprocal fixedEulerFactor
  rw [Finset.prod_inv_distrib, inv_inv]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
  set z : ℂ := eta p * (p : ℂ) ^ (-(σ : ℂ)) with hz
  have hpow : ‖(p : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (hS p hp).pos]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hS p hp).one_lt.le)
      (by linarith)
  have hzle : ‖z‖ ≤ ‖eta p‖ := by
    rw [hz, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hpow
  have hev : (reciprocalLocalPolynomial f p).eval z =
      1 - ((normalizedHeckeCoeff f p : ℝ) : ℂ) * z +
        (if p ∣ level f then 0 else 1) * z ^ 2 := by
    simp only [reciprocalLocalPolynomial]
    split_ifs <;> simp
  rw [hev]
  clear_value z
  have hc : ‖((if p ∣ level f then 0 else 1 : ℂ))‖ ≤ 1 := by split_ifs <;> simp
  set a : ℂ := ((normalizedHeckeCoeff f p : ℝ) : ℂ)
  set c : ℂ := (if p ∣ level f then 0 else 1 : ℂ)
  have ha : ‖a‖ = |normalizedHeckeCoeff f p| := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs]
  have e1 : ‖1 - a * z + c * z ^ 2‖ ≤ 1 + ‖a‖ * ‖z‖ + ‖c‖ * ‖z‖ ^ 2 := by
    calc ‖1 - a * z + c * z ^ 2‖ ≤ ‖1 - a * z‖ + ‖c * z ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖a * z‖) + ‖c * z ^ 2‖ := by gcongr; exact norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖z‖ + ‖c‖ * ‖z‖ ^ 2 := by rw [norm_one, norm_mul, norm_mul, norm_pow]
  refine e1.trans ?_
  rw [ha]
  have hz0 := norm_nonneg z
  calc 1 + |normalizedHeckeCoeff f p| * ‖z‖ + ‖c‖ * ‖z‖ ^ 2
      ≤ 1 + |normalizedHeckeCoeff f p| * ‖eta p‖ + 1 * ‖eta p‖ ^ 2 := by gcongr
    _ = 1 + |normalizedHeckeCoeff f p| * ‖eta p‖ + ‖eta p‖ ^ 2 := by ring

private lemma norm_halfReciprocalPolynomial_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (X : ℝ)
    {u : ℕ} (hu : 0 < u) :
    ‖halfReciprocalPolynomial f S eta σ X u‖ ≤
      Real.sqrt (fixedReciprocalBound f S eta) * (u : ℝ) ^ (-σ) := by
  classical
  unfold halfReciprocalPolynomial
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_nonneg (logCutoff_nonneg _)]
    have h1 := halfReciprocalCoeff_norm_le_one hRP f S u
    have h2 := logCutoff_le_one (Real.log u / Real.log X)
    have h3 : Real.sqrt (fixedReciprocal f S eta σ) ≤
        Real.sqrt (fixedReciprocalBound f S eta) :=
      Real.sqrt_le_sqrt (fixedReciprocal_le_fixedReciprocalBound f S hS eta hσ)
    have h4 : 0 ≤ (u : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h5 := logCutoff_nonneg (Real.log u / Real.log X)
    calc Real.sqrt (fixedReciprocal f S eta σ) * ‖halfReciprocalCoeff f S u‖ *
          (u : ℝ) ^ (-σ) * logCutoff (Real.log u / Real.log X)
        ≤ Real.sqrt (fixedReciprocalBound f S eta) * 1 * (u : ℝ) ^ (-σ) * 1 := by
          gcongr
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Full-square coefficient bound: for the fixed form `f`, prime set `S` and state `η`, there is a
constant `C` (chosen before `D`, `j` and `n`) such that whenever `σ = 1/2 + j / log D` lies in
`[1/2, 1]`, every coefficient of `M_full = P_X(σ) * P_X(σ)` satisfies
`|M_full(n)| ≤ C d₂(n) n^{-σ}`. -/
theorem exists_norm_fullSquare_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (eta : ℕ → ℂ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ C : ℝ, ∀ (D : ℝ) (j : ℕ), 1 / 2 ≤ modelSigma D j → modelSigma D j ≤ 1 →
      ∀ n : ℕ, ‖fullSquare f S eta D j n‖ ≤
        C * (divisorFunction 2 n : ℝ) * (n : ℝ) ^ (-(modelSigma D j)) := by
  classical
  set K := fixedReciprocalBound f S eta with hK
  have hK0 : 0 ≤ K := fixedReciprocalBound_nonneg f S eta
  refine ⟨K, fun D j hσ1 _ n => ?_⟩
  set σ := modelSigma D j with hσ
  have hσ0 : 0 ≤ σ := by linarith
  set P := halfReciprocalPolynomial f S eta σ (fullLength D) with hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fullSquare, dirichletConvolution_zero, divisorFunction]
  have hcoef : fullSquare f S eta D j n =
      ∑ u ∈ (Finset.Icc 1 n).filter (· ∣ n), P u * P (n / u) := rfl
  have hset : (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hn.ne'⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩
  rw [hcoef, hset, divisorFunction_two_eq_card_divisors n hn.ne']
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ u ∈ n.divisors, ‖P u * P (n / u)‖ ≤ K * (n : ℝ) ^ (-σ) := by
    intro u hu
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hu
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hdvd hn
    have hv0 : 0 < n / u := Nat.div_pos (Nat.le_of_dvd hn hdvd) hu0
    rw [norm_mul]
    have h1 := norm_halfReciprocalPolynomial_le hRP f S hS eta hσ0 (fullLength D) hu0
    have h2 := norm_halfReciprocalPolynomial_le hRP f S hS eta hσ0 (fullLength D) hv0
    have hmul : (n : ℝ) = (u : ℝ) * ((n / u : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    calc ‖P u‖ * ‖P (n / u)‖
        ≤ (Real.sqrt K * (u : ℝ) ^ (-σ)) * (Real.sqrt K * ((n / u : ℕ) : ℝ) ^ (-σ)) :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = (Real.sqrt K * Real.sqrt K) * ((u : ℝ) ^ (-σ) * ((n / u : ℕ) : ℝ) ^ (-σ)) := by ring
      _ = K * (n : ℝ) ^ (-σ) := by
          rw [Real.mul_self_sqrt hK0, hmul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring_nf
  exact le_refl _

open MeasureTheory

/-- The `m`-fold integrated-by-parts transform of the cutoff density:
`F_m(z) = ∫_{1/2}^1 ρ₀^{(m)}(u) e^{uz} du`. -/
private noncomputable def densityDerivTransform (m : ℕ) (z : ℂ) : ℂ :=
  ∫ u in (1 / 2 : ℝ)..1, ((iteratedDeriv m cutoffDensity u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)

/-- The total mass of `|ρ₀^{(m)}|` on the support interval. -/
private noncomputable def densityDerivMass (m : ℕ) : ℝ :=
  ∫ u in (1 / 2 : ℝ)..1, |iteratedDeriv m cutoffDensity u|

private theorem densityDeriv_continuous (m : ℕ) : Continuous (iteratedDeriv m cutoffDensity) :=
  ContDiff.continuous_iteratedDeriv' m (cutoffDensity_contDiff.of_le (by exact_mod_cast le_top))

private theorem densityDeriv_hasDerivAt (m : ℕ) (u : ℝ) :
    HasDerivAt (iteratedDeriv m cutoffDensity) (iteratedDeriv (m + 1) cutoffDensity u) u := by
  rw [iteratedDeriv_succ]
  exact (ContDiff.differentiable_iteratedDeriv' m (cutoffDensity_contDiff.of_le (by exact_mod_cast
      le_top))
    u).hasDerivAt

private theorem densityDerivIntegrand_continuous (m : ℕ) (z : ℂ) :
    Continuous (fun u : ℝ => ((iteratedDeriv m cutoffDensity u : ℝ) : ℂ) *
      Complex.exp ((u : ℂ) * z)) :=
  (Complex.continuous_ofReal.comp (densityDeriv_continuous m)).mul
    ((Complex.continuous_ofReal.mul_const z).cexp)

private theorem densityDerivTransform_zero (z : ℂ) : densityDerivTransform 0 z =
    cutoffTransform z := by
  simp only [densityDerivTransform, iteratedDeriv_zero, cutoffTransform]

private theorem densityDerivTransform_succ (m : ℕ) (z : ℂ) :
    densityDerivTransform (m + 1) z = -z * densityDerivTransform m z := by
  have hd (u : ℝ) : HasDerivAt
      (fun u : ℝ => ((iteratedDeriv m cutoffDensity u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z))
      (((iteratedDeriv (m + 1) cutoffDensity u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) +
        (((iteratedDeriv m cutoffDensity u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) * z) u := by
    convert! ((densityDeriv_hasDerivAt m u).ofReal_comp).mul
      (((hasDerivAt_id u).ofReal_comp.mul_const z).cexp) using 1
    simp [mul_assoc]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (((densityDerivIntegrand_continuous (m + 1) z).add
      ((densityDerivIntegrand_continuous m z).mul_const z)).intervalIntegrable (1 / 2) 1)
  rw [intervalIntegral.integral_add
    ((densityDerivIntegrand_continuous (m + 1) z).intervalIntegrable _ _)
    (((densityDerivIntegrand_continuous m z).mul_const z).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const] at hi
  change densityDerivTransform (m + 1) z + densityDerivTransform m z * z = _ at hi
  rw [cutoffDensity_iteratedDeriv_endpoint m (1 / 2) (Or.inl rfl),
    cutoffDensity_iteratedDeriv_endpoint m 1 (Or.inr rfl)] at hi
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hi
  linear_combination hi

private theorem densityDerivTransform_pow (m : ℕ) (z : ℂ) :
    densityDerivTransform m z = (-z) ^ m * cutoffTransform z := by
  induction m with
  | zero => simp [densityDerivTransform_zero]
  | succ m ih => rw [densityDerivTransform_succ, ih, pow_succ]; ring

private theorem densityDerivMass_nonneg (m : ℕ) : 0 ≤ densityDerivMass m :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun u => abs_nonneg _)

private theorem densityDerivTransform_bound (m : ℕ) (z : ℂ) :
    ‖densityDerivTransform m z‖ ≤ densityDerivMass m * Real.exp (max (z.re / 2) z.re) := by
  have hb (u : ℝ) (hu : u ∈ Set.Ioc (1 / 2 : ℝ) 1) :
      ‖((iteratedDeriv m cutoffDensity u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)‖ ≤
        |iteratedDeriv m cutoffDensity u| * Real.exp (max (z.re / 2) z.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hz : 0 ≤ z.re
    · exact (mul_le_mul_of_nonneg_right hu.2 hz).trans (by simp)
    · exact (mul_le_mul_of_nonpos_right hu.1.le (le_of_not_ge hz)).trans
        (by simp [div_eq_mul_inv, mul_comm])
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (Filter.Eventually.of_forall hb)
    (((densityDeriv_continuous m).abs.mul_const (Real.exp (max (z.re / 2) z.re))).intervalIntegrable
      (1 / 2) 1)
  simpa only [densityDerivTransform, intervalIntegral.integral_mul_const, densityDerivMass] using hi

private theorem cutoffTransform_weighted_bound (m : ℕ) (z : ℂ) :
    ‖z‖ ^ m * ‖cutoffTransform z‖ ≤ densityDerivMass m * Real.exp (max (z.re / 2) z.re) := by
  have h := densityDerivTransform_bound m z
  rwa [densityDerivTransform_pow, norm_mul, norm_pow, norm_neg] at h

/-- For every `m`, `‖F(z)‖ ≤ C_m e^{max(Re z/2, Re z)} / (1 + ‖z‖)^m`, with `C_m > 0`. -/
private theorem cutoffTransform_decay_div (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖cutoffTransform z‖ ≤ C * Real.exp (max (z.re / 2) z.re) / (1 + ‖z‖) ^ m := by
  refine ⟨(densityDerivMass m + densityDerivMass 0 + 1) * 2 ^ m,
    mul_pos (by linarith [densityDerivMass_nonneg m, densityDerivMass_nonneg 0])
      (pow_pos (by norm_num) _), ?_⟩
  intro z
  apply (le_div_iff₀ (pow_pos (by positivity : (0 : ℝ) < 1 + ‖z‖) m)).mpr
  by_cases hz : 1 ≤ ‖z‖
  · have hp : (1 + ‖z‖) ^ m ≤ 2 ^ m * ‖z‖ ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    have h1 : densityDerivMass m * Real.exp (max (z.re / 2) z.re) ≤
        densityDerivMass m * Real.exp (max (z.re / 2) z.re) +
          (densityDerivMass 0 + 1) * Real.exp (max (z.re / 2) z.re) :=
      le_add_of_nonneg_right (mul_nonneg (add_nonneg (densityDerivMass_nonneg 0) zero_le_one)
        (Real.exp_pos _).le)
    calc
      ‖cutoffTransform z‖ * (1 + ‖z‖) ^ m ≤ ‖cutoffTransform z‖ * (2 ^ m * ‖z‖ ^ m) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = 2 ^ m * (‖z‖ ^ m * ‖cutoffTransform z‖) := by ring
      _ ≤ 2 ^ m * (densityDerivMass m * Real.exp (max (z.re / 2) z.re)) :=
        mul_le_mul_of_nonneg_left (cutoffTransform_weighted_bound m z) (by positivity)
      _ ≤ 2 ^ m * (densityDerivMass m * Real.exp (max (z.re / 2) z.re) +
          (densityDerivMass 0 + 1) * Real.exp (max (z.re / 2) z.re)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) m)
      _ = (densityDerivMass m + densityDerivMass 0 + 1) * 2 ^ m *
          Real.exp (max (z.re / 2) z.re) := by ring
  · have hp : (1 + ‖z‖) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have hb0 : ‖cutoffTransform z‖ ≤ densityDerivMass 0 * Real.exp (max (z.re / 2) z.re) := by
      simpa using (cutoffTransform_weighted_bound 0 z)
    have h1 : densityDerivMass 0 * Real.exp (max (z.re / 2) z.re) ≤
        densityDerivMass 0 * Real.exp (max (z.re / 2) z.re) +
          (densityDerivMass m + 1) * Real.exp (max (z.re / 2) z.re) :=
      le_add_of_nonneg_right (mul_nonneg (add_nonneg (densityDerivMass_nonneg m) zero_le_one)
        (Real.exp_pos _).le)
    calc
      ‖cutoffTransform z‖ * (1 + ‖z‖) ^ m ≤
          (densityDerivMass 0 * Real.exp (max (z.re / 2) z.re)) * 2 ^ m := by
        exact mul_le_mul hb0 hp (by positivity)
          (mul_nonneg (densityDerivMass_nonneg 0) (Real.exp_pos _).le)
      _ ≤ (densityDerivMass 0 * Real.exp (max (z.re / 2) z.re) +
          (densityDerivMass m + 1) * Real.exp (max (z.re / 2) z.re)) * 2 ^ m :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) m)
      _ = (densityDerivMass m + densityDerivMass 0 + 1) * 2 ^ m *
          Real.exp (max (z.re / 2) z.re) := by ring

/-- For every integer `m ≥ 1` there is a constant `C_m` such that
`|F(z)| ≤ C_m e^{max(Re z / 2, Re z)} (1 + |z|)^{-m}` for every `z : ℂ`, where `F` is the
cutoff transform. -/
theorem cutoffTransform_decay (m : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ,
      ‖cutoffTransform z‖ ≤
        C * Real.exp (max (z.re / 2) z.re) * (1 + ‖z‖) ^ (-(m : ℤ)) := by
  obtain ⟨C, _, hC⟩ := cutoffTransform_decay_div m
  refine ⟨C, ?_⟩
  intro z
  have hpos : 0 < (1 + ‖z‖) ^ m := pow_pos (by positivity : (0 : ℝ) < 1 + ‖z‖) m
  have hpow : (1 + ‖z‖) ^ (-(m : ℤ)) = ((1 + ‖z‖) ^ m)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hpow]
  exact hC z

end AnalyticRankExpDecay
