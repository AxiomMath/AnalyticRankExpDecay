module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.PrimeModel.BandData
import AnalyticRankExpDecay.PrimeModel.BlockMoments.Variance
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.Norms
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Block polynomials and local Euler ratios in the prime model

This file proves the block-product estimate of the prime model: on an admissible band the
product `𝒯_i = ∏_{s < R_i} e^{P_s} E_{k_s}(-P_s)` of the truncated exponentials of the block
polynomials `P_s` (`blockPolynomial`) is close to `1` in every `modelNorm` with
`r ∈ {2, 4, 8, 16}`, with error `≪ e^{-K_i/2}` (`K_i = stopDegree j i`). The proof telescopes
`𝒯_i - 1`, bounds each factor through the Taylor estimate of `BlockMoments.Variance` and sums the
geometric series of the block degrees. It also collects the local facts on the reciprocal local
polynomial used by the finite Euler ratios (`local_eval_bounds`,
`norm_eval_div_eval_reciprocalLocalPolynomial_le`, `local_difference_bounds`) and the factorization
of the model norm over independent coordinates.

Conventions: the form `f`, its fixed prime set `S = badPrimes f` and the prescribed class state
`eta` (values in `{-1, 0, 1}` on `S`) are fixed first. "Either law" means `ν = ν^int`
(`integerZeroMass`) or `ν = ν^sf` (`squarefreeZeroMass`).

## Main results

* `DependsOnFin`: a function of the state depending on finitely many coordinates;
  `dependsOnFin_measurable_bounded`, `dependsOnFin_memLp`: such functions are bounded and in `Lᵖ`.
* `blockRelative_sub_one_modelNorm_le`: `‖𝒯_i - 1‖_{r,ν} ≤ C e^{-K_i/2}` on admissible bands.
* `local_eval_bounds`, `norm_eval_div_eval_reciprocalLocalPolynomial_le`: `1/16 ≤ |L_p(x)| ≤ 4` and
  `|L_p(a)/L_p(b)| ≤ 64` for `‖x‖, ‖a‖, ‖b‖ ≤ 3/4`.
* `local_difference_bounds`: `|z₁² - z₂²|, |z₁ - z₂|² ≪ p^{-1-2κ} min(1, |s₁ - s₂| log p)` for
  `z_a = p^{-s_a}`.
* `modelNorm_prod_single`: the model norm of a product of one-coordinate factors is the product
  of their norms.
-/
@[expose] public section

open Filter Topology MeasureTheory

namespace AnalyticRankExpDecay

/-! ### Functions of finitely many coordinates -/

section FiniteDep

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

/-- `A` depends only on the coordinates in the finite set `U`. -/
def DependsOnFin (U : Finset ℕ) (A : (ℕ → ℂ) → ℂ) : Prop :=
  ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ U, ξ p = ξ' p) → A ξ = A ξ'

private theorem dependsOnFin_mono {U V : Finset ℕ} {A : (ℕ → ℂ) → ℂ} (h : DependsOnFin U A)
    (hUV : U ⊆ V) : DependsOnFin V A := fun ξ ξ' hξ => h ξ ξ' fun p hp => hξ p (hUV hp)

private theorem dependsOnFin_set {U : Finset ℕ} {A : (ℕ → ℂ) → ℂ} (h : DependsOnFin U A)
    (P : Set ℕ) (hUP : ∀ p ∈ U, p ∈ P) :
    ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → A ξ = A ξ' :=
  fun ξ ξ' hξ => h ξ ξ' fun p hp => hξ p (hUP p hp)

private theorem dependsOnFin_compl {U : Finset ℕ} {A : (ℕ → ℂ) → ℂ} (h : DependsOnFin U A)
    (P : Set ℕ) (hUP : ∀ p ∈ U, p ∉ P) :
    ∀ ξ ξ' : ℕ → ℂ, (∀ p ∉ P, ξ p = ξ' p) → A ξ = A ξ' :=
  fun ξ ξ' hξ => h ξ ξ' fun p hp => hξ p (hUP p hp)

private theorem DependsOnFin.mul {U : Finset ℕ} {A B : (ℕ → ℂ) → ℂ} (hA : DependsOnFin U A)
    (hB : DependsOnFin U B) : DependsOnFin U (fun ξ => A ξ * B ξ) := fun ξ ξ' hξ => by
  change A ξ * B ξ = A ξ' * B ξ'
  rw [hA ξ ξ' hξ, hB ξ ξ' hξ]

/-- A function of finitely many coordinates gives a measurable and bounded integrand. -/
theorem dependsOnFin_measurable_bounded {U : Finset ℕ} {A : (ℕ → ℂ) → ℂ}
    (h : DependsOnFin U A) :
    Measurable (fun ω : ℕ → Fin 3 => A (decodePrimeState ω)) ∧
      ∃ C : ℝ, ∀ ω : ℕ → Fin 3, ‖A (decodePrimeState ω)‖ ≤ C := by
  classical
  let ext : (U → Fin 3) → (ℕ → Fin 3) := fun x p => if hp : p ∈ U then x ⟨p, hp⟩ else 0
  let G : (U → Fin 3) → ℂ := fun x => A (decodePrimeState (ext x))
  let res : (ℕ → Fin 3) → (U → Fin 3) := fun ω p => ω p
  have hfac : (fun ω : ℕ → Fin 3 => A (decodePrimeState ω)) = G ∘ res := by
    funext ω
    apply h
    intro p hp
    simp [ext, res, decodePrimeState, hp]
  have hres : Measurable res := measurable_pi_iff.mpr fun p => measurable_pi_apply _
  refine ⟨?_, ⟨∑ x : U → Fin 3, ‖G x‖, fun ω => ?_⟩⟩
  · rw [hfac]; exact (measurable_of_countable G).comp hres
  · have : A (decodePrimeState ω) = G (res ω) := congrFun hfac ω
    rw [this]
    exact Finset.single_le_sum (f := fun x => ‖G x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)

/-- A function of finitely many coordinates is in every `Lᵖ` of the model measure. -/
theorem dependsOnFin_memLp {U : Finset ℕ} {A : (ℕ → ℂ) → ℂ} (h : DependsOnFin U A)
    (q : ENNReal) :
    MemLp (fun ω => A (decodePrimeState ω)) q (primeModelMeasure nu S eta hnu heta) := by
  obtain ⟨hm, C, hC⟩ := dependsOnFin_measurable_bounded h
  exact MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)


end FiniteDep

/-! ### Elementary facts about the block degrees -/

private theorem stopDegree_even (j i : ℕ) : Even (stopDegree j i) := by
  unfold stopDegree; exact even_two_mul _

/-- The retained degrees: `k_{R-1-t} ≥ K + 2(t+1)`. -/
private theorem blockDegree_retained_ge (D : ℝ) (j i : ℕ) :
    ∀ t, t < retainedCount D j i →
      stopDegree j i + 2 * (t + 1) ≤ blockDegree D (retainedCount D j i - 1 - t) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have h1 := stopDegree_lt_blockDegree (D := D) (j := j) (i := i)
      (s := retainedCount D j i - 1) (by omega)
    obtain ⟨a, ha⟩ := stopDegree_even j i
    obtain ⟨b, hb⟩ := blockDegree_even D (retainedCount D j i - 1)
    simp only [Nat.sub_zero]
    omega
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    set s := retainedCount D j i - 1 - (t + 1)
    have hs1 : retainedCount D j i - 1 - t = s + 1 := by omega
    rw [hs1] at h1
    have hsR : s < retainedCount D j i := by omega
    have hks := stopDegree_lt_blockDegree (D := D) hsR
    have hcon := blockDegree_succ_double_le D s
      ((minDegree_le_stopDegree j i).trans hks.le)
    obtain ⟨a, ha⟩ := blockDegree_even D s
    obtain ⟨b, hb⟩ := blockDegree_even D (s + 1)
    omega

private theorem sum_exp_blockDegree_le (D : ℝ) (j i : ℕ) :
    ∑ s ∈ Finset.range (retainedCount D j i), Real.exp (-(blockDegree D s : ℝ) / 2) ≤
      Real.exp (-(stopDegree j i : ℝ) / 2) := by
  set R := retainedCount D j i
  set K := stopDegree j i
  rw [← Finset.sum_range_reflect]
  have hterm : ∀ t ∈ Finset.range R, Real.exp (-(blockDegree D (R - 1 - t) : ℝ) / 2) ≤
      Real.exp (-(K : ℝ) / 2) * (1 / 2) ^ (t + 1) := by
    intro t ht
    have h := blockDegree_retained_ge D j i t (Finset.mem_range.mp ht)
    have h' : (K : ℝ) + 2 * ((t : ℝ) + 1) ≤ (blockDegree D (R - 1 - t) : ℝ) := by
      exact_mod_cast h
    have he : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp 1
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    calc Real.exp (-(blockDegree D (R - 1 - t) : ℝ) / 2)
        ≤ Real.exp (-(K : ℝ) / 2 + (-1) * ((t : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(K : ℝ) / 2) * Real.exp (-1) ^ (t + 1) := by
          rw [Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (-(K : ℝ) / 2) * (1 / 2) ^ (t + 1) := by
          gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, (1 / 2 : ℝ) ^ (t + 1) = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hgeom]
  have : 0 ≤ (1 / 2 : ℝ) ^ R := by positivity
  have := Real.exp_pos (-(K : ℝ) / 2)
  nlinarith

/-! ### Evaluation of a block polynomial -/

private theorem blockPolynomial_eval_re (f : HolomorphicNewform) (S : Finset ℕ)
    (σ y lower upper : ℝ) (ξ : ℕ → ℂ) :
    (finitePolynomialEval (blockPolynomial f S σ y lower upper) (multiplicativeState ξ)).re =
      ∑ p ∈ (Finset.range (Nat.floor upper + 1)).filter
          (fun p => p.Prime ∧ p ∉ S ∧ y < (p : ℝ) ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper),
        (normalizedHeckeCoeff f p * (p : ℝ) ^ (-σ)) * (ξ p).re := by
  classical
  unfold blockPolynomial
  rw [finitePolynomialEval_sum_single, Complex.re_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [multiplicativeState_apply_prime ξ (Finset.mem_filter.mp hp).2.1]
  rw [show ((normalizedHeckeCoeff f p : ℂ) * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)) =
    (((normalizedHeckeCoeff f p * (p : ℝ) ^ (-σ)) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.re_ofReal_mul _ _

private theorem prod_sub_one_eq_sum (x : ℕ → ℂ) (m : ℕ) :
    ∏ s ∈ Finset.range m, x s - 1 = ∑ s ∈ Finset.range m, (x s - 1) * ∏ a ∈ Finset.range s, x a :=
        by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    ring

/-- Block-product error: for `r ∈ {2, 4, 8, 16}` there is `C = C_r` (depending on `r` only) such
that for every form, class state and `J`, all sufficiently large `D`, every admissible band
`(D, J, j, i)` and either law `ν`,
`‖𝒯_i - 1‖_{r,ν} ≤ C e^{-K_i/2}`, where `𝒯_i = ∏_{s < R_i} e^{P_s} E_{k_s}(-P_s)` and `P_s` is the
value of the block polynomial `blockPolynomial` (prime block `(z_{s-1}, z_s]`, cutoff `y`, `σ`) at
the state `ξ`; `P_s` is real and is taken as the real part. -/
theorem blockRelative_sub_one_modelNorm_le (hRP : RamanujanPetersson) (r : ℝ)
    (hr : r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HolomorphicNewform) (eta : ℕ → ℂ)
      (heta : ∀ p ∈ badPrimes f, eta p ∈ ({-1, 0, 1} : Set ℂ)) (J : ℕ),
      ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
        ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
          ∀ hnu : (∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1),
            modelNorm nu (badPrimes f) eta hnu heta r
                (fun xi : ℕ → ℂ =>
                  ((blockRelative (retainedCount D j i) (blockDegree D)
                      (fun s => (finitePolynomialEval
                        (blockPolynomial f (badPrimes f) (modelSigma D j) (smallPrimeCutoff D J i)
                          (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
                        (multiplicativeState xi)).re) : ℝ) : ℂ) - 1) ≤
              C * Real.exp (-(stopDegree j i : ℝ) / 2) := by
  obtain ⟨n, hn, hrn⟩ : ∃ n : ℕ, (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (n : ℝ) = r := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨2, Or.inl rfl, by norm_num⟩
    · exact ⟨4, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨8, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨16, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
  have hr1 : 1 ≤ r := by rw [← hrn]; rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  have hr0 : 0 < r := by linarith
  refine ⟨2 * Real.exp 2, by positivity, fun f eta heta J => ?_⟩
  obtain ⟨D₀, hD₀⟩ := blockVariance_le hRP f J
  refine ⟨D₀, fun D hD j i h nu hν hnu => ?_⟩
  have hL : 0 < logScale D := by
    have h1 := h.1
    have h3 := Real.add_one_le_exp (Real.exp 1)
    have h4 := Real.exp_pos 1
    exact Real.log_pos (by linarith)
  have hσ : 1 / 2 ≤ modelSigma D j := by
    unfold modelSigma modelShift
    have : 0 ≤ (j : ℝ) / logScale D := div_nonneg (Nat.cast_nonneg _) hL.le
    linarith
  set S := badPrimes f
  set σ := modelSigma D j
  set R := retainedCount D j i
  set k := blockDegree D
  set lo := blockLowerEndpoint D J i
  set up := blockEndpoint D J i
  set H : ℕ → Finset ℕ := fun s => (Finset.range (Nat.floor (up s) + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ smallPrimeCutoff D J i < (p : ℝ) ∧ lo s < (p : ℝ) ∧
        (p : ℝ) ≤ up s) with hHdef
  set c : ℕ → ℝ := fun p => normalizedHeckeCoeff f p * (p : ℝ) ^ (-σ) with hcdef
  set Y : ℕ → (ℕ → ℂ) → ℝ := fun s ξ => ∑ p ∈ H s, c p * (ξ p).re with hYdef
  set Z : ℕ → (ℕ → ℂ) → ℂ := fun s ξ =>
    ((Real.exp (Y s ξ) * taylorSum (k s) (-(Y s ξ)) : ℝ) : ℂ) with hZdef
  set ε : ℕ → ℝ := fun s => 2 * Real.exp (-(k s : ℝ) / 2) with hεdef
  have hε0 : ∀ s, 0 ≤ ε s := fun s => by positivity
  -- the target as a telescoping sum
  have hfun : (fun xi : ℕ → ℂ =>
      ((blockRelative R k (fun s => (finitePolynomialEval
        (blockPolynomial f S σ (smallPrimeCutoff D J i) (lo s) (up s))
        (multiplicativeState xi)).re) : ℝ) : ℂ) - 1) =
      ∑ s ∈ Finset.range R, fun ξ => (Z s ξ - 1) * ∏ a ∈ Finset.range s, Z a ξ := by
    funext ξ
    rw [Finset.sum_apply]
    unfold blockRelative
    simp_rw [blockPolynomial_eval_re]
    rw [Complex.ofReal_prod]
    exact prod_sub_one_eq_sum (fun s => Z s ξ) R
  rw [hfun]
  -- dependence on finitely many coordinates
  have hZdep : ∀ s, DependsOnFin (H s) (Z s) := by
    intro s ξ ξ' hξ
    simp only [hZdef, hYdef]
    rw [Finset.sum_congr rfl fun p hp => by rw [hξ p hp]]
  have hZ1dep : ∀ s, DependsOnFin (H s) (fun ξ => Z s ξ - 1) := fun s ξ ξ' hξ => by
    simp only [hZdep s ξ ξ' hξ]
  have hPdep : ∀ s, DependsOnFin ((Finset.range s).biUnion H)
      (fun ξ => ∏ a ∈ Finset.range s, Z a ξ) := by
    intro s ξ ξ' hξ
    refine Finset.prod_congr rfl fun a ha => hZdep a ξ ξ' fun p hp => hξ p ?_
    exact Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
  -- the blocks are separated
  have hsep : ∀ s, s < R → ∀ a < s, ∀ p ∈ H a, ¬ (lo s < (p : ℝ)) := by
    intro s hs a has p hp hlt
    have hpa : (p : ℝ) ≤ up a := (Finset.mem_filter.mp hp).2.2.2.2.2
    have hlo : lo s = up (s - 1) := by
      simp only [lo, up, blockLowerEndpoint, ite_eq_right (show s ≠ 0 by omega)]
    have hle : up a ≤ up (s - 1) := by
      rcases Nat.lt_or_ge a (s - 1) with h1 | h1
      · exact (block_endpoints_strict D J j i h a (s - 1) h1 (by omega)).le
      · rw [show a = s - 1 by omega]
    rw [hlo] at hlt
    linarith
  have hHin : ∀ s, ∀ p ∈ H s, lo s < (p : ℝ) := fun s p hp => (Finset.mem_filter.mp hp).2.2.2.2.1
  -- one block
  have hZ1 : ∀ s, s < R →
      modelNorm nu S eta hnu heta r (fun ξ => Z s ξ - 1) ≤ ε s := by
    intro s hs
    have hH : ∀ p ∈ H s, Nat.Prime p ∧ p ∉ S := fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩
    have hvar := hD₀ D hD j i h s hs
    have hc : ∑ p ∈ H s, c p ^ 2 ≤ (k s : ℝ) / 1000 := by
      refine le_trans ?_ hvar
      have hsub : H s ⊆ (Finset.range (⌊up s⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ lo s < (p : ℝ) ∧ (p : ℝ) ≤ up s) := by
        intro p hp
        have := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨this.1, this.2.1, this.2.2.2.2⟩
      refine le_trans (Finset.sum_le_sum fun p hp => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hH p hp).1.one_lt.le
      have hp0 : (0 : ℝ) < p := by linarith
      have hpow : ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ)⁻¹ := by
        rw [sq, ← Real.rpow_add hp0, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      simp only [hcdef, mul_pow]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hob := oneBlock_taylor_error_le nu S eta hnu heta (H s) hH c (k s) hc (b := 1) one_pos
      le_rfl hn
    simp only [one_mul, one_pow, mul_one] at hob
    rw [modelNorm_def]
    have hint : (∫ ω, ‖Z s (decodePrimeState ω) - 1‖ ^ r
        ∂(primeModelMeasure nu S eta hnu heta)) =
        ∫ ω, |Real.exp (∑ p ∈ H s, c p * (decodePrimeState ω p).re) *
          taylorSum (k s) (-∑ p ∈ H s, c p * (decodePrimeState ω p).re) - 1| ^ n
          ∂(primeModelMeasure nu S eta hnu heta) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hZdef, hYdef]
      rw [← hrn, Real.rpow_natCast]
      congr 1
      rw [show ((Real.exp (∑ p ∈ H s, c p * (decodePrimeState ω p).re) *
          taylorSum (k s) (-∑ p ∈ H s, c p * (decodePrimeState ω p).re) : ℝ) : ℂ) - 1 =
        (((Real.exp (∑ p ∈ H s, c p * (decodePrimeState ω p).re) *
          taylorSum (k s) (-∑ p ∈ H s, c p * (decodePrimeState ω p).re) - 1 : ℝ)) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rw [hint]
    have hI0 : 0 ≤ ∫ ω, |Real.exp (∑ p ∈ H s, c p * (decodePrimeState ω p).re) *
          taylorSum (k s) (-∑ p ∈ H s, c p * (decodePrimeState ω p).re) - 1| ^ n
          ∂(primeModelMeasure nu S eta hnu heta) :=
      integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
    calc (∫ ω, |Real.exp (∑ p ∈ H s, c p * (decodePrimeState ω p).re) *
          taylorSum (k s) (-∑ p ∈ H s, c p * (decodePrimeState ω p).re) - 1| ^ n
          ∂(primeModelMeasure nu S eta hnu heta)) ^ (1 / r)
        ≤ (2 * Real.exp (-((n : ℝ) * (k s) / 2))) ^ (1 / r) :=
          Real.rpow_le_rpow hI0 hob (by positivity)
      _ = 2 ^ (1 / r) * Real.exp (-(k s : ℝ) / 2) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, hrn]
          congr 2
          field_simp
      _ ≤ 2 * Real.exp (-(k s : ℝ) / 2) := by
          gcongr
          calc (2 : ℝ) ^ (1 / r) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by rw [div_le_one hr0]; exact hr1)
            _ = 2 := Real.rpow_one 2
  -- memberships in L^r
  have hmemZ1 : ∀ s, MemLp (fun ω => Z s (decodePrimeState ω) - 1) (ENNReal.ofReal r)
      (primeModelMeasure nu S eta hnu heta) := fun s => dependsOnFin_memLp (hZ1dep s) _
  have hmemP : ∀ s, MemLp (fun ω => ∏ a ∈ Finset.range s, Z a (decodePrimeState ω))
      (ENNReal.ofReal r) (primeModelMeasure nu S eta hnu heta) :=
    fun s => dependsOnFin_memLp (hPdep s) _
  -- the norm of one factor
  have hZn : ∀ s, s < R → modelNorm nu S eta hnu heta r (Z s) ≤ 1 + ε s := by
    intro s hs
    have he : Z s = (fun ξ => Z s ξ - 1) + (fun _ => (1 : ℂ)) := by
      funext ξ; simp
    rw [he]
    refine (modelNorm_add_le hr1 (hmemZ1 s) (memLp_const _)).trans ?_
    rw [modelNorm_const hr0.ne', norm_one]
    linarith [hZ1 s hs]
  -- the norm of the partial products
  have hprod : ∀ s, s ≤ R → modelNorm nu S eta hnu heta r
      (fun ξ => ∏ a ∈ Finset.range s, Z a ξ) ≤ ∏ a ∈ Finset.range s, (1 + ε a) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty]
      rw [modelNorm_const hr0.ne', norm_one]
    | succ s ih =>
      intro hs
      have hfe : (fun ξ => ∏ a ∈ Finset.range (s + 1), Z a ξ) =
          (Z s) * (fun ξ => ∏ a ∈ Finset.range s, Z a ξ) := by
        funext ξ; rw [Finset.prod_range_succ, Pi.mul_apply, mul_comm]
      rw [hfe, modelNorm_mul_eq_of_dependsOn {p : ℕ | lo s < (p : ℝ)}
        (dependsOnFin_measurable_bounded (hZdep s)).1
        (dependsOnFin_measurable_bounded (hPdep s)).1
        (dependsOnFin_set (hZdep s) _ (hHin s)) (dependsOnFin_compl (hPdep s) _ (fun p hp => by
          obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
          exact hsep s (by omega) a (Finset.mem_range.mp ha) p hpa)) r,
        Finset.prod_range_succ, mul_comm]
      exact mul_le_mul (ih (by omega)) (hZn s (by omega)) (modelNorm_nonneg _ _)
        (Finset.prod_nonneg fun a _ => by linarith [hε0 a])
  -- the summands
  have hsummand : ∀ s ∈ Finset.range R, modelNorm nu S eta hnu heta r
      (fun ξ => (Z s ξ - 1) * ∏ a ∈ Finset.range s, Z a ξ) ≤
      ε s * Real.exp (∑ a ∈ Finset.range R, ε a) := by
    intro s hs
    have hsR := Finset.mem_range.mp hs
    have heq : modelNorm nu S eta hnu heta r
        (fun ξ => (Z s ξ - 1) * ∏ a ∈ Finset.range s, Z a ξ) =
        modelNorm nu S eta hnu heta r (fun ξ => Z s ξ - 1) *
          modelNorm nu S eta hnu heta r (fun ξ => ∏ a ∈ Finset.range s, Z a ξ) :=
      modelNorm_mul_eq_of_dependsOn {p : ℕ | lo s < (p : ℝ)}
        (dependsOnFin_measurable_bounded (hZ1dep s)).1
        (dependsOnFin_measurable_bounded (hPdep s)).1
        (dependsOnFin_set (hZ1dep s) _ (hHin s)) (dependsOnFin_compl (hPdep s) _ (fun p hp => by
          obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
          exact hsep s hsR a (Finset.mem_range.mp ha) p hpa)) r
    rw [heq]
    have hP := hprod s hsR.le
    have hPR : ∏ a ∈ Finset.range s, (1 + ε a) ≤ Real.exp (∑ a ∈ Finset.range R, ε a) := by
      calc ∏ a ∈ Finset.range s, (1 + ε a)
          ≤ (∏ a ∈ Finset.range s, (1 + ε a)) * ∏ a ∈ Finset.Ico s R, (1 + ε a) :=
            le_mul_of_one_le_right (Finset.prod_nonneg fun a _ => by linarith [hε0 a])
              (Finset.one_le_prod₀ fun a _ => by linarith [hε0 a])
        _ = ∏ a ∈ Finset.range R, (1 + ε a) := Finset.prod_range_mul_prod_Ico _ hsR.le
        _ ≤ ∏ a ∈ Finset.range R, Real.exp (ε a) :=
            Finset.prod_le_prod₀ (fun a _ => by linarith [hε0 a])
              (fun a _ => by linarith [Real.add_one_le_exp (ε a)])
        _ = Real.exp (∑ a ∈ Finset.range R, ε a) := (Real.exp_sum _ _).symm
    exact mul_le_mul (hZ1 s hsR) (hP.trans hPR) (modelNorm_nonneg _ _) (hε0 s)
  have hsumε : ∑ a ∈ Finset.range R, ε a ≤ 2 * Real.exp (-(stopDegree j i : ℝ) / 2) := by
    simp only [hεdef]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_blockDegree_le D j i) (by norm_num)
  have hK : Real.exp (-(stopDegree j i : ℝ) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) (stopDegree j i); linarith)
  calc modelNorm nu S eta hnu heta r
        (∑ s ∈ Finset.range R, fun ξ => (Z s ξ - 1) * ∏ a ∈ Finset.range s, Z a ξ)
      ≤ ∑ s ∈ Finset.range R, modelNorm nu S eta hnu heta r
          (fun ξ => (Z s ξ - 1) * ∏ a ∈ Finset.range s, Z a ξ) :=
        modelNorm_sum_le hr1 _ fun s _ => by
          have := dependsOnFin_memLp (nu := nu) (hnu := hnu) (heta := heta)
            (dependsOnFin_mono (hZ1dep s) (Finset.subset_union_left
              (s₂ := (Finset.range s).biUnion H)) |>.mul (dependsOnFin_mono (hPdep s)
              Finset.subset_union_right)) (ENNReal.ofReal r)
          exact this
    _ ≤ ∑ s ∈ Finset.range R, ε s * Real.exp (∑ a ∈ Finset.range R, ε a) :=
        Finset.sum_le_sum hsummand
    _ = (∑ s ∈ Finset.range R, ε s) * Real.exp (∑ a ∈ Finset.range R, ε a) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * Real.exp (-(stopDegree j i : ℝ) / 2)) * Real.exp 2 := by
        apply mul_le_mul hsumε (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        positivity
    _ = 2 * Real.exp 2 * Real.exp (-(stopDegree j i : ℝ) / 2) := by ring

/-! ### Local factors and ratios -/

/-- Under Ramanujan–Petersson, `1/16 ≤ ‖L_p(x)‖ ≤ 4` for the reciprocal local polynomial and
`‖x‖ ≤ 3/4`. -/
theorem local_eval_bounds (hRP : RamanujanPetersson) (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {x : ℂ} (hx : ‖x‖ ≤ 3 / 4) :
    ‖(reciprocalLocalPolynomial f p).eval x‖ ≤ 4 ∧
      1 / 16 ≤ ‖(reciprocalLocalPolynomial f p).eval x‖ := by
  rw [reciprocalLocalPolynomial_eval_eq f p x, norm_mul]
  obtain ⟨hα, hβ⟩ := hRP.norm_satake_le_one f p hp
  have hax : ‖satakeAlpha f p * x‖ ≤ 3 / 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg (satakeAlpha f p)]
  have hbx : ‖satakeBeta f p * x‖ ≤ 3 / 4 := by
    rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg (satakeBeta f p)]
  have h1 : ‖1 - satakeAlpha f p * x‖ ≤ 2 := by
    calc ‖1 - satakeAlpha f p * x‖ ≤ ‖(1 : ℂ)‖ + ‖satakeAlpha f p * x‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have h2 : ‖1 - satakeBeta f p * x‖ ≤ 2 := by
    calc ‖1 - satakeBeta f p * x‖ ≤ ‖(1 : ℂ)‖ + ‖satakeBeta f p * x‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have h3 : 1 / 4 ≤ ‖1 - satakeAlpha f p * x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (satakeAlpha f p * x)
    rw [norm_one] at this; linarith
  have h4 : 1 / 4 ≤ ‖1 - satakeBeta f p * x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (satakeBeta f p * x)
    rw [norm_one] at this; linarith
  constructor
  · nlinarith [norm_nonneg (1 - satakeAlpha f p * x), norm_nonneg (1 - satakeBeta f p * x)]
  · nlinarith

/-- The ratio of two values of the reciprocal local polynomial in the disc `‖x‖ ≤ 3/4` is at most
`64`. -/
theorem norm_eval_div_eval_reciprocalLocalPolynomial_le (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) {p : ℕ}
    (hp : p.Prime) {a b : ℂ} (ha : ‖a‖ ≤ 3 / 4) (hb : ‖b‖ ≤ 3 / 4) :
    ‖(reciprocalLocalPolynomial f p).eval a / (reciprocalLocalPolynomial f p).eval b‖ ≤ 64 := by
  obtain ⟨h1, -⟩ := local_eval_bounds hRP f hp ha
  obtain ⟨-, h2⟩ := local_eval_bounds hRP f hp hb
  rw [norm_div, div_le_iff₀ (by linarith)]
  linarith

/-- `‖ξ p^{-s}‖ ≤ 3/4` for `‖ξ‖ ≤ 1` and `Re s ≥ 1/2`. -/
theorem norm_state_mul_cpow_le {p : ℕ} (hp : p.Prime) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : ‖ξ * (p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h0 : 0 ≤ (p : ℝ) ^ (-s.re) := by positivity
  calc ‖ξ‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hξ h0
    _ ≤ 3 / 4 := by linarith

/-- Mean value bound for `s ↦ e^{-L s}` on a right half-plane. -/
theorem exp_neg_mul_sub_le {L c : ℝ} (hL : 0 ≤ L) {s₁ s₂ : ℂ} (h₁ : c ≤ s₁.re)
    (h₂ : c ≤ s₂.re) :
    ‖Complex.exp (-(L : ℂ) * s₁) - Complex.exp (-(L : ℂ) * s₂)‖ ≤
      Real.exp (-L * c) * min 2 (L * ‖s₁ - s₂‖) := by
  have hnorm : ∀ s : ℂ, c ≤ s.re → ‖Complex.exp (-(L : ℂ) * s)‖ ≤ Real.exp (-L * c) := by
    intro s hs
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    nlinarith
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ ?_
  · calc _ ≤ ‖Complex.exp (-(L : ℂ) * s₁)‖ + ‖Complex.exp (-(L : ℂ) * s₂)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hnorm s₁ h₁, hnorm s₂ h₂]
  · have hconv : Convex ℝ {s : ℂ | c ≤ s.re} := by
      have : {s : ℂ | c ≤ s.re} = Complex.re ⁻¹' Set.Ici c := rfl
      rw [this]
      exact (convex_Ici c).linear_preimage Complex.reLm
    have hd : ∀ s ∈ {s : ℂ | c ≤ s.re},
        HasDerivWithinAt (fun s => Complex.exp (-(L : ℂ) * s))
          (Complex.exp (-(L : ℂ) * s) * (-(L : ℂ))) {s : ℂ | c ≤ s.re} s := by
      intro s _
      have := ((hasDerivAt_id s).const_mul (-(L : ℂ))).cexp
      simpa using this.hasDerivWithinAt
    have hbound : ∀ s ∈ {s : ℂ | c ≤ s.re},
        ‖Complex.exp (-(L : ℂ) * s) * (-(L : ℂ))‖ ≤ Real.exp (-L * c) * L := by
      intro s hs
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL]
      exact mul_le_mul_of_nonneg_right (hnorm s hs) hL
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound h₂ h₁
    calc _ ≤ Real.exp (-L * c) * L * ‖s₁ - s₂‖ := this
      _ = _ := by ring

/-- Local difference bounds for `z_a = p^{-s_a}` with `Re s_a ≥ 1/2 + κ`: both
`|z₁² - z₂²|` and `|z₁ - z₂|²` are `O(p^{-1-2κ} min(1, |s₁ - s₂| log p))`. -/
theorem local_difference_bounds {p : ℕ} (hp : p.Prime) {κ : ℝ} {s₁ s₂ : ℂ}
    (h₁ : 1 / 2 + κ ≤ s₁.re) (h₂ : 1 / 2 + κ ≤ s₂.re) :
    ‖((p : ℂ) ^ (-s₁)) ^ 2 - ((p : ℂ) ^ (-s₂)) ^ 2‖ ≤
        2 * ((p : ℝ) ^ (-1 - 2 * κ) * min 1 (‖s₁ - s₂‖ * Real.log p)) ∧
      ‖(p : ℂ) ^ (-s₁) - (p : ℂ) ^ (-s₂)‖ ^ 2 ≤
        4 * ((p : ℝ) ^ (-1 - 2 * κ) * min 1 (‖s₁ - s₂‖ * Real.log p)) := by
  have hp0 : 0 < p := hp.pos
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  set h := ‖s₁ - s₂‖
  have hz : ∀ s : ℂ, (p : ℂ) ^ (-s) = Complex.exp (-((Real.log p : ℝ) : ℂ) * s) := by
    intro s; rw [natCast_cpow_eq_exp hp0]; ring_nf
  have hz2 : ∀ s : ℂ, ((p : ℂ) ^ (-s)) ^ 2 = Complex.exp (-((2 * Real.log p : ℝ) : ℂ) * s) := by
    intro s; rw [hz, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hexp1 : Real.exp (-Real.log p * (1 / 2 + κ)) ^ 2 = (p : ℝ) ^ (-1 - 2 * κ) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hpR]; congr 1; push_cast; ring
  have hexp2 : Real.exp (-(2 * Real.log p) * (1 / 2 + κ)) = (p : ℝ) ^ (-1 - 2 * κ) := by
    rw [Real.rpow_def_of_pos hpR]; congr 1; ring
  have hm0 : 0 ≤ min 1 (h * Real.log p) := le_min zero_le_one (mul_nonneg (norm_nonneg _) hlog)
  constructor
  · rw [hz2, hz2]
    refine (exp_neg_mul_sub_le (by positivity) h₁ h₂).trans ?_
    rw [hexp2]
    have : min 2 (2 * Real.log p * h) ≤ 2 * min 1 (h * Real.log p) := by
      rw [show 2 * Real.log p * h = 2 * (h * Real.log p) by ring]
      rcases le_total (h * Real.log p) 1 with hx | hx
      · rw [min_eq_right hx]; exact min_le_right _ _
      · rw [min_eq_left hx]; linarith [min_le_left (2 : ℝ) (2 * (h * Real.log p))]
    have hp' : 0 ≤ (p : ℝ) ^ (-1 - 2 * κ) := by positivity
    nlinarith
  · rw [hz, hz]
    have hb := exp_neg_mul_sub_le hlog h₁ h₂
    have hb0 : 0 ≤ ‖Complex.exp (-((Real.log p : ℝ) : ℂ) * s₁) -
        Complex.exp (-((Real.log p : ℝ) : ℂ) * s₂)‖ := norm_nonneg _
    have hsq := pow_le_pow_left₀ hb0 hb 2
    refine hsq.trans ?_
    rw [mul_pow, hexp1]
    have : min 2 (Real.log p * h) ^ 2 ≤ 4 * min 1 (h * Real.log p) := by
      rw [mul_comm (Real.log p) h]
      set x := h * Real.log p
      have hx : 0 ≤ x := mul_nonneg (norm_nonneg _) hlog
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_right (by linarith), min_eq_right hx1]; nlinarith
      · rw [min_eq_left hx1]
        have := min_le_left 2 x
        have := le_min (show (0:ℝ) ≤ 2 by norm_num) hx
        nlinarith
    have hp' : 0 ≤ (p : ℝ) ^ (-1 - 2 * κ) := by positivity
    nlinarith

section ProdNorm

variable {nu : ℕ → ℝ} {S : Finset ℕ} {eta : ℕ → ℂ}
  {hnu : ∀ p, Nat.Prime p → p ∉ S → nu p ∈ Set.Icc (0 : ℝ) 1}
  {heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)}

/-- The model norm of a product of one-coordinate factors is the product of their norms. -/
theorem modelNorm_prod_single (H : Finset ℕ) (g : ℕ → (ℕ → ℂ) → ℂ)
    (hg : ∀ p, DependsOnFin {p} (g p)) (r : ℝ) :
    modelNorm nu S eta hnu heta r (fun ξ => ∏ p ∈ H, g p ξ) =
      ∏ p ∈ H, modelNorm nu S eta hnu heta r (g p) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases hr : r = 0
    · simp [modelNorm_def, hr]
    · rw [modelNorm_const hr, norm_one]
  | insert a T ha ih =>
    have hT : DependsOnFin T (fun ξ => ∏ p ∈ T, g p ξ) := fun ξ ξ' hξ =>
      Finset.prod_congr rfl fun p hp => hg p ξ ξ' fun q hq => by
        rw [Finset.mem_singleton.mp hq]; exact hξ p hp
    have hfe : (fun ξ => ∏ p ∈ insert a T, g p ξ) = (g a) * (fun ξ => ∏ p ∈ T, g p ξ) := by
      funext ξ; rw [Finset.prod_insert ha, Pi.mul_apply]
    rw [hfe, modelNorm_mul_eq_of_dependsOn {a}
      (dependsOnFin_measurable_bounded (hg a)).1 (dependsOnFin_measurable_bounded hT).1
      (dependsOnFin_set (hg a) _ (fun p hp => by simpa using hp))
      (dependsOnFin_compl hT _ (fun p hp => by
        simp only [Set.mem_singleton_iff]; rintro rfl; exact ha hp)) r,
      ih, Finset.prod_insert ha]

end ProdNorm

end AnalyticRankExpDecay

end
