module

public import AnalyticRankExpDecay.PrimeModel.Defs
public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.NewForms.SatakeBound
import AnalyticRankExpDecay.PrimeModel.BlockPartition
import AnalyticRankExpDecay.PrimeModel.DegreeBudget
import AnalyticRankExpDecay.PrimeModel.DriftBounds
import AnalyticRankExpDecay.PrimeModel.EulerRatios.BlockPolynomials
import AnalyticRankExpDecay.PrimeModel.EulerRatios.DirichletSeries
import AnalyticRankExpDecay.PrimeModel.EulerRatios.PrimeSums
import AnalyticRankExpDecay.PrimeModel.FiniteDependence
import AnalyticRankExpDecay.PrimeModel.LiteralEvaluation
import AnalyticRankExpDecay.PrimeModel.MultiplicativeState
import AnalyticRankExpDecay.PrimeModel.Norms
import AnalyticRankExpDecay.PrimeModel.RelativeError
import AnalyticRankExpDecay.PrimeModel.SatakeSeries
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The auxiliary mixed model norm

For a newform `f`, a class `(s₀, a)` and admissible band data `(D, J, j, i)`, the auxiliary
polynomial `B_i` evaluated at a model state factors as
`B_i(ξ) L(s, f; ξ) = E_S(σ) M_{≤Z}(ξ) ℛ_i(ξ) L_{>Z}(s, f; ξ)`, the product of the fixed
reciprocal, the small reciprocal product, the relative factor `ℛ_i` (block product times local
relative error) and the tail of the model `L`-function beyond `Z`. The factors depend on
disjoint sets of coordinates, so the model norm of the product is bounded by Hölder's
inequality and the norm bounds for the block product (`blockRelative_sub_one_modelNorm_le`), the
local relative error (`modelNorm_localRelative_sub_one_le`), the small reciprocal product
(`smallReciprocalProduct_ratio_modelNorm_le`) and the Euler tail
(`modelEulerTail_modelNorm_le`). Deligne's bound
`|α_f(p)|, |β_f(p)| ≤ 1` controls the local factors `Q_{f,p}(ξ_p p^{-s})` for `Re s ≥ 1/2`.

## Main results

* `band_model_norm_le`: `‖B_i L(1/2 + δ/2 + it, f; ξ)‖_{2,ν} ≤ C [1 + (j θ_i)⁻¹]⁵ (1 + |t|/δ)³⁴`
  uniformly in the band data, `t` and the law `ν`.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology MeasureTheory

/-! ### The auxiliary relative factor -/

/-- `𝒯_i(ξ)` (the block factor in `ℛ_i`), matching exactly the second argument of
`auxiliaryRelative` in `auxiliaryPolynomial_eval_eq`. -/
private noncomputable def auxBlockFactorAt (f : HolomorphicNewform) (S : Finset ℕ) (D : ℝ)
    (J j i : ℕ) (xi : ℕ → ℂ) : ℂ :=
  ((blockRelative (retainedCount D j i) (blockDegree D)
    (fun s => (finitePolynomialEval
      (blockPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
        (blockLowerEndpoint D J i s) (blockEndpoint D J i s))
          (multiplicativeState xi)).re) : ℝ) : ℂ)

/-- `𝒞_i(ξ)` (the local relative factor in `ℛ_i`), matching exactly the third argument of
`auxiliaryRelative` in `auxiliaryPolynomial_eval_eq`: notice the correction polynomial is
read through `constantAtUnit`, as there. -/
private noncomputable def auxLocalFactorAt (f : HolomorphicNewform) (S : Finset ℕ) (D : ℝ)
    (J j i : ℕ) (xi : ℕ → ℂ) : ℂ :=
  localRelative
    (finitePolynomialEval
      (smallReciprocal f S (modelSigma D j) (smallPrimeCutoff D J i) (smallPrimeDegree D J i))
      (multiplicativeState xi))
    (smallReciprocalProduct f S xi (modelSigma D j : ℂ) (smallPrimeCutoff D J i))
    (finitePolynomialEval
      (constantAtUnit
        (correctionPolynomial f S (modelSigma D j) (smallPrimeCutoff D J i)
          (finalEndpoint D J j i))) (multiplicativeState xi))
    (localLogRemainder f S xi (modelSigma D j) (smallPrimeCutoff D J i) (finalEndpoint D J j i))

/-- `ℛ_i(ξ) = 𝒯_i(ξ) · 𝒞_i(ξ)`. -/
private noncomputable def auxRelativeAt (f : HolomorphicNewform) (S : Finset ℕ) (D : ℝ)
    (J j i : ℕ) (xi : ℕ → ℂ) : ℂ :=
  auxiliaryRelative (auxBlockFactorAt f S D J j i xi) (auxLocalFactorAt f S D J j i xi)

/-- The exact auxiliary comparison with our definitions of the relative factor (a pointwise
restatement of `auxiliaryPolynomial_eval_eq`). -/
private lemma auxiliaryPolynomial_eval_eq_auxRelativeAt (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (S : Finset ℕ) (hS : badPrimes f ⊆ S) (eta : ℕ → ℂ) {D : ℝ} {J j i : ℕ}
    (hband : ModelBandData D J j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) (hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i)
    (hR : 1 ≤ retainedCount D j i) (ξ : ℕ → ℂ) (hξ : ∀ p, ξ p = -1 ∨ ξ p = 0 ∨ ξ p = 1) :
    finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) =
      (fixedReciprocal f S eta (modelSigma D j) : ℂ) *
        smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (finalEndpoint D J j i) *
        auxRelativeAt f S D J j i ξ := by
  simpa [auxBlockFactorAt, auxLocalFactorAt, auxRelativeAt] using
    auxiliaryPolynomial_eval_eq (hRP := hRP) (hS := hS) (eta := eta) (hband := hband) (hy := hy)
      (hyZ := hyZ) (hR := hR) (ξ := ξ) (hξ := hξ)

/-! ### Satake parameters and the local factors -/

-- |z| for z = a · p^{-w} with |a| ≤ 1 and Re w ≥ 1/2
/-- The norm of a natural-number complex power: `‖(p : ℂ) ^ w‖ = p ^ w.re`. -/
private lemma norm_cpow_natCast (p : ℕ) (hp1 : 1 ≤ p) (w : ℂ) :
    ‖(p : ℂ) ^ w‖ = (p : ℝ) ^ w.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp1 : 0 < (p : ℝ)) w

/-- `‖ξ_p · p^{-s}‖ ≤ p^{-Re s}` when `‖ξ_p‖ ≤ 1`. -/
private lemma state_times_cpow_norm_le (p : ℕ) (hp1 : 1 ≤ p) (a : ℂ) (ha : ‖a‖ ≤ 1)
    (s : ℂ) : ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
  rw [norm_mul]
  calc
    ‖a‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * (p : ℝ) ^ (-s.re) := by
      exact mul_le_mul ha (le_of_eq (norm_cpow_natCast p hp1 (-s))) (by positivity)
        (by positivity)
    _ = (p : ℝ) ^ (-s.re) := by rw [one_mul]

/-- `p^{-1/2} < 1` for a prime `p`. -/
private lemma rpow_half_lt_one (p : ℕ) (hp : p.Prime) : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.Prime.one_lt hp)
  have hgt : (1 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast (Nat.Prime.pos hp) : 0 < (p : ℝ))]
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hlt : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (p : ℝ) := by nlinarith
    have hone : Real.exp (0 : ℝ) < Real.exp ((1 / 2 : ℝ) * Real.log (p : ℝ)) :=
      (Real.exp_lt_exp.2 hlt)
    simpa using hone
  rw [Real.rpow_neg (le_of_lt (by exact_mod_cast (Nat.Prime.pos hp) : (0 : ℝ) < (p : ℝ)))]
  exact inv_lt_one_of_one_lt₀ hgt

/-- `0 ≤ p^{-1/2}`. -/
private lemma rpow_half_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_nonneg (le_of_lt (by exact_mod_cast (Nat.Prime.pos hp) : (0 : ℝ) < (p : ℝ)))
    (-(1 / 2 : ℝ))

/-- `0 ≤ 1 - p^{-1/2}`. -/
private lemma one_sub_rpow_half_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
  le_of_lt (sub_pos.mpr (rpow_half_lt_one p hp))

/-- Upper bound for the reciprocal local polynomial: `|Q_{f,p}(z)| ≤ (1 + p^{-1/2})²` when
`‖z‖ ≤ p^{-1/2}` and `p` is prime. -/
private lemma localFactor_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) (z : ℂ) (hz : ‖z‖ ≤ p ^ (-(1 / 2 : ℝ))) :
    ‖(reciprocalLocalPolynomial f p).eval z‖ ≤
      (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
  rw [reciprocalLocalPolynomial_eval_eq_satake]
  rw [norm_mul]
  have h1 (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖1 - a * z‖ ≤ 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      ‖1 - a * z‖ ≤ ‖1‖ + ‖a * z‖ := norm_sub_le _ _
      _ =  1 + ‖a‖ * ‖z‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr
      _ = 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [one_mul]
  calc
    ‖1 - satakeAlpha f p * z‖ * ‖1 - satakeBeta f p * z‖
        ≤ (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) * (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul (h1 (satakeAlpha f p) (hRP.norm_satake_le_one f p hp).1)
        (h1 (satakeBeta f p) (hRP.norm_satake_le_one f p hp).2) (norm_nonneg _)
        (by exact add_nonneg zero_le_one (rpow_half_nonneg p hp))
    _ = (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring

/-- Lower bound for the reciprocal local polynomial: `(1 - p^{-1/2})² ≤ |Q_{f,p}(z)|` when
`‖z‖ ≤ p^{-1/2}` and `p` is prime. -/
private lemma localFactor_norm_ge (hRP : RamanujanPetersson) (f : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) (z : ℂ) (hz : ‖z‖ ≤ p ^ (-(1 / 2 : ℝ))) :
    (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ‖(reciprocalLocalPolynomial f p).eval z‖ := by
  have h1 (a : ℂ) (ha : ‖a‖ ≤ 1) : 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖1 - a * z‖ := by
    have haz : ‖a * z‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul]
      calc
        ‖a‖ * ‖z‖ ≤ 1 * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul ha hz (norm_nonneg _) (by positivity)
        _ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    calc
      1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - ‖a * z‖ := by linarith
      _ = ‖(1 : ℂ)‖ - ‖a * z‖ := by simp
      _ ≤ ‖1 - a * z‖ := by
        rw [norm_one]
        have h := norm_add_le ((1 : ℂ) - a * z) (a * z)
        have hab : (1 - a * z) + a * z = 1 := by ring
        rw [hab, norm_one] at h
        linarith
  calc
    (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2
        = (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ ‖1 - satakeAlpha f p * z‖ * ‖1 - satakeBeta f p * z‖ :=
      mul_le_mul (h1 (satakeAlpha f p) (hRP.norm_satake_le_one f p hp).1)
        (h1 (satakeBeta f p) (hRP.norm_satake_le_one f p hp).2) (one_sub_rpow_half_nonneg p hp)
        (norm_nonneg _)
    _ = ‖(1 - satakeAlpha f p * z) * (1 - satakeBeta f p * z)‖ := by rw [norm_mul]
    _ = ‖(reciprocalLocalPolynomial f p).eval z‖ := by rw [reciprocalLocalPolynomial_eval_eq_satake]

/-- The reciprocal local polynomial is nonzero at small arguments. -/
private lemma localFactor_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) (z : ℂ) (hz : ‖z‖ ≤ p ^ (-(1 / 2 : ℝ))) :
    (reciprocalLocalPolynomial f p).eval z ≠ 0 := by
  have hpos : 0 < (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    nlinarith [sub_pos.mpr (rpow_half_lt_one p hp)]
  intro hz0
  have : (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 0 := by
    simpa [hz0] using localFactor_norm_ge hRP f p hp z hz
  nlinarith

/-! ### Finite products of nonnegative reals -/

/-- Pointwise product inequality for finite products of nonnegative reals. -/
private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      exact mul_le_mul (hfg a (by simp))
        (ih (fun x hx => hf x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
          (fun x hx => hfg x (by simp [hx])))
        (Finset.prod_nonneg (fun x hx => hf x (by simp [hx]))) (hg a (by simp))

/-- Pointwise product inequality for finite products of nonnegative reals, the other side. -/
private lemma prod_ge_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (hfg : ∀ x ∈ s, g x ≤ f x) :
    (∏ x ∈ s, g x) ≤ (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      exact mul_le_mul (hfg a (by simp))
        (ih (fun x hx => hf x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
          (fun x hx => hfg x (by simp [hx])))
        (Finset.prod_nonneg (fun x hx => hg x (by simp [hx]))) (hf a (by simp))

/-- `⌊p ≤ Z⌋`-alignment: `(p : ℝ) ≤ Z ↔ p ≤ Nat.floor Z` for `0 ≤ Z`. -/
private lemma natCast_le_floor_iff (p : ℕ) (Z : ℝ)
    (hZ : 0 ≤ Z) : (p : ℝ) ≤ Z ↔ p ≤ Nat.floor Z := by
  exact (Nat.le_floor_iff hZ).symm

/-- The index set of `smallReciprocalProduct` is `goodPrimePrefix`. -/
private lemma goodPrimePrefix_eq (S : Finset ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    goodPrimePrefix S Z = (Finset.range (Nat.floor Z + 1)).filter
      (fun p => p.Prime ∧ p ∉ S ∧ (p : ℝ) ≤ Z) := by
  ext p
  simp only [goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    Nat.lt_add_one_iff, natCast_le_floor_iff p Z hZ]
  constructor
  · intro hp
    exact ⟨hp.1.2, hp.2.1, hp.2.2, hp.1.2⟩
  · intro hp
    exact ⟨⟨hp.right.1.two_le, hp.left⟩, hp.right.1, hp.right.2.1⟩

/-- `‖ξ_p · p^{-s}‖ ≤ p^{-1/2}` for a state with `‖ξ_p‖ ≤ 1`, `p` prime and `Re s ≥ 1/2`. -/
private lemma state_times_cpow_half_le (p : ℕ) (hp : p.Prime) (a : ℂ) (ha : ‖a‖ ≤ 1)
    (s : ℂ) (hRe : (1 / 2 : ℝ) ≤ s.re) :
    ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  calc
    ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) :=
      state_times_cpow_norm_le p (Nat.Prime.one_le hp) a ha s
    _ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (Nat.Prime.one_le hp) : (1 : ℝ) ≤ (p : ℝ)) ?_
      linarith

/-- The local factor is nonzero at `a · p^{-s}` for `‖a‖ ≤ 1`. -/
private lemma localFactor_ne_zero_of_norm_le_one (hRP : RamanujanPetersson)
    (f : HolomorphicNewform) (p : ℕ)
    (hp : p.Prime) (a : ℂ) (ha : ‖a‖ ≤ 1) (s : ℂ) (hRe : (1 / 2 : ℝ) ≤ s.re) :
    (reciprocalLocalPolynomial f p).eval (a * (p : ℂ) ^ (-s)) ≠ 0 :=
  localFactor_ne_zero hRP f p hp (a * (p : ℂ) ^ (-s)) (state_times_cpow_half_le p hp a ha s hRe)

/-- The fixed Euler factor is nonzero. -/
private lemma fixedEulerFactor_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ)
    (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (s : ℂ) (hRe : (1 / 2 : ℝ) ≤ s.re) : fixedEulerFactor f S eta s ≠ 0 := by
  unfold fixedEulerFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact inv_ne_zero (localFactor_ne_zero_of_norm_le_one hRP f p (hSpr p hp) (eta p)
    (norm_le_one_of_mem_states (heta p hp)) s hRe)

/-- The small reciprocal product is nonzero. -/
private lemma smallReciprocalProduct_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (xi : ℕ → ℂ) (hxi : ∀ p : ℕ, ‖xi p‖ ≤ 1) (s : ℂ)
    (hRe : (1 / 2 : ℝ) ≤ s.re) (x : ℝ) : smallReciprocalProduct f S xi s x ≠ 0 := by
  unfold smallReciprocalProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp' : p.Prime ∧ p ∉ S ∧ (p : ℝ) ≤ x := (Finset.mem_filter.mp hp).2
  exact localFactor_ne_zero hRP f p hp'.1 (xi p * (p : ℂ) ^ (-s))
    (state_times_cpow_half_le p hp'.1 (xi p) (hxi p) s hRe)

/-- `finiteGoodEuler` is nonzero. -/
private lemma finiteGoodEuler_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (H : Finset ℕ) (hH : ∀ p ∈ H, p.Prime) (xi : ℕ → ℂ) (hxi : ∀ p : ℕ, ‖xi p‖ ≤ 1) (s : ℂ)
    (hRe : (1 / 2 : ℝ) ≤ s.re) : finiteGoodEuler f H xi s ≠ 0 := by
  unfold finiteGoodEuler
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact inv_ne_zero (localFactor_ne_zero_of_norm_le_one hRP f p (hH p hp) (xi p) (hxi p) s hRe)

/-- `prefixEuler` is nonzero at `Z` with `Re s ≥ 1/2`. -/
private lemma prefixEuler_ne_zero (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (xi : ℕ → ℂ) (hxi : ∀ p : ℕ, ‖xi p‖ ≤ 1) (Z : ℝ) (s : ℂ)
    (hRe : (1 / 2 : ℝ) ≤ s.re) : prefixEuler f S eta xi Z s ≠ 0 := by
  unfold prefixEuler
  rw [finiteEuler]
  exact mul_ne_zero (fixedEulerFactor_ne_zero hRP f S hSpr eta heta s hRe)
    (finiteGoodEuler_ne_zero hRP f (goodPrimePrefix S Z)
      (by intro p hp; exact (Finset.mem_filter.mp hp).2.1) xi hxi s hRe)

/-- `L_{≤x}(s) = L_S(s) · Q_{≤x}(s)⁻¹`. -/
private lemma prefixEuler_eq (f : HolomorphicNewform) (S : Finset ℕ) (eta xi : ℕ → ℂ)
    (x : ℝ) (hZ : 0 ≤ x) (s : ℂ) : prefixEuler f S eta xi x s =
      fixedEulerFactor f S eta s * (smallReciprocalProduct f S xi s x)⁻¹ := by
  unfold prefixEuler finiteEuler
  congr 1
  unfold finiteGoodEuler smallReciprocalProduct
  rw [goodPrimePrefix_eq S x hZ]
  rw [Finset.prod_inv_distrib]

/-! ### Fixed-factor and small-product bounds -/

/-- `a ≤ b` with `0 < a` gives `b⁻¹ ≤ a⁻¹`. -/
private lemma inv_le_inv_of_pos_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  simpa [one_div] using (one_div_le_one_div_of_le ha hab)

/-- `‖L_S(s)‖ ≤ ∏_{p ∈ S} (1 - p^{-1/2})⁻²` for `Re s ≥ 1/2`. -/
private lemma fixedEulerFactor_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ)
    (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (s : ℂ) (hRe : (1 / 2 : ℝ) ≤ s.re) :
    ‖fixedEulerFactor f S eta s‖ ≤
      ∏ p ∈ S, ((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹ := by
  unfold fixedEulerFactor
  rw [norm_prod]
  simp_rw [norm_inv]
  refine prod_le_prod_of_nonneg S
    (fun p => ‖(reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s))‖⁻¹)
    (fun p => ((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹) ?hf ?hg ?hfg
  · intro p hp
    exact inv_nonneg.mpr (norm_nonneg _)
  · intro p hp
    exact inv_nonneg.mpr (sq_nonneg _)
  · intro p hp
    have hge : (1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        ‖(reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s))‖ :=
      localFactor_norm_ge hRP f p (hSpr p hp) (eta p * (p : ℂ) ^ (-s))
        (state_times_cpow_half_le p (hSpr p hp) (eta p) (norm_le_one_of_mem_states
          (heta p hp)) s hRe)
    exact inv_le_inv_of_pos_le
      (by exact sq_pos_of_pos (sub_pos.mpr (rpow_half_lt_one p (hSpr p hp)))) hge

/-- `∏_{p ∈ S} (1 + p^{-1/2})⁻² ≤ ‖L_S(s)‖` for `Re s ≥ 1/2`. -/
private lemma fixedEulerFactor_norm_ge (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ)
    (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (s : ℂ) (hRe : (1 / 2 : ℝ) ≤ s.re) :
    (∏ p ∈ S, ((1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹) ≤ ‖fixedEulerFactor f S eta s‖ := by
  unfold fixedEulerFactor
  rw [norm_prod]
  simp_rw [norm_inv]
  refine prod_ge_prod_of_nonneg S
    (fun p => ‖(reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s))‖⁻¹)
    (fun p => ((1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹) ?hf ?hg ?hfg
  · intro p hp
    exact inv_nonneg.mpr (norm_nonneg _)
  · intro p hp
    exact inv_nonneg.mpr (sq_nonneg _)
  · intro p hp
    have hle : ‖(reciprocalLocalPolynomial f p).eval (eta p * (p : ℂ) ^ (-s))‖ ≤
        (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 :=
      localFactor_norm_le hRP f p (hSpr p hp) (eta p * (p : ℂ) ^ (-s))
        (state_times_cpow_half_le p (hSpr p hp) (eta p) (norm_le_one_of_mem_states
          (heta p hp)) s hRe)
    exact inv_le_inv_of_pos_le
      (by exact norm_pos_iff.mpr (localFactor_ne_zero_of_norm_le_one hRP f p (hSpr p hp) (eta p)
        (norm_le_one_of_mem_states (heta p hp)) s hRe)) hle

/-- Bound for the fixed ratio `|L_S(s) / L_S(σ)|`. -/
private lemma fixedRatio_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ) (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ))
    (σ s : ℂ) (hReσ : (1 / 2 : ℝ) ≤ σ.re) (hRes : (1 / 2 : ℝ) ≤ s.re) :
    ‖(fixedEulerFactor f S eta σ)⁻¹ * fixedEulerFactor f S eta s‖ ≤
      (∏ p ∈ S, ((1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) *
        (∏ p ∈ S, ((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹) := by
  rw [norm_mul]
  have h1 : ‖(fixedEulerFactor f S eta σ)⁻¹‖ ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have hge := fixedEulerFactor_norm_ge hRP f S hSpr eta heta σ hReσ
    -- ‖L_S(σ)‖⁻¹ ≤ (∏ ((1+p^{-1/2})²)⁻¹)⁻¹ = ∏ (1+p^{-1/2})²
    rw [norm_inv]
    have hgt0 : 0 < ∏ p ∈ S, ((1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹ := by
      apply Finset.prod_pos
      intro p hp
      positivity
    have hinv := inv_le_inv_of_pos_le hgt0 hge
    -- (∏ ((1+p^{-1/2})²)⁻¹)⁻¹ = ∏ (1+p^{-1/2})²
    rw [Finset.prod_inv_distrib] at hinv
    simpa using hinv
  exact mul_le_mul h1 (fixedEulerFactor_norm_le hRP f S hSpr eta heta s hRes) (norm_nonneg _)
    (Finset.prod_nonneg (fun p hp => by positivity))

/-! ### The pointwise factorization -/

/-- `B_i(ξ) · modelL(ξ, s) = [E_S(σ)L_S(s)] · [Q(σ)/Q(s)] · ℛ_i(ξ) · L^∘_{>Z}(s, ξ)`. -/
private lemma band_model_identity (hRP : RamanujanPetersson) (f : HolomorphicNewform) (S : Finset ℕ)
    (hSbd : badPrimes f ⊆ S) (hSpr : ∀ p ∈ S, p.Prime) (eta : ℕ → ℂ)
    (heta : ∀ p ∈ S, eta p ∈ ({-1, 0, 1} : Set ℂ)) {D : ℝ} {J j i : ℕ}
    (hband : ModelBandData D J j i)
    (hy : 5 ≤ smallPrimeCutoff D J i) (hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i)
    (hR : 1 ≤ retainedCount D j i) (hδ : 0 ≤ modelShift D j)
    (t : ℝ) (ξ : ℕ → ℂ) (hξ : ∀ p, ξ p = -1 ∨ ξ p = 0 ∨ ξ p = 1) :
    finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) *
      modelL f S eta ξ ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) =
    ((fixedReciprocal f S eta (modelSigma D j) : ℂ) *
        fixedEulerFactor f S eta ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) *
      (smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (finalEndpoint D J j i) /
        smallReciprocalProduct f S ξ
          ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)
          (finalEndpoint D J j i)) *
      auxRelativeAt f S D J j i ξ *
      modelEulerTail f S eta ξ (finalEndpoint D J j i)
        ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) := by
  let σ : ℝ := modelSigma D j
  let s : ℂ := (((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I
  let Z : ℝ := finalEndpoint D J j i
  have hxi : ∀ p : ℕ, ‖ξ p‖ ≤ 1 := by
    intro p
    rcases hξ p with hp | hp | hp <;> simp [hp]
  have hRe : (1 / 2 : ℝ) ≤ s.re := by
    dsimp [s]
    simp
    linarith [hδ]
  have hZ0 : 0 ≤ Z := by
    dsimp [Z]
    exact le_trans (by linarith [hy]) hyZ
  have hpre0 : prefixEuler f S eta ξ Z s ≠ 0 :=
    prefixEuler_ne_zero hRP f S hSpr eta heta ξ hxi Z s hRe
  have hmod : modelL f S eta ξ s = prefixEuler f S eta ξ Z s * modelEulerTail f S eta ξ Z s := by
    unfold modelEulerTail
    field_simp [hpre0]
  have hB : finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) *
      prefixEuler f S eta ξ Z s =
      ((fixedReciprocal f S eta σ : ℂ) * fixedEulerFactor f S eta s) *
        (smallReciprocalProduct f S ξ (σ : ℂ) Z / smallReciprocalProduct f S ξ s Z) *
        auxRelativeAt f S D J j i ξ := by
    rw [auxiliaryPolynomial_eval_eq_auxRelativeAt hRP f S hSbd eta hband hy hyZ hR ξ hξ]
    rw [prefixEuler_eq f S eta ξ Z hZ0 s]
    have hQ0 : smallReciprocalProduct f S ξ s Z ≠ 0 :=
      smallReciprocalProduct_ne_zero hRP f S ξ hxi s hRe Z
    field_simp [hQ0]
    ring
  calc
    finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) *
        modelL f S eta ξ s
        = finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) *
            (prefixEuler f S eta ξ Z s * modelEulerTail f S eta ξ Z s) := by rw [hmod]
    _ = (finitePolynomialEval (auxiliaryPolynomial f S eta D J j i) (multiplicativeState ξ) *
            prefixEuler f S eta ξ Z s) * modelEulerTail f S eta ξ Z s := by ring
    _ = ((fixedReciprocal f S eta σ : ℂ) * fixedEulerFactor f S eta s) *
          (smallReciprocalProduct f S ξ (σ : ℂ) Z / smallReciprocalProduct f S ξ s Z) *
          auxRelativeAt f S D J j i ξ * modelEulerTail f S eta ξ Z s := by rw [hB]
    _ = ((fixedReciprocal f S eta (modelSigma D j) : ℂ) *
          fixedEulerFactor f S eta
            ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) *
          (smallReciprocalProduct f S ξ (modelSigma D j : ℂ) (finalEndpoint D J j i) /
            smallReciprocalProduct f S ξ
              ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)
              (finalEndpoint D J j i)) *
          auxRelativeAt f S D J j i ξ *
          modelEulerTail f S eta ξ (finalEndpoint D J j i)
            ((((1 / 2 + modelShift D j / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I) := by
            dsimp [σ, s, Z]

/-! ### Dependence on coordinates -/

private lemma finitePolynomialEval_congr_of_support (a : ℕ →₀ ℂ) {ξ ξ' : ℕ → ℂ}
    (h : ∀ n ∈ a.support, ∀ p ∈ n.primeFactors, ξ p = ξ' p) :
    finitePolynomialEval a (multiplicativeState ξ) =
      finitePolynomialEval a (multiplicativeState ξ') := by
  unfold finitePolynomialEval
  exact Finset.sum_congr rfl fun n hn => by rw [multiplicativeState_congr_primeFactors (h n hn)]

private lemma mem_support_sum_single {ι : Type*} {s : Finset ι} {g : ι → ℕ} {c : ι → ℂ}
    {n : ℕ} (hn : n ∈ (∑ i ∈ s, Finsupp.single (g i) (c i)).support) : ∃ i ∈ s, n = g i := by
  classical
  obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hn)
  exact ⟨i, hi, Finset.mem_singleton.mp (Finsupp.support_single_subset hni)⟩

private lemma blockPolynomial_support_prime_le {f : HolomorphicNewform} {S : Finset ℕ}
    {σ y lower upper : ℝ} {n : ℕ}
    (hn : n ∈ (blockPolynomial f S σ y lower upper).support) : n.Prime ∧ (n : ℝ) ≤ upper := by
  unfold blockPolynomial at hn
  obtain ⟨p, hp, rfl⟩ := mem_support_sum_single hn
  have := (Finset.mem_filter.mp hp).2
  exact ⟨this.1, this.2.2.2.2⟩

private lemma smallReciprocal_support_prime_le {f : HolomorphicNewform} {S : Finset ℕ}
    {σ y : ℝ} {ny n : ℕ} (hn : n ∈ (smallReciprocal f S σ y ny).support) :
    ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y := by
  classical
  unfold smallReciprocal at hn
  obtain ⟨m, hm, rfl⟩ := mem_support_sum_single hn
  have := (Finset.mem_filter.mp hm).2
  exact fun p hp hpm => (this.1 p hp hpm).2

private lemma constantAtUnit_correction_support {f : HolomorphicNewform} {S : Finset ℕ}
    {σ y z : ℝ} {n : ℕ}
    (hn : n ∈ (constantAtUnit (correctionPolynomial f S σ y z)).support) :
    n = 1 ∨ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ (n = p ^ 2 ∨ n = p ^ 3) := by
  classical
  unfold constantAtUnit at hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h1 | h2
  · left
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
  · right
    rw [Finsupp.support_erase, Finset.mem_erase] at h2
    obtain ⟨hn0, h2⟩ := h2
    unfold correctionPolynomial at h2
    rcases Finset.mem_union.mp (Finsupp.support_add h2) with h3 | h4
    · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h3)) hn0
    · obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h4)
      have hp' := (Finset.mem_filter.mp hp).2
      refine ⟨p, hp'.1, hp'.2.2.2, ?_⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hnp) with h5 | h6
      · left; exact Finset.mem_singleton.mp (Finsupp.support_single_subset h5)
      · right; exact Finset.mem_singleton.mp (Finsupp.support_single_subset h6)

/-- Clamping a state into `{-1, 0, 1}`. -/
private noncomputable def clampState (ξ : ℕ → ℂ) : ℕ → ℂ :=
  decodePrimeState (fun p => encodePrimeState (ξ p))

private lemma clampState_decodePrimeState (ω : ℕ → Fin 3) :
    clampState (decodePrimeState ω) = decodePrimeState ω := by
  funext p
  simp only [clampState, decodePrimeState]
  generalize ω p = k
  fin_cases k <;> norm_num [encodePrimeState]

/-! ### The tail beyond `Z` -/

private lemma modelL_congr_of_eventually {f : HolomorphicNewform} {S : Finset ℕ} {η ξ ξ' : ℕ → ℂ}
    {s : ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ T : ℕ in atTop, prefixEuler f S η ξ' (T : ℝ) s = c * prefixEuler f S η ξ (T : ℝ) s) :
    modelL f S η ξ' s = c * modelL f S η ξ s := by
  unfold modelL
  by_cases hu : ∃ l : ℂ, Tendsto (fun T : ℕ => prefixEuler f S η ξ (T : ℝ) s) atTop (𝓝 l)
  · have hv : Tendsto (fun T : ℕ => prefixEuler f S η ξ' (T : ℝ) s) atTop
        (𝓝 (c * limUnder atTop (fun T : ℕ => prefixEuler f S η ξ (T : ℝ) s))) :=
      ((tendsto_nhds_limUnder hu).const_mul c).congr' (h.mono fun T hT => hT.symm)
    rw [ite_eq_left ⟨_, hv⟩, ite_eq_left hu]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hv⟩) hv
  · have hv : ¬ ∃ l : ℂ, Tendsto (fun T : ℕ => prefixEuler f S η ξ' (T : ℝ) s) atTop (𝓝 l) := by
      rintro ⟨l, hl⟩
      apply hu
      refine ⟨c⁻¹ * l, (hl.const_mul c⁻¹).congr' (h.mono fun T hT => ?_)⟩
      simp only
      rw [hT, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [ite_eq_right hv, ite_eq_right hu, mul_zero]

private lemma prefixEuler_split (f : HolomorphicNewform) (S : Finset ℕ) (η ξ : ℕ → ℂ)
    {Z : ℝ} (hZ : 0 ≤ Z) {T : ℕ} (hT : Z ≤ T) (s : ℂ) :
    prefixEuler f S η ξ (T : ℝ) s =
      prefixEuler f S η ξ Z s *
        ∏ p ∈ (goodPrimePrefix S (T : ℝ)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z),
          ((reciprocalLocalPolynomial f p).eval (ξ p * (p : ℂ) ^ (-s)))⁻¹ := by
  classical
  unfold prefixEuler finiteEuler finiteGoodEuler
  rw [← Finset.prod_filter_mul_prod_filter_not (goodPrimePrefix S (T : ℝ))
    (fun p : ℕ => (p : ℝ) ≤ Z)]
  have hfilt : (goodPrimePrefix S (T : ℝ)).filter (fun p : ℕ => (p : ℝ) ≤ Z) =
      goodPrimePrefix S Z := by
    ext p
    simp only [goodPrimePrefix, Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
    constructor
    · rintro ⟨⟨⟨h2, -⟩, hp⟩, hpZ⟩
      exact ⟨⟨h2, Nat.le_floor hpZ⟩, hp⟩
    · rintro ⟨⟨h2, hpZ⟩, hp⟩
      have hpZ' : (p : ℝ) ≤ Z := (Nat.le_floor_iff hZ).mp hpZ
      refine ⟨⟨⟨h2, ?_⟩, hp⟩, hpZ'⟩
      exact_mod_cast hpZ'.trans hT
  rw [hfilt]
  ring

private lemma measurable_prefixEuler_decodePrimeState (f : HolomorphicNewform) (S : Finset ℕ)
    (η : ℕ → ℂ) (x : ℝ) (s : ℂ) :
    Measurable (fun ω : ℕ → Fin 3 => prefixEuler f S η (decodePrimeState ω) x s) := by
  have hfac : ∀ p : ℕ, Measurable (fun ω : ℕ → Fin 3 =>
      ((reciprocalLocalPolynomial f p).eval (decodePrimeState ω p * (p : ℂ) ^ (-s)))⁻¹) :=
    fun p => (measurable_of_finite (fun k : Fin 3 =>
      ((reciprocalLocalPolynomial f p).eval ((((k : ℕ) : ℂ) - 1) * (p : ℂ) ^ (-s)))⁻¹)).comp
      (measurable_pi_apply p)
  unfold prefixEuler finiteEuler finiteGoodEuler
  exact measurable_const.mul (Finset.measurable_prod _ fun p _ => hfac p)

/-- The tail beyond `Z` depends only on the coordinates `p > Z` (for states in `{-1, 0, 1}`). -/
private lemma modelEulerTail_congr (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    (S : Finset ℕ) (hSpr : ∀ p ∈ S, p.Prime) (η : ℕ → ℂ)
    (hη : ∀ p ∈ S, η p ∈ ({-1, 0, 1} : Set ℂ)) {Z : ℝ} (hZ : 0 ≤ Z) {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) {ζ ζ' : ℕ → ℂ} (hζ : ∀ p, ‖ζ p‖ ≤ 1) (hζ' : ∀ p, ‖ζ' p‖ ≤ 1)
    (h : ∀ p : ℕ, ¬ (p : ℝ) ≤ Z → ζ p = ζ' p) :
    modelEulerTail f S η ζ Z s = modelEulerTail f S η ζ' Z s := by
  have ha := prefixEuler_ne_zero hRP f S hSpr η hη ζ hζ Z s hs
  have ha' := prefixEuler_ne_zero hRP f S hSpr η hη ζ' hζ' Z s hs
  set c : ℂ := prefixEuler f S η ζ' Z s / prefixEuler f S η ζ Z s with hcdef
  have hc : c ≠ 0 := div_ne_zero ha' ha
  have hev : ∀ᶠ T : ℕ in atTop,
      prefixEuler f S η ζ' (T : ℝ) s = c * prefixEuler f S η ζ (T : ℝ) s := by
    filter_upwards [eventually_ge_atTop (Nat.ceil Z)] with T hT
    have hZT : Z ≤ (T : ℝ) := (Nat.le_ceil Z).trans (by exact_mod_cast hT)
    rw [prefixEuler_split f S η ζ' hZ hZT, prefixEuler_split f S η ζ hZ hZT]
    have hprod : (∏ p ∈ (goodPrimePrefix S (T : ℝ)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z),
        ((reciprocalLocalPolynomial f p).eval (ζ' p * (p : ℂ) ^ (-s)))⁻¹) =
        ∏ p ∈ (goodPrimePrefix S (T : ℝ)).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z),
          ((reciprocalLocalPolynomial f p).eval (ζ p * (p : ℂ) ^ (-s)))⁻¹ :=
      Finset.prod_congr rfl fun p hp => by rw [h p (Finset.mem_filter.mp hp).2]
    rw [hprod, hcdef]
    field_simp
  unfold modelEulerTail
  rw [modelL_congr_of_eventually hc hev, hcdef]
  field_simp

/-- **Auxiliary mixed model norm.** Fix a newform `f` and a class `(s₀, a)`, so that `S = S_f` and
the prescribed states are `η = η_{f,s₀,a}`, and fix the lower limit `J` of the derivative order.
Then there are a constant `C` and a threshold `D₀` such that for every `D ≥ D₀`, all admissible band
data `(D, J, j, i)`, every real `t` and either law `ν ∈ {ν^int, ν^sf}`,
`‖B_i L(1/2 + δ/2 + it, f; ξ)‖_{2,ν} ≤ C [1 + (j θ_i)⁻¹]⁵ (1 + |t|/δ)³⁴`,
where `δ = j / log D`. (The hypotheses `hnu`, `heta` of the model norm hold for both laws; they
are quantified so that no proof obligation appears in the statement.) -/
theorem band_model_norm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform) (s0 a : ℤ) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ j i : ℕ, ModelBandData D J j i →
      ∀ t : ℝ, ∀ nu : ℕ → ℝ, (nu = integerZeroMass ∨ nu = squarefreeZeroMass) →
        ∀ (hnu : ∀ p, Nat.Prime p → p ∉ badPrimes f → nu p ∈ Set.Icc (0 : ℝ) 1)
          (heta : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)),
        modelNorm nu (badPrimes f) (fixedClassState f s0 a) hnu heta 2
            (fun xi =>
              finitePolynomialEval (auxiliaryPolynomial f (badPrimes f) (fixedClassState f s0 a)
                D J j i) (multiplicativeState xi) *
                modelL f (badPrimes f) (fixedClassState f s0 a) xi
                  (((1 / 2 + modelShift D j / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤
          C * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 *
            (1 + |t| / modelShift D j) ^ 34 := by
  classical
  have hSprime : ∀ p ∈ badPrimes f, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hη : ∀ p ∈ badPrimes f, fixedClassState f s0 a p ∈ ({-1, 0, 1} : Set ℂ)
  swap
  · exact ⟨1, one_pos, 0, fun D _ j i _ t nu _ hnu heta => absurd heta hη⟩
  obtain ⟨CTb, hCTb0, hCTb⟩ := blockRelative_sub_one_modelNorm_le hRP 8 (by norm_num)
  obtain ⟨Db, hDb⟩ := hCTb f (fixedClassState f s0 a) hη J
  obtain ⟨CC, hCC⟩ := modelNorm_localRelative_sub_one_le hRP f (badPrimes f) subset_rfl hSprime
    (fixedClassState f s0 a) hη 8 (by norm_num)
  obtain ⟨CR, hCR0, hCR⟩ := smallReciprocalProduct_ratio_modelNorm_le hRP f
    (fixedClassState f s0 a) hη
  obtain ⟨CTl, hCTl0, hCTl⟩ := modelEulerTail_modelNorm_le hRP f (fixedClassState f s0 a) hη
  obtain ⟨D1, hD1⟩ := retainedCount_pos_of_large J
  obtain ⟨D2, hD2⟩ := smallPrimeCutoff_ge_five_of_large J
  obtain ⟨D3, hD3⟩ := smallPrimeCutoff_lt_blockEndpoint_zero_of_large J
  obtain ⟨D4, hD4⟩ := smallPrimeDegree_ge_sqrt_cutoff J
  set CK : ℝ := (∏ p ∈ badPrimes f, ((1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) *
      (∏ p ∈ badPrimes f, ((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)⁻¹) with hCKdef
  have hCK0 : 0 ≤ CK := by
    apply mul_nonneg
    · exact Finset.prod_nonneg fun p _ => sq_nonneg _
    · exact Finset.prod_nonneg fun p _ => inv_nonneg.mpr (sq_nonneg _)
  set CC' : ℝ := max CC 0 with hCC'def
  have hCC'0 : 0 ≤ CC' := le_max_right _ _
  set C0 : ℝ := CK * CR * ((1 + CTb) * (1 + 2 * CC')) * CTl with hC0def
  have hC00 : 0 ≤ C0 := by
    have h1 : 0 ≤ (1 + CTb) * (1 + 2 * CC') := by
      apply mul_nonneg <;> linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hCK0 hCR0.le) h1) hCTl0.le
  refine ⟨C0 + 1, by linarith, max (max Db D1) (max (max D2 D3) D4), ?_⟩
  intro D hD j i hband t nu hnulaw hnu heta
  have hDb' : Db ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD1' : D1 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD2' : D2 ≤ D :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hD3' : D3 ≤ D :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hD4' : D4 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨hDe, hJ, hJj, hjL, -, -⟩ := id hband
  have hDgt1 : 1 < D :=
    lt_trans (by simpa using Real.exp_pos 1 : (1 : ℝ) < Real.exp (Real.exp 1)) hDe
  have hL : 0 < logScale D := Real.log_pos hDgt1
  have hj256 : (256 : ℝ) ≤ j := by
    have : 256 ≤ j := le_trans (le_trans (le_max_left _ _) hJ) hJj
    exact_mod_cast this
  have hδ : 0 < modelShift D j := div_pos (by linarith) hL
  have hR : 1 ≤ retainedCount D j i := hD1 D j i hD1' hband
  have hy5 : 5 ≤ smallPrimeCutoff D J i := hD2 D j i hD2' hband
  have hyz0 : smallPrimeCutoff D J i < blockEndpoint D J i 0 := hD3 D j i hD3' hband
  have hny : 128 * Real.sqrt (smallPrimeCutoff D J i) ≤ (smallPrimeDegree D J i : ℝ) :=
    hD4 D hD4' j i hband
  -- the block endpoints up to the final one
  have hblockZ : ∀ s : ℕ, s < retainedCount D j i →
      blockEndpoint D J i s ≤ finalEndpoint D J j i := by
    intro s hs
    change blockEndpoint D J i s ≤ blockEndpoint D J i (retainedCount D j i - 1)
    rcases Nat.lt_or_ge s (retainedCount D j i - 1) with h | h
    · exact (block_endpoints_strict D J j i hband s _ h (by omega)).le
    · have : s = retainedCount D j i - 1 := by omega
      rw [this]
  have hyZ : smallPrimeCutoff D J i ≤ finalEndpoint D J j i :=
    hyz0.le.trans (hblockZ 0 (by omega))
  set S := badPrimes f with hSdef
  set η := fixedClassState f s0 a with hηdef
  set σ := modelSigma D j with hσdef
  set δ := modelShift D j with hδdef
  set Z := finalEndpoint D J j i with hZdef
  set y := smallPrimeCutoff D J i with hydef
  have hZ0 : 0 ≤ Z := by linarith
  set s : ℂ := (((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : (1 / 2 : ℝ) ≤ s.re := by
    simp only [hsdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  have hσre : (1 / 2 : ℝ) ≤ ((σ : ℂ)).re := by
    simp only [Complex.ofReal_re, hσdef, modelSigma]
    linarith
  set μ := primeModelMeasure nu S η hnu heta with hμdef
  have : IsProbabilityMeasure μ := isProbabilityMeasure_primeModelMeasure
  -- the finite set of coordinates `p ≤ Z`
  set P : Finset ℕ := Finset.range (Nat.floor Z + 1) with hPdef
  have hPmem : ∀ p : ℕ, (p : ℝ) ≤ Z → p ∈ P := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp))
  have hPnot : ∀ p : ℕ, p ∉ P → ¬ (p : ℝ) ≤ Z := fun p hp h => hp (hPmem p h)
  -- the factors
  obtain ⟨Rat, hRatdef⟩ : ∃ F : (ℕ → ℂ) → ℂ, F = fun ξ =>
      smallReciprocalProduct f S ξ (σ : ℂ) Z / smallReciprocalProduct f S ξ s Z := ⟨_, rfl⟩
  obtain ⟨Tf, hTfdef⟩ : ∃ F : (ℕ → ℂ) → ℂ, F = fun ξ => auxBlockFactorAt f S D J j i ξ :=
    ⟨_, rfl⟩
  obtain ⟨Cf, hCfdef⟩ : ∃ F : (ℕ → ℂ) → ℂ, F = fun ξ => auxLocalFactorAt f S D J j i ξ :=
    ⟨_, rfl⟩
  obtain ⟨Ar, hArdef⟩ : ∃ F : (ℕ → ℂ) → ℂ, F = Rat * (Tf * Cf) := ⟨_, rfl⟩
  obtain ⟨Tl, hTldef⟩ : ∃ F : (ℕ → ℂ) → ℂ, F = fun ξ => modelEulerTail f S η (clampState ξ) Z s :=
    ⟨_, rfl⟩
  set K1 : ℂ := (fixedReciprocal f S η σ : ℂ) * fixedEulerFactor f S η s with hK1def
  -- dependence on the coordinates `p ≤ Z`
  have hsrp : ∀ (ξ ξ' : ℕ → ℂ), (∀ p ∈ P, ξ p = ξ' p) → ∀ (w : ℂ) (x : ℝ), x ≤ Z →
      smallReciprocalProduct f S ξ w x = smallReciprocalProduct f S ξ' w x := by
    intro ξ ξ' h w x hx
    unfold smallReciprocalProduct
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [h p (hPmem p (((Finset.mem_filter.mp hp).2.2.2).trans hx))]
  have hdepRat : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → Rat ξ = Rat ξ' := by
    intro ξ ξ' h
    simp only [hRatdef]
    rw [hsrp ξ ξ' h _ Z le_rfl, hsrp ξ ξ' h _ Z le_rfl]
  have hdepT : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → Tf ξ = Tf ξ' := by
    intro ξ ξ' h
    simp only [hTfdef, auxBlockFactorAt, blockRelative]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrZ := hblockZ r (Finset.mem_range.mp hr)
    have he : finitePolynomialEval
        (blockPolynomial f S σ y (blockLowerEndpoint D J i r) (blockEndpoint D J i r))
          (multiplicativeState ξ) =
        finitePolynomialEval
        (blockPolynomial f S σ y (blockLowerEndpoint D J i r) (blockEndpoint D J i r))
          (multiplicativeState ξ') := by
      refine finitePolynomialEval_congr_of_support _ fun n hn p hp => ?_
      obtain ⟨hnp, hnle⟩ := blockPolynomial_support_prime_le hn
      rw [hnp.primeFactors, Finset.mem_singleton] at hp
      subst hp
      exact h _ (hPmem _ (hnle.trans hrZ))
    rw [he]
  have hdepC : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → Cf ξ = Cf ξ' := by
    intro ξ ξ' h
    simp only [hCfdef, auxLocalFactorAt]
    have e1 : finitePolynomialEval (smallReciprocal f S σ y (smallPrimeDegree D J i))
          (multiplicativeState ξ) =
        finitePolynomialEval (smallReciprocal f S σ y (smallPrimeDegree D J i))
          (multiplicativeState ξ') := by
      refine finitePolynomialEval_congr_of_support _ fun n hn p hp => ?_
      have hp' := Nat.mem_primeFactors.mp hp
      exact h _ (hPmem _ ((smallReciprocal_support_prime_le hn p hp'.1 hp'.2.1).trans hyZ))
    have e2 : finitePolynomialEval (constantAtUnit (correctionPolynomial f S σ y Z))
          (multiplicativeState ξ) =
        finitePolynomialEval (constantAtUnit (correctionPolynomial f S σ y Z))
          (multiplicativeState ξ') := by
      refine finitePolynomialEval_congr_of_support _ fun n hn p hp => ?_
      rcases constantAtUnit_correction_support hn with h1 | ⟨q, hq, hqZ, h23⟩
      · subst h1
        simp at hp
      · have hpq : p = q := by
          rcases h23 with h2 | h3
          · subst h2
            rw [Nat.primeFactors_pow _ (by norm_num), hq.primeFactors,
              Finset.mem_singleton] at hp
            exact hp
          · subst h3
            rw [Nat.primeFactors_pow _ (by norm_num), hq.primeFactors,
              Finset.mem_singleton] at hp
            exact hp
        subst hpq
        exact h _ (hPmem _ hqZ)
    have e3 : localLogRemainder f S ξ σ y Z = localLogRemainder f S ξ' σ y Z := by
      unfold localLogRemainder
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h p (hPmem p (Finset.mem_filter.mp hp).2.2.2.2)]
    rw [e1, e2, e3, hsrp ξ ξ' h _ y hyZ]
  have hdepR : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → (Tf * Cf) ξ = (Tf * Cf) ξ' := by
    intro ξ ξ' h
    simp only [Pi.mul_apply]
    rw [hdepT ξ ξ' h, hdepC ξ ξ' h]
  have hdepA : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ (P : Set ℕ), ξ p = ξ' p) → Ar ξ = Ar ξ' := by
    intro ξ ξ' h
    have h' : ∀ p ∈ P, ξ p = ξ' p := fun p hp => h p (Finset.mem_coe.mpr hp)
    simp only [hArdef, Pi.mul_apply]
    rw [hdepRat ξ ξ' h', hdepT ξ ξ' h', hdepC ξ ξ' h']
  -- dependence of the tail on the coordinates `p > Z`
  have hdepTl : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∉ (P : Set ℕ), ξ p = ξ' p) → Tl ξ = Tl ξ' := by
    intro ξ ξ' h
    simp only [hTldef]
    refine modelEulerTail_congr hRP f S hSprime η hη hZ0 hsre
      (fun p => norm_decodePrimeState_le_one _ p)
        (fun p => norm_decodePrimeState_le_one _ p) fun p hp => ?_
    have hpP : p ∉ (P : Set ℕ) := by
      rw [Finset.mem_coe]
      intro hpP
      exact hp (by
        have := Finset.mem_range.mp hpP
        have h2 : p ≤ Nat.floor Z := Nat.lt_succ_iff.mp this
        exact (Nat.le_floor_iff hZ0).mp h2)
    simp only [clampState, decodePrimeState, h p hpP]
  -- measurability
  have hArm : Measurable (fun ω : ℕ → Fin 3 => Ar (decodePrimeState ω)) :=
    measurable_decode_of_finiteDependence P fun ξ ξ' h => hdepA ξ ξ' fun p hp => h p
      (Finset.mem_coe.mp hp)
  have hTlm : Measurable (fun ω : ℕ → Fin 3 => Tl (decodePrimeState ω)) := by
    have heq : (fun ω : ℕ → Fin 3 => Tl (decodePrimeState ω)) =
        fun ω => modelL f S η (decodePrimeState ω) s / prefixEuler f S η (decodePrimeState ω) Z s :=
          by
      funext ω
      simp only [hTldef, clampState_decodePrimeState, modelEulerTail]
    rw [heq]
    exact (measurable_decode_modelL f S η s).div
      (measurable_prefixEuler_decodePrimeState f S η Z s)
  -- the pointwise factorization on decoded states
  have hpt : ∀ ω : ℕ → Fin 3,
      finitePolynomialEval (auxiliaryPolynomial f S η D J j i)
          (multiplicativeState (decodePrimeState ω)) *
        modelL f S η (decodePrimeState ω) s =
      K1 * (Ar * Tl) (decodePrimeState ω) := by
    intro ω
    have hid := band_model_identity hRP f S subset_rfl hSprime η hη hband hy5 hyZ hR hδ.le t
      (decodePrimeState ω) (fun p => by simpa using decodePrimeState_mem_states ω p)
    rw [hid]
    simp only [hArdef, hTldef, hRatdef, hTfdef, hCfdef, Pi.mul_apply, auxRelativeAt,
      auxiliaryRelative, clampState_decodePrimeState, hK1def]
    ring
  have hnorm_eq : modelNorm nu S η hnu heta 2
      (fun xi => finitePolynomialEval (auxiliaryPolynomial f S η D J j i)
          (multiplicativeState xi) * modelL f S η xi s) =
      ‖K1‖ * (modelNorm nu S η hnu heta 2 Ar * modelNorm nu S η hnu heta 2 Tl) := by
    rw [← modelNorm_mul_eq_of_dependsOn (P : Set ℕ) hArm hTlm hdepA hdepTl 2,
      ← modelNorm_const_mul (by norm_num : (2 : ℝ) ≠ 0)]
    unfold modelNorm
    congr 2
    funext ω
    beta_reduce
    rw [hpt ω]
  -- the constant
  have hK1 : ‖K1‖ ≤ CK := by
    rw [hK1def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |fixedReciprocal f S η σ| ≤ ‖(fixedEulerFactor f S η (σ : ℂ))⁻¹‖ :=
      Complex.abs_re_le_norm _
    have h2 := fixedRatio_norm_le hRP f S hSprime η hη (σ : ℂ) s hσre hsre
    rw [norm_mul] at h2
    calc |fixedReciprocal f S η σ| * ‖fixedEulerFactor f S η s‖
        ≤ ‖(fixedEulerFactor f S η (σ : ℂ))⁻¹‖ * ‖fixedEulerFactor f S η s‖ := by gcongr
      _ ≤ CK := h2
  -- the tail
  have hTl : modelNorm nu S η hnu heta 2 Tl ≤
      CTl * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 := by
    have hcongr : modelNorm nu S η hnu heta 2 Tl = modelNorm nu S η hnu heta 2
        (fun xi : ℕ → ℂ => modelEulerTail f S η xi (D ^ endpointExponent D J j i)
          ((((1 / 2 + δ / 2 : ℝ)) : ℂ) + (t : ℂ) * Complex.I)) := by
      unfold modelNorm
      congr 2
      funext ω
      simp only [hTldef, clampState_decodePrimeState]
      rfl
    have hZ3 : 3 ≤ D ^ endpointExponent D J j i := by
      change (3 : ℝ) ≤ Z
      linarith
    have hδL : δ * logScale D = j := by
      rw [hδdef, modelShift]
      field_simp
    have hδL1 : 1 ≤ δ * logScale D := by rw [hδL]; linarith
    have := (hCTl D (endpointExponent D J j i) δ t hDgt1 hδ hZ3 hδL1 nu hnulaw hnu).2
    rw [hcongr]
    rw [hδL] at this
    exact this
  -- the ratio
  have hRat : modelNorm nu S η hnu heta 4 Rat ≤ CR * (1 + |t| / δ) ^ 34 := by
    rw [hRatdef]
    exact hCR δ t Z hδ nu hnulaw hnu
  -- the block factor
  have hTb : modelNorm nu S η hnu heta 8 (fun ξ => Tf ξ - 1) ≤ CTb := by
    have h : modelNorm nu S η hnu heta 8 (fun ξ => Tf ξ - 1) ≤
        CTb * Real.exp (-(stopDegree j i : ℝ) / 2) := by
      simp only [hTfdef, auxBlockFactorAt]
      exact hDb D hDb' j i hband nu hnulaw hnu
    have hexp : Real.exp (-(stopDegree j i : ℝ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (by linarith [(Nat.cast_nonneg (stopDegree j i) : (0 : ℝ) ≤ (stopDegree j i : ℝ))])
    exact h.trans (mul_le_of_le_one_right hCTb0.le hexp)
  -- the local factor
  have hCl : modelNorm nu S η hnu heta 8 (fun ξ => Cf ξ - 1) ≤ 2 * CC' := by
    have h : modelNorm nu S η hnu heta 8 (fun ξ => Cf ξ - 1) ≤
        CC * (y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (smallPrimeDegree D J i : ℝ))) := by
      simp only [hCfdef, auxLocalFactorAt]
      exact hCC nu hnulaw hnu σ y Z (smallPrimeDegree D J i) hσre hy5 hyZ hny
    have hy1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hexp : Real.exp (-(Real.log 2 - 9 / 64) * (smallPrimeDegree D J i : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hl2 : 9 / 64 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    have hpos : 0 ≤ y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (smallPrimeDegree D J i : ℝ)) := by
      exact add_nonneg (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le
    calc modelNorm nu S η hnu heta 8 (fun ξ => Cf ξ - 1)
        ≤ CC * (y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (smallPrimeDegree D J i : ℝ))) := h
      _ ≤ CC' * (y⁻¹ + Real.exp (-(Real.log 2 - 9 / 64) * (smallPrimeDegree D J i : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
      _ ≤ CC' * 2 := mul_le_mul_of_nonneg_left (by linarith) hCC'0
      _ = 2 * CC' := by ring
  -- Lp memberships
  have hmem : ∀ (F : (ℕ → ℂ) → ℂ), (∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → F ξ = F ξ') →
      ∀ q : ENNReal, MemLp (fun ω : ℕ → Fin 3 => F (decodePrimeState ω)) q μ :=
    fun F hF q => memLp_decode_of_finiteDependence P hF μ q
  have hdepT1 : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → (fun ξ => Tf ξ - 1) ξ =
      (fun ξ => Tf ξ - 1) ξ' := fun ξ ξ' h =>
    congrArg (· - 1) (hdepT ξ ξ' h)
  have hdepC1 : ∀ ξ ξ' : ℕ → ℂ, (∀ p ∈ P, ξ p = ξ' p) → (fun ξ => Cf ξ - 1) ξ =
      (fun ξ => Cf ξ - 1) ξ' := fun ξ ξ' h =>
    congrArg (· - 1) (hdepC ξ ξ' h)
  have hT8 : modelNorm nu S η hnu heta 8 Tf ≤ 1 + CTb := by
    have h := modelNorm_add_le (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta)
      (r := 8) (A := fun ξ => Tf ξ - 1) (B := fun _ => (1 : ℂ)) (by norm_num) (hmem _ hdepT1 _)
      (memLp_const (1 : ℂ))
    have hfun : (fun ξ => Tf ξ - 1) + (fun _ => (1 : ℂ)) = Tf := by
      funext ξ; simp
    rw [hfun, modelNorm_const (by norm_num)] at h
    simp only [norm_one] at h
    linarith
  have hC8 : modelNorm nu S η hnu heta 8 Cf ≤ 1 + 2 * CC' := by
    have h := modelNorm_add_le (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta)
      (r := 8) (A := fun ξ => Cf ξ - 1) (B := fun _ => (1 : ℂ)) (by norm_num) (hmem _ hdepC1 _)
      (memLp_const (1 : ℂ))
    have hfun : (fun ξ => Cf ξ - 1) + (fun _ => (1 : ℂ)) = Cf := by
      funext ξ; simp
    rw [hfun, modelNorm_const (by norm_num)] at h
    simp only [norm_one] at h
    linarith
  have hR4 : modelNorm nu S η hnu heta 4 (Tf * Cf) ≤ (1 + CTb) * (1 + 2 * CC') := by
    have h := modelNorm_mul_le (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta)
      (p := 8) (q := 8) (r := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hmem Tf hdepT _) (hmem Cf hdepC _)
    refine h.trans (mul_le_mul hT8 hC8 (modelNorm_nonneg _ _) (by linarith))
  have hA2 : modelNorm nu S η hnu heta 2 Ar ≤
      CR * (1 + |t| / δ) ^ 34 * ((1 + CTb) * (1 + 2 * CC')) := by
    have h := modelNorm_mul_le_four (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta)
      (hmem Rat hdepRat _) (hmem (Tf * Cf) hdepR _)
    rw [hArdef]
    exact h.trans (mul_le_mul hRat hR4 (modelNorm_nonneg _ _)
      (by have := hCR0.le; positivity))
  -- assembly
  rw [hnorm_eq]
  have hx : 0 ≤ (1 + |t| / δ) ^ 34 := by positivity
  have hW : 0 ≤ (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 := by
    have hθ : 0 < endpointExponent D J j i := endpointExponent_pos D J j i hband hR
    positivity
  have hA0 := modelNorm_nonneg (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta) 2 Ar
  have hT0 := modelNorm_nonneg (nu := nu) (S := S) (eta := η) (hnu := hnu) (heta := heta) 2 Tl
  have hRC : 0 ≤ (1 + CTb) * (1 + 2 * CC') := by apply mul_nonneg <;> linarith
  calc ‖K1‖ * (modelNorm nu S η hnu heta 2 Ar * modelNorm nu S η hnu heta 2 Tl)
      ≤ CK * ((CR * (1 + |t| / δ) ^ 34 * ((1 + CTb) * (1 + 2 * CC'))) *
          (CTl * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5)) := by
        apply mul_le_mul hK1 _ (by positivity) hCK0
        exact mul_le_mul hA2 hTl hT0 (by have := hCR0.le; positivity)
    _ = C0 * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 * (1 + |t| / δ) ^ 34 := by
        rw [hC0def]; ring
    _ ≤ (C0 + 1) * (1 + ((j : ℝ) * endpointExponent D J j i)⁻¹) ^ 5 * (1 + |t| / δ) ^ 34 := by
        gcongr
        linarith

end AnalyticRankExpDecay
