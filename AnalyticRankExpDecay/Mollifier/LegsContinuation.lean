module

public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Finset.Functor
import Mathlib.Topology.Algebra.InfiniteSum.Field

import AnalyticRankExpDecay.Mollifier.LocalMasses
import AnalyticRankExpDecay.NumberTheory.DirichletCharacters.PolyaVinogradov
import AnalyticRankExpDecay.PrimeModel.PrimeProductBound
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.Local
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The continuation of the squarefree legs series

The squarefree legs series `ℒ_{g,d,S}(z₁, z₂)` (`squarefreeLegSeries`) is an Euler product over
the primes (`squarefreeLegSeries_eq_tprod`). Dividing out the Euler products of `L(z, g ⊗ χ_d)`
leaves the residual product `E_{g,d,S}(z₁, z₂)` (`squarefreeLegResidual`), whose local factors are
`1 + O(p^{-2σ})` by the Ramanujan bound `|λ_g(p)| ≤ 2` and the factorization `(1 - αX)(1 - βX)` of
the local polynomials; it therefore converges locally uniformly, hence is holomorphic, on
`Re z₁, Re z₂ > 1/2`, and the legs series agrees with `L(z₁) L(z₂) E(z₁, z₂)` on `Re zᵢ > 1`.
Since the primitive twists are entire, the continuation `ℒ^an_{g,d,S}` is holomorphic on
`Re z₁, Re z₂ > 1/2`. On `Re zᵢ ≥ 1/2 + ε` the residual product is `≪_g ε^{-71} 8^{ω(vbr)}` for
`S = S_g ∪ {p ∣ v b r}`: the good local factors are `1 + O(p^{-1-2ε})`, and each of the
`ω(vbr)` extra primes costs at most `8`.

## Main results

* `squarefreeLegResidual_differentiableOn`: `E_{g,d,S}` is holomorphic on `Re z₁, Re z₂ > 1/2`.
* `squarefreeLegSeries_eq_continuation`: `ℒ_{g,d,S} = ℒ^an_{g,d,S}` on `Re z₁, Re z₂ > 1`.
* `squarefreeLegContinuation_differentiableOn`: `ℒ^an_{g,d,S}` is holomorphic on
  `Re z₁, Re z₂ > 1/2`.
* `squarefreeLegResidual_norm_le`: `|E_{g,d,S}(z₁, z₂)| ≪_g ε^{-71} 8^{ω(vbr)}` on
  `Re zᵢ ≥ 1/2 + ε`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open scoped BigOperators

/-! ### Local factors -/

/-- `∑_p p^{-σ} < ∞` over the primes for `σ > 1`. -/
private lemma summable_prime_rpow (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    (Real.summable_nat_rpow).2 (by linarith)
  have hi : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := by
    intro a b h
    apply Subtype.ext
    exact h
  simpa [Function.comp_def] using hnat.comp_injective hi

/-- `‖p^{-z}‖ = p^{-Re z}` for a prime `p`. -/
private lemma norm_cpow_prime (p : ℕ) (hp : p.Prime) (z : ℂ) :
    ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
  rw [← Complex.ofReal_natCast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (Nat.Prime.pos hp)) (-z)]
  rfl

/-! ### Holomorphy of the residual Euler product -/

open Filter Topology Metric in
/-- A uniform limit, on a closed polydisc, of entire functions of two complex variables is
complex differentiable at the centre of the polydisc. The partial derivatives of the
approximants converge uniformly on the half-radius polydisc by the Cauchy estimates (`cderiv`)
in each variable, which gives the convergence of the Fréchet derivatives. -/
private lemma differentiableAt_of_tendstoUniformlyOn_closedBall {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {z₀ : ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ∀ n, Differentiable ℂ (F n)) (hlim : TendstoUniformlyOn F f l (closedBall z₀ R)) :
    DifferentiableAt ℂ f z₀ := by
  set δ := R / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hfc : ContinuousOn f (closedBall z₀ R) :=
    hlim.continuousOn (Frequently.of_forall fun n => (hF n).continuous.continuousOn)
  have hball : ∀ z ∈ ball z₀ δ, dist z.1 z₀.1 < δ ∧ dist z.2 z₀.2 < δ := by
    intro z hz
    rw [mem_ball, Prod.dist_eq] at hz
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hz, lt_of_le_of_lt (le_max_right _ _) hz⟩
  have hmem1 : ∀ z ∈ ball z₀ δ, ∀ w ∈ sphere z.1 δ, ((w, z.2) : ℂ × ℂ) ∈ closedBall z₀ R := by
    intro z hz w hw
    obtain ⟨h1, h2⟩ := hball z hz
    rw [mem_sphere] at hw
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · calc dist w z₀.1 ≤ dist w z.1 + dist z.1 z₀.1 := dist_triangle _ _ _
        _ ≤ R := by linarith
    · simp only; linarith
  have hmem2 : ∀ z ∈ ball z₀ δ, ∀ w ∈ sphere z.2 δ, ((z.1, w) : ℂ × ℂ) ∈ closedBall z₀ R := by
    intro z hz w hw
    obtain ⟨h1, h2⟩ := hball z hz
    rw [mem_sphere] at hw
    rw [mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · simp only; linarith
    · calc dist w z₀.2 ≤ dist w z.2 + dist z.2 z₀.2 := dist_triangle _ _ _
        _ ≤ R := by linarith
  have hs1 : ∀ n (z : ℂ × ℂ), Differentiable ℂ (fun w => F n (w, z.2)) := fun n z =>
    (hF n).comp (differentiable_id.prodMk (differentiable_const _))
  have hs2 : ∀ n (z : ℂ × ℂ), Differentiable ℂ (fun w => F n (z.1, w)) := fun n z =>
    (hF n).comp ((differentiable_const _).prodMk differentiable_id)
  have hc1 : ∀ z ∈ ball z₀ δ, ContinuousOn (fun w => f (w, z.2)) (sphere z.1 δ) := fun z hz =>
    hfc.comp (continuous_id.prodMk continuous_const).continuousOn (fun w hw => hmem1 z hz w hw)
  have hc2 : ∀ z ∈ ball z₀ δ, ContinuousOn (fun w => f (z.1, w)) (sphere z.2 δ) := fun z hz =>
    hfc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => hmem2 z hz w hw)
  -- the partial derivatives and their candidate limits
  set G₁ : ℂ × ℂ → ℂ := fun z => Complex.cderiv δ (fun w => f (w, z.2)) z.1
  set G₂ : ℂ × ℂ → ℂ := fun z => Complex.cderiv δ (fun w => f (z.1, w)) z.2
  have hD1 : ∀ n (z : ℂ × ℂ), fderiv ℂ (F n) z (1, 0) =
      Complex.cderiv δ (fun w => F n (w, z.2)) z.1 := by
    intro n z
    rw [Complex.cderiv_eq_deriv isOpen_univ (hs1 n z).differentiableOn hδ0 (Set.subset_univ _)]
    have h := (show HasFDerivAt (F n) (fderiv ℂ (F n) z) (z.1, z.2) from
      ((hF n) z).hasFDerivAt).comp (f := fun w : ℂ => ((w, z.2) : ℂ × ℂ)) z.1
        ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    exact (show HasDerivAt (fun w => F n (w, z.2)) (fderiv ℂ (F n) z (1, 0)) z.1 by
      simpa [Function.comp_def] using h.hasDerivAt).deriv.symm
  have hD2 : ∀ n (z : ℂ × ℂ), fderiv ℂ (F n) z (0, 1) =
      Complex.cderiv δ (fun w => F n (z.1, w)) z.2 := by
    intro n z
    rw [Complex.cderiv_eq_deriv isOpen_univ (hs2 n z).differentiableOn hδ0 (Set.subset_univ _)]
    have h := (show HasFDerivAt (F n) (fderiv ℂ (F n) z) (z.1, z.2) from
      ((hF n) z).hasFDerivAt).comp (f := fun w : ℂ => ((z.1, w) : ℂ × ℂ)) z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    exact (show HasDerivAt (fun w => F n (z.1, w)) (fderiv ℂ (F n) z (0, 1)) z.2 by
      simpa [Function.comp_def] using h.hasDerivAt).deriv.symm
  have hdecomp : ∀ L : ℂ × ℂ →L[ℂ] ℂ,
      L = (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (L (1, 0)) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (L (0, 1)) := by
    intro L
    ext
    · simp
    · simp
  set g' : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ := fun z =>
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (G₁ z) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (G₂ z)
  have hconv : TendstoUniformlyOn (fun n z => fderiv ℂ (F n) z) g' l (ball z₀ δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev := (Metric.tendstoUniformlyOn_iff.mp hlim) (ε / 2 * δ) (by positivity)
    filter_upwards [hev] with n hn z hz
    have e1 : ‖G₁ z - Complex.cderiv δ (fun w => F n (w, z.2)) z.1‖ < ε / 2 := by
      have := Complex.norm_cderiv_sub_lt hδ0 (M := ε / 2 * δ)
        (f := fun w => f (w, z.2)) (g := fun w => F n (w, z.2))
        (fun w hw => by rw [← dist_eq_norm]; exact hn _ (hmem1 z hz w hw)) (hc1 z hz)
        (hs1 n z).continuous.continuousOn
      rwa [mul_div_cancel_right₀ _ hδ0.ne'] at this
    have e2 : ‖G₂ z - Complex.cderiv δ (fun w => F n (z.1, w)) z.2‖ < ε / 2 := by
      have := Complex.norm_cderiv_sub_lt hδ0 (M := ε / 2 * δ)
        (f := fun w => f (z.1, w)) (g := fun w => F n (z.1, w))
        (fun w hw => by rw [← dist_eq_norm]; exact hn _ (hmem2 z hz w hw)) (hc2 z hz)
        (hs2 n z).continuous.continuousOn
      rwa [mul_div_cancel_right₀ _ hδ0.ne'] at this
    rw [dist_eq_norm, hdecomp (fderiv ℂ (F n) z), hD1, hD2]
    have hsub : g' z - ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
          (Complex.cderiv δ (fun w => F n (w, z.2)) z.1) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight
          (Complex.cderiv δ (fun w => F n (z.1, w)) z.2)) =
        (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
            (G₁ z - Complex.cderiv δ (fun w => F n (w, z.2)) z.1) +
          (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight
            (G₂ z - Complex.cderiv δ (fun w => F n (z.1, w)) z.2) := by
      ext <;> simp [g']
    rw [hsub]
    calc _ ≤ ‖(ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
            (G₁ z - Complex.cderiv δ (fun w => F n (w, z.2)) z.1)‖ +
          ‖(ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight
            (G₂ z - Complex.cderiv δ (fun w => F n (z.1, w)) z.2)‖ := norm_add_le _ _
      _ ≤ 1 * ‖G₁ z - Complex.cderiv δ (fun w => F n (w, z.2)) z.1‖ +
          1 * ‖G₂ z - Complex.cderiv δ (fun w => F n (z.1, w)) z.2‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
        gcongr
        · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
        · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hsub : ball z₀ δ ⊆ closedBall z₀ R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hconv.tendstoLocallyUniformlyOn
    (fun n x _ => ((hF n) x).hasFDerivAt) (fun x hx => hlim.tendsto_at (hsub hx))
    (mem_ball_self hδ0)).differentiableAt

open Filter Metric in
/-- For a fundamental `d` and a finite `S_aux ⊇ S_g`, `E_{g,d,S_aux}` is holomorphic (jointly in
`(z₁, z₂) ∈ ℂ × ℂ`) on `Re z₁, Re z₂ > 1/2`. -/
theorem squarefreeLegResidual_differentiableOn (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (d : ℤ) (hd : IsFundamental d) (Sprime : Finset ℕ) (hS : badPrimes g ⊆ Sprime) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => squarefreeLegResidual g d Sprime z.1 z.2)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} := by
  classical
  set Q : Nat.Primes → Polynomial ℂ := fun p => reciprocalLocalPolynomial (primitiveTwist g d) p
  set lam : Nat.Primes → ℂ := fun p =>
    ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ)
  set fac : Nat.Primes → ℂ × ℂ → ℂ := fun p z =>
    (if (p : ℕ) ∈ Sprime then 1 else 1 + lam p * ((p : ℂ) ^ (-z.1) + (p : ℂ) ^ (-z.2))) *
      (Q p).eval ((p : ℂ) ^ (-z.1)) * (Q p).eval ((p : ℂ) ^ (-z.2)) with hfac
  have hE : (fun z : ℂ × ℂ => squarefreeLegResidual g d Sprime z.1 z.2) =
      fun z => ∏' p, fac p z := by
    funext z
    unfold squarefreeLegResidual
    refine tprod_congr fun p => ?_
    simp only [hfac, Q, lam, mul_assoc]
  have hd1 : ∀ p : Nat.Primes, Differentiable ℂ (fun z : ℂ × ℂ => (p : ℂ) ^ (-z.1)) := fun p =>
    differentiable_fst.neg.const_cpow (Or.inl (by exact_mod_cast p.prop.ne_zero))
  have hd2 : ∀ p : Nat.Primes, Differentiable ℂ (fun z : ℂ × ℂ => (p : ℂ) ^ (-z.2)) := fun p =>
    differentiable_snd.neg.const_cpow (Or.inl (by exact_mod_cast p.prop.ne_zero))
  have hfacd : ∀ p, Differentiable ℂ (fac p) := by
    intro p
    have hQ := (Q p).differentiable
    refine (Differentiable.mul ?_ (hQ.comp (hd1 p))).mul (hQ.comp (hd2 p))
    by_cases h : (p : ℕ) ∈ Sprime
    · simp only [h, ite_true]
      exact differentiable_const _
    · simp only [h, ite_false]
      exact (differentiable_const _).add ((differentiable_const _).mul ((hd1 p).add (hd2 p)))
  have hd0 := IsFundamental.ne_zero hd
  -- the exceptional primes
  set T : Finset ℕ := Sprime ∪ d.natAbs.primeFactors
  have hgood : ∀ p : Nat.Primes, (p : ℕ) ∉ T → ∀ z : ℂ × ℂ,
      fac p z = (1 + lam p * ((p : ℂ) ^ (-z.1) + (p : ℂ) ^ (-z.2))) *
        (1 - lam p * (p : ℂ) ^ (-z.1) + ((p : ℂ) ^ (-z.1)) ^ 2) *
        (1 - lam p * (p : ℂ) ^ (-z.2) + ((p : ℂ) ^ (-z.2)) ^ 2) := by
    intro p hp z
    have hpS : (p : ℕ) ∉ Sprime := fun h => hp (Finset.mem_union_left _ h)
    have hpd : ¬ ((p : ℕ) : ℤ) ∣ d := by
      intro h
      apply hp
      refine Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨p.prop, ?_, Int.natAbs_ne_zero.mpr hd0⟩)
      exact Int.natCast_dvd.mp h
    have hpl : ¬ (p : ℕ) ∣ level g := by
      intro h
      apply hpS
      apply hS
      refine Nat.mem_primeFactors.mpr ⟨p.prop, dvd_mul_of_dvd_right h 2, ?_⟩
      have : 1 ≤ level g := g.one_le_q
      omega
    obtain ⟨hcoef, hval⟩ := primitiveTwist_prime_of_not_dvd g d hd p p.prop hpd
    have hpl' : ¬ (p : ℕ) ∣ level (primitiveTwist g d) := by
      intro h
      have := Fact.mk p.prop
      have hpos : 1 ≤ level (primitiveTwist g d) := (primitiveTwist g d).one_le_q
      have hg1 : 1 ≤ level g := g.one_le_q
      have hf : (level (primitiveTwist g d)).factorization p = (level g).factorization p := by
        have hv := hval
        rw [Nat.padicValNat_def, Nat.padicValNat_def] at hv
        rw [Nat.factorization_def _ p.prop, Nat.factorization_def _ p.prop]
        exact hv
      have h1 := (p.prop.dvd_iff_one_le_factorization (by omega)).mp h
      rw [hf] at h1
      exact hpl ((p.prop.dvd_iff_one_le_factorization (by omega)).mpr h1)
    have hQe : ∀ x : ℂ, (Q p).eval x = 1 - lam p * x + x ^ 2 := by
      intro x
      simp only [Q, reciprocalLocalPolynomial, hpl', ite_false, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, one_mul]
      rw [hcoef]
    simp only [hfac, hpS, ite_false, hQe]
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨h1, h2⟩ := hz₀
  set ρ := (min z₀.1.re z₀.2.re - 1 / 2) / 2 with hρ
  have hmin : 1 / 2 < min z₀.1.re z₀.2.re := lt_min h1 h2
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hK : ∀ z ∈ closedBall z₀ ρ, 1 / 2 + ρ ≤ z.1.re ∧ 1 / 2 + ρ ≤ z.2.re := by
    intro z hz
    rw [mem_closedBall, Prod.dist_eq] at hz
    have e1 : |z.1.re - z₀.1.re| ≤ ρ := by
      calc |z.1.re - z₀.1.re| = |(z.1 - z₀.1).re| := by rw [Complex.sub_re]
        _ ≤ ‖z.1 - z₀.1‖ := Complex.abs_re_le_norm _
        _ = dist z.1 z₀.1 := (dist_eq_norm _ _).symm
        _ ≤ ρ := (le_max_left _ _).trans hz
    have e2 : |z.2.re - z₀.2.re| ≤ ρ := by
      calc |z.2.re - z₀.2.re| = |(z.2 - z₀.2).re| := by rw [Complex.sub_re]
        _ ≤ ‖z.2 - z₀.2‖ := Complex.abs_re_le_norm _
        _ = dist z.2 z₀.2 := (dist_eq_norm _ _).symm
        _ ≤ ρ := (le_max_right _ _).trans hz
    have m1 : min z₀.1.re z₀.2.re ≤ z₀.1.re := min_le_left _ _
    have m2 : min z₀.1.re z₀.2.re ≤ z₀.2.re := min_le_right _ _
    constructor <;> linarith [(abs_le.mp e1).1, (abs_le.mp e2).1]
  have hu : Summable (fun p : Nat.Primes => 71 * (p : ℝ) ^ (-(1 + 2 * ρ))) :=
    (summable_prime_rpow _ (by linarith)).mul_left 71
  have hbound : ∀ p : Nat.Primes, (p : ℕ) ∉ T → ∀ z ∈ closedBall z₀ ρ,
      ‖fac p z - 1‖ ≤ 71 * (p : ℝ) ^ (-(1 + 2 * ρ)) := by
    intro p hp z hz
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
    have hp0 : (0 : ℝ) < p := by linarith
    set r : ℝ := (p : ℝ) ^ (-(1 / 2 + ρ)) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
    have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    have hlam : ‖lam p‖ ≤ 2 := by
      simp only [lam]
      rw [norm_mul]
      have := norm_normalizedHeckeCoeff_prime_le_two hRP g p.prop
      have := norm_quadraticCharacter_le_one d (p : ℤ)
      nlinarith [norm_nonneg ((normalizedHeckeCoeff g p : ℝ) : ℂ),
        norm_nonneg (quadraticCharacter d (p : ℤ))]
    have hx : ∀ w : ℂ, 1 / 2 + ρ ≤ w.re → ‖(p : ℂ) ^ (-w)‖ ≤ r := by
      intro w hw
      rw [norm_cpow_prime p p.prop w]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hr2 : r ^ 2 = (p : ℝ) ^ (-(1 + 2 * ρ)) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      congr 1; push_cast; ring
    rw [hgood p hp z, ← hr2]
    exact norm_residual_local_factor_sub_one_le (lam p) _ _ r hr0 hr1 hlam
      (hx z.1 (hK z hz).1) (hx z.2 (hK z hz).2)
  have hev : ∀ᶠ p in cofinite, ∀ z ∈ closedBall z₀ ρ,
      ‖fac p z - 1‖ ≤ 71 * (p : ℝ) ^ (-(1 + 2 * ρ)) := by
    have hfin : {p : Nat.Primes | (p : ℕ) ∈ T}.Finite :=
      T.finite_toSet.preimage Subtype.val_injective.injOn
    refine Filter.eventually_cofinite.mpr (hfin.subset fun p hp => ?_)
    by_contra hpT
    exact hp (hbound p hpT)
  have hprod := Summable.hasProdUniformlyOn_one_add (isCompact_closedBall z₀ ρ) hu hev
    (fun p => ((hfacd p).sub_const 1).continuous.continuousOn)
  simp only [add_sub_cancel] at hprod
  have hprodd : ∀ s : Finset Nat.Primes, Differentiable ℂ (fun z => ∏ p ∈ s, fac p z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const _
    | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hfacd a).mul ih
  exact differentiableAt_of_tendstoUniformlyOn_closedBall hρ0 hprodd hprod.tendstoUniformlyOn

/-- For `Re z₁, Re z₂ > 1` the leg series equals its analytic continuation:
`ℒ_{g,d,S}(z₁,z₂) = ℒ^an_{g,d,S}(z₁,z₂)` (for every `d` and every finite set of primes `S`). -/
theorem squarefreeLegSeries_eq_continuation (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    (d : ℤ) (Sprime : Finset ℕ)
    (z₁ z₂ : ℂ) (hz₁ : 1 < z₁.re) (hz₂ : 1 < z₂.re) :
    squarefreeLegSeries g d Sprime z₁ z₂ = squarefreeLegContinuation g d Sprime z₁ z₂ := by
  classical
  let f : Nat.Primes → ℂ := fun p => if (p : ℕ) ∈ Sprime then 1 else
    1 + ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
      ((p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂))
  let Q : ℂ → Nat.Primes → ℂ := fun z p =>
    (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-z))
  /- The series is the Euler product over the primes. -/
  have hseries : squarefreeLegSeries g d Sprime z₁ z₂ = ∏' p : Nat.Primes, f p := by
    simpa [f] using squarefreeLegSeries_eq_tprod hRP g d Sprime z₁ z₂ hz₁ hz₂
  /- The primitive twist has the Euler product `∏ Q_p(p^{-z})⁻¹ = L(z, g⊗χ_d)` -/
  have hb (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun p : Nat.Primes => (Q z p)⁻¹) (twistL g d z) := by
    simpa [Q, twistL] using (unitaryL_hasProd_euler hRP (primitiveTwist g d) z hz).1
  /- `∑_p p^{-σ} < ∞` for `σ > 1`, so all the local factors are multipliable. -/
  have hms : Multipliable f := by
    let g₀ : Nat.Primes → ℂ := fun p => if (p : ℕ) ∈ Sprime then 0 else
      ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
        ((p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂))
    have hg : Summable g₀ := by
      let σ₁ : ℝ := z₁.re
      let σ₂ : ℝ := z₂.re
      have hs₁ : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ₁)) :=
        summable_prime_rpow σ₁ (by simpa [σ₁] using hz₁)
      have hs₂ : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ₂)) :=
        summable_prime_rpow σ₂ (by simpa [σ₂] using hz₂)
      have hs : Summable (fun p : Nat.Primes => 2 * ((p : ℝ) ^ (-σ₁) + (p : ℝ) ^ (-σ₂))) := by
        exact Summable.mul_left 2 (hs₁.add hs₂)
      apply Summable.of_norm_bounded hs
      intro p
      by_cases hp : (p : ℕ) ∈ Sprime
      · simp only [hp, ↓reduceIte, norm_zero, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, g₀]
        exact add_nonneg (Real.rpow_nonneg (by exact_mod_cast (Nat.Prime.pos p.2).le) _)
          (Real.rpow_nonneg (by exact_mod_cast (Nat.Prime.pos p.2).le) _)
      · have hχ : ‖quadraticCharacter d (p : ℤ)‖ ≤ 1 := norm_quadraticCharacter_le_one d (p : ℤ)
        have hlam : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ ≤ 2 :=
          norm_normalizedHeckeCoeff_prime_le_two hRP g p.2
        have hx₁ : ‖(p : ℂ) ^ (-z₁)‖ = (p : ℝ) ^ (-σ₁) := by
          dsimp [σ₁]
          rw [norm_cpow_prime p p.2 z₁]
        have hx₂ : ‖(p : ℂ) ^ (-z₂)‖ = (p : ℝ) ^ (-σ₂) := by
          dsimp [σ₂]
          rw [norm_cpow_prime p p.2 z₂]
        have hsum : ‖(p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂)‖ ≤ (p : ℝ) ^ (-σ₁) + (p : ℝ) ^ (-σ₂) := by
          calc
            ‖(p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂)‖ ≤ ‖(p : ℂ) ^ (-z₁)‖ + ‖(p : ℂ) ^ (-z₂)‖ :=
              norm_add_le _ _
            _ = (p : ℝ) ^ (-σ₁) + (p : ℝ) ^ (-σ₂) := by rw [hx₁, hx₂]
        calc
          ‖g₀ p‖ =
              ‖((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
                ((p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂))‖ := by simp [g₀, hp]
          _ ≤ ‖((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ)‖ *
                ‖(p : ℂ) ^ (-z₁) + (p : ℂ) ^ (-z₂)‖ := norm_mul_le _ _
          _ ≤ (‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ * ‖quadraticCharacter d (p : ℤ)‖) *
                ((p : ℝ) ^ (-σ₁) + (p : ℝ) ^ (-σ₂)) := by
            exact mul_le_mul (norm_mul_le _ _) hsum (norm_nonneg _) (by positivity)
          _ ≤ 2 * ((p : ℝ) ^ (-σ₁) + (p : ℝ) ^ (-σ₂)) := by
            have hm : ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ * ‖quadraticCharacter d (p : ℤ)‖
                ≤ 2 := by
              calc
                ‖((normalizedHeckeCoeff g p : ℝ) : ℂ)‖ * ‖quadraticCharacter d (p : ℤ)‖ ≤ 2 * 1 :=
                  mul_le_mul hlam hχ (norm_nonneg _) (by norm_num)
                _ = 2 := by ring
            exact mul_le_mul_of_nonneg_right hm (by positivity)
    have hf : f = fun p => 1 + g₀ p := by
      funext p
      by_cases hp : (p : ℕ) ∈ Sprime <;> simp [f, g₀, hp]
    rw [hf]
    exact Complex.multipliable_one_add_of_summable hg
  have hmQ (z : ℂ) (hz : 1 < z.re) : Multipliable (Q z) := by
    let h (p : Nat.Primes) : ℂ :=
      -((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * (p : ℂ) ^ (-z) +
        (if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1) * ((p : ℂ) ^ (-z)) ^ 2
    have hh : Summable h := by
      let σ : ℝ := z.re
      have hs₁ : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ)) :=
        summable_prime_rpow σ (by simpa [σ] using hz)
      have hs₂ : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(2 * σ))) :=
        summable_prime_rpow (2 * σ) (by linarith)
      have hs : Summable (fun p : Nat.Primes => 2 * (p : ℝ) ^ (-σ) + (p : ℝ) ^ (-(2 * σ))) := by
        exact (Summable.mul_left (2 : ℝ) hs₁).add hs₂
      apply Summable.of_norm_bounded hs
      intro p
      let x : ℂ := (p : ℂ) ^ (-z)
      have hx : ‖x‖ = (p : ℝ) ^ (-σ) := by
        dsimp [x, σ]
        rw [norm_cpow_prime p p.2 z]
      have hlam : ‖((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ)‖ ≤ 2 :=
        norm_normalizedHeckeCoeff_prime_le_two hRP (primitiveTwist g d) p.2
      have hterm1 : ‖-((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * x‖ ≤ 2 * (p : ℝ) ^
          (-σ) := by
        calc
          ‖-((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * x‖ =
              ‖((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * x‖ := by simp
          _ ≤ ‖((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ)‖ * ‖x‖ := norm_mul_le _ _
          _ ≤ 2 * (p : ℝ) ^ (-σ) := mul_le_mul hlam hx.le (norm_nonneg _) (by positivity)
      have hε : ‖(if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ)‖ ≤ 1 := by
        by_cases hpdiv : (p : ℕ) ∣ level (primitiveTwist g d) <;> simp [hpdiv]
      have hterm2 : ‖(if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ) * x ^ 2‖ ≤
          (p : ℝ) ^ (-(2 * σ)) := by
        calc
          ‖(if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ) * x ^ 2‖
              ≤ ‖(if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ)‖ * ‖x ^ 2‖ :=
                norm_mul_le _ _
          _ ≤ 1 * ‖x ^ 2‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
          _ = ‖x‖ ^ 2 := by rw [norm_pow]; simp
          _ ≤ (p : ℝ) ^ (-(2 * σ)) := by
            rw [hx]
            rw [← Real.rpow_mul_natCast (by exact_mod_cast (Nat.Prime.pos p.2).le) (-σ) 2]
            ring_nf
            exact le_rfl
      calc
        ‖h p‖ =
            ‖-((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * x +
              (if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ) * x ^ 2‖ := by dsimp
                  [h, x]
        _ ≤ ‖-((normalizedHeckeCoeff (primitiveTwist g d) p : ℝ) : ℂ) * x‖ +
              ‖(if (p : ℕ) ∣ level (primitiveTwist g d) then 0 else 1 : ℂ) * x ^ 2‖ :=
                norm_add_le _ _
        _ ≤ 2 * (p : ℝ) ^ (-σ) + (p : ℝ) ^ (-(2 * σ)) := add_le_add hterm1 hterm2
    have hQ : Q z = fun p => 1 + h p := by
      funext p
      dsimp [Q, h]
      by_cases hpdiv : (p : ℕ) ∣ level (primitiveTwist g d)
      · simp [reciprocalLocalPolynomial, hpdiv]
        ring
      · simp [reciprocalLocalPolynomial, hpdiv]
        ring
    rw [hQ]
    exact Complex.multipliable_one_add_of_summable hh
  /- The local factors of the primitive twist do not vanish on `Re z > 1`. -/
  have hQnz (z : ℂ) (hz : 1 < z.re) (p : Nat.Primes) : Q z p ≠ 0 := by
    have hx : ‖(p : ℂ) ^ (-z)‖ < 1 := by
      let σ : ℝ := z.re
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.Prime.two_le p.2)
      have hle : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (2 : ℝ)) hp2 (by linarith : -σ ≤ 0)
      have hlt : (2 : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) σ]
        exact inv_lt_one_of_one_lt₀ (by
          have h : 1 ≤ σ := by dsimp [σ]; linarith
          have h2σ := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) h
          -- h2σ : (2:ℝ)^1 ≤ (2:ℝ)^σ, and `2^1 = 2`
          simpa using (show (1 : ℝ) < 2 by norm_num).trans_le (by simpa using h2σ))
      calc
        ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-σ) := by
          dsimp [σ]
          rw [norm_cpow_prime p p.2 z]
        _ ≤ (2 : ℝ) ^ (-σ) := hle
        _ < 1 := hlt
    exact reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP (primitiveTwist g d) p.2 hx
  /- `(∏ Q_p(p^{-z})) · L(z, g⊗χ_d) = 1`, from `Q_p(p^{-z})·Q_p(p^{-z})⁻¹ = 1`. -/
  have hq (z : ℂ) (hz : 1 < z.re) : (∏' p : Nat.Primes, Q z p) * twistL g d z = 1 := by
    have hmQinv : Multipliable (fun p : Nat.Primes => (Q z p)⁻¹) := (hb z hz).multipliable
    have hstep : (∏' p : Nat.Primes, Q z p) * (∏' p : Nat.Primes, (Q z p)⁻¹) = 1 := by
      rw [← Multipliable.tprod_mul (hmQ z hz) hmQinv]
      rw [tprod_congr (fun p => mul_inv_cancel₀ (hQnz z hz p))]
      exact tprod_one
    simpa [HasProd.tprod_eq (hb z hz)] using hstep
  /- The residual product splits as `(∏ f) · (∏ Q z₁) · (∏ Q z₂)`. -/
  have hsplit : (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p)) =
      (∏' p : Nat.Primes, f p) * (∏' p : Nat.Primes, Q z₁ p) *
        (∏' p : Nat.Primes, Q z₂ p) := by
    calc
      (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p))
          = ∏' p : Nat.Primes, (f p * (Q z₁ p * Q z₂ p)) := by
            apply tprod_congr
            intro p
            ring
      _ = (∏' p : Nat.Primes, f p) * (∏' p : Nat.Primes, (Q z₁ p * Q z₂ p)) := by
            rw [← Multipliable.tprod_mul hms (Multipliable.mul (hmQ z₁ hz₁) (hmQ z₂ hz₂))]
      _ = (∏' p : Nat.Primes, f p) *
          ((∏' p : Nat.Primes, Q z₁ p) * (∏' p : Nat.Primes, Q z₂ p)) := by
            rw [← Multipliable.tprod_mul (hmQ z₁ hz₁) (hmQ z₂ hz₂)]
      _ = (∏' p : Nat.Primes, f p) * (∏' p : Nat.Primes, Q z₁ p) *
            (∏' p : Nat.Primes, Q z₂ p) := by ring
  have hmain : twistL g d z₁ * twistL g d z₂ * (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p)) =
      ∏' p : Nat.Primes, f p := by
    calc
      twistL g d z₁ * twistL g d z₂ * (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p))
          = twistL g d z₁ * twistL g d z₂ *
              ((∏' p : Nat.Primes, f p) * (∏' p : Nat.Primes, Q z₁ p) *
                (∏' p : Nat.Primes, Q z₂ p)) := by rw [hsplit]
      _ = (∏' p : Nat.Primes, f p) * ((∏' p : Nat.Primes, Q z₁ p) * twistL g d z₁) *
            ((∏' p : Nat.Primes, Q z₂ p) * twistL g d z₂) := by ring
      _ = (∏' p : Nat.Primes, f p) * 1 * 1 := by rw [hq z₁ hz₁, hq z₂ hz₂]
      _ = ∏' p : Nat.Primes, f p := by ring
  /- The residual's infinite product is exactly the legs residual. -/
  have hres : (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p)) =
      squarefreeLegResidual g d Sprime z₁ z₂ := by
    rw [squarefreeLegResidual]
  calc
    squarefreeLegSeries g d Sprime z₁ z₂ = ∏' p : Nat.Primes, f p := hseries
    _ = twistL g d z₁ * twistL g d z₂ * (∏' p : Nat.Primes, (f p * Q z₁ p * Q z₂ p)) := hmain.symm
    _ = twistL g d z₁ * twistL g d z₂ * squarefreeLegResidual g d Sprime z₁ z₂ := by rw [hres]
    _ = squarefreeLegContinuation g d Sprime z₁ z₂ := rfl


/-! ### Holomorphy of the continuation -/

/-- For a fundamental `d` and a finite `S_aux ⊇ S_g`, `ℒ^an_{g,d,S_aux}` is holomorphic (jointly in
`(z₁, z₂) ∈ ℂ × ℂ`) on `Re z₁, Re z₂ > 1/2`. -/
theorem squarefreeLegContinuation_differentiableOn (hRP : RamanujanPetersson)
    (g : HolomorphicNewform)
    (d : ℤ) (hd : IsFundamental d) (Sprime : Finset ℕ) (hS : badPrimes g ⊆ Sprime) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => squarefreeLegContinuation g d Sprime z.1 z.2)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} := by
  intro z hz
  have hL1 : DifferentiableWithinAt ℂ (fun w : ℂ × ℂ => twistL g d w.1)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} z :=
    (((differentiable_twistL g d).comp
      (differentiable_fst : Differentiable ℂ
          (fun z : ℂ × ℂ => z.1))).differentiableAt).differentiableWithinAt
  have hL2 : DifferentiableWithinAt ℂ (fun w : ℂ × ℂ => twistL g d w.2)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} z :=
    (((differentiable_twistL g d).comp
      (differentiable_snd : Differentiable ℂ
          (fun z : ℂ × ℂ => z.2))).differentiableAt).differentiableWithinAt
  have hres : DifferentiableWithinAt ℂ (fun w : ℂ × ℂ => squarefreeLegResidual g d Sprime w.1 w.2)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} z :=
    (squarefreeLegResidual_differentiableOn hRP g d hd Sprime hS z hz)
  convert (hL1.mul hL2).mul hres using 1
  · funext w
    rfl

/-! ### The size of the residual product -/

private lemma quadraticCharacter_prime_eq_zero (d : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : (p : ℤ) ∣ d) : quadraticCharacter d (p : ℤ) = 0 := by
  rw [quadraticCharacter_prime_eq d hp]
  unfold kroneckerLocal
  rw [ite_eq_right hp2, ite_eq_left hpd]

private lemma norm_eval_reciprocalLocalPolynomial_le (hRP : RamanujanPetersson)
    (h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (t : ℂ) :
    ‖(reciprocalLocalPolynomial h p).eval t‖ ≤ (1 + ‖t‖) ^ 2 := by
  rw [reciprocalLocalPolynomial_eval_eq_quadratic]
  have hl := norm_normalizedHeckeCoeff_prime_le_two hRP h hp
  have hi : ‖((if p ∣ level h then 0 else 1 : ℂ))‖ ≤ 1 := by split_ifs <;> simp
  calc _ ≤ ‖(1 : ℂ) - ((normalizedHeckeCoeff h p : ℝ) : ℂ) * t‖ +
        ‖(if p ∣ level h then 0 else 1 : ℂ) * t ^ 2‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖((normalizedHeckeCoeff h p : ℝ) : ℂ) * t‖) +
        ‖(if p ∣ level h then 0 else 1 : ℂ) * t ^ 2‖ := by gcongr; exact norm_sub_le _ _
    _ = 1 + ‖((normalizedHeckeCoeff h p : ℝ) : ℂ)‖ * ‖t‖ +
        ‖(if p ∣ level h then 0 else 1 : ℂ)‖ * ‖t‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_one]
    _ ≤ 1 + 2 * ‖t‖ + 1 * ‖t‖ ^ 2 := by gcongr
    _ = (1 + ‖t‖) ^ 2 := by ring

/-- The local factor of `E_{g,d,S_aux}` at `p`. -/
private noncomputable def legLocal (g : HolomorphicNewform) (d : ℤ) (Sprime : Finset ℕ)
    (z1 z2 : ℂ) (p : ℕ) : ℂ :=
  (if p ∈ Sprime then 1 else
      1 + ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ) *
        ((p : ℂ) ^ (-z1) + (p : ℂ) ^ (-z2))) *
    (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-z1)) *
    (reciprocalLocalPolynomial (primitiveTwist g d) p).eval ((p : ℂ) ^ (-z2))

private lemma norm_prime_cpow_le {p : ℕ} (hp : p.Prime) {ε : ℝ} {z : ℂ} (hz : 1 / 2 + ε ≤ z.re) :
    ‖(p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ (-(1 / 2 + ε)) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

private lemma rpow_half_sq {p : ℕ} (hp : p.Prime) (ε : ℝ) :
    ((p : ℝ) ^ (-(1 / 2 + ε))) ^ 2 = 1 / (p : ℝ) ^ (1 + 2 * ε) := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpp.le, show (-(1 / 2 + ε)) * ((2 : ℕ) : ℝ) =
    -(1 + 2 * ε) by push_cast; ring, Real.rpow_neg hpp.le, one_div]

private lemma legLocal_good (hRP : RamanujanPetersson) (g : HolomorphicNewform) {d : ℤ}
    (hd : IsFundamental d) {Sprime : Finset ℕ} (hS : badPrimes g ⊆ Sprime) {ε : ℝ} (hε : 0 < ε)
    {z₁ z₂ : ℂ} (hz₁ : 1 / 2 + ε ≤ z₁.re) (hz₂ : 1 / 2 + ε ≤ z₂.re) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ Sprime) :
    ‖legLocal g d Sprime z₁ z₂ p‖ ≤ 1 + (71 : ℕ) / (p : ℝ) ^ (1 + 2 * ε) := by
  have hpB : p ∉ badPrimes g := fun h => hpS (hS h)
  have hlev : 1 ≤ level g := g.one_le_q
  have hnd : ¬ p ∣ 2 * level g := fun h =>
    hpB (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
  have hp2 : p ≠ 2 := fun h => hnd (by rw [h]; exact dvd_mul_right 2 _)
  have hnl : ¬ p ∣ level g := fun h => hnd (dvd_mul_of_dvd_right h 2)
  set x := (p : ℂ) ^ (-z₁)
  set y := (p : ℂ) ^ (-z₂)
  set r := (p : ℝ) ^ (-(1 / 2 + ε))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hx : ‖x‖ ≤ r := norm_prime_cpow_le hp hz₁
  have hy : ‖y‖ ≤ r := norm_prime_cpow_le hp hz₂
  have hlevh : 1 ≤ level (primitiveTwist g d) := (primitiveTwist g d).one_le_q
  have hloc : _ ∧ _ :=
    ⟨primitiveTwist_prime_of_not_dvd g d hd p hp, primitiveTwist_prime_of_dvd g d hd p hp⟩
  unfold legLocal
  rw [ite_eq_right hpS, reciprocalLocalPolynomial_eval_eq_quadratic,
    reciprocalLocalPolynomial_eval_eq_quadratic]
  by_cases hpd : (p : ℤ) ∣ d
  · obtain ⟨hl0, hv⟩ := hloc.2 hpd hnl
    have hd0 : d ≠ 0 := by
      rcases hd with ⟨h0, -⟩ | ⟨m, hm, -, -, rfl⟩
      · exact h0
      · omega
    have hvd : 1 ≤ padicValInt p d := by
      have := Fact.mk hp
      unfold padicValInt
      exact one_le_multiplicity_of_dvd (by omega) (Int.natCast_dvd.mp hpd)
    have hdvd : p ∣ level (primitiveTwist g d) := by
      have h2 : 2 ≤ multiplicity p (level (primitiveTwist g d)) := by
        rw [← Nat.padicValNat_def, hv]; omega
      exact dvd_of_one_le_multiplicity (by omega)
    rw [quadraticCharacter_prime_eq_zero d hp hp2 hpd, ite_eq_left hdvd, hl0]
    simp only [mul_zero, zero_mul, add_zero, sub_zero, mul_one, Complex.ofReal_zero, norm_one]
    have : (0 : ℝ) ≤ (71 : ℕ) / (p : ℝ) ^ (1 + 2 * ε) := by positivity
    linarith
  · obtain ⟨hlam, hv⟩ := hloc.1 hpd
    have hndh : ¬ p ∣ level (primitiveTwist g d) := by
      intro hdiv
      have := Fact.mk hp
      have h1 := one_le_multiplicity_of_dvd (by omega) hdiv
      rw [← Nat.padicValNat_def, hv, Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hnl] at h1
      omega
    rw [ite_eq_right hndh, hlam]
    set lam := ((normalizedHeckeCoeff g p : ℝ) : ℂ) * quadraticCharacter d (p : ℤ)
    have hlam2 : ‖lam‖ ≤ 2 := by
      rw [norm_mul]
      calc _ ≤ 2 * 1 := mul_le_mul (norm_normalizedHeckeCoeff_prime_le_two hRP g hp)
            (norm_quadraticCharacter_le_one d p) (norm_nonneg _) (by norm_num)
        _ = 2 := by ring
    have hb := norm_residual_local_factor_sub_one_le lam x y r hr0 hr1 hlam2 hx hy
    rw [rpow_half_sq hp ε] at hb
    have he : (1 + lam * (x + y)) * (1 - lam * x + 1 * x ^ 2) * (1 - lam * y + 1 * y ^ 2) =
        (1 + lam * (x + y)) * (1 - lam * x + x ^ 2) * (1 - lam * y + y ^ 2) - 1 + 1 := by ring
    rw [he]
    calc _ ≤ ‖(1 + lam * (x + y)) * (1 - lam * x + x ^ 2) * (1 - lam * y + y ^ 2) - 1‖ +
          ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 71 * (1 / (p : ℝ) ^ (1 + 2 * ε)) + 1 := by rw [norm_one]; linarith
      _ = _ := by push_cast; ring

private lemma norm_legLocal_le_of_mem (hRP : RamanujanPetersson) (g : HolomorphicNewform) (d : ℤ)
    {Sprime : Finset ℕ} {ε : ℝ} {z₁ z₂ : ℂ} (hε : 0 < ε) (hz₁ : 1 / 2 + ε ≤ z₁.re)
    (hz₂ : 1 / 2 + ε ≤ z₂.re) {p : ℕ} (hp : p.Prime) (hpS : p ∈ Sprime) :
    ‖legLocal g d Sprime z₁ z₂ p‖ ≤ 16 ∧ (p ≠ 2 → ‖legLocal g d Sprime z₁ z₂ p‖ ≤ 8) := by
  unfold legLocal
  rw [ite_eq_left hpS, one_mul, norm_mul]
  have hx := norm_prime_cpow_le hp hz₁
  have hy := norm_prime_cpow_le hp hz₂
  set x := (p : ℂ) ^ (-z₁)
  set y := (p : ℂ) ^ (-z₂)
  set r := (p : ℝ) ^ (-(1 / 2 + ε))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hQx := norm_eval_reciprocalLocalPolynomial_le hRP (primitiveTwist g d) hp x
  have hQy := norm_eval_reciprocalLocalPolynomial_le hRP (primitiveTwist g d) hp y
  constructor
  · calc _ ≤ (1 + ‖x‖) ^ 2 * (1 + ‖y‖) ^ 2 := mul_le_mul hQx hQy (norm_nonneg _) (by positivity)
      _ ≤ (1 + 1) ^ 2 * (1 + 1) ^ 2 := by gcongr <;> linarith
      _ = 16 := by norm_num
  · intro hp2
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hr2 : r ^ 2 ≤ 1 / 3 := by
      rw [rpow_half_sq hp ε]
      have : (3 : ℝ) ≤ (p : ℝ) ^ (1 + 2 * ε) := by
        calc (3 : ℝ) ≤ p := hp3
          _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hr6 : r ≤ 3 / 5 := by nlinarith
    calc _ ≤ (1 + ‖x‖) ^ 2 * (1 + ‖y‖) ^ 2 := mul_le_mul hQx hQy (norm_nonneg _) (by positivity)
      _ ≤ (1 + 3 / 5) ^ 2 * (1 + 3 / 5) ^ 2 := by gcongr <;> linarith
      _ ≤ 8 := by norm_num

private lemma prod_le_prod_of_subset_of_one_le_real {T U : Finset ℕ} {f : ℕ → ℝ} (h : T ⊆ U)
    (h1 : ∀ i ∈ U, 1 ≤ f i) : ∏ i ∈ T, f i ≤ ∏ i ∈ U, f i := by
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i hi => by linarith [h1 i (h hi)])
    (Finset.one_le_prod₀ fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)

/-- Let `v, b ≥ 1` be odd integers, `r ≥ 1` an integer, `d` fundamental and
`S_aux = S_g ∪ {p : p ∣ v b r}`. For `0 < ε ≤ 1/32` and `Re zᵢ ≥ 1/2 + ε`,
`|E_{g,d,S_aux}(z₁,z₂)| ≪_g ε^{-71} 8^{ω(vbr)}`, the implied constant depending only on `g`. -/
theorem squarefreeLegResidual_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v b r : ℕ) (d : ℤ) (ε : ℝ) (z₁ z₂ : ℂ),
      Odd v → Odd b → 1 ≤ r → IsFundamental d → 0 < ε → ε ≤ 1 / 32 →
      1 / 2 + ε ≤ z₁.re → 1 / 2 + ε ≤ z₂.re →
        ‖squarefreeLegResidual g d (badPrimes g ∪ (v * b * r).primeFactors) z₁ z₂‖ ≤
          C * ε ^ (-(71 : ℤ)) * (8 : ℝ) ^ (v * b * r).primeFactors.card := by
  classical
  refine ⟨16 ^ (badPrimes g).card, by positivity, ?_⟩
  intro v b r d ε z₁ z₂ _ _ _ hd hε hε' hz₁ hz₂
  set S := badPrimes g ∪ (v * b * r).primeFactors with hSdef
  set f : Nat.Primes → ℂ := fun p => legLocal g d S z₁ z₂ (p : ℕ) with hfdef
  have hE : squarefreeLegResidual g d S z₁ z₂ = ∏' p : Nat.Primes, f p := rfl
  set s : ℝ := 1 + 2 * ε with hsdef
  have hs : 1 < s := by linarith
  set w : ℕ → ℝ := fun q => if q ∈ badPrimes g then 16 else 8 with hwdef
  have hw1 : ∀ q, 1 ≤ w q := fun q => by simp only [w]; split_ifs <;> norm_num
  have hSB : badPrimes g ⊆ S := Finset.subset_union_left
  -- the finite product over `S`
  have hwS : ∏ q ∈ S, w q ≤ 16 ^ (badPrimes g).card * 8 ^ (v * b * r).primeFactors.card := by
    rw [← Finset.prod_sdiff hSB]
    have h1 : ∏ q ∈ badPrimes g, w q = 16 ^ (badPrimes g).card := by
      rw [Finset.prod_congr rfl (fun q hq => (ite_eq_left hq : w q = 16)), Finset.prod_const]
    have h2 : ∏ q ∈ S \ badPrimes g, w q = 8 ^ (S \ badPrimes g).card := by
      rw [Finset.prod_congr rfl (fun q hq => (ite_eq_right (Finset.mem_sdiff.mp hq).2 : w q = 8)),
        Finset.prod_const]
    rw [h1, h2, mul_comm]
    gcongr
    · norm_num
    · intro q hq
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hq).1 with h | h
      · exact absurd h (Finset.mem_sdiff.mp hq).2
      · exact h
  -- local bounds
  have hgood : ∀ p : Nat.Primes, (p : ℕ) ∉ S → ‖f p‖ ≤ 1 + (71 : ℕ) / ((p : ℕ) : ℝ) ^ s :=
    fun p hp => legLocal_good hRP g hd hSB hε hz₁ hz₂ p.prop hp
  have hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S → ‖f p‖ ≤ w p := by
    intro p hp
    obtain ⟨h16, h8⟩ := norm_legLocal_le_of_mem hRP g d hε hz₁ hz₂ p.prop hp
    simp only [w]
    split_ifs with hB
    · exact h16
    · apply h8
      intro h2
      apply hB
      have hlev : 1 ≤ level g := g.one_le_q
      exact Nat.mem_primeFactors.mpr ⟨p.prop, by rw [h2]; exact dvd_mul_right 2 _, by omega⟩
  -- partial products
  have hpartial : ∀ T : Finset Nat.Primes, ∏ p ∈ T, ‖f p‖ ≤
      (16 ^ (badPrimes g).card * 8 ^ (v * b * r).primeFactors.card) *
        (1 + 1 / (s - 1)) ^ 71 := by
    intro T
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p : Nat.Primes => (p : ℕ) ∈ S)]
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (T : Set Nat.Primes) :=
      fun a _ b _ hab => Subtype.ext hab
    apply mul_le_mul _ _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    · calc _ ≤ ∏ p ∈ T.filter (fun p : Nat.Primes => (p : ℕ) ∈ S), w p :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun p hp => hbad p (Finset.mem_filter.mp hp).2)
        _ = ∏ q ∈ (T.filter (fun p : Nat.Primes => (p : ℕ) ∈ S)).image Subtype.val, w q :=
            (Finset.prod_image (fun a _ b _ hab => Subtype.ext hab)).symm
        _ ≤ ∏ q ∈ S, w q := by
            apply prod_le_prod_of_subset_of_one_le_real _ (fun q _ => hw1 q)
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (Finset.mem_filter.mp hp).2
        _ ≤ _ := hwS
    · calc _ ≤ ∏ p ∈ T.filter (fun p : Nat.Primes => (p : ℕ) ∉ S),
              (1 + (71 : ℕ) / ((p : ℕ) : ℝ) ^ s) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun p hp => hgood p (Finset.mem_filter.mp hp).2)
        _ = ∏ q ∈ (T.filter (fun p : Nat.Primes => (p : ℕ) ∉ S)).image Subtype.val,
              (1 + (71 : ℕ) / (q : ℝ) ^ s) :=
            (Finset.prod_image (f := fun q : ℕ => 1 + (71 : ℕ) / (q : ℝ) ^ s)
              (fun a _ b _ hab => Subtype.ext hab)).symm
        _ ≤ _ := by
            apply PrimeModel.prod_one_add_mul_rpow_le hs 71
            intro q hq
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
            exact p.prop
  have hgap : (1 + 1 / (s - 1)) ^ 71 ≤ ε ^ (-(71 : ℤ)) := by
    rw [zpow_neg, show (71 : ℤ) = ((71 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show s - 1 = 2 * ε by rw [hsdef]; ring]
    rw [show (1 : ℝ) + 1 / (2 * ε) = (2 * ε + 1) / (2 * ε) by field_simp]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hε]
    nlinarith
  have hfinal : (16 ^ (badPrimes g).card * 8 ^ (v * b * r).primeFactors.card) *
      (1 + 1 / (s - 1)) ^ 71 ≤
      (16 : ℝ) ^ (badPrimes g).card * ε ^ (-(71 : ℤ)) * (8 : ℝ) ^
          (v * b * r).primeFactors.card := by
    calc _ ≤ ((16 : ℝ) ^ (badPrimes g).card * 8 ^ (v * b * r).primeFactors.card) *
          ε ^ (-(71 : ℤ)) := by gcongr
      _ = _ := by ring
  rw [hE]
  by_cases hm : Multipliable f
  · have ht := hm.hasProd.norm
    exact (le_of_tendsto' ht hpartial).trans hfinal
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]
    refine le_trans ?_ hfinal
    have h1 : (1 : ℝ) ≤ (1 + 1 / (s - 1)) ^ 71 := one_le_pow₀ (by
      have : 0 ≤ 1 / (s - 1) := by apply div_nonneg <;> linarith
      linarith)
    have h2 : (1 : ℝ) ≤ 16 ^ (badPrimes g).card * 8 ^ (v * b * r).primeFactors.card :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    nlinarith

end AnalyticRankExpDecay

end
