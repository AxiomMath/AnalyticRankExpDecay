module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.ZetaBounds

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.LocalParameters.FormParameterSystem
import AnalyticRankExpDecay.NumberTheory.Zeta.Inverse
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.Deletion.DyadicSum
import AnalyticRankExpDecay.SecondMoment.Li.NumeratorBound
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.Bounds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The separated identity: holomorphy of the local factors and of the reciprocals

Analytic properties of the factors of the separated identity near the lines `Re = 1`. The local
factors of `Z_{2,h}(α, β, γ; k₁, 1)` are holomorphic in `(α, β)` on `Re α, Re β > -1/20` (for
`Re γ ≥ 3/5`), and Li's locally uniform convergence of the Euler product makes
`Z_{2,h}(·, ·, γ; k₁, 1)` continuous and separately holomorphic there. The reciprocal
`ζ(z)⁻¹` (with value `0` at `z = 1`) and the reciprocal of the deleted symmetric-square
`L`-function `L^{(S)}(z, sym² h)⁻¹` are holomorphic on a region `Re z ≥ 1 - b / log (3 + |Im z|)`
and bounded there by powers of `log (3 + |Im z|)`.

## Main results

* `norm_natCast_cpow_neg`: `‖p^{-z}‖ = p^{-Re z}`.
* `differentiableAt_finset_prod_fun`: a finite product of differentiable functions.
* `differentiableAt_fun_comp`: composition of differentiable maps, in the `fun y => f (g y)` form.
* `continuousOn_and_differentiableOn_gaussRegularNumerator`: `Z_{2,h}(·, ·, γ; k₁, 1)` is
  continuous, and holomorphic in each variable, on `Re α, Re β > -1/20`.
* `analyticZetaInverse_region`: `ζ⁻¹` is holomorphic and `≪ log (3 + |Im z|)` near `Re z = 1`.
* `deletedSymmetricSquareL_inv_region`: `L^{(S)}(z, sym² h)⁻¹` is holomorphic and
  `≪ log² (3 + |Im z|)` near `Re z = 1`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Set MeasureTheory
open scoped Topology

/-! ### Local factors: nonvanishing and holomorphy -/

/-- At a prime `p` and `Re z > 0`, the symmetric-square local factor is the inverse of a nonzero
polynomial value. -/
private lemma symmetricSquareLocalFactor_inv_eq (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime)
    (z : ℂ) :
    haveI : Fact p.Prime := ⟨hp⟩
    symmetricSquareLocalFactor h p z =
      (((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval ((p : ℂ) ^ (-z)))⁻¹ := by
  simp [symmetricSquareLocalFactor, symmetricSquareLocalFactorOf, hp]

private lemma symmetricSquareLocalPoly_ne_zero (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.re) :
    haveI : Fact p.Prime := ⟨hp⟩
    (((formParameterSystem h (.prime p hp) : PadicLocalParameter p 2).symSquareLocalPolynomial
        (geometricFrobeniusLift p)).eval ((p : ℂ) ^ (-z))) ≠ 0 :=
  hRP.eval_symSquareLocalPolynomial_formParameter_ne_zero h p hp _
      (norm_natCast_cpow_neg_lt_one_of_one_lt hp.one_lt hz)

private lemma symmetricSquareLocalFactor_differentiableAt (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) (p : ℕ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (symmetricSquareLocalFactor h p) z ∧
      symmetricSquareLocalFactor h p z ≠ 0 := by
  have hd := (SquarePair.symmetricSquareLocalFactor_inv_differentiable h p z).inv
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hne := symmetricSquareLocalPoly_ne_zero hRP h hp hz
    have hne' : (symmetricSquareLocalFactor h p z)⁻¹ ≠ 0 := by
      rw [symmetricSquareLocalFactor_inv_eq h hp, inv_inv]
      exact hne
    refine ⟨?_, ?_⟩
    · have := (SquarePair.symmetricSquareLocalFactor_inv_differentiable h p z).inv hne'
      convert this using 1
      funext w
      simp
    · intro h0
      exact hne' (by rw [h0, inv_zero])
  · have he : symmetricSquareLocalFactor h p = fun _ => 1 := by
      funext z
      simp [symmetricSquareLocalFactor, symmetricSquareLocalFactorOf, hp]
    rw [he]
    exact ⟨differentiableAt_const _, one_ne_zero⟩

private lemma localPairGenerating_differentiableAt (hRP : RamanujanPetersson)
    (h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) (t : ℂ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {x y : E → ℂ} {z : E} (hx : DifferentiableAt ℂ x z)
    (hy : DifferentiableAt ℂ y z) (hxt : ‖x z * t‖ < 1) (hyt : ‖y z * t‖ < 1) :
    DifferentiableAt ℂ (fun w => localPairGenerating h p (x w) (y w) t) z := by
  unfold localPairGenerating
  apply DifferentiableAt.inv
  · exact ((Polynomial.differentiable _ _).comp z (hx.mul_const t)).mul
      ((Polynomial.differentiable _ _).comp z (hy.mul_const t))
  · exact mul_ne_zero (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp hxt)
      (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h hp hyt)

private lemma localPairCoeff_differentiableAt (h : HolomorphicNewform) (p : ℕ) (b : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x y : E → ℂ} {z : E}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z) :
    DifferentiableAt ℂ (fun w => localPairCoeff h p (x w) (y w) b) z := by
  unfold localPairCoeff
  apply DifferentiableAt.fun_sum
  intro i _
  exact ((differentiableAt_const _).mul (hx.pow _)).mul (hy.pow _)

/-- The local Gauss series is holomorphic in `(α, β)` (through `x = p^{-(1+α)}`,
`y = p^{-(1+β)}`) wherever `|x τ|, |y τ| < 1`, `τ = p^{1-γ}`. -/
private lemma gaussLocalSeries_differentiableAt (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {p : ℕ} (hp : p.Prime) (γ : ℂ) {k1 : ℤ} (hk1 : k1 ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z : E} {x y : E → ℂ}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (hxt : ‖(p : ℂ) ^ (-(1 + x z)) * ((p : ℂ) * (p : ℂ) ^ (-γ))‖ < 1)
    (hyt : ‖(p : ℂ) ^ (-(1 + y z)) * ((p : ℂ) * (p : ℂ) ^ (-γ))‖ < 1) :
    DifferentiableAt ℂ (fun w => gaussLocalSeries h p (x w) (y w) γ k1) z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX : DifferentiableAt ℂ (fun w => (p : ℂ) ^ (-(1 + x w))) z :=
    ((differentiableAt_const _).add hx).neg.const_cpow (Or.inl hp0)
  have hY : DifferentiableAt ℂ (fun w => (p : ℂ) ^ (-(1 + y w))) z :=
    ((differentiableAt_const _).add hy).neg.const_cpow (Or.inl hp0)
  set τ : ℂ := (p : ℂ) * (p : ℂ) ^ (-γ) with hτ
  have hxt' : ‖(p : ℂ) ^ (-(1 + x z)) * -τ‖ < 1 := by rwa [mul_neg, norm_neg]
  have hyt' : ‖(p : ℂ) ^ (-(1 + y z)) * -τ‖ < 1 := by rwa [mul_neg, norm_neg]
  have hG1 := localPairGenerating_differentiableAt hRP h hp τ hX hY hxt hyt
  have hG2 := localPairGenerating_differentiableAt hRP h hp (-τ) hX hY hxt' hyt'
  have hRP' := fun b => localPairCoeff_differentiableAt h p b hX hY
  unfold gaussLocalSeries
  simp only [hk1, ite_false]
  rw [← hτ]
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.add
  · apply DifferentiableAt.mul_const
    apply DifferentiableAt.add
    · exact DifferentiableAt.fun_sum (fun b _ => (hRP' b).mul_const _)
    · apply DifferentiableAt.mul (differentiableAt_const _)
      apply DifferentiableAt.sub
      · exact (hG1.add hG2).mul_const _
      · exact DifferentiableAt.fun_sum (fun b _ => (hRP' b).mul_const _)
  · apply DifferentiableAt.mul (differentiableAt_const _)
    apply DifferentiableAt.sub
    · exact (hG1.add ((differentiableAt_const _).mul hG2)).mul_const _
    · exact DifferentiableAt.fun_sum (fun b _ => (hRP' b).mul_const _)

private lemma natCast_cpow_shift_norm_lt_one {p : ℕ} (hp : 1 < p) {a γ : ℂ}
    (hag : 0 < a.re + γ.re) :
    ‖(p : ℂ) ^ (-(1 + a)) * ((p : ℂ) * (p : ℂ) ^ (-γ))‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [norm_mul, norm_mul, norm_natCast_cpow_neg (by omega), norm_natCast_cpow_neg (by omega),
    Complex.norm_natCast]
  have he : (p : ℝ) ^ (-(1 + a).re) * ((p : ℝ) * (p : ℝ) ^ (-γ.re)) =
      (p : ℝ) ^ (-(a.re + γ.re)) := by
    rw [show (p : ℝ) * (p : ℝ) ^ (-γ.re) = (p : ℝ) ^ ((1 : ℝ) + -γ.re) by
      rw [Real.rpow_add hp0, Real.rpow_one], ← Real.rpow_add hp0]
    congr 1
    simp only [Complex.add_re, Complex.one_re]
    ring
  rw [he]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp)
  linarith

/-- The local factor of `Z_{2,h}(α,β,γ;k₁,1)` is jointly holomorphic in `(α, β)` on
`Re α, Re β > -1/20` for `Re γ ≥ 3/5` and `k₁ ≠ 0`. -/
private lemma gaussRegularLocalFactor_differentiableAt (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {p : ℕ} (hp : p.Prime) {γ : ℂ} (hγ : 3 / 5 ≤ γ.re) {k1 : ℤ}
    (hk1 : k1 ≠ 0) {q : ℂ × ℂ} (hq1 : -1 / 20 < q.1.re) (hq2 : -1 / 20 < q.2.re) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => gaussRegularLocalFactor g h p q.1 q.2 γ k1 1) q := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold gaussRegularLocalFactor
  by_cases hS : p ∈ badPrimes g
  · simp only [hS, ite_true]
    exact differentiableAt_const _
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
  simp only [hS, hp1, ite_false]
  have hL := gaussLocalSeries_differentiableAt hRP h hp γ hk1 (z := q) differentiableAt_fst
    differentiableAt_snd (natCast_cpow_shift_norm_lt_one hp.one_lt (by linarith))
    (natCast_cpow_shift_norm_lt_one hp.one_lt (by linarith))
  have hpoly : ∀ c : ℂ, DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
        ((p : ℂ) ^ (-(c + q.1)))) q ∧ DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      (reciprocalLocalPolynomial (primitiveTwist h (frequencyDiscriminant k1)) p).eval
        ((p : ℂ) ^ (-(c + q.2)))) q := by
    intro c
    have hP : ∀ (P : Polynomial ℂ) {f : ℂ × ℂ → ℂ}, DifferentiableAt ℂ f q →
        DifferentiableAt ℂ (fun q => P.eval (f q)) q :=
      fun P f hf => (P.differentiable.differentiableAt).comp q hf
    exact ⟨hP _ (((differentiableAt_const _).add differentiableAt_fst).neg.const_cpow (Or.inl hp0)),
      hP _ (((differentiableAt_const _).add differentiableAt_snd).neg.const_cpow (Or.inl hp0))⟩
  have hzeta : DifferentiableAt ℂ (fun q : ℂ × ℂ => (1 - (p : ℂ) ^ (-(1 + q.1 + q.2)))⁻¹) q := by
    apply DifferentiableAt.inv
    · exact (differentiableAt_const _).sub
        ((((differentiableAt_const _).add differentiableAt_fst).add
          differentiableAt_snd).neg.const_cpow (Or.inl hp0))
    · intro h0
      have h1 : (p : ℂ) ^ (-(1 + q.1 + q.2)) = 1 := by linear_combination -h0
      have := norm_natCast_cpow_neg_lt_one_of_one_lt hp.one_lt (z := 1 + q.1 + q.2)
        (by simp only [Complex.add_re, Complex.one_re]; linarith)
      rw [h1, norm_one] at this
      exact lt_irrefl _ this
  have hsym : ∀ c : ℂ × ℂ → ℂ, DifferentiableAt ℂ c q → 0 < (c q).re →
      DifferentiableAt ℂ (fun q => symmetricSquareLocalFactor h p (c q)) q := by
    intro c hc hre
    exact (symmetricSquareLocalFactor_differentiableAt hRP h p hre).1.comp q hc
  have hs1 := hsym (fun q => 1 + 2 * q.1) ((differentiableAt_const _).add
    ((differentiableAt_const _).mul differentiableAt_fst)) (by simp; linarith)
  have hs2 := hsym (fun q => 1 + q.1 + q.2) (((differentiableAt_const _).add
    differentiableAt_fst).add differentiableAt_snd) (by simp; linarith)
  have hs3 := hsym (fun q => 1 + 2 * q.2) ((differentiableAt_const _).add
    ((differentiableAt_const _).mul differentiableAt_snd)) (by simp; linarith)
  exact (((((hL.mul (hpoly _).1).mul (hpoly _).2).mul hzeta).mul hs1).mul hs2).mul hs3

/-- A finite product of functions differentiable at `x` is differentiable at `x`. -/
lemma differentiableAt_finset_prod_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {S : Finset ι} {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableAt_fun_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → ℂ}
    {g : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f (g x)) (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun y => f (g y)) x :=
  hf.comp x hg

/-- The locally uniform convergence of the partial Euler products of `Z_{2,h}(·,·,γ;k₁,1)`
on `Re α, Re β ≥ -1/20` (`Re γ ≥ 3/5`), from Li's numerator convergence. -/
private lemma gaussRegularNumerator_tendsto (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) {γ : ℂ} (hγ : 3 / 5 ≤ γ.re) {k1 : ℤ} (hk1 : k1 ≠ 0)
    (hsq : Squarefree k1) :
    TendstoLocallyUniformlyOn
      (fun (S : Finset {p : ℕ // p.Prime}) (q : ℂ × ℂ) =>
        ∏ p ∈ S, gaussRegularLocalFactor g h p.1 q.1 q.2 γ k1 1)
      (fun q : ℂ × ℂ => gaussRegularNumerator g h q.1 q.2 γ k1 1) atTop
      {q : ℂ × ℂ | -1 / 20 ≤ q.1.re ∧ -1 / 20 ≤ q.2.re} := by
  have hconv := hRP.hasProdLocallyUniformlyOn_gaussRegularLocalFactor g h hh (1 / 10)
    (by norm_num) (by norm_num) k1 hsq hk1 1 le_rfl
  have h2 := (hconv : TendstoLocallyUniformlyOn _ _ _ _).comp (fun q : ℂ × ℂ => (q.1, q.2, γ))
    (t := {q : ℂ × ℂ | -1 / 20 ≤ q.1.re ∧ -1 / 20 ≤ q.2.re}) (by
      intro q hq
      refine ⟨?_, ?_, ?_⟩
      · simp only; linarith [hq.1]
      · simp only; linarith [hq.2]
      · simp only; linarith) (by fun_prop)
  exact h2

lemma continuousOn_and_differentiableOn_gaussRegularNumerator (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) (hh : h ∈ fixedTwistOrbit g) {γ : ℂ} (hγ : 3 / 5 ≤ γ.re) {k1 : ℤ}
    (hk1 : k1 ≠ 0) (hsq : Squarefree k1) :
    ContinuousOn (fun q : ℂ × ℂ => gaussRegularNumerator g h q.1 q.2 γ k1 1)
        {q : ℂ × ℂ | -1 / 20 < q.1.re ∧ -1 / 20 < q.2.re} ∧
      (∀ β : ℂ, -1 / 20 < β.re → DifferentiableOn ℂ
        (fun α => gaussRegularNumerator g h α β γ k1 1) {α : ℂ | -1 / 20 < α.re}) ∧
      (∀ α : ℂ, -1 / 20 < α.re → DifferentiableOn ℂ
        (fun β => gaussRegularNumerator g h α β γ k1 1) {β : ℂ | -1 / 20 < β.re}) := by
  have hT := gaussRegularNumerator_tendsto hRP g h hh hγ hk1 hsq
  have hloc : ∀ (p : {p : ℕ // p.Prime}) (q : ℂ × ℂ), -1 / 20 < q.1.re → -1 / 20 < q.2.re →
      DifferentiableAt ℂ (fun q : ℂ × ℂ => gaussRegularLocalFactor g h p.1 q.1 q.2 γ k1 1) q :=
    fun p q h1 h2 => gaussRegularLocalFactor_differentiableAt hRP g h p.2 hγ hk1 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT' := hT.mono (s' := {q : ℂ × ℂ | -1 / 20 < q.1.re ∧ -1 / 20 < q.2.re})
      (fun q hq => ⟨hq.1.le, hq.2.le⟩)
    apply hT'.continuousOn
    refine (Eventually.of_forall fun S => ?_).frequently
    intro q hq
    apply ContinuousAt.continuousWithinAt
    exact (differentiableAt_finset_prod_fun (fun p _ => hloc p q hq.1 hq.2)).continuousAt
  · intro β hβ
    have hT' := hT.comp (fun α : ℂ => (α, β)) (t := {α : ℂ | -1 / 20 < α.re})
      (fun α hα => ⟨le_of_lt hα, hβ.le⟩) (by fun_prop)
    apply hT'.differentiableOn _ (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards with S
    intro α hα
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_finset_prod_fun (fun p _ => ?_)
    have h1 := hloc p (α, β) hα hβ
    have h2 : DifferentiableAt ℂ (fun a : ℂ => (a, β)) α := by fun_prop
    exact DifferentiableAt.comp (f := fun a : ℂ => (a, β))
      (g := fun q : ℂ × ℂ => gaussRegularLocalFactor g h p.1 q.1 q.2 γ k1 1) α h1 h2
  · intro α hα
    have hT' := hT.comp (fun β : ℂ => (α, β)) (t := {β : ℂ | -1 / 20 < β.re})
      (fun β hβ => ⟨hα.le, le_of_lt hβ⟩) (by fun_prop)
    apply hT'.differentiableOn _ (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards with S
    intro β hβ
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_finset_prod_fun (fun p _ => ?_)
    have h1 := hloc p (α, β) hα hβ
    have h2 : DifferentiableAt ℂ (fun b : ℂ => (α, b)) β := by fun_prop
    exact DifferentiableAt.comp (f := fun b : ℂ => (α, b))
      (g := fun q : ℂ × ℂ => gaussRegularLocalFactor g h p.1 q.1 q.2 γ k1 1) β h1 h2

/-! ### The reciprocal zeta factor -/

private lemma analyticZetaInverse_eq_of_ne {z : ℂ} (hz : z ≠ 1) :
    analyticZetaInverse z = 1 / riemannZeta z := by
  simp [analyticZetaInverse, hz]

private lemma analyticZetaInverse_differentiableAt_of_ne {z : ℂ} (hz1 : z ≠ 1)
    (hz : riemannZeta z ≠ 0) : DifferentiableAt ℂ analyticZetaInverse z := by
  have he : (fun w => 1 / riemannZeta w) =ᶠ[𝓝 z] analyticZetaInverse := by
    filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
    rw [analyticZetaInverse_eq_of_ne hw]
  have hd : DifferentiableAt ℂ (fun w => 1 / riemannZeta w) z :=
    (differentiableAt_const 1).div (differentiableAt_riemannZeta hz1) hz
  exact hd.congr_of_eventuallyEq he.symm

private lemma analyticZetaInverse_differentiableAt_one :
    DifferentiableAt ℂ analyticZetaInverse 1 := by
  have hres := riemannZeta_residue_one
  have hev : ∀ᶠ w in 𝓝[≠] (1 : ℂ), (w - 1) * riemannZeta w ≠ 0 :=
    hres.eventually_ne one_ne_zero
  rw [eventually_nhdsWithin_iff] at hev
  set s : Set ℂ := {w | w ∈ ({1} : Set ℂ)ᶜ → (w - 1) * riemannZeta w ≠ 0}
  have hs : s ∈ 𝓝 (1 : ℂ) := hev
  have hdiff : DifferentiableOn ℂ analyticZetaInverse (s \ {1}) := by
    intro w hw
    have hw1 : w ≠ 1 := hw.2
    have hz : riemannZeta w ≠ 0 := by
      intro h0
      exact hw.1 hw1 (by rw [h0, mul_zero])
    exact (analyticZetaInverse_differentiableAt_of_ne hw1 hz).differentiableWithinAt
  have hcont : ContinuousAt analyticZetaInverse 1 := by
    rw [← continuousWithinAt_compl_self]
    have h0 : analyticZetaInverse 1 = 0 := by simp [analyticZetaInverse]
    rw [ContinuousWithinAt, h0]
    have hsub : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have : Tendsto (fun w : ℂ => w - 1) (𝓝 (1 : ℂ)) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hq := hsub.div hres one_ne_zero
    rw [zero_div] at hq
    apply hq.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1 : w ≠ 1 := hw
    have hw0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    rw [analyticZetaInverse_eq_of_ne hw1]
    simp only [Pi.div_apply]
    by_cases hz : riemannZeta w = 0
    · simp [hz]
    · field_simp
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨hdiff, hcont⟩
  exact this.differentiableAt hs

private lemma analyticZetaInverse_differentiableAt {z : ℂ} (hz : z = 1 ∨ riemannZeta z ≠ 0) :
    DifferentiableAt ℂ analyticZetaInverse z := by
  by_cases h1 : z = 1
  · rw [h1]
    exact analyticZetaInverse_differentiableAt_one
  · exact analyticZetaInverse_differentiableAt_of_ne h1 (hz.resolve_left h1)

/-- The zeta factor near the line `Re z = 1`: there are `b > 0` and `C` with
`analyticZetaInverse` holomorphic at `z` and `|analyticZetaInverse z| ≤ C log(3 + |Im z|)` for
`1 - b / log(3 + |Im z|) ≤ Re z ≤ 3`. -/
lemma analyticZetaInverse_region :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 - b / Real.log (3 + |z.im|) ≤ z.re → z.re ≤ 3 →
      DifferentiableAt ℂ analyticZetaInverse z ∧
        ‖analyticZetaInverse z‖ ≤ C * Real.log (3 + |z.im|) := by
  obtain ⟨b₁, hb₁, hnz, C₁, hC₁, hbd⟩ := exists_riemannZeta_ne_zero_inv_uniformBound
  obtain ⟨σ₀, hσ₀, hbox⟩ := ZetaNoZerosInBox 1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let b : ℝ := min b₁ ((1 - σ₀) * Real.log 3)
  have hb : 0 < b := lt_min hb₁ (mul_pos (sub_pos.mpr hσ₀) hlog3)
  -- the zeta factor is holomorphic on the small-height box
  have hdiffK : ∀ z : ℂ, |z.im| ≤ 1 → σ₀ ≤ z.re → DifferentiableAt ℂ analyticZetaInverse z := by
    intro z hzi hzr
    apply analyticZetaInverse_differentiableAt
    by_cases h1 : z = 1
    · exact Or.inl h1
    · right
      have := hbox z.im hzi z.re hzr
      rwa [Complex.re_add_im] at this
  let K : Set ℂ := Complex.re ⁻¹' Icc σ₀ 3 ∩ Complex.im ⁻¹' Icc (-1) 1
  have hK : IsCompact K := by
    have : K = (Icc σ₀ 3 ×ℂ Icc (-1) 1) := rfl
    rw [this]
    exact (isCompact_Icc.reProdIm isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := analyticZetaInverse) (by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply (hdiffK z (abs_le.mpr ⟨hz.2.1, hz.2.2⟩) hz.1.1).continuousAt)
  refine ⟨b, hb, C₁ + |M| / Real.log 3, by positivity, ?_⟩
  intro z hz hz3
  have hlogz : Real.log 3 ≤ Real.log (3 + |z.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have hlogz0 : 0 < Real.log (3 + |z.im|) := lt_of_lt_of_le hlog3 hlogz
  by_cases hi : 1 ≤ |z.im|
  · have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hi
      simp at hi
      linarith
    have hreg : 1 - b₁ / Real.log (3 + |z.im|) ≤ z.re := by
      have : b / Real.log (3 + |z.im|) ≤ b₁ / Real.log (3 + |z.im|) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hlogz0.le
      linarith
    have hzne : riemannZeta z ≠ 0 := by
      have := hnz z.re z.im hi hreg
      rwa [Complex.re_add_im] at this
    refine ⟨analyticZetaInverse_differentiableAt (Or.inr hzne), ?_⟩
    have hb' := hbd (z.re, z.im) ⟨hi, hreg⟩
    simp only [Complex.re_add_im] at hb'
    rw [analyticZetaInverse_eq_of_ne hz1, one_div]
    calc ‖(riemannZeta z)⁻¹‖ ≤ C₁ * Real.log (3 + |z.im|) := hb'
      _ ≤ (C₁ + |M| / Real.log 3) * Real.log (3 + |z.im|) := by
        apply mul_le_mul_of_nonneg_right _ hlogz0.le
        linarith [div_nonneg (abs_nonneg M) hlog3.le]
  · rw [not_le] at hi
    have hσ : σ₀ ≤ z.re := by
      have h1 : b / Real.log (3 + |z.im|) ≤ b / Real.log 3 :=
        div_le_div_of_nonneg_left hb.le hlog3 hlogz
      have h2 : b / Real.log 3 ≤ 1 - σ₀ := by
        rw [div_le_iff₀ hlog3]
        exact min_le_right _ _
      linarith
    refine ⟨hdiffK z hi.le hσ, ?_⟩
    have hzK : z ∈ K := ⟨⟨hσ, hz3⟩, (abs_le.mp hi.le)⟩
    calc ‖analyticZetaInverse z‖ ≤ |M| := (hM z hzK).trans (le_abs_self M)
      _ = |M| / Real.log 3 * Real.log 3 := by field_simp
      _ ≤ (C₁ + |M| / Real.log 3) * Real.log (3 + |z.im|) := by
        apply mul_le_mul (by linarith) hlogz hlog3.le (by positivity)

/-! ### The deleted symmetric-square reciprocals -/

/-- `L^{(S)}(z, sym² h)⁻¹` near `Re z = 1`: there are `b > 0` and `C` with the reciprocal
holomorphic at `z` and `≤ C log²(3 + |Im z|)` for `Re z ≥ 1 - b / log(3 + |Im z|)`. -/
lemma deletedSymmetricSquareL_inv_region (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    (S : Finset ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 - b / Real.log (3 + |z.im|) ≤ z.re →
      DifferentiableAt ℂ (fun w => (deletedSymmetricSquareL h S w)⁻¹) z ∧
        ‖(deletedSymmetricSquareL h S z)⁻¹‖ ≤ C * Real.log (3 + |z.im|) ^ 2 := by
  obtain ⟨b₁, hb₁, C₁, hC₁, hbd⟩ := deletedSymmetricSquareL_inv_uniformBound hRP h S
  obtain ⟨b₂, hb₂, hnz⟩ := symmetricSquareL_ne_zero_of_ge hRP h
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let b : ℝ := min (min b₁ b₂) (Real.log 3 / 2)
  have hb : 0 < b := lt_min (lt_min hb₁ hb₂) (by positivity)
  refine ⟨b, hb, C₁, hC₁, ?_⟩
  intro z hz
  have hlogz : Real.log 3 ≤ Real.log (3 + |z.im|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have hlogz0 : 0 < Real.log (3 + |z.im|) := lt_of_lt_of_le hlog3 hlogz
  have hbi : ∀ c : ℝ, b ≤ c → 1 - c / Real.log (3 + |z.im|) ≤ z.re := by
    intro c hc
    have : b / Real.log (3 + |z.im|) ≤ c / Real.log (3 + |z.im|) :=
      div_le_div_of_nonneg_right hc hlogz0.le
    linarith
  have hre : 0 < z.re := by
    have h1 : b / Real.log (3 + |z.im|) ≤ b / Real.log 3 :=
      div_le_div_of_nonneg_left hb.le hlog3 hlogz
    have h2 : b / Real.log 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ hlog3]
      linarith [min_le_right (min b₁ b₂) (Real.log 3 / 2)]
    linarith
  have hL : symmetricSquareL h z ≠ 0 := by
    have := hnz z.re z.im (hbi b₂ ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [Complex.re_add_im] at this
  have hP : ∀ p ∈ S, (symmetricSquareLocalFactor h p z)⁻¹ ≠ 0 := by
    intro p _
    exact inv_ne_zero (symmetricSquareLocalFactor_differentiableAt hRP h p hre).2
  have hne : deletedSymmetricSquareL h S z ≠ 0 := by
    unfold deletedSymmetricSquareL
    exact mul_ne_zero hL (Finset.prod_ne_zero_iff.mpr hP)
  have hdiff : DifferentiableAt ℂ (deletedSymmetricSquareL h S) z := by
    unfold deletedSymmetricSquareL
    exact (SquarePair.symmetricSquareL_differentiable hRP h z).mul
      (differentiableAt_finset_prod_fun
        (fun p _ => SquarePair.symmetricSquareLocalFactor_inv_differentiable h p z))
  refine ⟨hdiff.inv hne, ?_⟩
  exact hbd z (hbi b₁ ((min_le_left _ _).trans (min_le_left _ _)))

end AnalyticRankExpDecay

end
