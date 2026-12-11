module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.NumberTheory.EulerProduct.Basic

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.VerticalStrip
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.NumberTheory.Quadratic.KroneckerCharacter
import AnalyticRankExpDecay.SecondMoment.DeletedFE.Growth
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DualKernel
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.Twists.Discriminants
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# The deleted functional equation: the deleted Dirichlet series and the contour shifts

For a member `h` of the fixed twist orbit, a fixed discriminant `δ` and an odd fundamental
discriminant `e` coprime to `P_g`, let `λ_{h_δ}(n) χ_e(n)` be the coefficients of the twisted seed
`h_δ ⊗ χ_e`. Removing the `S_g`-smooth part of its Dirichlet series (a finite Euler product of
reciprocal local polynomials) gives the deleted Dirichlet series
`∑_{(n,P_g)=1} λ_{h_δ}(n) χ_e(n) n^{-s} = L(s, h_δ ⊗ χ_e) ∑_{a ∣ P_g²} E[a] a^{-s}` for `Re s > 1`.

The second half moves the vertical contours in the Mellin integral of the Li cutoff against
`L(1/2 + it + w, H ⊗ χ_e)`: Cauchy's theorem on rectangles with cubically decaying integrands, the
shift from `Re w = 1` to `Re w = -1/2`, the functional equation of the twisted seed, the shift of
the dual integrand to `Re w = -c`, and the identification of the resulting kernel with the dual Li
kernel `liDualKernel`.

## Main results

* `deletedDirichlet_hasSum`: the deleted Dirichlet series as `L(s, h_δ ⊗ χ_e)` times the deleted
  Euler numerator.
* `verticalIntegral_eq_of_strip_decay`: moving a vertical contour across a holomorphic strip.
* `verticalIntegral_twistL_one_eq_neg_half`: the first contour shift, `Re w = 1 → -1/2`.
* `twistL_primitiveSeed_functional_equation`: the functional equation of `L(s, h_δ ⊗ χ_e)`.
* `verticalIntegral_dualIntegrand_shift_left`: the second contour shift, `Re w = -1/2 → -c`.
* `liDualKernel_eq_reflect`, `dualKernelIntegrand_integrable`: the dual kernel.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology Set MeasureTheory
open scoped Interval

/-! ### The deleted Dirichlet series -/

/-- The twisted seed coefficient `λ_{h_δ}(n) χ_e(n)`. -/
noncomputable def seedCoeff (H : HolomorphicNewform) (e : ℤ) (n : ℕ) : ℂ :=
  ((normalizedHeckeCoeff H n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ)

lemma seedCoeff_zero (H : HolomorphicNewform) (e : ℤ) : seedCoeff H e 0 = 0 := by
  simp [seedCoeff, normalizedHeckeCoeff]

lemma quadraticCharacter_apply_one (b : ℤ) : quadraticCharacter b 1 = 1 := by
  unfold quadraticCharacter
  simp

private lemma seedCoeff_one (H : HolomorphicNewform) (e : ℤ) : seedCoeff H e 1 = 1 := by
  simp only [seedCoeff, ofReal_normalizedHeckeCoeff_one, Nat.cast_one, quadraticCharacter_apply_one,
    mul_one]

lemma seedCoeff_mul (H : HolomorphicNewform) (e : ℤ) {m n : ℕ}
    (hmn : Nat.Coprime m n) : seedCoeff H e (m * n) = seedCoeff H e m * seedCoeff H e n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [seedCoeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seedCoeff_zero]
  unfold seedCoeff
  rw [ofReal_normalizedHeckeCoeff_mul_of_coprime H hm hn hmn,
    quadraticCharacter_natCast_mul e hm.ne' hn.ne']
  ring

/-- The twisted coefficients are those of the dual twist `(h_δ ⊗ χ_e)^new`. -/
private lemma seedCoeff_eq_dualTwist {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ)) (n : ℕ) :
    seedCoeff (primitiveSeed h δ) e n =
      ((normalizedHeckeCoeff (primitiveTwist (primitiveSeed h δ) e) n : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seedCoeff_zero, normalizedHeckeCoeff]
  exact (normalizedHeckeCoeff_dualTwist hh hδ he hecop hn).symm

lemma seedCoeff_hasSum_twistL (hRP : RamanujanPetersson) {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖seedCoeff (primitiveSeed h δ) e n * (n : ℂ) ^ (-s)‖) ∧
      HasSum (fun n : ℕ => seedCoeff (primitiveSeed h δ) e n * (n : ℂ) ^ (-s))
        (twistL (primitiveSeed h δ) e s) := by
  obtain ⟨h1, h2⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP
      (primitiveTwist (primitiveSeed h δ) e) s hs
  simp only [seedCoeff_eq_dualTwist hh hδ he hecop]
  exact ⟨h1, h2⟩

private lemma isSmooth_mul_iff (S : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (0 < m * n ∧ ∀ p : ℕ, p.Prime → p ∣ m * n → p ∈ S) ↔
      ((0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) ∧
        (0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S)) := by
  constructor
  · rintro ⟨-, hS⟩
    exact ⟨⟨hm, fun p hp hd => hS p hp (hd.mul_right n)⟩,
      ⟨hn, fun p hp hd => hS p hp (hd.mul_left m)⟩⟩
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    refine ⟨Nat.mul_pos hm hn, fun p hp hd => ?_⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact h1 p hp h
    · exact h2 p hp h

open Classical in
/-- The `S_g`-smooth part of the twisted Dirichlet series is the finite Euler product
`∏_{p ∈ S_g} Q_{h_δ⊗χ_e,p}(p^{-s})⁻¹`. -/
private lemma smoothDirichlet_eq_prod (hRP : RamanujanPetersson) {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    {s : ℂ} (hs : 1 < s.re) :
    (∑' b : ℕ, if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ badPrimes g then
        seedCoeff (primitiveSeed h δ) e b * (b : ℂ) ^ (-s) else 0) =
      ∏ p ∈ badPrimes g,
        ((reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h δ) e) p).eval
          ((p : ℂ) ^ (-s)))⁻¹ := by
  set H := primitiveSeed h δ
  set S := badPrimes g
  set f : ℕ → ℂ := fun n => seedCoeff H e n * (n : ℂ) ^ (-s) with hf
  set fS : ℕ → ℂ := fun n => if 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S then f n else 0 with hfS
  obtain ⟨hsum, -⟩ := seedCoeff_hasSum_twistL hRP hh hδ he hecop hs
  have hf0 : f 0 = 0 := by simp [hf, seedCoeff_zero]
  have hS1 : fS 1 = 1 := by
    simp only [hfS, hf]
    rw [ite_eq_left ⟨one_pos, fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.one_lt.ne'⟩]
    simp [seedCoeff_one]
  have hS0 : fS 0 = 0 := by simp [hfS]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → fS (m * n) = fS m * fS n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hS0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hS0]
    have hfm : f (m * n) = f m * f n := by
      simp only [hf]
      rw [seedCoeff_mul H e hmn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    simp only [hfS]
    by_cases h1 : 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S
    · by_cases h2 : 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S
      · rw [ite_eq_left ((isSmooth_mul_iff S hm hn).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
          hfm]
      · rw [ite_eq_right (fun hh' => h2 ((isSmooth_mul_iff S hm hn).mp hh').2), ite_eq_right h2,
          mul_zero]
    · rw [ite_eq_right (fun hh' => h1 ((isSmooth_mul_iff S hm hn).mp hh').1), ite_eq_right h1,
        zero_mul]
  have hsumS : Summable (fun n => ‖fS n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    simp only [hfS]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _
  have hprod := EulerProduct.eulerProduct_hasProd hS1 hmul hsumS hS0
  -- the local factors
  set F : Nat.Primes → ℂ := fun p => if (p : ℕ) ∈ S then
      ((reciprocalLocalPolynomial (primitiveTwist H e) p).eval ((p : ℂ) ^ (-s)))⁻¹ else 1 with hF
  have hloc : (fun p : Nat.Primes => ∑' k : ℕ, fS ((p : ℕ) ^ k)) = F := by
    funext p
    have hp := p.2
    simp only [hF]
    split_ifs with hpS
    · have hsm : ∀ k, (0 < (p : ℕ) ^ k ∧ ∀ q : ℕ, q.Prime → q ∣ (p : ℕ) ^ k → q ∈ S) := by
        intro k
        refine ⟨pow_pos hp.pos k, fun q hq hd => ?_⟩
        rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]
      have hterm : ∀ k, fS ((p : ℕ) ^ k) =
          ((normalizedHeckeCoeff (primitiveTwist H e) ((p : ℕ) ^ k) : ℝ) : ℂ) *
            ((p : ℂ) ^ (-s)) ^ k := by
        intro k
        simp only [hfS, hf, ite_eq_left (hsm k)]
        rw [seedCoeff_eq_dualTwist hh hδ he hecop, Nat.cast_pow,
          ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      simp only [hterm]
      exact (hasSum_local_coefficients hRP _ hp _
        (norm_natCast_cpow_neg_lt_one hp (by linarith))).tsum_eq
    · rw [tsum_eq_single 0]
      · simp [hS1]
      · intro k hk
        simp only [hfS]
        rw [ite_eq_right]
        rintro ⟨-, hd⟩
        exact hpS (hd p hp (dvd_pow_self _ hk))
  rw [hloc] at hprod
  have hprod2 : HasProd F (∏ p ∈ S.subtype Nat.Prime, F p) :=
    hasProd_prod_of_ne_finset_one (fun p hp => by
      simp only [hF]
      rw [ite_eq_right]
      intro hpS
      exact hp (Finset.mem_subtype.mpr hpS))
  have heq := hprod.unique hprod2
  change ∑' n, fS n = _
  rw [heq]
  rw [Finset.prod_subtype_eq_prod_filter (p := Nat.Prime) (f := fun p : ℕ =>
    if p ∈ S then ((reciprocalLocalPolynomial (primitiveTwist H e) p).eval ((p : ℂ) ^ (-s)))⁻¹
    else 1)]
  have hfilt : S.filter Nat.Prime = S :=
    Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors (n := 2 * level g) hp)
  rw [hfilt]
  exact Finset.prod_congr rfl (fun p hp => ite_eq_left hp)

open Classical in
/-- **The deleted Dirichlet series.** For `Re s > 1`,
`∑_{(n,P_g)=1} λ_{h_δ}(n) χ_e(n) n^{-s} = L(s, h_δ ⊗ χ_e) ∑_{a ∣ P_g²} E[a] a^{-s}`. -/
theorem deletedDirichlet_hasSum (hRP : RamanujanPetersson) {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => if 0 < n ∧ Nat.Coprime n (badProduct g) then
        seedCoeff (primitiveSeed h δ) e n * (n : ℂ) ^ (-s) else 0)
      (twistL (primitiveSeed h δ) e s *
        ∑ a ∈ (badProduct g ^ 2).divisors, deletedEulerNumerator g h δ e a * (a : ℂ) ^ (-s)) := by
  set H := primitiveSeed h δ
  set S := badPrimes g
  set f : ℕ → ℂ := fun n => seedCoeff H e n * (n : ℂ) ^ (-s) with hf
  obtain ⟨hsum, hL⟩ := seedCoeff_hasSum_twistL hRP hh hδ he hecop hs
  have hf0 : f 0 = 0 := by simp [hf, seedCoeff_zero]
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (n := 2 * level g) hp
  set D : ℂ := ∑' n : ℕ, if 0 < n ∧ Nat.Coprime n (badProduct g) then f n else 0 with hD
  have hDsum : Summable (fun n : ℕ => if 0 < n ∧ Nat.Coprime n (badProduct g) then f n else 0) := by
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _
  -- `L = B · D`
  have hR := tsum_eq_tsum_smooth_coprime hS hsum.of_norm hf0
  have hfac : ∀ b : ℕ, (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S then
      ∑' n : ℕ, (if 0 < n ∧ Nat.Coprime n (∏ p ∈ S, p) then f (b * n) else 0) else 0) =
      (if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S then f b else 0) * D := by
    intro b
    split_ifs with hb
    · rw [hD, ← tsum_mul_left]
      refine tsum_congr (fun n => ?_)
      by_cases hn : 0 < n ∧ Nat.Coprime n (∏ p ∈ S, p)
      · rw [ite_eq_left hn, ite_eq_left (show 0 < n ∧ Nat.Coprime n (badProduct g) from hn)]
        have hbn : Nat.Coprime b n := by
          rw [Nat.coprime_comm, Nat.Coprime]
          by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpS := hb.2 p hp (hpd.trans (Nat.gcd_dvd_right n b))
          have h1 : p ∣ Nat.gcd n (∏ p ∈ S, p) :=
            Nat.dvd_gcd (hpd.trans (Nat.gcd_dvd_left n b)) (Finset.dvd_prod_of_mem _ hpS)
          rw [hn.2.gcd_eq_one] at h1
          exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
        simp only [hf]
        rw [seedCoeff_mul H e hbn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      · rw [ite_eq_right hn, ite_eq_right (show ¬ (0 < n ∧ Nat.Coprime n (badProduct g)) from hn),
          mul_zero]
    · exact (zero_mul _).symm
  have hBD : twistL H e s = (∑' b : ℕ, if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S then
      f b else 0) * D := by
    rw [← hL.tsum_eq, hR, tsum_congr hfac, tsum_mul_right]
  rw [smoothDirichlet_eq_prod hRP hh hδ he hecop hs] at hBD
  rw [deletedEulerNumerator_eval, hBD]
  have hne : ∀ p ∈ S,
      (reciprocalLocalPolynomial (primitiveTwist H e) p).eval ((p : ℂ) ^ (-s)) ≠ 0 :=
    fun p hp => reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP _ (hS p hp)
      (norm_natCast_cpow_neg_lt_one (hS p hp) (by linarith))
  have hone : (∏ p ∈ S, ((reciprocalLocalPolynomial (primitiveTwist H e) p).eval
      ((p : ℂ) ^ (-s)))⁻¹) * ∏ p ∈ S, (reciprocalLocalPolynomial (primitiveTwist H e) p).eval
      ((p : ℂ) ^ (-s)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun p hp => inv_mul_cancel₀ (hne p hp))
  have : (∏ p ∈ S, ((reciprocalLocalPolynomial (primitiveTwist H e) p).eval
      ((p : ℂ) ^ (-s)))⁻¹) * D * ∏ p ∈ S, (reciprocalLocalPolynomial (primitiveTwist H e) p).eval
      ((p : ℂ) ^ (-s)) = D := by
    rw [mul_right_comm, hone, one_mul]
  rw [this]
  exact hDsum.hasSum

/-! ### Moving vertical contours -/

/-! ### The first contour shift -/

/-- Peetre's inequality in the form `(1+|t+v|)^r ≤ (1+|t|)^r (1+|v|)^r` for `r ≥ 0`. -/
private lemma one_add_abs_add_rpow_le_mul (t v : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + |t + v|) ^ r ≤ (1 + |t|) ^ r * (1 + |v|) ^ r := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_add_le t v) hr

/-- Turning a rapid decay bound into the cubic one used by the contour shift. -/
private lemma rpow_div_pow_le_inv_cube {v A : ℝ} {n : ℕ} (hn : A + 3 ≤ n) :
    (1 + |v|) ^ A / (1 + |v|) ^ n ≤ ((1 + |v|) ^ (3 : ℕ))⁻¹ := by
  have h1 : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
  have h0 : (0 : ℝ) < 1 + |v| := by linarith
  rw [div_le_iff₀ (pow_pos h0 n), ← Real.rpow_natCast (1 + |v|) n,
    ← Real.rpow_natCast (1 + |v|) 3, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_le h1
  push_cast
  linarith

/-- **First shift**: `𝒱_1 (𝔐G(w) Y^w L(1/2+it+w)) = 𝒱_{-1/2} (same)`. -/
theorem verticalIntegral_twistL_one_eq_neg_half (hRP : RamanujanPetersson) (H : HolomorphicNewform)
    {e : ℤ} (t : ℝ) {Y : ℝ} (hY : 0 < Y) :
    verticalIntegral 1 (fun w => mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w * (Y : ℂ) ^ w *
        twistL H e (1 / 2 + (t : ℂ) * Complex.I + w)) =
      verticalIntegral (-1 / 2) (fun w => mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w *
        (Y : ℂ) ^ w * twistL H e (1 / 2 + (t : ℂ) * Complex.I + w)) := by
  obtain ⟨CL, hCL0, hCL⟩ := twistL_norm_le_poly hRP H
  obtain ⟨CM, hCM0, hCM⟩ := liCutoff_mellin_vertical_decay (-1 / 2) 1 5
  have hdiff : Differentiable ℂ (twistL H e) := differentiable_twistL H e
  symm
  apply verticalIntegral_eq_of_strip_decay (C := CM * (Y ^ (-1 / 2 : ℝ) + Y ^ (1 : ℝ)) * CL *
    (1 + |t|) ^ (2 : ℝ)) (by norm_num)
  · intro z _
    refine DifferentiableAt.mul (DifferentiableAt.mul
      (liCutoff_mellin_differentiable z) ?_) ?_
    · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hY.ne'))
    · exact (hdiff _).comp z (by fun_prop)
  · intro σ hσ v
    have hre : ((σ : ℂ) + v * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + v * Complex.I).im = v := by simp
    have hM := hCM σ hσ v
    have hYb : ‖(Y : ℂ) ^ ((σ : ℂ) + v * Complex.I)‖ ≤ Y ^ (-1 / 2 : ℝ) + Y ^ (1 : ℝ) := by
      rw [norm_ofReal_cpow_eq_rpow_re hY, hre]
      exact rpow_le_rpow_add_rpow_of_mem_Icc hY hσ.1 hσ.2
    have hLb : ‖twistL H e (1 / 2 + (t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))‖ ≤
        CL * ((1 + |t|) ^ (2 : ℝ) * (1 + |v|) ^ (2 : ℝ)) := by
      have h0 : 0 ≤ (1 / 2 + (t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)).re := by
        simp; linarith [hσ.1]
      have him' : (1 / 2 + (t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)).im = t + v := by simp
      refine (hCL _ h0).trans ?_
      rw [him']
      apply mul_le_mul_of_nonneg_left _ hCL0
      rw [show ((1 + |t + v|) ^ 2 : ℝ) = (1 + |t + v|) ^ (2 : ℝ) by norm_cast]
      exact one_add_abs_add_rpow_le_mul t v (by norm_num)
    have hcomb := rpow_div_pow_le_inv_cube (v := v) (A := 2) (n := 5) (by norm_num)
    rw [norm_mul, norm_mul]
    calc ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) ((σ : ℂ) + v * Complex.I)‖ *
          ‖(Y : ℂ) ^ ((σ : ℂ) + v * Complex.I)‖ *
          ‖twistL H e (1 / 2 + (t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))‖
        ≤ (CM / (1 + |v|) ^ 5) * (Y ^ (-1 / 2 : ℝ) + Y ^ (1 : ℝ)) *
          (CL * ((1 + |t|) ^ (2 : ℝ) * (1 + |v|) ^ (2 : ℝ))) := by
          gcongr
      _ = CM * (Y ^ (-1 / 2 : ℝ) + Y ^ (1 : ℝ)) * CL * (1 + |t|) ^ (2 : ℝ) *
          ((1 + |v|) ^ (2 : ℝ) / (1 + |v|) ^ 5) := by ring
      _ ≤ CM * (Y ^ (-1 / 2 : ℝ) + Y ^ (1 : ℝ)) * CL * (1 + |t|) ^ (2 : ℝ) *
          ((1 + |v|) ^ (3 : ℕ))⁻¹ := by
          gcongr

/-! ### The functional equation and the second shift -/

/-- The dual conductor scale: `√(q_{(h_δ ⊗ χ_e)^new}) / (2π) = √q_{h_δ} |e| / (2π)`. -/
private lemma dualConductorScale_eq {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ)) :
    Real.sqrt (level (primitiveTwist (primitiveSeed h δ) e) : ℝ) / (2 * Real.pi) =
      Real.sqrt (level (primitiveSeed h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) := by
  rw [level_dualTwist hh hδ he hecop]
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  congr 2
  rw [Nat.cast_natAbs, Int.cast_abs, abs_abs]

/-- **Pointwise functional equation**: for `|Re z| < 1`,
`L(1/2+z) = ε X^{-2z} Γ(k/2 - z)/Γ(k/2 + z) L(1/2 - z)`, with `X = √q_{h_δ} |e| / (2π)`. -/
theorem twistL_primitiveSeed_functional_equation {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    {z : ℂ} (hz : |z.re| < 1) :
    twistL (primitiveSeed h δ) e (1 / 2 + z) =
      primitiveRootNumber (primitiveSeed h δ) e *
        (((Real.sqrt (level (primitiveSeed h δ) : ℝ) * |(e : ℝ)| / (2 * Real.pi) : ℝ) : ℂ) ^
          (-(2 * z))) *
        (Complex.Gamma ((weight (primitiveSeed h δ) : ℂ) / 2 - z) /
          Complex.Gamma ((weight (primitiveSeed h δ) : ℂ) / 2 + z)) *
        twistL (primitiveSeed h δ) e (1 / 2 - z) := by
  set H := primitiveSeed h δ with hH
  set X : ℝ := Real.sqrt (level H : ℝ) * |(e : ℝ)| / (2 * Real.pi) with hX
  have hk : (2 : ℝ) ≤ (weight H : ℝ) := by exact_mod_cast H.two_le_k
  have habs := abs_lt.mp hz
  have h1 : 0 < ((weight H : ℂ) / 2 + z).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have h2 : 0 < ((weight H : ℂ) / 2 + -z).re := by
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.natCast_re]; linarith
  have hA := primitiveCentralCompletion_eq_gamma_mul_twistL H (Delta := e) h1
  have hB := primitiveCentralCompletion_eq_gamma_mul_twistL H (Delta := e) h2
  have hFE := primitiveCentralCompletion_eq_primitiveRootNumber_mul H e z
  rw [dualConductorScale_eq hh hδ he hecop] at hA hB
  rw [← hX] at hA hB
  have hq : (1 : ℝ) ≤ (level H : ℝ) := by exact_mod_cast H.one_le_q
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne_zero
  have hXpos : 0 < X := by
    rw [hX]; apply div_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (abs_pos.mpr he0))
    positivity
  have hXz : ((X : ℂ) ^ z) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h0; exact absurd (Complex.ofReal_eq_zero.mp h0) hXpos.ne'
  have hG1 : Complex.Gamma ((weight H : ℂ) / 2 + z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1
  have hG0 : Complex.Gamma ((weight H : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.div_ofNat_re, Complex.natCast_re]; linarith
  rw [hA, hB] at hFE
  have hsub : (1 / 2 + -z) = 1 / 2 - z := by ring
  have hsub2 : (weight H : ℂ) / 2 + -z = (weight H : ℂ) / 2 - z := by ring
  rw [hsub, hsub2] at hFE
  have hpow : (X : ℂ) ^ (-(2 * z)) = ((X : ℂ) ^ (-z)) * ((X : ℂ) ^ z)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_neg, show (2 : ℂ) * z = z + z by ring,
      Complex.cpow_add _ _ (by exact_mod_cast hXpos.ne'), mul_inv]
  have key : (X : ℂ) ^ z * Complex.Gamma ((weight H : ℂ) / 2 + z) *
      twistL H e (1 / 2 + z) = primitiveRootNumber H e * (X : ℂ) ^ (-z) *
      Complex.Gamma ((weight H : ℂ) / 2 - z) * twistL H e (1 / 2 - z) := by
    set A0 := Complex.Gamma ((weight H : ℂ) / 2)
    set A1 := Complex.Gamma ((weight H : ℂ) / 2 + z)
    set A2 := Complex.Gamma ((weight H : ℂ) / 2 - z)
    set Lp := twistL H e (1 / 2 + z)
    set Lm := twistL H e (1 / 2 - z)
    have := hFE
    field_simp at this
    linear_combination this
  rw [hpow]
  have hinv : twistL H e (1 / 2 + z) = ((X : ℂ) ^ z * Complex.Gamma ((weight H : ℂ) / 2 + z))⁻¹ *
      ((X : ℂ) ^ z * Complex.Gamma ((weight H : ℂ) / 2 + z) * twistL H e (1 / 2 + z)) := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hXz hG1), one_mul]
  rw [hinv, key, mul_inv, div_eq_mul_inv (Complex.Gamma _)]
  ring

/-- The integrand after the functional equation. -/
noncomputable def dualIntegrand (H : HolomorphicNewform) (e : ℤ) (t X Y : ℝ)
    (w : ℂ) : ℂ :=
  mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w * (Y : ℂ) ^ w *
    (primitiveRootNumber H e * (X : ℂ) ^ (-(2 * ((t : ℂ) * Complex.I + w))) *
      (Complex.Gamma ((weight H : ℂ) / 2 - ((t : ℂ) * Complex.I + w)) /
        Complex.Gamma ((weight H : ℂ) / 2 + ((t : ℂ) * Complex.I + w))) *
      twistL H e (1 / 2 - ((t : ℂ) * Complex.I + w)))

private lemma norm_gamma_ratio_le (k : ℕ) (hk : 2 ≤ k) {c : ℝ} (hc : 1 < c) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ (t : ℝ) (w : ℂ), -c ≤ w.re → w.re ≤ -1 / 2 →
      ‖Complex.Gamma ((k : ℂ) / 2 - ((t : ℂ) * Complex.I + w)) /
        Complex.Gamma ((k : ℂ) / 2 + ((t : ℂ) * Complex.I + w))‖ ≤
        C * (1 + |t + w.im|) ^ A := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C1, hC1, h1⟩ := Complex.exists_norm_Gamma_le_strip (a := (k : ℝ) / 2 + 1 / 2)
    (b := (k : ℝ) / 2 + c) (by positivity)
  obtain ⟨C2, c2, h2⟩ := Complex.exists_norm_inv_Gamma_le_strip ((k : ℝ) / 2 - c)
    ((k : ℝ) / 2 - 1 / 2)
  refine ⟨C1 * |C2|, (k : ℝ) / 2 + c + |c2|, by positivity, by positivity, ?_⟩
  intro t w hw1 hw2
  set z1 : ℂ := (k : ℂ) / 2 - ((t : ℂ) * Complex.I + w)
  set z2 : ℂ := (k : ℂ) / 2 + ((t : ℂ) * Complex.I + w)
  have hz1re : z1.re = (k : ℝ) / 2 - w.re := by simp [z1]
  have hz2re : z2.re = (k : ℝ) / 2 + w.re := by simp [z2]
  have hz1im : |z1.im| = |t + w.im| := by
    simp only [z1, Complex.sub_im, Complex.div_ofNat_im, Complex.natCast_im, zero_div,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_zero, mul_one, zero_sub, abs_neg]
    ring_nf
  have hz2im : |z2.im| = |t + w.im| := by
    simp [z2]
  have hb1 := h1 z1 (by rw [hz1re]; linarith) (by rw [hz1re]; linarith)
  have hb2 := h2 z2 (by rw [hz2re]; linarith) (by rw [hz2re]; linarith)
  rw [hz1im] at hb1
  rw [hz2im] at hb2
  have hbase : (1 : ℝ) ≤ 1 + |t + w.im| := by linarith [abs_nonneg (t + w.im)]
  have hpos : (0 : ℝ) < 1 + |t + w.im| := by linarith
  rw [div_eq_mul_inv, norm_mul]
  have hC2 : C2 ≤ |C2| := le_abs_self C2
  have e1 : (1 + |t + w.im|) ^ (z1.re - 1 / 2) * (1 + |t + w.im|) ^ c2 ≤
      (1 + |t + w.im|) ^ ((k : ℝ) / 2 + c + |c2|) := by
    rw [← Real.rpow_add hpos]
    apply Real.rpow_le_rpow_of_exponent_le hbase
    rw [hz1re]; linarith [le_abs_self c2]
  have hexp : Real.exp (-(Real.pi / 2) * |t + w.im|) * Real.exp (Real.pi / 2 * |t + w.im|) = 1 := by
    rw [← Real.exp_add]; simp
  have hnn2 : 0 ≤ ‖(Complex.Gamma z2)⁻¹‖ := norm_nonneg _
  have hC2nn : 0 ≤ C2 := by
    have := hnn2.trans hb2
    have hp : 0 < (1 + |t + w.im|) ^ c2 * Real.exp (Real.pi / 2 * |t + w.im|) := by positivity
    by_contra hneg; push Not at hneg
    have : C2 * ((1 + |t + w.im|) ^ c2 * Real.exp (Real.pi / 2 * |t + w.im|)) < 0 :=
      mul_neg_of_neg_of_pos hneg hp
    linarith [show C2 * (1 + |t + w.im|) ^ c2 * Real.exp (Real.pi / 2 * |t + w.im|) =
      C2 * ((1 + |t + w.im|) ^ c2 * Real.exp (Real.pi / 2 * |t + w.im|)) by ring]
  calc ‖Complex.Gamma z1‖ * ‖(Complex.Gamma z2)⁻¹‖
      ≤ (C1 * (1 + |t + w.im|) ^ (z1.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |t + w.im|)) *
        (C2 * (1 + |t + w.im|) ^ c2 * Real.exp (Real.pi / 2 * |t + w.im|)) :=
        mul_le_mul hb1 hb2 hnn2 (by positivity)
    _ = C1 * C2 * ((1 + |t + w.im|) ^ (z1.re - 1 / 2) * (1 + |t + w.im|) ^ c2) *
        (Real.exp (-(Real.pi / 2) * |t + w.im|) * Real.exp (Real.pi / 2 * |t + w.im|)) := by ring
    _ ≤ C1 * |C2| * (1 + |t + w.im|) ^ ((k : ℝ) / 2 + c + |c2|) := by
        rw [hexp, mul_one]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hC2 hC1.le) e1 (by positivity)
          (by positivity)

/-- **Second shift**: the integrand after the functional equation moves from `Re w = -1/2` to
`Re w = -c`. -/
theorem verticalIntegral_dualIntegrand_shift_left (hRP : RamanujanPetersson)
    (H : HolomorphicNewform) {e : ℤ} (t : ℝ) {X Y c : ℝ} (hX : 0 < X) (hY : 0 < Y) (hc : 1 < c) :
    verticalIntegral (-1 / 2) (dualIntegrand H e t X Y) =
      verticalIntegral (-c) (dualIntegrand H e t X Y) := by
  obtain ⟨CL, hCL0, hCL⟩ := twistL_norm_le_poly hRP H
  obtain ⟨CG, A, hCG0, hA0, hCG⟩ := norm_gamma_ratio_le (weight H) H.two_le_k hc
  set n : ℕ := ⌈A + 2⌉₊ + 3 with hn
  have hnA : A + 2 + 3 ≤ (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (A + 2)]
  obtain ⟨CM, hCM0, hCM⟩ := liCutoff_mellin_vertical_decay (-c) (-1 / 2) n
  have hdiff : Differentiable ℂ (twistL H e) := differentiable_twistL H e
  have hk : (2 : ℝ) ≤ (weight H : ℝ) := by exact_mod_cast H.two_le_k
  symm
  apply verticalIntegral_eq_of_strip_decay (C := CM * (Y ^ (-c) + Y ^ (-1 / 2 : ℝ)) *
    (‖primitiveRootNumber H e‖ * (X ^ (1 : ℝ) + X ^ (2 * c)) * CG * CL) *
      (1 + |t|) ^ (A + 2)) (by linarith)
  · intro z hz
    have hzre : -c ≤ z.re ∧ z.re ≤ -1 / 2 := hz
    unfold dualIntegrand
    refine DifferentiableAt.mul (DifferentiableAt.mul
      (liCutoff_mellin_differentiable z) ?_) ?_
    · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hY.ne'))
    · refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul
        (differentiableAt_const _) ?_) ?_) ((hdiff _).comp z (by fun_prop))
      · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hX.ne'))
      · rw [div_eq_mul_inv]
        refine DifferentiableAt.mul ?_ ((Complex.differentiable_one_div_Gamma.comp
          (by fun_prop : Differentiable ℂ fun w : ℂ =>
            (weight H : ℂ) / 2 + ((t : ℂ) * Complex.I + w))) z |>.congr_of_eventuallyEq ?_)
        · refine (Complex.differentiableAt_Gamma _ ?_).comp z (by fun_prop)
          intro m hm
          have := congrArg Complex.re hm
          simp at this
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        · exact Filter.Eventually.of_forall (fun w => rfl)
  · intro σ hσ v
    have hre : ((σ : ℂ) + v * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + v * Complex.I).im = v := by simp
    have hM := hCM σ hσ v
    have hYb : ‖(Y : ℂ) ^ ((σ : ℂ) + v * Complex.I)‖ ≤ Y ^ (-c) + Y ^ (-1 / 2 : ℝ) := by
      rw [norm_ofReal_cpow_eq_rpow_re hY, hre]
      exact rpow_le_rpow_add_rpow_of_mem_Icc hY hσ.1 hσ.2
    have hXb : ‖(X : ℂ) ^ (-(2 * ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))))‖ ≤
        X ^ (1 : ℝ) + X ^ (2 * c) := by
      rw [norm_ofReal_cpow_eq_rpow_re hX]
      have : (-(2 * ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)))).re = -2 * σ := by
        simp
      rw [this]
      exact rpow_le_rpow_add_rpow_of_mem_Icc hX (by linarith [hσ.2]) (by linarith [hσ.1])
    have hGb := hCG t ((σ : ℂ) + v * Complex.I) (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2)
    rw [him] at hGb
    have hLb : ‖twistL H e (1 / 2 - ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)))‖ ≤
        CL * (1 + |t + v|) ^ (2 : ℝ) := by
      have h0 : 0 ≤ (1 / 2 - ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))).re := by
        simp; linarith [hσ.2]
      have him' : |(1 / 2 - ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))).im| = |t + v| := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, zero_add]
        rw [show (1 / 2 : ℂ).im = 0 by simp, zero_sub, abs_neg]
        ring_nf
      refine (hCL _ h0).trans ?_
      rw [him']
      rw [show ((1 + |t + v|) ^ 2 : ℝ) = (1 + |t + v|) ^ (2 : ℝ) by norm_cast]
    have hbase : (1 : ℝ) ≤ 1 + |t + v| := by linarith [abs_nonneg (t + v)]
    have hpoly : (1 + |t + v|) ^ A * (1 + |t + v|) ^ (2 : ℝ) ≤
        (1 + |t|) ^ (A + 2) * (1 + |v|) ^ (A + 2) := by
      rw [← Real.rpow_add (by linarith)]
      exact one_add_abs_add_rpow_le_mul t v (by linarith)
    have hcomb := rpow_div_pow_le_inv_cube (v := v) (A := A + 2) (n := n) (by linarith)
    unfold dualIntegrand
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) ((σ : ℂ) + v * Complex.I)‖ *
          ‖(Y : ℂ) ^ ((σ : ℂ) + v * Complex.I)‖ *
          (‖primitiveRootNumber H e‖ *
            ‖(X : ℂ) ^ (-(2 * ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))))‖ *
            ‖Complex.Gamma ((weight H : ℂ) / 2 -
                ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I))) /
              Complex.Gamma ((weight H : ℂ) / 2 +
                ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)))‖ *
            ‖twistL H e (1 / 2 - ((t : ℂ) * Complex.I + ((σ : ℂ) + v * Complex.I)))‖)
        ≤ (CM / (1 + |v|) ^ n) * (Y ^ (-c) + Y ^ (-1 / 2 : ℝ)) *
          (‖primitiveRootNumber H e‖ * (X ^ (1 : ℝ) + X ^ (2 * c)) *
            (CG * (1 + |t + v|) ^ A) * (CL * (1 + |t + v|) ^ (2 : ℝ))) := by
          gcongr
      _ = CM * (Y ^ (-c) + Y ^ (-1 / 2 : ℝ)) *
          (‖primitiveRootNumber H e‖ * (X ^ (1 : ℝ) + X ^ (2 * c)) * CG * CL) *
          ((1 + |t + v|) ^ A * (1 + |t + v|) ^ (2 : ℝ)) / (1 + |v|) ^ n := by ring
      _ ≤ CM * (Y ^ (-c) + Y ^ (-1 / 2 : ℝ)) *
          (‖primitiveRootNumber H e‖ * (X ^ (1 : ℝ) + X ^ (2 * c)) * CG * CL) *
          ((1 + |t|) ^ (A + 2) * (1 + |v|) ^ (A + 2)) / (1 + |v|) ^ n := by
          gcongr
      _ = CM * (Y ^ (-c) + Y ^ (-1 / 2 : ℝ)) *
          (‖primitiveRootNumber H e‖ * (X ^ (1 : ℝ) + X ^ (2 * c)) * CG * CL) *
          (1 + |t|) ^ (A + 2) * ((1 + |v|) ^ (A + 2) / (1 + |v|) ^ n) := by ring
      _ ≤ _ := by gcongr

/-! ### The dual kernel -/

/-- The kernel integrand `Γ(k/2 - it - w)/Γ(k/2 + it + w) 𝔐G(w)`. -/
noncomputable def dualKernelIntegrand (k : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.Gamma ((k : ℂ) / 2 - ((t : ℂ) * Complex.I + w)) /
      Complex.Gamma ((k : ℂ) / 2 + ((t : ℂ) * Complex.I + w)) *
    mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w

lemma ofReal_cpow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

/-- Reflection `w = -z` identifies the kernel. -/
lemma liDualKernel_eq_reflect (k : ℕ) (t x c : ℝ) :
    verticalIntegral (-c) (fun w => dualKernelIntegrand k t w * (x : ℂ) ^ w) =
      liDualKernel k t x c := by
  unfold liDualKernel verticalIntegral dualKernelIntegrand
  refine congrArg (fun u => (1 / (2 * (Real.pi : ℂ))) * u) ?_
  rw [← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : (k : ℂ) / 2 - ((t : ℂ) * Complex.I + (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) =
      (k : ℂ) / 2 + ((c : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ) * Complex.I := by push_cast; ring
  have h2 : (k : ℂ) / 2 + ((t : ℂ) * Complex.I + (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) =
      (k : ℂ) / 2 - ((c : ℂ) + (y : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by push_cast; ring
  have h3 : (((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = -((c : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  simp only [Complex.ofReal_neg] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- Integrability and an `L¹` bound for the kernel integrand on `Re w = -c`. -/
lemma dualKernelIntegrand_integrable (k : ℕ) (hk : 2 ≤ k) (t : ℝ) {c : ℝ} (hc : 1 < c) :
    Integrable (fun y : ℝ => dualKernelIntegrand k t ((-c : ℂ) + (y : ℂ) * Complex.I)) := by
  obtain ⟨CG, A, hCG0, hA0, hCG⟩ := norm_gamma_ratio_le k hk hc
  set n : ℕ := ⌈A⌉₊ + 3 with hn
  have hnA : A + 3 ≤ (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil A]
  obtain ⟨CM, hCM0, hCM⟩ := liCutoff_mellin_vertical_decay (-c) (-c) n
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcont :
      Continuous (fun y : ℝ => dualKernelIntegrand k t ((-c : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold dualKernelIntegrand
    rw [continuous_iff_continuousAt]
    intro y
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · refine ContinuousAt.comp (f := fun y : ℝ => (k : ℂ) / 2 - ((t : ℂ) * Complex.I +
        ((-c : ℂ) + (y : ℂ) * Complex.I))) ?_ (by fun_prop)
      refine (Complex.differentiableAt_Gamma _ ?_).continuousAt
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · exact ((Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop :
        Continuous fun y : ℝ => (k : ℂ) / 2 + ((t : ℂ) * Complex.I +
          ((-c : ℂ) + (y : ℂ) * Complex.I))))).continuousAt
    · exact ((liCutoff_mellin_differentiable.continuous.comp (by fun_prop :
        Continuous fun y : ℝ => ((-c : ℂ) + (y : ℂ) * Complex.I)))).continuousAt
  refine ((Fourier.integrable_inv_one_add_abs_pow_three.const_mul (CG * CM * (1 + |t|) ^ A))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hre : ((-c : ℂ) + (y : ℂ) * Complex.I).re = -c := by simp
  have him : ((-c : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hGb := hCG t ((-c : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]) (by rw [hre]; linarith)
  rw [him] at hGb
  have hM := hCM (-c) ⟨le_rfl, le_rfl⟩ y
  have hM' : ‖mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) ((-c : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      CM / (1 + |y|) ^ n := by simpa using hM
  have hpoly : (1 + |t + y|) ^ A ≤ (1 + |t|) ^ A * (1 + |y|) ^ A :=
    one_add_abs_add_rpow_le_mul t y hA0
  have hcomb := rpow_div_pow_le_inv_cube (v := y) (A := A) (n := n) hnA
  unfold dualKernelIntegrand
  rw [norm_mul]
  calc _ ≤ (CG * (1 + |t + y|) ^ A) * (CM / (1 + |y|) ^ n) := by gcongr
    _ ≤ (CG * ((1 + |t|) ^ A * (1 + |y|) ^ A)) * (CM / (1 + |y|) ^ n) := by gcongr
    _ = CG * CM * (1 + |t|) ^ A * ((1 + |y|) ^ A / (1 + |y|) ^ n) := by ring
    _ ≤ CG * CM * (1 + |t|) ^ A * ((1 + |y|) ^ (3 : ℕ))⁻¹ := by gcongr
    _ = _ := by ring

lemma dualIntegrand_term_eq (H : HolomorphicNewform) (e : ℤ) (t : ℝ) {X Y : ℝ} (hX : 0 < X)
    (hY : 0 < Y) (N : ℕ) (w : ℂ) :
    mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w * (Y : ℂ) ^ w *
        (primitiveRootNumber H e * (X : ℂ) ^ (-(2 * ((t : ℂ) * Complex.I + w))) *
          (Complex.Gamma ((weight H : ℂ) / 2 - ((t : ℂ) * Complex.I + w)) /
            Complex.Gamma ((weight H : ℂ) / 2 + ((t : ℂ) * Complex.I + w))) *
          (seedCoeff H e N * (N : ℂ) ^ (-(1 / 2 - ((t : ℂ) * Complex.I + w))))) =
      seedCoeff H e N * (N : ℂ) ^ (-(1 / 2 - (t : ℂ) * Complex.I)) *
        (primitiveRootNumber H e * (X : ℂ) ^ (-(2 * (t : ℂ) * Complex.I))) *
        (dualKernelIntegrand (weight H) t w * (((N * Y / X ^ 2 : ℝ)) : ℂ) ^ w) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [seedCoeff_zero]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : ((N : ℂ)) = ((N : ℝ) : ℂ) := by push_cast; rfl
  have hx : 0 < (N : ℝ) * Y / X ^ 2 := by positivity
  rw [hNc, ofReal_cpow_eq_exp_log_mul hNr, ofReal_cpow_eq_exp_log_mul hNr,
    ofReal_cpow_eq_exp_log_mul hY, ofReal_cpow_eq_exp_log_mul hX, ofReal_cpow_eq_exp_log_mul hX,
    ofReal_cpow_eq_exp_log_mul hx]
  have hlog : Real.log ((N : ℝ) * Y / X ^ 2) = Real.log N + Real.log Y - 2 * Real.log X := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hNr.ne' hY.ne',
      Real.log_pow]; push_cast; ring
  rw [hlog]
  unfold dualKernelIntegrand
  have key : Complex.exp ((Real.log Y : ℂ) * w) *
      Complex.exp ((Real.log X : ℂ) * -(2 * ((t : ℂ) * Complex.I + w))) *
      Complex.exp ((Real.log N : ℂ) * -(1 / 2 - ((t : ℂ) * Complex.I + w))) =
      Complex.exp ((Real.log N : ℂ) * -(1 / 2 - (t : ℂ) * Complex.I)) *
      Complex.exp ((Real.log X : ℂ) * -(2 * (t : ℂ) * Complex.I)) *
      Complex.exp (((Real.log N + Real.log Y - 2 * Real.log X : ℝ) : ℂ) * w) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  linear_combination (mellinTransform (fun y : ℝ => (liCutoff y : ℂ)) w *
    primitiveRootNumber H e *
    (Complex.Gamma ((weight H : ℂ) / 2 - ((t : ℂ) * Complex.I + w)) /
      Complex.Gamma ((weight H : ℂ) / 2 + ((t : ℂ) * Complex.I + w))) *
    seedCoeff H e N) * key

end AnalyticRankExpDecay

end
