module

public import AnalyticRankExpDecay.SecondMoment.Defs

import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable

import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.VerticalStrip
import AnalyticRankExpDecay.NewForms.Hecke
import AnalyticRankExpDecay.SecondMoment.LiPoisson
import AnalyticRankExpDecay.SecondMoment.Majorization
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.SymmetricSquare.RankinSelberg.ZeroFreeRegion
import AnalyticRankExpDecay.Twists.Associativity
import AnalyticRankExpDecay.Twists.AtkinLi.RamifiedLevel
import AnalyticRankExpDecay.Twists.Convexity
import AnalyticRankExpDecay.Twists.Primitive.Entire
import AnalyticRankExpDecay.Twists.Primitive.FunctionalEquation
import AnalyticRankExpDecay.Twists.Primitive.Local
import AnalyticRankExpDecay.Twists.Primitive.OrbitClosure
import AnalyticRankExpDecay.Twists.Primitive.OrderOne
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# The deleted functional equation: growth, rearrangement and the deleted numerator

This file collects the analytic and arithmetic facts behind the deleted functional equation of
the second moment. Deligne's bound (from `RamanujanPetersson`) and the Euler product give the
non-vanishing of `L(s, h)` for `Re s > 1`, hence that the zeros of the central completion
`Λ*_{g,Δ}` lie in `|Re z| ≤ 1/2`, and the fixed zero-free region of `L(s, sym² g)`. For the twists
`H ⊗ χ_e`, an absolute bound on `Re s > 1`, the order-one bound for `Λ*` with Stirling, and
Phragmén–Lindelöf give polynomial growth of `L(s, H ⊗ χ_e)` on `Re s ≥ 0`. A series over `ℕ` is
rearranged as a double series over `S`-smooth `b` and `n` coprime to `S`. Finally, the Hecke
coefficients of the twisted seeds `(h_δ ⊗ χ_e)^new` are computed on `n` coprime to `P_g`, and the
deleted Euler numerator `∑_{a ∣ P_g²} E[a] a^{-s}` is evaluated as `∏_{p ∈ S_g} Q_{p}(p^{-s})`.

## Main results

* `reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt`: `Q_{h,p}(X) ≠ 0` for `‖X‖ < 1`.
* `primitiveCentralCompletion_zero_re_le`: the zeros of `Λ*_{g,Δ}` satisfy `|Re z| ≤ 1/2`.
* `symmetricSquareL_ne_zero_of_ge`: the fixed zero-free region of `L(s, sym² g)`.
* `twistL_norm_le_poly`: `‖L(s, H ⊗ χ_e)‖ ≤ C (1 + |Im s|)²` on `Re s ≥ 0`.
* `tsum_eq_tsum_smooth_coprime`: `∑ φ(N) = ∑_{b S-smooth} ∑_{n coprime to S} φ(b n)`.
* `liCoeff_eq_seedCoeff`: `λ_h(n) χ_m(n) = λ_{h_δ}(n) χ_e(n)` for `n` coprime to `P_g`.
* `deletedEulerNumerator_eval`: `∑_{a ∣ P_g²} E[a] a^{-s} = ∏_{p ∈ S_g} Q_{h_δ ⊗ χ_e, p}(p^{-s})`.

## References

* X. Li, *Moments of quadratic twists of modular L-functions*, Invent. Math. 237 (2024), 697–733.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter Topology Set

/-! ### Non-vanishing in the region of absolute convergence -/

/-- `L(s, h) ≠ 0` for `Re s > 1`, from the absolutely convergent Euler product. -/
private theorem unitaryL_ne_zero_of_one_lt_re (hRP : RamanujanPetersson) (h : HolomorphicNewform)
    {s : ℂ} (hs : 1 < s.re) : unitaryL h s ≠ 0 := by
  obtain ⟨hprod, hsum⟩ := unitaryL_hasProd_euler hRP h s hs
  have hne : ∀ p : Nat.Primes,
      1 + (((reciprocalLocalPolynomial h (p : ℕ)).eval (((p : ℕ) : ℂ) ^ (-s)))⁻¹ - 1) ≠ 0 := by
    intro p
    rw [add_sub_cancel]
    refine inv_ne_zero (reciprocalLocalPolynomial_eval_ne_zero_of_norm_lt hRP h p.2 ?_)
    have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h0 := tprod_one_add_ne_zero_of_summable hne hsum
  simp only [add_sub_cancel] at h0
  rwa [hprod.tprod_eq] at h0

/-- Every zero `z` of the central completion `Λ*_{g,Δ}` satisfies `|Re z| ≤ 1/2`. -/
theorem primitiveCentralCompletion_zero_re_le (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {Delta : ℤ} {z : ℂ}
    (hz : primitiveCentralCompletion g Delta z = 0) : |z.re| ≤ 1 / 2 := by
  have key : ∀ w : ℂ, 1 / 2 < w.re → primitiveCentralCompletion g Delta w ≠ 0 := by
    intro w hw
    have hk2 : (0 : ℝ) < ((weight g : ℂ) / 2).re := by
      have : (2 : ℝ) ≤ (weight g : ℝ) := by exact_mod_cast g.two_le_k
      simp only [Complex.div_ofNat_re, Complex.natCast_re]
      linarith
    have hk : (0 : ℝ) < ((weight g : ℂ) / 2 + w).re := by
      rw [Complex.add_re]; linarith
    rw [primitiveCentralCompletion_eq_gamma_mul_twistL g hk]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · have hq : (1 : ℝ) ≤ (level (primitiveTwist g Delta) : ℝ) := by
        exact_mod_cast (primitiveTwist g Delta).one_le_q
      have hpos : (0 : ℝ) < Real.sqrt (level (primitiveTwist g Delta) : ℝ) / (2 * Real.pi) :=
        div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
      rw [Ne, Complex.cpow_eq_zero_iff]
      push Not
      intro h0
      exact absurd (Complex.ofReal_eq_zero.mp h0) hpos.ne'
    · exact div_ne_zero (Complex.Gamma_ne_zero_of_re_pos hk) (Complex.Gamma_ne_zero_of_re_pos hk2)
    · exact unitaryL_ne_zero_of_one_lt_re hRP _ (by rw [Complex.add_re]; norm_num; linarith)
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hfe := primitiveCentralCompletion_eq_primitiveRootNumber_mul g Delta (-z)
    rw [neg_neg, hz, mul_zero] at hfe
    exact key (-z) (by rw [Complex.neg_re]; linarith) hfe
  · by_contra hlt
    push Not at hlt
    exact key z hlt hz

/-- Fixed symmetric-square zero-free region: there is `b_g > 0` such that
`L(σ + it, sym² g) ≠ 0` whenever `σ ≥ 1 - b_g / log (3 + |t|)`. -/
theorem symmetricSquareL_ne_zero_of_ge (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ b : ℝ, 0 < b ∧ ∀ sigma t : ℝ, 1 - b / Real.log (3 + |t|) ≤ sigma →
      symmetricSquareL g ((sigma : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨b2, hb2, hlow⟩ := hRP.exists_rankinL_eq_zero_unique g
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogpos : ∀ t : ℝ, 0 < Real.log (3 + |t|) := fun t =>
    Real.log_pos (by linarith [abs_nonneg t])
  have hre : ∀ sigma t : ℝ, ((sigma : ℂ) + (t : ℂ) * Complex.I).re = sigma := by
    intro sigma t; simp
  have him : ∀ sigma t : ℝ, ((sigma : ℂ) + (t : ℂ) * Complex.I).im = t := by
    intro sigma t; simp
  by_cases hex : ∃ s0 : ℂ, 1 - b2 / Real.log (3 + |s0.im|) ≤ s0.re ∧ rankinL g s0 = 0
  · obtain ⟨s0, hs0R, hs0⟩ := hex
    obtain ⟨-, hs0im, hs0re⟩ := hlow s0 s0 hs0R hs0R hs0 hs0
    have hgap : 0 < 1 - s0.re := by linarith
    refine ⟨min b2 ((1 - s0.re) * Real.log 3 / 2), lt_min hb2 (by positivity), ?_⟩
    intro sigma t hsig h0
    have hR : 1 - b2 / Real.log (3 + |((sigma : ℂ) + (t : ℂ) * Complex.I).im|) ≤
        ((sigma : ℂ) + (t : ℂ) * Complex.I).re := by
      rw [hre, him]
      have : min b2 ((1 - s0.re) * Real.log 3 / 2) / Real.log (3 + |t|) ≤
          b2 / Real.log (3 + |t|) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (hlogpos t).le
      linarith
    have hrk : rankinL g ((sigma : ℂ) + (t : ℂ) * Complex.I) = 0 := by
      simp [rankinL, h0]
    obtain ⟨heq, -, -⟩ := hlow _ s0 hR hs0R hrk hs0
    have ht : t = 0 := by rw [← him sigma t, heq, hs0im]
    have hsig' : sigma = s0.re := by rw [← hre sigma t, heq]
    rw [ht, abs_zero, add_zero] at hsig
    have hle : min b2 ((1 - s0.re) * Real.log 3 / 2) / Real.log 3 ≤ (1 - s0.re) / 2 := by
      rw [div_le_iff₀ hlog3]
      linarith [min_le_right b2 ((1 - s0.re) * Real.log 3 / 2)]
    linarith
  · push Not at hex
    refine ⟨b2, hb2, ?_⟩
    intro sigma t hsig h0
    refine hex ((sigma : ℂ) + (t : ℂ) * Complex.I) (by rw [hre, him]; exact hsig) ?_
    simp [rankinL, h0]

/-! ### Growth of the twisted `L`-functions -/

/-- Absolute bound for `L(s, H ⊗ χ_e)` on a right half-plane `Re s ≥ σ₀ > 1`. -/
theorem twistL_norm_le_of_re_ge (hRP : RamanujanPetersson) (H : HolomorphicNewform) (e : ℤ)
    {σ0 : ℝ} (hσ0 : 1 < σ0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, σ0 ≤ s.re → ‖twistL H e s‖ ≤ M := by
  obtain ⟨hsum0, -⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP (primitiveTwist H e)
      (σ0 : ℂ) (by simpa using hσ0)
  refine ⟨∑' n : ℕ,
    ‖((normalizedHeckeCoeff (primitiveTwist H e) n : ℝ) : ℂ) * (n : ℂ) ^ (-(σ0 : ℂ))‖,
    tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro s hs
  obtain ⟨hsum, hhas⟩ := hasSum_normalizedHeckeCoeff_mul_cpow_unitaryL hRP (primitiveTwist H e) s
      (by linarith)
  have hL : twistL H e s = ∑' n : ℕ,
      ((normalizedHeckeCoeff (primitiveTwist H e) n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    rw [twistL, hhas.tsum_eq]
  rw [hL]
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun n => ?_) hsum0)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (-s) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : (-(σ0 : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp [Complex.zero_cpow h1, Complex.zero_cpow h2]
  · rw [Complex.norm_natCast_cpow_of_pos hn, Complex.norm_natCast_cpow_of_pos hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply Real.rpow_le_rpow_of_exponent_le hn1
    simp; linarith

/-- `(2 + x)^2 ≤ 4 e^x` for `x ≥ 0`. -/
private lemma two_add_sq_le_four_mul_exp {x : ℝ} (hx : 0 ≤ x) : (2 + x) ^ 2 ≤ 4 * Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  rw [← Real.exp_nat_mul] at h2
  have : (2 : ℕ) * (x / 2) = x := by push_cast; ring
  rw [this] at h2
  nlinarith

/-- A priori growth of `L(s, H ⊗ χ_e)` on the strip `0 ≤ Re s ≤ 2`: from the order-one bound for
`Λ*` and Stirling's lower bound for `Γ`. -/
private theorem twistL_norm_le_exp_exp (H : HolomorphicNewform) {e : ℤ} :
    ∃ A B : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      ‖twistL H e s‖ ≤ A * Real.exp (B * Real.exp |s.im|) := by
  obtain ⟨-, hord⟩ := entireOrderAtMostOne_primitiveCentralCompletion H e
  obtain ⟨K, hK⟩ := hord 1 one_pos
  set k : ℝ := (weight H : ℝ) with hk
  have hk2 : (2 : ℝ) ≤ k := by
    have := H.two_le_k
    simp only [hk]; exact_mod_cast this
  obtain ⟨C1, c1, hC1⟩ := Complex.exists_norm_inv_Gamma_le_strip (k / 2 - 1 / 2) (k / 2 + 3 / 2)
  set X : ℝ := Real.sqrt (level (primitiveTwist H e) : ℝ) / (2 * Real.pi) with hX
  have hXpos : 0 < X := by
    have : (1 : ℝ) ≤ (level (primitiveTwist H e) : ℝ) := by
      exact_mod_cast (primitiveTwist H e).one_le_q
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  set G0 : ℝ := ‖Complex.Gamma ((weight H : ℂ) / 2)‖
  refine ⟨|K| * Real.exp (2 * |Real.log X|) * G0 * |C1|,
    4 * |K| + |c1| + 2, ?_⟩
  intro s hs0 hs2
  set z : ℂ := s - 1 / 2 with hz
  have hzre : z.re = s.re - 1 / 2 := by simp [hz]
  have hzim : z.im = s.im := by simp [hz]
  have hpos : 0 < ((weight H : ℂ) / 2 + z).re := by
    have : ((weight H : ℂ) / 2 + z).re = k / 2 + z.re := by simp [hk]
    rw [this, hzre]; linarith
  have hfe := primitiveCentralCompletion_eq_gamma_mul_twistL H (Delta := e) hpos
  have hs : (1 / 2 : ℂ) + z = s := by rw [hz]; ring
  rw [hs] at hfe
  have hΓ : Complex.Gamma ((weight H : ℂ) / 2 + z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos
  have hΓ0 : Complex.Gamma ((weight H : ℂ) / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [Complex.div_ofNat_re, Complex.natCast_re]
    have := H.two_le_k
    have : (2 : ℝ) ≤ (weight H : ℝ) := by exact_mod_cast this
    linarith
  have hXz : ((X : ℂ) ^ z) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) hXpos.ne'
  have hL : twistL H e s = primitiveCentralCompletion H e z * ((X : ℂ) ^ z)⁻¹ *
      Complex.Gamma ((weight H : ℂ) / 2) * (Complex.Gamma ((weight H : ℂ) / 2 + z))⁻¹ := by
    rw [hfe, ← hX]
    have e1 := mul_inv_cancel₀ hXz
    have e2 := mul_inv_cancel₀ hΓ
    have e3 := mul_inv_cancel₀ hΓ0
    linear_combination (-(twistL H e s)) * e1 +
      (-(twistL H e s) * ((X : ℂ) ^ z * ((X : ℂ) ^ z)⁻¹)) * e2 +
      (-(twistL H e s) * ((X : ℂ) ^ z * ((X : ℂ) ^ z)⁻¹) *
        (Complex.Gamma ((weight H : ℂ) / 2 + z) * (Complex.Gamma ((weight H : ℂ) / 2 + z))⁻¹)) * e3
  rw [hL]
  -- the individual bounds
  have hy0 : 0 ≤ |s.im| := abs_nonneg _
  have hE1 : 1 ≤ Real.exp |s.im| := Real.one_le_exp hy0
  have hnz : ‖z‖ ≤ 2 + |s.im| := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 + |s.im| := by
        rw [hzre, hzim]
        have : |s.re - 1 / 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        linarith
  have hΛ : ‖primitiveCentralCompletion H e z‖ ≤ |K| * Real.exp (4 * |K| * Real.exp |s.im|) := by
    have h := hK z
    have hz2 : ‖z‖ ^ (1 + 1 : ℝ) = ‖z‖ ^ 2 := by
      rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hz2] at h
    have hsq : ‖z‖ ^ 2 ≤ 4 * Real.exp |s.im| :=
      (pow_le_pow_left₀ (norm_nonneg z) hnz 2).trans (two_add_sq_le_four_mul_exp hy0)
    calc ‖primitiveCentralCompletion H e z‖ ≤ K * Real.exp (K * ‖z‖ ^ 2) := h
      _ ≤ |K| * Real.exp (|K| * ‖z‖ ^ 2) := by
        have h1 : K * Real.exp (K * ‖z‖ ^ 2) ≤ |K| * Real.exp (K * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      _ ≤ |K| * Real.exp (4 * |K| * Real.exp |s.im|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg K)
        nlinarith [abs_nonneg K]
  have hXinv : ‖((X : ℂ) ^ z)⁻¹‖ ≤ Real.exp (2 * |Real.log X|) := by
    rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hXpos, ← Real.rpow_neg hXpos.le,
      Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have : |-z.re| ≤ 2 := by rw [abs_neg, hzre, abs_le]; constructor <;> linarith
    calc Real.log X * -z.re ≤ |Real.log X * -z.re| := le_abs_self _
      _ = |Real.log X| * |-z.re| := abs_mul _ _
      _ ≤ |Real.log X| * 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 2 * |Real.log X| := by ring
  have hGinv : ‖(Complex.Gamma ((weight H : ℂ) / 2 + z))⁻¹‖ ≤
      |C1| * Real.exp ((|c1| + 2) * Real.exp |s.im|) := by
    have hre : ((weight H : ℂ) / 2 + z).re = k / 2 + (s.re - 1 / 2) := by simp [hk, hzre]
    have him : ((weight H : ℂ) / 2 + z).im = s.im := by simp [hzim]
    have h := hC1 ((weight H : ℂ) / 2 + z) (by rw [hre]; linarith) (by rw [hre]; linarith)
    rw [him] at h
    refine h.trans ?_
    have hp : (1 + |s.im|) ^ c1 ≤ Real.exp (|c1| * Real.exp |s.im|) := by
      have h1 : (1 + |s.im|) ^ c1 ≤ (1 + |s.im|) ^ |c1| :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self c1)
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 + |s.im|) ≤ Real.exp |s.im| := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + |s.im| by linarith)
        have := Real.add_one_le_exp |s.im|
        linarith
      nlinarith [abs_nonneg c1, Real.log_nonneg (show (1 : ℝ) ≤ 1 + |s.im| by linarith)]
    have hpi : Real.pi / 2 * |s.im| ≤ 2 * Real.exp |s.im| := by
      have := Real.add_one_le_exp |s.im|
      nlinarith [Real.pi_lt_four]
    calc C1 * (1 + |s.im|) ^ c1 * Real.exp (Real.pi / 2 * |s.im|)
        ≤ |C1| * ((1 + |s.im|) ^ c1 * Real.exp (Real.pi / 2 * |s.im|)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
      _ ≤ |C1| * (Real.exp (|c1| * Real.exp |s.im|) * Real.exp (2 * Real.exp |s.im|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul hp (Real.exp_le_exp.mpr hpi) (by positivity) (by positivity)
      _ = |C1| * Real.exp ((|c1| + 2) * Real.exp |s.im|) := by
          rw [← Real.exp_add]; ring_nf
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖primitiveCentralCompletion H e z‖ * ‖((X : ℂ) ^ z)⁻¹‖ * G0 *
        ‖(Complex.Gamma ((weight H : ℂ) / 2 + z))⁻¹‖
      ≤ (|K| * Real.exp (4 * |K| * Real.exp |s.im|)) * Real.exp (2 * |Real.log X|) * G0 *
        (|C1| * Real.exp ((|c1| + 2) * Real.exp |s.im|)) := by
        gcongr
    _ = |K| * Real.exp (2 * |Real.log X|) * G0 * |C1| *
        Real.exp ((4 * |K| + |c1| + 2) * Real.exp |s.im|) := by
        rw [show (4 * |K| + |c1| + 2) * Real.exp |s.im| =
          4 * |K| * Real.exp |s.im| + (|c1| + 2) * Real.exp |s.im| by ring, Real.exp_add]
        ring

private lemma one_le_norm_add_one_sq {s : ℂ} (hs : 0 ≤ s.re) :
    1 ≤ ‖(s + 1) ^ 2‖ ∧ (1 + |s.im|) ^ 2 ≤ 2 * ‖(s + 1) ^ 2‖ := by
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  have h1 : (1 + |s.im|) ^ 2 = 1 + 2 * |s.im| + s.im * s.im := by
    rw [add_sq, ← abs_mul_abs_self s.im]; ring
  constructor
  · nlinarith [mul_self_nonneg s.im]
  · rw [h1]; nlinarith [mul_self_nonneg (|s.im| - 1), abs_mul_abs_self s.im]

/-- Polynomial growth of `L(s, H ⊗ χ_e)` on the half-plane `Re s ≥ 0`:
`|L(s)| ≤ C (1 + |Im s|)²`. Phragmén–Lindelöf on `0 ≤ Re s ≤ 2` from the convexity bound on
`Re s = 0`, the absolute bound on `Re s = 2` and the a priori bound. -/
theorem twistL_norm_le_poly (hRP : RamanujanPetersson) (H : HolomorphicNewform) {e : ℤ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → ‖twistL H e s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := twistL_norm_le_of_re_ge hRP H e (σ0 := 2) (by norm_num)
  obtain ⟨A, B, hAB⟩ := twistL_norm_le_exp_exp H
  obtain ⟨Cv, hCv⟩ := hRP.exists_norm_twistL_le H e 1 one_pos
  have hdiff : Differentiable ℂ (twistL H e) := differentiable_twistL H e
  set f : ℂ → ℂ := fun s => twistL H e s / (s + 1) ^ 2 with hf
  have hne : ∀ s : ℂ, 0 ≤ s.re → (s + 1) ^ 2 ≠ 0 := by
    intro s hs h
    have := (one_le_norm_add_one_sq hs).1
    rw [h, norm_zero] at this; linarith
  set Cm : ℝ := max (2 * max Cv 0) M with hCm
  have hPL : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ Cm := by
    intro s h0 h2
    apply PhragmenLindelof.vertical_strip (a := 0) (b := 2) (f := f) (z := s) _ _ _ _ h0 h2
    · apply DifferentiableOn.diffContOnCl
      have hcl : closure (Complex.re ⁻¹' Ioo (0 : ℝ) 2) ⊆ Complex.re ⁻¹' Icc 0 2 :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      intro z hz
      have hz' := hcl hz
      exact ((hdiff z).div (by fun_prop) (hne z hz'.1)).differentiableWithinAt
    · refine ⟨1, by linarith [Real.pi_gt_three], B, ?_⟩
      refine Asymptotics.IsBigO.of_bound (|A|) ?_
      refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun z hz => ?_)
      have hz0 : 0 ≤ z.re := le_of_lt hz.1
      have hz2 : z.re ≤ 2 := le_of_lt hz.2
      have hnorm := (one_le_norm_add_one_sq hz0).1
      simp only [hf, norm_div, Real.norm_eq_abs, Real.abs_exp, one_mul]
      calc ‖twistL H e z‖ / ‖(z + 1) ^ 2‖ ≤ ‖twistL H e z‖ := div_le_self (norm_nonneg _) hnorm
        _ ≤ A * Real.exp (B * Real.exp |z.im|) := hAB z hz0 hz2
        _ ≤ |A| * Real.exp (B * Real.exp |z.im|) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le
    · intro z hz
      have hz0 : 0 ≤ z.re := by rw [hz]
      obtain ⟨h1, h2⟩ := one_le_norm_add_one_sq hz0
      have hc := hCv 0 z.im le_rfl zero_le_one
      have hz' : ((0 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := by
        apply Complex.ext <;> simp [hz]
      rw [hz'] at hc
      have he2 : ((1 : ℝ) - 0 + 1) = ((2 : ℕ) : ℝ) := by norm_num
      rw [he2, Real.rpow_natCast] at hc
      have hc' : ‖twistL H e z‖ ≤ max Cv 0 * (1 + |z.im|) ^ 2 :=
        hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      simp only [hf, norm_div]
      rw [div_le_iff₀ (by linarith)]
      calc ‖twistL H e z‖ ≤ max Cv 0 * (1 + |z.im|) ^ 2 := hc'
        _ ≤ max Cv 0 * (2 * ‖(z + 1) ^ 2‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ = 2 * max Cv 0 * ‖(z + 1) ^ 2‖ := by ring
        _ ≤ Cm * ‖(z + 1) ^ 2‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · intro z hz
      have hz0 : 0 ≤ z.re := by rw [hz]; norm_num
      obtain ⟨h1, -⟩ := one_le_norm_add_one_sq hz0
      simp only [hf, norm_div]
      calc ‖twistL H e z‖ / ‖(z + 1) ^ 2‖ ≤ ‖twistL H e z‖ := div_le_self (norm_nonneg _) h1
        _ ≤ M := hM z (by rw [hz])
        _ ≤ Cm := le_max_right _ _
  have hCm0 : 0 ≤ Cm := le_trans hM0 (le_max_right _ _)
  refine ⟨9 * Cm + M, by positivity, ?_⟩
  intro s hs
  have hy : 1 ≤ (1 + |s.im|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg s.im])
  by_cases h2 : s.re ≤ 2
  · have hfs := hPL s hs h2
    have hL : twistL H e s = f s * (s + 1) ^ 2 := by
      simp only [hf]; rw [div_mul_cancel₀ _ (hne s hs)]
    have hn1 : ‖s + 1‖ ≤ 3 * (1 + |s.im|) := by
      calc ‖s + 1‖ ≤ |(s + 1).re| + |(s + 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 3 * (1 + |s.im|) := by
          simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
          rw [abs_of_nonneg (by linarith)]
          nlinarith [abs_nonneg s.im]
    rw [hL, norm_mul, norm_pow]
    calc ‖f s‖ * ‖s + 1‖ ^ 2 ≤ Cm * (3 * (1 + |s.im|)) ^ 2 :=
          mul_le_mul hfs (pow_le_pow_left₀ (norm_nonneg _) hn1 2) (by positivity) hCm0
      _ = 9 * Cm * (1 + |s.im|) ^ 2 := by ring
      _ ≤ (9 * Cm + M) * (1 + |s.im|) ^ 2 := by nlinarith
  · push Not at h2
    calc ‖twistL H e s‖ ≤ M := hM s h2.le
      _ ≤ M * (1 + |s.im|) ^ 2 := le_mul_of_one_le_right hM0 hy
      _ ≤ (9 * Cm + M) * (1 + |s.im|) ^ 2 := by nlinarith

/-! ### Rearrangement -/

/-- `S`-part of `N`. -/
private noncomputable def smoothPartOf (S : Finset ℕ) (N : ℕ) : ℕ := ∏ p ∈ S, p ^ N.factorization p

private lemma smoothPartOf_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    smoothPartOf S N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)

private lemma smoothPartOf_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N q : ℕ) :
    (smoothPartOf S N).factorization q = if q ∈ S then N.factorization q else 0 := by
  classical
  unfold smoothPartOf
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
  rw [Finset.sum_apply']
  rw [Finset.sum_congr rfl (fun p hp => by rw [Nat.Prime.factorization_pow (hS p hp)])]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

private lemma smoothPartOf_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {N : ℕ} (hN : N ≠ 0) :
    smoothPartOf S N ∣ N := by
  rw [← Nat.factorization_le_iff_dvd (smoothPartOf_ne_zero hS N) hN]
  intro q
  rw [smoothPartOf_factorization hS]
  split_ifs <;> simp

private lemma mem_of_dvd_smoothPartOf {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ smoothPartOf S N → p ∈ S := by
  intro p hp hd
  by_contra hpS
  have h1 := Nat.Prime.factorization_pos_of_dvd hp (smoothPartOf_ne_zero hS N) hd
  rw [smoothPartOf_factorization hS, ite_eq_right hpS] at h1
  exact lt_irrefl 0 h1

private lemma coprime_div_smoothPartOf {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {N : ℕ} (hN : N ≠ 0) :
    Nat.Coprime (N / smoothPartOf S N) (∏ p ∈ S, p) := by
  have hd := smoothPartOf_dvd hS hN
  have hq0 : N / smoothPartOf S N ≠ 0 :=
    (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨hN, smoothPartOf_ne_zero hS N⟩
  apply Nat.Coprime.prod_right
  intro p hp
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hS p hp)]
  intro hpd
  have h1 := Nat.Prime.factorization_pos_of_dvd (hS p hp) hq0 hpd
  rw [Nat.factorization_div hd, Finsupp.coe_tsub, Pi.sub_apply, smoothPartOf_factorization hS,
    ite_eq_left hp] at h1
  simp at h1

private lemma smoothPartOf_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {b n : ℕ} (hb : 0 < b)
    (hbs : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S) (hn : 0 < n)
    (hnc : Nat.Coprime n (∏ p ∈ S, p)) : smoothPartOf S (b * n) = b := by
  apply Nat.eq_of_factorization_eq (smoothPartOf_ne_zero hS _) hb.ne'
  intro q
  rw [smoothPartOf_factorization hS, Nat.factorization_mul hb.ne' hn.ne']
  simp only [Finsupp.coe_add, Pi.add_apply]
  split_ifs with hq
  · have : n.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hqn
      have hqP : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hq
      have := Nat.dvd_gcd hqn hqP
      rw [hnc.gcd_eq_one] at this
      exact (hS q hq).one_lt.ne' (Nat.dvd_one.mp this)
    rw [this, add_zero]
  · symm
    rw [Nat.factorization_eq_zero_iff]
    by_cases hqp : q.Prime
    · right; left
      exact fun h => hq (hbs q hqp h)
    · left; exact hqp

/-- The equivalence `{(b, n) : b S-smooth, n coprime to S} ≃ ℕ_{>0}`. -/
private noncomputable def smoothCoprimeEquiv {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    {x : ℕ × ℕ // (0 < x.1 ∧ ∀ p : ℕ, p.Prime → p ∣ x.1 → p ∈ S) ∧
      (0 < x.2 ∧ Nat.Coprime x.2 (∏ p ∈ S, p))} ≃ {N : ℕ // 0 < N} where
  toFun x := ⟨x.1.1 * x.1.2, Nat.mul_pos x.2.1.1 x.2.2.1⟩
  invFun N := ⟨(smoothPartOf S N.1, N.1 / smoothPartOf S N.1),
    ⟨⟨Nat.pos_of_ne_zero (smoothPartOf_ne_zero hS _), mem_of_dvd_smoothPartOf hS _⟩,
      ⟨Nat.pos_of_ne_zero ((Nat.div_ne_zero_iff_of_dvd (smoothPartOf_dvd hS N.2.ne')).mpr
          ⟨N.2.ne', smoothPartOf_ne_zero hS _⟩),
        coprime_div_smoothPartOf hS N.2.ne'⟩⟩⟩
  left_inv x := by
    obtain ⟨⟨b, n⟩, ⟨hb, hbs⟩, ⟨hn, hnc⟩⟩ := x
    have h := smoothPartOf_mul hS hb hbs hn hnc
    apply Subtype.ext
    simp only [h, Prod.mk.injEq, true_and]
    exact Nat.mul_div_cancel_left n hb
  right_inv N := by
    apply Subtype.ext
    exact Nat.mul_div_cancel' (smoothPartOf_dvd hS N.2.ne')

open Classical in
theorem tsum_eq_tsum_smooth_coprime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {φ : ℕ → ℂ}
    (hφ : Summable φ) (h0 : φ 0 = 0) :
    ∑' N, φ N = ∑' b : ℕ, if 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S then
      ∑' n : ℕ, (if 0 < n ∧ Nat.Coprime n (∏ p ∈ S, p) then φ (b * n) else 0) else 0 := by
  classical
  set A : Set (ℕ × ℕ) := {x | (0 < x.1 ∧ ∀ p : ℕ, p.Prime → p ∣ x.1 → p ∈ S) ∧
      (0 < x.2 ∧ Nat.Coprime x.2 (∏ p ∈ S, p))} with hA
  have h1 : HasSum φ (∑' N, φ N) := hφ.hasSum
  have hsupp : Function.support φ ⊆ {N : ℕ | 0 < N} := by
    intro N hN
    simp only [Set.mem_ofPred_eq]
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd (h ▸ h0) hN
    · exact h
  have h2 := (hasSum_subtype_iff_of_support_subset hsupp).mpr h1
  have h3 := (Equiv.hasSum_iff (smoothCoprimeEquiv hS)).mpr h2
  have h4 : HasSum (A.indicator fun x : ℕ × ℕ => φ (x.1 * x.2)) (∑' N, φ N) :=
    hasSum_subtype_iff_indicator.mp h3
  have hψ : (A.indicator fun x : ℕ × ℕ => φ (x.1 * x.2)) = fun x : ℕ × ℕ =>
      if (0 < x.1 ∧ ∀ p : ℕ, p.Prime → p ∣ x.1 → p ∈ S) ∧
        (0 < x.2 ∧ Nat.Coprime x.2 (∏ p ∈ S, p)) then φ (x.1 * x.2) else 0 := by
    funext x
    rw [Set.indicator_apply]
    rfl
  rw [hψ] at h4
  rw [← h4.tsum_eq, h4.summable.tsum_prod' (fun b => h4.summable.prod_factor b)]
  congr 1
  funext b
  by_cases hb : 0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ S
  · rw [ite_eq_left hb]
    congr 1
    funext n
    simp only [hb.1, true_and]
    exact if_congr ⟨fun h => h.2, fun h => ⟨hb.2, h⟩⟩ rfl rfl
  · rw [ite_eq_right hb]
    simp [hb]

/-! ### Coefficients -/

/-- The primes dividing a fixed discriminant are bad. -/
private lemma mem_badPrimes_of_dvd_fixedDiscriminant (g : HolomorphicNewform) {δ : ℤ}
    (hδ : δ ∈ fixedDiscriminants g) {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ δ) :
    p ∈ badPrimes g := by
  unfold fixedDiscriminants at hδ
  obtain ⟨⟨u, J⟩, hx, rfl⟩ := Finset.mem_image.mp hδ
  rw [Finset.mem_product, Finset.mem_powerset] at hx
  obtain ⟨hu, hJ⟩ := hx
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hpd with h1 | h2
  · have h8 : (p : ℤ) ∣ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact h1.trans (by norm_num)
      · exact h1.trans (by norm_num)
      · exact h1
      · exact h1.trans (by norm_num)
    have h8' : p ∣ 2 ^ 3 := by exact_mod_cast h8
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8')
    subst this
    exact g.two_mem_badPrimes
  · obtain ⟨q, hq, hpq⟩ := (hpZ.dvd_finsetProd_iff _).mp h2
    have hqS := hJ hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqS)
    have hpq' : (p : ℤ) ∣ (q : ℤ) := by
      unfold primeDiscriminant at hpq
      exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hpq
    have : p ∣ q := by exact_mod_cast hpq'
    rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp this]
    exact Finset.mem_of_mem_erase hqS

/-- The primes dividing the level of a member of the orbit are bad. -/
lemma mem_badPrimes_of_dvd_level {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {p : ℕ} (hp : p.Prime) (hpd : p ∣ level h) :
    p ∈ badPrimes g := by
  classical
  unfold fixedTwistOrbit at hh
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hh
  have h2 := prime_dvd_level_primitiveSeed g hd hp hpd
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  have := g.one_le_q
  exact ⟨hp, h2, by unfold level; omega⟩

lemma kroneckerLocal_sq_of_not_dvd {δ : ℤ} {p : ℕ} (hp : p.Prime)
    (hpd : ¬ (p : ℤ) ∣ δ) : kroneckerLocal δ p ^ 2 = 1 := by
  unfold kroneckerLocal
  by_cases h1 : p = 2
  · subst h1
    have h2 : ¬ δ % 2 = 0 := fun h => hpd (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
    rw [ite_eq_left rfl, ite_eq_right h2]
    split_ifs <;> norm_num
  · rw [ite_eq_right h1, ite_eq_right hpd]
    split_ifs <;> norm_num

/-- Prime-power coefficients of a quadratic twist at a prime not dividing `δ` or the level. -/
lemma normalizedHeckeCoeff_primitiveTwist_prime_pow (h : HolomorphicNewform)
    {δ : ℤ} (hδ : IsFundamental δ) {p : ℕ} (hp : p.Prime) (hpδ : ¬ (p : ℤ) ∣ δ)
    (hph : ¬ p ∣ level h) (a : ℕ) :
    ((normalizedHeckeCoeff (primitiveTwist h δ) (p ^ a) : ℝ) : ℂ) =
      quadraticCharacter δ (p : ℤ) ^ a * ((normalizedHeckeCoeff h (p ^ a) : ℝ) : ℂ) := by
  obtain ⟨hlam, hv⟩ := primitiveTwist_prime_of_not_dvd h δ hδ p hp hpδ
  have hpH : ¬ p ∣ level (primitiveTwist h δ) := by
    intro hd
    have h0 : padicValNat p (level (primitiveTwist h δ)) = 0 := by
      rw [hv, Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hph
    rw [Nat.padicValNat_def] at h0
    rcases Nat.multiplicity_eq_zero_iff.mp h0 with h1 | h1 | h1
    · exact hp.one_lt.ne' h1
    · have := (primitiveTwist h δ).one_le_q
      exact absurd h1 (by unfold level; omega)
    · exact h1 hd
  have hχ : quadraticCharacter δ (p : ℤ) ^ 2 = 1 := by
    rw [quadraticCharacter_prime hp]
    exact kroneckerLocal_sq_of_not_dvd hp hpδ
  have hrec : ∀ f : HolomorphicNewform, ¬ p ∣ level f → ∀ a : ℕ,
      ((normalizedHeckeCoeff f (p ^ (a + 2)) : ℝ) : ℂ) =
        ((normalizedHeckeCoeff f p : ℝ) : ℂ) * ((normalizedHeckeCoeff f (p ^ (a + 1)) : ℝ) : ℂ) -
          ((normalizedHeckeCoeff f (p ^ a) : ℝ) : ℂ) := by
    intro f hf a
    have := ofReal_normalizedHeckeCoeff_prime_mul f hp (Nat.one_le_pow (a + 1) p hp.pos)
    rw [ite_eq_right hf, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero a))] at this
    rw [show p ^ (a + 2) = p * p ^ (a + 1) by ring, this,
      show p ^ (a + 1) / p = p ^ a by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]]
    ring
  have key : ∀ a : ℕ,
      (((normalizedHeckeCoeff (primitiveTwist h δ) (p ^ a) : ℝ) : ℂ) =
        quadraticCharacter δ (p : ℤ) ^ a * ((normalizedHeckeCoeff h (p ^ a) : ℝ) : ℂ)) ∧
      (((normalizedHeckeCoeff (primitiveTwist h δ) (p ^ (a + 1)) : ℝ) : ℂ) =
        quadraticCharacter δ (p : ℤ) ^ (a + 1) *
          ((normalizedHeckeCoeff h (p ^ (a + 1)) : ℝ) : ℂ)) := by
    intro a
    induction a with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [ofReal_normalizedHeckeCoeff_one]
      · simpa [mul_comm] using hlam
    | succ a ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec _ hpH, hrec _ hph, ih.1, ih.2, hlam]
      have : quadraticCharacter δ (p : ℤ) ^ (a + 1 + 1) = quadraticCharacter δ (p : ℤ) ^ a := by
        rw [show a + 1 + 1 = a + 2 by ring, pow_add, hχ, mul_one]
      linear_combination (((normalizedHeckeCoeff h (p ^ a) : ℝ) : ℂ)) * this
  exact (key a).1

lemma quadraticCharacter_natCast_eq_prod_primeFactors (δ : ℤ) {n : ℕ} (hn : n ≠ 0) :
    quadraticCharacter δ (n : ℤ) =
      ∏ p ∈ n.primeFactors, quadraticCharacter δ (p : ℤ) ^ n.factorization p := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hneg : ¬ ((n : ℤ) < 0 ∧ δ < 0) := fun h => by have := h.1; omega
  unfold quadraticCharacter
  rw [ite_eq_right hn', ite_eq_right hneg, one_mul, Int.natAbs_natCast, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← quadraticCharacter_prime (Nat.prime_of_mem_primeFactors hp)]
  unfold quadraticCharacter
  rfl

/-- `λ_{(h ⊗ χ_δ)^new}(n) = λ_h(n) χ_δ(n)` for `n` coprime to `P_g`. -/
private lemma normalizedHeckeCoeff_primitiveTwist_of_coprime_badProduct
    {g h : HolomorphicNewform} (hh : h ∈ fixedTwistOrbit g) {δ : ℤ}
    (hδ : δ ∈ fixedDiscriminants g) {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n (badProduct g)) :
    ((normalizedHeckeCoeff (primitiveTwist h δ) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter δ (n : ℤ) := by
  have hδf : IsFundamental δ := isFundamental_mem_fixedDiscriminants hδ
  rw [normalizedHeckeCoeff_eq_prod_primeFactors _ hn,
    normalizedHeckeCoeff_eq_prod_primeFactors _ hn,
    quadraticCharacter_natCast_eq_prod_primeFactors δ (by omega)]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpS : p ∉ badPrimes g := by
    intro hS
    have h1 : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hS
    have h2 : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have := Nat.dvd_gcd h2 h1
    rw [hcop.gcd_eq_one] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
  have hpδ : ¬ (p : ℤ) ∣ δ := fun hd => hpS (mem_badPrimes_of_dvd_fixedDiscriminant g hδ hpp hd)
  have hph : ¬ p ∣ level h := fun hd => hpS (mem_badPrimes_of_dvd_level hh hpp hd)
  rw [normalizedHeckeCoeff_primitiveTwist_prime_pow h hδf hpp hpδ hph]
  ring

private lemma natAbs_coprime_badProduct {g : HolomorphicNewform} {e : ℤ}
    (hecop : IsCoprime e (badProduct g : ℤ)) : Nat.Coprime e.natAbs (badProduct g) := by
  have := Int.isCoprime_iff_gcd_eq_one.mp hecop
  rwa [Int.gcd, Int.natAbs_natCast] at this

private lemma natAbs_coprime_two_mul_level {g f : HolomorphicNewform} {e : ℤ}
    (hc : Nat.Coprime e.natAbs (badProduct g))
    (hf : ∀ p : ℕ, p.Prime → p ∣ level f → p ∈ badPrimes g) :
    Nat.Coprime e.natAbs (2 * level f) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have hpS : p ∈ badPrimes g := by
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; exact g.two_mem_badPrimes
    · exact hf p hp h
  have h3 : p ∣ badProduct g := Finset.dvd_prod_of_mem _ hpS
  have := Nat.dvd_gcd h1 h3
  rw [hc.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

private lemma mem_badPrimes_of_dvd_level_self (g : HolomorphicNewform) :
    ∀ p : ℕ, p.Prime → p ∣ level g → p ∈ badPrimes g := by
  intro p hp hd
  unfold badPrimes
  rw [Nat.mem_primeFactors]
  have := g.one_le_q
  exact ⟨hp, dvd_mul_of_dvd_right hd 2, by unfold level; omega⟩

/-- The seed `h_δ` lies in the orbit. -/
private lemma primitiveSeed_mem_fixedTwistOrbit {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ : ℤ} (hδ : δ ∈ fixedDiscriminants g) :
    primitiveSeed h δ ∈ fixedTwistOrbit g :=
  primitiveTwist_mem_fixedTwistOrbit g h hh hδ

private lemma natAbs_coprime_two_mul_level_primitiveSeed {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (hecop : IsCoprime e (badProduct g : ℤ)) :
    Nat.Coprime e.natAbs (2 * level (primitiveSeed h δ)) :=
  natAbs_coprime_two_mul_level (natAbs_coprime_badProduct hecop)
    (fun _ hp hd => mem_badPrimes_of_dvd_level (primitiveSeed_mem_fixedTwistOrbit hh hδ) hp hd)

/-- `λ_{(h_δ ⊗ χ_e)^new}(n) = λ_{h_δ}(n) χ_e(n)`. -/
lemma normalizedHeckeCoeff_dualTwist {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    ((normalizedHeckeCoeff (primitiveTwist (primitiveSeed h δ) e) n : ℝ) : ℂ) =
      ((normalizedHeckeCoeff (primitiveSeed h δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) :=
  normalizedHeckeCoeff_primitiveTwist_of_coprime _ he
    (natAbs_coprime_two_mul_level_primitiveSeed hh hδ hecop) hn

lemma level_dualTwist {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {δ e : ℤ} (hδ : δ ∈ fixedDiscriminants g)
    (he : IsFundamental e) (hecop : IsCoprime e (badProduct g : ℤ)) :
    level (primitiveTwist (primitiveSeed h δ) e) = level (primitiveSeed h δ) * e.natAbs ^ 2 :=
  level_primitiveTwist_of_coprime _ he (natAbs_coprime_two_mul_level_primitiveSeed hh hδ hecop)

/-- On `n` coprime to `P_g`, `λ_h(n) χ_m(n) = λ_{h_δ}(n) χ_e(n)`. -/
lemma liCoeff_eq_seedCoeff {g h : HolomorphicNewform}
    (hh : h ∈ fixedTwistOrbit g) {m δ e : ℤ} (hm : IsFundamental m)
    (hδ : δ ∈ fixedDiscriminants g) (he : IsFundamental e)
    (hecop : IsCoprime e (badProduct g : ℤ)) (hsplit : m = δ * e) {n : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime n (badProduct g)) :
    ((normalizedHeckeCoeff h n : ℝ) : ℂ) * quadraticCharacter m (n : ℤ) =
      ((normalizedHeckeCoeff (primitiveSeed h δ) n : ℝ) : ℂ) * quadraticCharacter e (n : ℤ) := by
  have hcg : Nat.Coprime e.natAbs (2 * level g) :=
    natAbs_coprime_two_mul_level (natAbs_coprime_badProduct hecop)
      (mem_badPrimes_of_dvd_level_self g)
  subst hsplit
  rw [quadraticCharacter_mul_of_bad_decomposition g hδ he,
    show primitiveSeed h δ = primitiveTwist h δ from rfl,
    normalizedHeckeCoeff_primitiveTwist_of_coprime_badProduct hh hδ hn hcop]
  ring

/-! ### Evaluation of the deleted numerator -/

private noncomputable def natCpowHom (s : ℂ) : ℕ →* ℂ where
  toFun a := (a : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by push_cast; exact Complex.natCast_mul_natCast_cpow a b (-s)

private lemma lift_localSum (s : ℂ) (p : ℕ) (Q : Polynomial ℂ) :
    MonoidAlgebra.lift ℂ ℂ ℕ (natCpowHom s)
        (Q.sum (fun j c => MonoidAlgebra.single (p ^ j) c)) = Q.eval ((p : ℂ) ^ (-s)) := by
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [MonoidAlgebra.lift_single, smul_eq_mul]
  change Q.coeff j * (((p ^ j : ℕ) : ℂ)) ^ (-s) = _
  rw [natCast_pow_cpow]

private lemma coeff_localSum_ne_zero (p : ℕ) (Q : Polynomial ℂ)
    (hQ : ∀ j, 2 < j → Q.coeff j = 0) {a : ℕ}
    (ha : (Q.sum (fun j c => MonoidAlgebra.single (p ^ j) c) : MonoidAlgebra ℂ ℕ).coeff a ≠ 0) :
    a ∣ p ^ 2 := by
  classical
  rw [Polynomial.sum_def] at ha
  by_contra hna
  apply ha
  have : ∀ j ∈ Q.support,
      (MonoidAlgebra.single (p ^ j) (Q.coeff j) : MonoidAlgebra ℂ ℕ).coeff a = 0 := by
    intro j hj
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    rintro rfl
    apply hna
    have hj2 : j ≤ 2 := by
      by_contra h
      exact (Polynomial.mem_support_iff.mp hj) (hQ j (by omega))
    exact pow_dvd_pow p hj2
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero this

private lemma coeff_prod_localSum_dvd (S : Finset ℕ) (Q : ℕ → Polynomial ℂ)
    (hQ : ∀ p ∈ S, ∀ j, 2 < j → (Q p).coeff j = 0) {a : ℕ}
    (ha : (∏ p ∈ S, (Q p).sum (fun j c => MonoidAlgebra.single (p ^ j) c) :
      MonoidAlgebra ℂ ℕ).coeff a ≠ 0) :
    a ∣ (∏ p ∈ S, p) ^ 2 := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp only [Finset.prod_empty] at ha ⊢
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
    by_cases h : (1 : ℕ) = a
    · rw [← h]; exact one_dvd _
    · exact absurd (ite_eq_right h) ha
  | insert q S hq ih =>
    rw [Finset.prod_insert hq] at ha ⊢
    have hmem : a ∈ (_ : MonoidAlgebra ℂ ℕ).coeff.support := Finsupp.mem_support_iff.mpr ha
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hmem)
    have h1 : y ∣ q ^ 2 := coeff_localSum_ne_zero q (Q q) (hQ q (Finset.mem_insert_self q S))
      (Finsupp.mem_support_iff.mp hy)
    have h2 : z ∣ (∏ p ∈ S, p) ^ 2 :=
      ih (fun p hp => hQ p (Finset.mem_insert_of_mem hp)) (Finsupp.mem_support_iff.mp hz)
    rw [mul_pow]
    exact mul_dvd_mul h1 h2

private lemma reciprocalLocalPolynomial_coeff_eq_zero (f : HolomorphicNewform) (p j : ℕ)
    (hj : 2 < j) :
    (reciprocalLocalPolynomial f p).coeff j = 0 := by
  unfold reciprocalLocalPolynomial
  have h1 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff j = 0 := by
    rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
  have h2 : ((if p ∣ level f then (0 : Polynomial ℂ) else 1) * Polynomial.X ^ 2).coeff j = 0 := by
    split_ifs <;> simp [h1]
  rw [Polynomial.coeff_add, h2, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

private lemma badProduct_ne_zero (g : HolomorphicNewform) : badProduct g ≠ 0 := by
  unfold badProduct
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- `∑_{a ∣ P_g²} E[a] a^{-s} = ∏_{p ∈ S_g} Q_{h_δ ⊗ χ_e, p}(p^{-s})`. -/
lemma deletedEulerNumerator_eval (g h : HolomorphicNewform) (d e : ℤ) (s : ℂ) :
    ∑ a ∈ (badProduct g ^ 2).divisors, deletedEulerNumerator g h d e a * (a : ℂ) ^ (-s) =
      ∏ p ∈ badPrimes g,
        (reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h d) e) p).eval
          ((p : ℂ) ^ (-s)) := by
  classical
  set X : MonoidAlgebra ℂ ℕ := ∏ p ∈ badPrimes g,
      (reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h d) e) p).sum
        (fun j c => MonoidAlgebra.single (p ^ j) c) with hX
  have hE : deletedEulerNumerator g h d e = X.coeff := rfl
  have hev : MonoidAlgebra.lift ℂ ℂ ℕ (natCpowHom s) X = ∏ p ∈ badPrimes g,
      (reciprocalLocalPolynomial (primitiveTwist (primitiveSeed h d) e) p).eval
        ((p : ℂ) ^ (-s)) := by
    rw [hX, map_prod]
    exact Finset.prod_congr rfl (fun p _ => lift_localSum s p _)
  rw [← hev, MonoidAlgebra.lift_apply, hE]
  have hsub : X.coeff.support ⊆ (badProduct g ^ 2).divisors := by
    intro a ha
    rw [Nat.mem_divisors]
    refine ⟨?_, pow_ne_zero 2 (badProduct_ne_zero g)⟩
    exact coeff_prod_localSum_dvd (badPrimes g) _
      (fun p _ j hj => reciprocalLocalPolynomial_coeff_eq_zero _ p j hj)
      (Finsupp.mem_support_iff.mp ha)
  rw [Finsupp.sum_of_support_subset _ hsub]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [smul_eq_mul]
    rfl
  · intro i _
    simp

end AnalyticRankExpDecay

end
