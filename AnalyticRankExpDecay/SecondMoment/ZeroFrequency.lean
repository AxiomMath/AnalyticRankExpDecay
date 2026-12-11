module

public import AnalyticRankExpDecay.SecondMoment.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Complex.ContourPoleShift
import AnalyticRankExpDecay.Analysis.Complex.LineIntegrals
import AnalyticRankExpDecay.Analysis.Complex.NatCpow
import AnalyticRankExpDecay.Analysis.Fourier.Weighted
import AnalyticRankExpDecay.SecondMoment.DeletedFE.DualSide
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.SquarePairFactorization
import AnalyticRankExpDecay.SecondMoment.SquarePairResidual
import AnalyticRankExpDecay.SymmetricSquare.SquarePair.Bounds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The zero-frequency term of Li's second moment

The zero-frequency part `liZeroTerm g h X N t` of the smoothed Li moment is `X` times the Fourier
coefficient at `0` of the Li majorant times the diagonal sum
`∑_{n₁ n₂ = □, (n₁ n₂, N_g) = 1} λ_h(n₁) λ_h(n₂) n₁^{-1/2-it} n₂^{-1/2+it} ∏_{p ∣ n₁ n₂} (1 - 1/p)
G(n₁/N) G(n₂/N)`. Opening the two cutoffs by Mellin inversion on the lines `Re u = Re v = 1/128`
writes it as a double vertical integral of `𝔐G(u) 𝔐G(v) N^{u+v}` against the square-pair series
`𝒟_h(u + it, v - it)` (`zeroSum_eq_verticalIntegral`). The meromorphic continuation of
`𝒟_h` (`squarePairContinuation`) is `ζ(1 + u + v)` times a function holomorphic for
`Re u, Re v > -1/4`; shifting the `u`-line to `Re u = -1/64` crosses only the pole at `u = -v`
(`zeroIntegrand_shift`). Bounding the shifted integral (with the bound
`norm_squarePairContinuation_le` for the continuation) and the residue
(`norm_squarePairResidue_le`) uniformly in `N ≥ 1` gives
`‖liZeroTerm g h X N t‖ ≤ C X (1 + |t|)^{1/4}`, uniformly over the twist orbit of `g`.

## Main results

* `liZeroTerm_norm_le`: `‖liZeroTerm g h X N t‖ ≤ C X (1 + |t|)^{1/4}` for `X, N ≥ 1` and
  every `h` in the fixed twist orbit of `g`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Asymptotics

namespace AnalyticRankExpDecay

/-! ### The integrand of the `u`-shift and its pole at `u = -v` -/

/-- `𝔐G(w)`, the Mellin transform of the Li cutoff. -/
private noncomputable def zeroMellin (w : ℂ) : ℂ :=
    mellinTransform (fun x : ℝ => (liCutoff x : ℂ)) w

private lemma zeroMellin_differentiable : Differentiable ℂ zeroMellin :=
    liCutoff_mellin_differentiable

/-- The non-polar part `Ψ_v(u)` of the `u`-integrand. -/
private noncomputable def zeroRegularPart (g h : HolomorphicNewform) (N t : ℝ) (v u : ℂ) : ℂ :=
  zeroMellin u * (N : ℂ) ^ u *
    (deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (u + (t : ℂ) * I)) *
      deletedSymmetricSquareL h (badPrimes g) (1 + (u + (t : ℂ) * I) + (v - (t : ℂ) * I)) *
      deletedSymmetricSquareL h (badPrimes g) (1 + 2 * (v - (t : ℂ) * I)) *
      squarePairResidual g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)) *
    ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + u + v)))

/-- The `u`-integrand `Φ_v(u) = 𝔐G(u) N^u 𝒟_h^{mer}(u + it, v - it)`. -/
private noncomputable def zeroIntegrand (g h : HolomorphicNewform) (N t : ℝ) (v u : ℂ) : ℂ :=
  zeroMellin u * (N : ℂ) ^ u * squarePairContinuation g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)

private lemma zeroIntegrand_eq (g h : HolomorphicNewform) (N t : ℝ) {u v : ℂ} (huv : u + v ≠ 0) :
    zeroIntegrand g h N t v u = riemannZeta (1 + u + v) * zeroRegularPart g h N t v u := by
  have h0 : u + (t : ℂ) * I + (v - (t : ℂ) * I) ≠ 0 := by
    have : u + (t : ℂ) * I + (v - (t : ℂ) * I) = u + v := by ring
    rwa [this]
  unfold zeroIntegrand zeroRegularPart squarePairContinuation deletedZeta
  rw [ite_eq_right h0]
  have e : (1 + (u + (t : ℂ) * I) + (v - (t : ℂ) * I)) = 1 + u + v := by ring
  rw [e]
  ring

private lemma isOpen_residualDomain :
    IsOpen {uv : ℂ × ℂ | -1 / 4 < uv.1.re ∧ -1 / 4 < uv.2.re} :=
  (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))

private lemma zeroRegularPart_differentiableAt (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {N : ℝ}
    (hN : 0 < N) (t : ℝ) {u v : ℂ} (hu : -1 / 4 < u.re) (hv : -1 / 4 < v.re) :
    DifferentiableAt ℂ (zeroRegularPart g h N t v) u := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hL := SquarePair.deletedSymmetricSquareL_differentiable hRP h (badPrimes g)
  have hJ : DifferentiableAt ℂ (fun w : ℂ => squarePairResidual g h (w + (t : ℂ) * I)
      (v - (t : ℂ) * I)) u := by
    have hmem : (u + (t : ℂ) * I, v - (t : ℂ) * I) ∈
        {uv : ℂ × ℂ | -1 / 4 < uv.1.re ∧ -1 / 4 < uv.2.re} := by
      constructor <;> simp <;> linarith
    have hd := (squarePairResidual_differentiableOn hRP g h).differentiableAt
      (isOpen_residualDomain.mem_nhds hmem)
    have hin : DifferentiableAt ℂ (fun w : ℂ => (w + (t : ℂ) * I, v - (t : ℂ) * I)) u :=
      (differentiableAt_id.add_const _).prodMk (differentiableAt_const _)
    exact hd.comp u hin
  have hP : DifferentiableAt ℂ
      (fun w : ℂ => ∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + w + v)))) u := by
    refine DifferentiableAt.fun_finsetProd fun p hp => ?_
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (differentiableAt_const _).sub
      ((((differentiableAt_const _).add differentiableAt_id).add_const _).neg.const_cpow
        (Or.inl hp0))
  unfold zeroRegularPart
  refine (((zeroMellin_differentiable u).mul (differentiableAt_id.const_cpow (Or.inl hN0))).mul
    (((((hL _).comp u ((differentiableAt_id.add_const _).const_mul _ |>.const_add _)).mul
      ((hL _).comp u (((differentiableAt_id.add_const _).const_add _).add_const _))).mul
      (differentiableAt_const _)).mul hJ)).mul hP

private lemma zeroIntegrand_differentiableAt (hRP : RamanujanPetersson)
    (g h : HolomorphicNewform) {N : ℝ}
    (hN : 0 < N) (t : ℝ) {u v : ℂ} (hu : -1 / 4 < u.re) (hv : -1 / 4 < v.re) (huv : u ≠ -v) :
    DifferentiableAt ℂ (zeroIntegrand g h N t v) u := by
  have hev : zeroIntegrand g h N t v =ᶠ[𝓝 u] fun w => riemannZeta (1 + w + v) *
      zeroRegularPart g h N t v w := by
    filter_upwards [isOpen_ne.mem_nhds huv] with w hw
    exact zeroIntegrand_eq g h N t (fun h0 => hw (eq_neg_of_add_eq_zero_left h0))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hz : 1 + u + v ≠ 1 := by
    intro h1; apply huv; linear_combination h1
  exact ((differentiableAt_riemannZeta hz).comp u
    ((differentiableAt_id.const_add _).add_const _)).mul (zeroRegularPart_differentiableAt hRP g h
        hN t hu hv)

private lemma zeroIntegrand_sub_pole_isBigO (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {N : ℝ} (hN : 0 < N)
    (t : ℝ) {v : ℂ} (hv : v.re = 1 / 128) :
    (fun u => zeroIntegrand g h N t v u - zeroRegularPart g h N t v (-v) / (u - -v)) =O[𝓝[≠] (-v)]
      (1 : ℂ → ℂ) := by
  have hd := zeroRegularPart_differentiableAt hRP g h hN t (u := -v) (v := v) (by simp; linarith)
    (by linarith)
  have := ContourShift.mul_sub_div_isBigO hd (ContourShift.riemannZeta_shift_sub_inv_isBigO v)
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [zeroIntegrand_eq g h N t (fun h0 => hu (eq_neg_of_add_eq_zero_left h0))]

/-- **The bound for the `u`-integrand** off the polar line. -/
private lemma norm_zeroIntegrand_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 0 < N → ∀ t : ℝ, ∀ v : ℂ, v.re = 1 / 128 →
      ∀ c ∈ Icc (-1 / 64 : ℝ) (1 / 128), ∀ y : ℝ, 1 / 128 ≤ ‖(c : ℂ) + (y : ℂ) * I + v‖ →
      ‖zeroIntegrand g h N t v ((c : ℂ) + (y : ℂ) * I)‖ ≤
        K * N ^ c * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |v.im|) ^ 3 * ((1 + |y|) ^ 3)⁻¹ := by
  obtain ⟨KD, hKD0, hD⟩ := norm_squarePairContinuation_le hRP g h hh
  obtain ⟨CM, hCM0, hCM⟩ := liCutoff_mellin_vertical_decay (-1) 1 6
  refine ⟨CM * KD, by positivity, ?_⟩
  intro N hN t v hv c hc y huv
  have hre : ((c : ℂ) + (y : ℂ) * I).re = c := by simp
  have him : ((c : ℂ) + (y : ℂ) * I).im = y := by simp
  have hDb := hD t ((c : ℂ) + (y : ℂ) * I) v (by rw [hre]; exact hc.1) (by rw [hre]; exact hc.2)
    hv huv
  rw [him] at hDb
  have hMb := hCM c ⟨by linarith [hc.1], by linarith [hc.2]⟩ y
  have hNb : ‖(N : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)‖ = N ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN, hre]
  have hy1 : (0 : ℝ) < 1 + |y| := by linarith [abs_nonneg y]
  unfold zeroIntegrand
  rw [norm_mul, norm_mul, hNb]
  have hM' : ‖zeroMellin ((c : ℂ) + (y : ℂ) * I)‖ ≤ CM / (1 + |y|) ^ 6 := hMb
  calc ‖zeroMellin ((c : ℂ) + (y : ℂ) * I)‖ * N ^ c *
        ‖squarePairContinuation g h ((c : ℂ) + (y : ℂ) * I + (t : ℂ) * I) (v - (t : ℂ) * I)‖
      ≤ CM / (1 + |y|) ^ 6 * N ^ c *
        (KD * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y|) ^ 3 * (1 + |v.im|) ^ 3) := by gcongr
    _ = CM * KD * N ^ c * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |v.im|) ^ 3 * ((1 + |y|) ^ 3)⁻¹ := by
        field_simp

/-- **The `u`-shift across the pole**: for `Re v = 1/128`,
`𝒱_{1/128}(Φ_v) = 𝒱_{-1/64}(Φ_v) + Ψ_v(-v)`. -/
private lemma zeroIntegrand_shift (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g)
    {N : ℝ} (hN : 0 < N) (t : ℝ) {v : ℂ} (hv : v.re = 1 / 128) :
    verticalIntegral (1 / 128) (zeroIntegrand g h N t v) =
      verticalIntegral (-1 / 64) (zeroIntegrand g h N t v) + zeroRegularPart g h N t v (-v) := by
  obtain ⟨K, hK0, hK⟩ := norm_zeroIntegrand_le hRP g h hh
  set B : ℝ := K * (N ^ (-1 / 64 : ℝ) + N ^ (1 / 128 : ℝ)) * (1 + |t|) ^ (1 / 4 : ℝ) *
    (1 + |v.im|) ^ 3 with hB
  have hNc : ∀ c ∈ Icc (-1 / 64 : ℝ) (1 / 128), N ^ c ≤ N ^ (-1 / 64 : ℝ) + N ^ (1 / 128 : ℝ) := by
    intro c hc
    rcases le_total N 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge hN h1 hc.1
      linarith [Real.rpow_nonneg hN.le (1 / 128 : ℝ)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 hc.2
      linarith [Real.rpow_nonneg hN.le (-1 / 64 : ℝ)]
  have hbd : ∀ c ∈ Icc (-1 / 64 : ℝ) (1 / 128), ∀ y : ℝ,
      1 / 128 ≤ ‖(c : ℂ) + (y : ℂ) * I + v‖ →
      ‖zeroIntegrand g h N t v ((c : ℂ) + (y : ℂ) * I)‖ ≤ B * ((1 + |y|) ^ 3)⁻¹ := by
    intro c hc y hcy
    refine (hK N hN t v hv c hc y hcy).trans ?_
    rw [hB]
    gcongr
    exact hNc c hc
  have hdiff : ∀ z : ℂ, z.re ∈ Icc (-1 / 64 : ℝ) (1 / 128) → z ≠ -v →
      DifferentiableAt ℂ (zeroIntegrand g h N t v) z := fun z hz hzv =>
    zeroIntegrand_differentiableAt hRP g h hN t (by linarith [hz.1]) (by linarith) hzv
  have hline : ∀ c : ℝ, c ∈ Icc (-1 / 64 : ℝ) (1 / 128) → c ≠ -1 / 128 →
      (∀ y : ℝ, 1 / 128 ≤ ‖(c : ℂ) + (y : ℂ) * I + v‖) →
      Integrable (fun y : ℝ => zeroIntegrand g h N t v ((c : ℂ) + (y : ℂ) * I)) := by
    intro c hc hc' hfar
    have hcont : Continuous (fun y : ℝ => zeroIntegrand g h N t v ((c : ℂ) + (y : ℂ) * I)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hne : (c : ℂ) + (y : ℂ) * I ≠ -v := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        exact hc' (by linarith)
      exact (hdiff _ (by simpa using hc) hne).continuousAt.comp
        (f := fun y : ℝ => (c : ℂ) + (y : ℂ) * I) (by fun_prop)
    refine (Fourier.integrable_inv_one_add_abs_pow_three.const_mul B).mono'
        hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => hbd c hc y (hfar y))
  have hfar_re : ∀ c y : ℝ, 1 / 128 ≤ |c + 1 / 128| → 1 / 128 ≤ ‖(c : ℂ) + (y : ℂ) * I + v‖ := by
    intro c y hc
    refine hc.trans ?_
    have := Complex.abs_re_le_norm ((c : ℂ) + (y : ℂ) * I + v)
    simpa [hv] using this
  have hia := hline (-1 / 64) ⟨le_rfl, by norm_num⟩ (by norm_num)
    (fun y => hfar_re _ y (by norm_num [abs_of_neg]))
  have hib := hline (1 / 128) ⟨by norm_num, le_rfl⟩ (by norm_num)
    (fun y => hfar_re _ y (by norm_num [abs_of_pos]))
  have hh' : ∀ c ∈ Icc (-1 / 64 : ℝ) (1 / 128), ∀ y : ℝ, |v.im| + 1 ≤ |y| →
      ‖zeroIntegrand g h N t v ((c : ℂ) + (y : ℂ) * I)‖ ≤ B * ((1 + |y|) ^ 3)⁻¹ := by
    intro c hc y hy
    refine hbd c hc y ?_
    have him := Complex.abs_im_le_norm ((c : ℂ) + (y : ℂ) * I + v)
    have e : ((c : ℂ) + (y : ℂ) * I + v).im = y + v.im := by simp
    rw [e] at him
    have : |y| - |v.im| ≤ |y + v.im| := by
      have := abs_add_le (y + v.im) (-v.im)
      rw [add_neg_cancel_right, abs_neg] at this
      linarith
    linarith
  have key := ContourShift.integral_sub_integral_eq_of_simplePole (F := zeroIntegrand g h N t v)
    (a := -1 / 64) (b := 1 / 128) (p := -v) (A := zeroRegularPart g h N t v (-v))
    (by simp; linarith) (by simp; linarith) hdiff (zeroIntegrand_sub_pole_isBigO hRP g h hN t hv)
        hia hib hh'
  unfold verticalIntegral
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  rw [sub_eq_iff_eq_add] at key
  rw [key, mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul, add_comm]

/-! ### Mellin inversion and the interchange of sums and integrals -/

private lemma norm_densityWeight_le (N : ℕ) :
    ‖∏ p ∈ N.primeFactors, (1 - 1 / (p : ℂ))‖ ≤ 1 := by
  rw [norm_prod]
  calc ∏ p ∈ N.primeFactors, ‖1 - 1 / (p : ℂ)‖ ≤ ∏ _p ∈ N.primeFactors, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
    _ = 1 := by simp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : (1 - 1 / (p : ℂ)) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

/-- The coefficient `a(n₁, n₂)` of the zero-frequency sum, with the twist `n₁^{-it} n₂^{it}`. -/
private noncomputable def zeroCoeff (g h : HolomorphicNewform) (t : ℝ) (n : ℕ × ℕ) : ℂ :=
  open Classical in
  if 0 < n.1 ∧ 0 < n.2 ∧ IsSquare (n.1 * n.2) ∧ Nat.Coprime (n.1 * n.2) (badProduct g) then
    ((normalizedHeckeCoeff h n.1 : ℝ) : ℂ) * ((normalizedHeckeCoeff h n.2 : ℝ) : ℂ) *
      (n.1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * (n.2 : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * I)) *
      ∏ p ∈ (n.1 * n.2).primeFactors, (1 - 1 / (p : ℂ))
  else 0

private lemma norm_zeroCoeff_le (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (t : ℝ) (δ : ℝ)
    (n : ℕ × ℕ) :
    ‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-δ) * (n.2 : ℝ) ^ (-δ) ≤ SquarePair.pairMajorant δ n := by
  unfold zeroCoeff SquarePair.pairMajorant
  split_ifs with h1 h2
  · obtain ⟨hn1, hn2, -, -⟩ := h1
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1,
      Complex.norm_natCast_cpow_of_pos hn2]
    have e1 : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2) := by simp
    have e2 : (-((1 / 2 : ℂ) - (t : ℂ) * I)).re = -(1 / 2) := by simp
    rw [e1, e2]
    have hl1 := norm_normalizedHeckeCoeff_le_card_divisors hRP h n.1
    have hl2 := norm_normalizedHeckeCoeff_le_card_divisors hRP h n.2
    have hw := norm_densityWeight_le (n.1 * n.2)
    have hp1 : (0 : ℝ) < n.1 := by exact_mod_cast hn1
    have hp2 : (0 : ℝ) < n.2 := by exact_mod_cast hn2
    have k1 : (n.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (n.1 : ℝ) ^ (-δ) = (n.1 : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
      rw [← Real.rpow_add hp1]; ring_nf
    have k2 : (n.2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n.2 : ℝ) ^ (-δ) = (n.2 : ℝ) ^ (-(1 / 2 : ℝ) - δ) := by
      rw [← Real.rpow_add hp2]; ring_nf
    calc ‖((normalizedHeckeCoeff h n.1 : ℝ) : ℂ)‖ * ‖((normalizedHeckeCoeff h n.2 : ℝ) : ℂ)‖ *
          (n.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (n.2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ‖∏ p ∈ (n.1 * n.2).primeFactors, (1 - 1 / (p : ℂ))‖ * (n.1 : ℝ) ^ (-δ) * (n.2 : ℝ) ^ (-δ)
        ≤ (n.1.divisors.card : ℝ) * n.2.divisors.card * (n.1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (n.2 : ℝ) ^ (-(1 / 2 : ℝ)) * 1 * (n.1 : ℝ) ^ (-δ) * (n.2 : ℝ) ^ (-δ) := by gcongr
      _ = _ := by rw [← k1, ← k2]; ring
  all_goals first
    | exact absurd h1.2.2.1 ‹_›
    | (simp only [norm_zero, zero_mul]; positivity)

private lemma squarePairSeries_eq_tsum_zeroCoeff (g h : HolomorphicNewform) (t : ℝ) {u v : ℂ}
    (hu : 0 < u.re)
    (hv : 0 < v.re) :
    ∑' n : ℕ × ℕ, zeroCoeff g h t n * (n.1 : ℂ) ^ (-u) * (n.2 : ℂ) ^ (-v) =
      squarePairSeries g h (u + (t : ℂ) * I) (v - (t : ℂ) * I) := by
  rw [squarePairSeries, ite_eq_left ⟨by simpa using hu, by simpa using hv⟩]
  congr 1
  funext n
  unfold zeroCoeff
  split_ifs with h1
  · obtain ⟨hn1, hn2, -, -⟩ := h1
    have hc1 : (n.1 : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
    have hc2 : (n.2 : ℂ) ≠ 0 := by exact_mod_cast hn2.ne'
    have e1 : (n.1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * (n.1 : ℂ) ^ (-u) =
        (n.1 : ℂ) ^ (-(1 / 2 : ℂ) - (u + (t : ℂ) * I)) := by
      rw [← Complex.cpow_add _ _ hc1]; ring_nf
    have e2 : (n.2 : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * I)) * (n.2 : ℂ) ^ (-v) =
        (n.2 : ℂ) ^ (-(1 / 2 : ℂ) - (v - (t : ℂ) * I)) := by
      rw [← Complex.cpow_add _ _ hc2]; ring_nf
    rw [← e1, ← e2]
    ring
  · simp

/-- `|G(n/N)| ≤ (2N)^δ n^{-δ}`. -/
private lemma liCutoff_le_rpow {N : ℝ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 0 < n) :
    ‖((liCutoff ((n : ℝ) / N) : ℝ) : ℂ)‖ ≤ (2 * N) ^ δ * (n : ℝ) ^ (-δ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (liCutoff_nonneg _)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h2 : 2 ≤ (n : ℝ) / N
  · rw [liCutoff_eq_zero_of_ge h2]; positivity
  · push Not at h2
    have hle : (n : ℝ) ≤ 2 * N := by
      rw [div_lt_iff₀ hN] at h2; linarith
    calc liCutoff ((n : ℝ) / N) ≤ 1 := liCutoff_le_one _
      _ = (n : ℝ) ^ δ * (n : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
      _ ≤ (2 * N) ^ δ * (n : ℝ) ^ (-δ) := by gcongr

/-- Interchange of a series and a vertical integral. -/
private lemma verticalIntegral_tsum {ι : Type*} [Countable ι] (c : ℝ) (F : ι → ℂ → ℂ)
    (hint : ∀ n, Integrable (fun y : ℝ => F n ((c : ℂ) + (y : ℂ) * I)))
    (hs : Summable fun n => ∫ y : ℝ, ‖F n ((c : ℂ) + (y : ℂ) * I)‖) :
    ∑' n, verticalIntegral c (F n) = verticalIntegral c (fun z => ∑' n, F n z) := by
  unfold verticalIntegral
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hint hs]

private lemma verticalIntegral_const_mul (c : ℝ) (K : ℂ) (F : ℂ → ℂ) :
    verticalIntegral c (fun z => K * F z) = K * verticalIntegral c F := by
  unfold verticalIntegral
  rw [integral_const_mul]
  ring

/-- The inner Mellin inversion. -/
private lemma verticalIntegral_liCutoff_inversion {N : ℝ} (hN : 0 < N) (c : ℝ) {n : ℕ} (hn : 0 < n)
    (K : ℂ) :
    verticalIntegral c (fun u => zeroMellin u * (N : ℂ) ^ u * (K * (n : ℂ) ^ (-u))) =
      K * (liCutoff ((n : ℝ) / N) : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← liCutoff_mellin_inversion c (div_pos hn0 hN), ← verticalIntegral_const_mul]
  congr 1
  funext u
  rw [ofReal_div_cpow_neg hn0 hN]
  unfold zeroMellin
  push_cast
  ring

private lemma zeroMellin_line_integrable (c : ℝ) :
    Integrable (fun y : ℝ => zeroMellin ((c : ℂ) + (y : ℂ) * I)) :=
  liCutoff_mellin_verticalIntegrable c

private lemma zeroMellin_line_continuous (c : ℝ) :
    Continuous (fun y : ℝ => zeroMellin ((c : ℂ) + (y : ℂ) * I)) :=
  zeroMellin_differentiable.continuous.comp (by fun_prop)

private lemma norm_natCast_cpow_line {n : ℕ} (hn : 0 < n) (c y : ℝ) :
    ‖(n : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))‖ = (n : ℝ) ^ (-c) := by
  rw [Complex.norm_natCast_cpow_of_pos hn]; simp

private lemma norm_ofReal_cpow_line {N : ℝ} (hN : 0 < N) (c y : ℝ) :
    ‖(N : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)‖ = N ^ c := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]; simp

/-- **The Mellin representation of the zero-frequency sum.** -/
private lemma zeroSum_eq_verticalIntegral (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    {N : ℝ} (hN : 0 < N)
    (t : ℝ) :
    ∑' n : ℕ × ℕ, zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) *
        (liCutoff ((n.2 : ℝ) / N) : ℂ) =
      verticalIntegral (1 / 128) (fun v => zeroMellin v * (N : ℂ) ^ v *
        verticalIntegral (1 / 128) (fun u => zeroMellin u * (N : ℂ) ^ u *
          squarePairSeries g h (u + (t : ℂ) * I) (v - (t : ℂ) * I))) := by
  set η : ℝ := 1 / 128 with hη
  have hη0 : (0 : ℝ) < η := by norm_num
  set m := SquarePair.pairMajorant η
  have hm := SquarePair.squarePair_majorant_summable hη0
  set IM : ℝ := ∫ y : ℝ, ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ with hIM
  -- the inner terms
  set Fi : ℕ × ℕ → ℂ → ℂ → ℂ := fun n v u =>
    zeroMellin u * (N : ℂ) ^ u * (zeroCoeff g h t n * (n.1 : ℂ) ^ (-u) * (n.2 : ℂ) ^ (-v)) with hFi
  have hFi_eval : ∀ n v, verticalIntegral η (Fi n v) =
      zeroCoeff g h t n * (n.2 : ℂ) ^ (-v) * (liCutoff ((n.1 : ℝ) / N) : ℂ) := by
    intro n v
    by_cases hn : zeroCoeff g h t n = 0
    · have : Fi n v = fun _ => 0 := by funext u; simp [hFi, hn]
      rw [this, hn]; simp [verticalIntegral]
    · have hn1 : 0 < n.1 := by
        by_contra h0; apply hn; unfold zeroCoeff; rw [ite_eq_right (fun hc => h0 hc.1)]
      have e : Fi n v = fun u => zeroMellin u * (N : ℂ) ^ u *
          ((zeroCoeff g h t n * (n.2 : ℂ) ^ (-v)) * (n.1 : ℂ) ^ (-u)) := by
        funext u; simp only [hFi]; ring
      rw [e, verticalIntegral_liCutoff_inversion hN η hn1]
  -- the outer terms
  set Fo : ℕ × ℕ → ℂ → ℂ := fun n v => zeroMellin v * (N : ℂ) ^ v * verticalIntegral η (Fi n v)
    with hFo
  have hFo_eval : ∀ n, verticalIntegral η (Fo n) =
      zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) * (liCutoff ((n.2 : ℝ) / N) : ℂ) := by
    intro n
    by_cases hn : zeroCoeff g h t n = 0
    · have : Fo n = fun _ => 0 := by funext v; simp [hFo, hFi_eval, hn]
      rw [this, hn]; simp [verticalIntegral]
    · have hn2 : 0 < n.2 := by
        by_contra h0; apply hn; unfold zeroCoeff; rw [ite_eq_right (fun hc => h0 hc.2.1)]
      have e : Fo n = fun v => zeroMellin v * (N : ℂ) ^ v *
          ((zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ)) * (n.2 : ℂ) ^ (-v)) := by
        funext v; simp only [hFo, hFi_eval]; ring
      rw [e, verticalIntegral_liCutoff_inversion hN η hn2]
  -- the norm bounds on the line
  have hFi_norm : ∀ (n : ℕ × ℕ) (v : ℂ) (y : ℝ), ‖Fi n v ((η : ℂ) + (y : ℂ) * I)‖ ≤
      ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η * (‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η)) *
        ‖(n.2 : ℂ) ^ (-v)‖ := by
    intro n v y
    simp only [hFi]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ofReal_cpow_line hN]
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
      simp [this]
    · rw [norm_natCast_cpow_line h0]; ring_nf; exact le_rfl
  -- the inner interchange, for `Re v = η`
  have hinner : ∀ v : ℂ, v.re = η → ∑' n, verticalIntegral η (Fi n v) =
      verticalIntegral η (fun u => zeroMellin u * (N : ℂ) ^ u *
        squarePairSeries g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)) := by
    intro v hv
    have hv2 : ∀ n : ℕ × ℕ, ‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η) * ‖(n.2 : ℂ) ^ (-v)‖ ≤ m n := by
      intro n
      rcases Nat.eq_zero_or_pos n.2 with h0 | h0
      · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
        simp only [this, norm_zero, zero_mul]
        exact SquarePair.pairMajorant_nonneg η n
      · rw [Complex.norm_natCast_cpow_of_pos h0, Complex.neg_re, hv]
        exact norm_zeroCoeff_le hRP g h t η n
    rw [verticalIntegral_tsum η (Fi · v)]
    · refine verticalIntegral_congr (α := η) fun y => ?_
      simp only [hFi]
      rw [← squarePairSeries_eq_tsum_zeroCoeff g h t (u := (η : ℂ) + (y : ℂ) * I) (v := v)
          (by simp [hη]) (by rw [hv]; norm_num),
        ← tsum_mul_left]
    · intro n
      have hcont : Continuous (fun y : ℝ => Fi n v ((η : ℂ) + (y : ℂ) * I)) := by
        simp only [hFi]
        rcases Nat.eq_zero_or_pos n.1 with h0 | h0
        · have : zeroCoeff g h t n = 0 :=
            by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
          simp only [this, zero_mul, mul_zero]; exact continuous_const
        · have hc1 : (n.1 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
          have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
          refine ((zeroMellin_line_continuous η).mul ?_).mul (((continuous_const).mul ?_).mul
            continuous_const)
          · exact Continuous.const_cpow (by fun_prop) (Or.inl hN0)
          · exact Continuous.const_cpow (by fun_prop) (Or.inl hc1)
      refine (((zeroMellin_line_integrable η).norm.mul_const
          (N ^ η * (‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η)) *
        ‖(n.2 : ℂ) ^ (-v)‖))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      refine (hFi_norm n v y).trans (le_of_eq ?_)
      ring
    · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hm.mul_left (IM * N ^ η))
      calc ∫ y : ℝ, ‖Fi n v ((η : ℂ) + (y : ℂ) * I)‖
          ≤ ∫ y : ℝ, ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * (N ^ η * m n) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((zeroMellin_line_integrable η).norm.mul_const _) (Eventually.of_forall fun y => ?_)
            refine (hFi_norm n v y).trans ?_
            have := hv2 n
            calc ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η *
                (‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η)) *
                  ‖(n.2 : ℂ) ^ (-v)‖
                = ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η *
                  (‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η) * ‖(n.2 : ℂ) ^ (-v)‖) := by ring
              _ ≤ ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η * m n := by gcongr
              _ = _ := by ring
        _ = IM * N ^ η * m n := by rw [integral_mul_const]; ring
  -- the outer interchange
  have hsum : ∑' n : ℕ × ℕ, zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) *
      (liCutoff ((n.2 : ℝ) / N) : ℂ) = ∑' n, verticalIntegral η (Fo n) := by
    congr 1; funext n; rw [hFo_eval]
  rw [hsum, verticalIntegral_tsum η Fo]
  · refine verticalIntegral_congr (α := η) fun y => ?_
    simp only [hFo]
    rw [tsum_mul_left, hinner _ (by simp [hη])]
  · intro n
    have e : (fun y : ℝ => Fo n ((η : ℂ) + (y : ℂ) * I)) = fun y : ℝ =>
        zeroMellin ((η : ℂ) + (y : ℂ) * I) * (N : ℂ) ^ ((η : ℂ) + (y : ℂ) * I) *
          (zeroCoeff g h t n * (n.2 : ℂ) ^ (-((η : ℂ) + (y : ℂ) * I)) *
            (liCutoff ((n.1 : ℝ) / N) : ℂ)) := by
      funext y; simp only [hFo, hFi_eval]
    rw [e]
    rcases Nat.eq_zero_or_pos n.2 with h0 | h0
    · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
      simp only [this, zero_mul, mul_zero]; exact integrable_zero _ _ _
    · have hc2 : (n.2 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hcont : Continuous (fun y : ℝ => zeroMellin ((η : ℂ) + (y : ℂ) * I) *
          (N : ℂ) ^ ((η : ℂ) + (y : ℂ) * I) *
          (zeroCoeff g h t n * (n.2 : ℂ) ^ (-((η : ℂ) + (y : ℂ) * I)) *
            (liCutoff ((n.1 : ℝ) / N) : ℂ))) := by
        refine ((zeroMellin_line_continuous η).mul ?_).mul ((continuous_const.mul ?_).mul
          continuous_const)
        · exact Continuous.const_cpow (by fun_prop) (Or.inl hN0)
        · exact Continuous.const_cpow (by fun_prop) (Or.inl hc2)
      refine ((zeroMellin_line_integrable η).norm.mul_const (N ^ η * (‖zeroCoeff g h t n‖ *
        (n.2 : ℝ) ^ (-η) * ‖(liCutoff ((n.1 : ℝ) / N) : ℂ)‖))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun y => le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ofReal_cpow_line hN,
        norm_natCast_cpow_line h0]
      ring
  · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (hm.mul_left (IM * N ^ η * (2 * N) ^ η))
    have hb : ∀ y : ℝ, ‖Fo n ((η : ℂ) + (y : ℂ) * I)‖ ≤
        ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * (N ^ η * (2 * N) ^ η * m n) := by
      intro y
      simp only [hFo, hFi_eval]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ofReal_cpow_line hN]
      rcases Nat.eq_zero_or_pos n.2 with h0 | h0
      · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
        simp only [this, norm_zero, zero_mul, mul_zero]
        have := SquarePair.pairMajorant_nonneg η n
        positivity
      rcases Nat.eq_zero_or_pos n.1 with h1 | h1
      · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
        simp only [this, norm_zero, zero_mul, mul_zero]
        have := SquarePair.pairMajorant_nonneg η n
        positivity
      rw [norm_natCast_cpow_line h0]
      have hG := liCutoff_le_rpow hN hη0.le h1
      have hA := norm_zeroCoeff_le hRP g h t η n
      calc ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η * (‖zeroCoeff g h t n‖ * (n.2 : ℝ) ^ (-η) *
            ‖(liCutoff ((n.1 : ℝ) / N) : ℂ)‖)
          ≤ ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * N ^ η * (‖zeroCoeff g h t n‖ * (n.2 : ℝ) ^ (-η) *
            ((2 * N) ^ η * (n.1 : ℝ) ^ (-η))) := by gcongr
        _ = ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * (N ^ η * (2 * N) ^ η *
            (‖zeroCoeff g h t n‖ * (n.1 : ℝ) ^ (-η) * (n.2 : ℝ) ^ (-η))) := by ring
        _ ≤ _ := by gcongr
    calc ∫ y : ℝ, ‖Fo n ((η : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ, ‖zeroMellin ((η : ℂ) + (y : ℂ) * I)‖ * (N ^ η * (2 * N) ^ η * m n) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((zeroMellin_line_integrable η).norm.mul_const _) (Eventually.of_forall hb)
      _ = IM * N ^ η * (2 * N) ^ η * m n := by rw [integral_mul_const]; ring

/-! ### Assembly -/

private lemma norm_verticalIntegral_le (c : ℝ) {F : ℂ → ℂ} {G : ℝ → ℝ} (hG : Integrable G)
    (hF : ∀ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * I)‖ ≤ G y) :
    ‖verticalIntegral c F‖ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, G y := by
  unfold verticalIntegral
  rw [norm_mul]
  have h1 : ‖(1 / (2 * (Real.pi : ℂ)))‖ = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [h1]
  gcongr
  exact norm_integral_le_of_norm_le hG (Eventually.of_forall hF)

/-- The finite zero-frequency sum is the series of `a(n) G(n₁/N) G(n₂/N)`. -/
private lemma zeroSum_eq_tsum (g h : HolomorphicNewform) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    (∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, ∑ n₂ ∈ Finset.Icc 1 ⌊2 * N⌋₊,
      open Classical in
      if Nat.Coprime (n₁ * n₂) (badProduct g) ∧ IsSquare (n₁ * n₂) then
        liPairCoefficient h N t n₁ n₂ * ∏ p ∈ (n₁ * n₂).primeFactors, (1 - 1 / (p : ℂ))
      else 0) =
      ∑' n : ℕ × ℕ, zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) *
        (liCutoff ((n.2 : ℝ) / N) : ℂ) := by
  have hG0 : ∀ n : ℕ, ⌊2 * N⌋₊ < n → liCutoff ((n : ℝ) / N) = 0 := by
    intro n hn
    apply liCutoff_eq_zero_of_ge
    have h1 : 2 * N < n := by
      have := Nat.lt_floor_add_one (2 * N)
      have h2 : ((⌊2 * N⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    rw [le_div_iff₀ hN]; linarith
  rw [← Finset.sum_product' (s := Finset.Icc 1 ⌊2 * N⌋₊) (t := Finset.Icc 1 ⌊2 * N⌋₊)
    (f := fun n₁ n₂ => open Classical in
      if Nat.Coprime (n₁ * n₂) (badProduct g) ∧ IsSquare (n₁ * n₂) then
        liPairCoefficient h N t n₁ n₂ * ∏ p ∈ (n₁ * n₂).primeFactors, (1 - 1 / (p : ℂ))
      else 0)]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊2 * N⌋₊ ×ˢ Finset.Icc 1 ⌊2 * N⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
    have hn1 : 0 < n.1 := by omega
    have hn2 : 0 < n.2 := by omega
    unfold zeroCoeff liPairCoefficient
    by_cases hc : Nat.Coprime (n.1 * n.2) (badProduct g) ∧ IsSquare (n.1 * n.2)
    · rw [ite_eq_left hc, ite_eq_left ⟨hn1, hn2, hc.2, hc.1⟩, Complex.cpow_neg, Complex.cpow_neg]
      field_simp
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.2.2.2, h'.2.2.1⟩), zero_mul, zero_mul]
  · intro n hn
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
    by_cases h1 : n.1 = 0
    · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
      simp [this]
    by_cases h2 : n.2 = 0
    · have : zeroCoeff g h t n = 0 := by unfold zeroCoeff; rw [ite_eq_right (fun hc => by omega)]
      simp [this]
    by_cases h3 : ⌊2 * N⌋₊ < n.1
    · simp [hG0 n.1 h3]
    have h4 : ⌊2 * N⌋₊ < n.2 := by omega
    simp [hG0 n.2 h4]

/-- **The bound for a single member of the orbit.** -/
private lemma liZeroTerm_bound_one (hRP : RamanujanPetersson) (g h : HolomorphicNewform)
    (hh : h ∈ fixedTwistOrbit g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X N t : ℝ, 1 ≤ X → 1 ≤ N →
      ‖liZeroTerm g h X N t‖ ≤ C * X * (1 + |t|) ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := norm_zeroIntegrand_le hRP g h hh
  obtain ⟨KR, hKR0, hKR⟩ := norm_squarePairResidue_le hRP g h hh
  obtain ⟨CM, hCM0, hCM⟩ := liCutoff_mellin_vertical_decay (-1) 1 6
  set C3 : ℝ := ∫ y : ℝ, ((1 + |y|) ^ 3)⁻¹ with hC3
  have hC30 : 0 ≤ C3 := integral_nonneg fun y => by positivity
  set cF : ℂ := arithmeticFourier (fun x => (liMajorant x : ℂ)) 0
  set B : ℝ := CM * ((2 * Real.pi)⁻¹ * (K * C3) + CM * KR * 2 ^ (badPrimes g).card) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨‖cF‖ * ((2 * Real.pi)⁻¹ * (B * C3)), by positivity, ?_⟩
  intro X N t hX hN
  have hN0 : 0 < N := by linarith
  set η : ℝ := 1 / 128 with hη
  have ht1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  -- the Mellin representation and the shift
  have hrep := zeroSum_eq_verticalIntegral hRP g h hN0 t
  have hS : ∀ v : ℂ, v.re = η →
      verticalIntegral η (fun u => zeroMellin u * (N : ℂ) ^ u *
        squarePairSeries g h (u + (t : ℂ) * I) (v - (t : ℂ) * I)) =
        verticalIntegral (-1 / 64) (zeroIntegrand g h N t v) + zeroRegularPart g h N t v (-v) := by
    intro v hv
    rw [← zeroIntegrand_shift hRP g h hh hN0 t hv]
    refine verticalIntegral_congr (α := η) fun y => ?_
    unfold zeroIntegrand
    rw [squarePairSeries_eq_squarePairContinuation hRP g h _ _ (by simp [hη]) (by simp [hv, hη])]
  -- bound on the line `Re v = η`
  have hW : ∀ y2 : ℝ, ‖zeroMellin ((η : ℂ) + (y2 : ℂ) * I) * (N : ℂ) ^ ((η : ℂ) + (y2 : ℂ) * I) *
      verticalIntegral η (fun u => zeroMellin u * (N : ℂ) ^ u *
        squarePairSeries g h (u + (t : ℂ) * I) ((η : ℂ) + (y2 : ℂ) * I - (t : ℂ) * I))‖ ≤
      B * (1 + |t|) ^ (1 / 4 : ℝ) * ((1 + |y2|) ^ 3)⁻¹ := by
    intro y2
    set v : ℂ := (η : ℂ) + (y2 : ℂ) * I with hvdef
    have hv : v.re = η := by simp [hvdef]
    have hvim : v.im = y2 := by simp [hvdef]
    rw [hS v hv, norm_mul, norm_mul, norm_ofReal_cpow_line hN0]
    have hy1 : (1 : ℝ) ≤ 1 + |y2| := by linarith [abs_nonneg y2]
    -- the shifted integral
    have hI : ‖verticalIntegral (-1 / 64) (zeroIntegrand g h N t v)‖ ≤
        (2 * Real.pi)⁻¹ * (K * N ^ (-1 / 64 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y2|) ^ 3 *
            C3) := by
      have := norm_verticalIntegral_le (-1 / 64) (F := zeroIntegrand g h N t v)
        (G := fun y => K * N ^ (-1 / 64 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y2|) ^ 3 *
          ((1 + |y|) ^ 3)⁻¹) (Fourier.integrable_inv_one_add_abs_pow_three.const_mul _)
              (fun y => ?_)
      · refine this.trans (le_of_eq ?_)
        rw [integral_const_mul]
      · have hb := hK N hN0 t v hv (-1 / 64) ⟨le_rfl, by norm_num⟩ y (by
          refine le_trans ?_ (Complex.abs_re_le_norm _)
          simp [hv, hη]; norm_num [abs_of_neg])
        rw [hvim] at hb
        push_cast at hb ⊢
        exact hb
    -- the residue
    have hR : ‖zeroRegularPart g h N t v (-v)‖ ≤
        CM / (1 + |y2|) ^ 6 * N ^ (-η) * (KR * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y2|) ^ 2) *
          2 ^ (badPrimes g).card := by
      unfold zeroRegularPart
      rw [norm_mul, norm_mul, norm_mul]
      have hM := hCM (-η) ⟨by norm_num [hη], by norm_num [hη]⟩ (-y2)
      have e1 : (((-η : ℝ) : ℂ) + ((-y2 : ℝ) : ℂ) * I) = -v := by simp [hvdef]; ring
      rw [e1, abs_neg] at hM
      have hNv : ‖(N : ℂ) ^ (-v)‖ = N ^ (-η) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hN0]; simp [hv]
      have hP : ‖∏ p ∈ badPrimes g, (1 - (p : ℂ) ^ (-(1 + -v + v)))‖ ≤ 2 ^ (badPrimes g).card :=
        norm_prod_one_sub_prime_cpow_le g (by simp)
      have hL := hKR t v hv
      rw [hvim] at hL
      rw [hNv]
      gcongr
      exact hM
    -- combine
    have hNη : N ^ η * N ^ (-1 / 64 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num [hη])
    have hNη' : N ^ η * N ^ (-η) = 1 := by
      rw [← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero]
    have hM : ‖zeroMellin v‖ ≤ CM / (1 + |y2|) ^ 6 := hCM η ⟨by norm_num [hη], by norm_num [hη]⟩ y2
    have hpos : (0 : ℝ) < 1 + |y2| := by linarith
    have hq1 : (1 + |y2|) ^ 3 / (1 + |y2|) ^ 6 = ((1 + |y2|) ^ 3)⁻¹ := by
      rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, div_mul_cancel_left₀ (by positivity)]
    have hq2 : (1 + |y2|) ^ 2 / ((1 + |y2|) ^ 6 * (1 + |y2|) ^ 6) ≤ ((1 + |y2|) ^ 3)⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add,
        ← pow_add]
      exact pow_le_pow_right₀ hy1 (by norm_num)
    calc ‖zeroMellin v‖ * N ^ η * ‖verticalIntegral (-1 / 64) (zeroIntegrand g h N t v) +
        zeroRegularPart g h N t v (-v)‖
        ≤ CM / (1 + |y2|) ^ 6 * N ^ η *
          ((2 * Real.pi)⁻¹ *
              (K * N ^ (-1 / 64 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y2|) ^ 3 * C3) +
            CM / (1 + |y2|) ^ 6 * N ^ (-η) * (KR * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |y2|) ^ 2) *
              2 ^ (badPrimes g).card) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hI hR)
      _ = CM * ((2 * Real.pi)⁻¹ * (K * C3) * (N ^ η * N ^ (-1 / 64 : ℝ)) *
            ((1 + |y2|) ^ 3 / (1 + |y2|) ^ 6) + CM * KR * 2 ^ (badPrimes g).card *
            (N ^ η * N ^ (-η)) * ((1 + |y2|) ^ 2 / ((1 + |y2|) ^ 6 * (1 + |y2|) ^ 6))) *
            (1 + |t|) ^ (1 / 4 : ℝ) := by
          field_simp
      _ ≤ CM * ((2 * Real.pi)⁻¹ * (K * C3) * 1 * ((1 + |y2|) ^ 3)⁻¹ +
            CM * KR * 2 ^ (badPrimes g).card * 1 * ((1 + |y2|) ^ 3)⁻¹) *
            (1 + |t|) ^ (1 / 4 : ℝ) := by
          rw [hNη', hq1]
          gcongr
      _ = B * (1 + |t|) ^ (1 / 4 : ℝ) * ((1 + |y2|) ^ 3)⁻¹ := by rw [hB]; ring
  -- the bound for the whole sum
  have hsum : ‖∑' n : ℕ × ℕ, zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) *
      (liCutoff ((n.2 : ℝ) / N) : ℂ)‖ ≤ (2 * Real.pi)⁻¹ * (B * C3) * (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [hrep]
    refine (norm_verticalIntegral_le η (G := fun y => B * (1 + |t|) ^ (1 / 4 : ℝ) *
      ((1 + |y|) ^ 3)⁻¹) (Fourier.integrable_inv_one_add_abs_pow_three.const_mul _) hW).trans
          (le_of_eq ?_)
    rw [integral_const_mul]
    ring
  unfold liZeroTerm
  rw [zeroSum_eq_tsum g h hN0 t, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < X)]
  calc X * ‖cF‖ * ‖∑' n : ℕ × ℕ, zeroCoeff g h t n * (liCutoff ((n.1 : ℝ) / N) : ℂ) *
        (liCutoff ((n.2 : ℝ) / N) : ℂ)‖
      ≤ X * ‖cF‖ * ((2 * Real.pi)⁻¹ * (B * C3) * (1 + |t|) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The zero-frequency bound, uniform over the finite orbit. -/
theorem liZeroTerm_norm_le (hRP : RamanujanPetersson) (g : HolomorphicNewform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ fixedTwistOrbit g, ∀ X N t : ℝ, 1 ≤ X → 1 ≤ N →
      ‖liZeroTerm g h X N t‖ ≤ C * X * (1 + |t|) ^ (1 / 4 : ℝ) := by
  have hone := fun h (hh : h ∈ fixedTwistOrbit g) => liZeroTerm_bound_one hRP g h hh
  choose! C hC0 hb using hone
  refine ⟨∑ h ∈ fixedTwistOrbit g, C h, Finset.sum_nonneg fun h hh => hC0 h hh, ?_⟩
  intro h hh X N t hX hN
  refine (hb h hh X N t hX hN).trans ?_
  have hle : C h ≤ ∑ h ∈ fixedTwistOrbit g, C h :=
    Finset.single_le_sum (fun h hh => hC0 h hh) hh
  have hX0 : 0 ≤ X := by linarith
  gcongr

end AnalyticRankExpDecay
