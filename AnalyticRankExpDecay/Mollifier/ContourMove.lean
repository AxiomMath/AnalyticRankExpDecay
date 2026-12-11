module

public import AnalyticRankExpDecay.Mollifier.Defs

import PrimeNumberTheoremAnd.MediumPNT

import AnalyticRankExpDecay.Analysis.Real.Inequalities
import AnalyticRankExpDecay.Mollifier.Expectations
import AnalyticRankExpDecay.Mollifier.LegsContinuation
import AnalyticRankExpDecay.Mollifier.ShellMellinDecay
import AnalyticRankExpDecay.Mollifier.SquarePart
import AnalyticRankExpDecay.Mollifier.TwistGrowth
import AnalyticRankExpDecay.SecondMoment.Li.Cutoff
import AnalyticRankExpDecay.SecondMoment.Li.DualKernel

/-!
# Moving the outer line of the transfer Mellin expression

The transfer Mellin expression `𝓘_σ(D,U,N,H₀,R; w,H₁,H₂,F)` is a finite sum of triple vertical
integrals, with the outer variable `s` on the line `Re s = σ`, of products of the Mellin
transforms of the numerator weights `H₁`, `H̄₂`, the shell kernel `W^ε_{F,R,α}` and the
continued squarefree legs series. We move the outer line from `Re s = 1` to
`Re s = -1/2 + ε`: every factor is holomorphic in the strip, and the integrand decays fast
enough in the heights (the Mellin transforms of the weights and the shell kernel decay like
`(1+|t|)^{-12}`, the legs continuation grows polynomially) for the horizontal segments to vanish.

## Main results

* `transferMellinExpression_one_eq_shift`: `𝓘₁ = 𝓘_{-1/2+ε}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, §5.3, Lemma 5.5 and its proof.
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Set MeasureTheory Filter

open scoped Topology Interval

/-! ### Holomorphy of the Mellin factors -/

/-- The Mellin transform of a function continuous on `(0, ∞)` and supported in a compact
`[a, b] ⊂ (0, ∞)` is entire. -/
private theorem differentiable_mellinTransform_of_support {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Ioi 0)) (hs : ∀ x, x ∉ Icc a b → f x = 0) :
    Differentiable ℂ (mellinTransform f) := by
  have he : mellinTransform f = mellin f := by
    funext z
    simp only [mellinTransform, mellin, smul_eq_mul, mul_comm]
  intro z
  rw [he]
  have htop : f =O[atTop] fun x : ℝ => x ^ (-(z.re + 1)) := by
    have h0 : f =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop b] with x hx
      exact hs x (fun h => by linarith [h.2])
    exact h0.trans_isBigO (Asymptotics.isBigO_zero _ _)
  have hbot : f =O[𝓝[>] 0] fun x : ℝ => x ^ (-(z.re - 1)) := by
    have h0 : f =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT ha] with x hx
      exact hs x (fun h => by linarith [h.1, hx.2])
    exact h0.trans_isBigO (Asymptotics.isBigO_zero _ _)
  exact mellin_differentiableAt_of_isBigO_rpow (hf.locallyIntegrableOn measurableSet_Ioi) htop
    (by linarith) hbot (by linarith)

private theorem continuous_quadraticPoissonTransform {F : ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) : Continuous (quadraticPoissonTransform F) := by
  unfold quadraticPoissonTransform
  apply continuous_of_dominated (bound := fun t => 2 * ‖F t‖)
  · intro y
    exact (Continuous.mul (by fun_prop) hF).aestronglyMeasurable
  · intro y
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * t * y))
    have h2 := abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * t * y))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · exact ((hF.integrable_of_hasCompactSupport hFc).norm).const_mul 2
  · filter_upwards with t
    fun_prop

private theorem continuous_arithmeticFourierShell {F : ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (R : ℝ) : Continuous (arithmeticFourierShell F R) := by
  have hP := continuous_quadraticPoissonTransform hF hFc
  have hc : Continuous arithmeticShellCutoff := by
    unfold arithmeticShellCutoff
    exact Real.smoothTransition.continuous.comp (continuous_const.sub continuous_abs)
  unfold arithmeticFourierShell
  split_ifs
  · exact (Complex.continuous_ofReal.comp hc).mul hP
  · exact (Complex.continuous_ofReal.comp ((hc.comp (continuous_id.div_const R)).sub
      (hc.comp ((continuous_const.mul continuous_id).div_const R)))).mul hP

private theorem differentiable_shellMellinKernel {F : ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (R α : ℝ) (ε : ℤ) :
    Differentiable ℂ (shellMellinKernel F R α ε) := by
  unfold shellMellinKernel
  apply differentiable_mellinTransform_of_support (a := 3 / 4) (b := 2) (by norm_num)
  · intro x hx
    have hx0 : x ≠ 0 := (ne_of_gt hx)
    have hli : Continuous liCutoff := by
      unfold liCutoff
      exact (Real.smoothTransition.continuous.comp (by fun_prop)).mul
        (continuous_const.sub (Real.smoothTransition.continuous.comp (by fun_prop)))
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul (Complex.continuous_ofReal.comp hli).continuousAt
    exact (continuous_arithmeticFourierShell hF hFc R).continuousAt.comp
      (continuousAt_const.div continuousAt_id hx0)
  · intro x hx
    simp [liCutoff_eq_zero_of_notMem hx]

private theorem differentiable_mellinTransform_numerator {H : ℝ → ℂ} {N : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hs : ∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) (2 * N) → H x = 0) :
    Differentiable ℂ (mellinTransform H) :=
  differentiable_mellinTransform_of_support (by norm_num) hH.continuous.continuousOn hs

private theorem differentiable_mellinTransform_conj {H : ℝ → ℂ} {N : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hs : ∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) (2 * N) → H x = 0) :
    Differentiable ℂ (mellinTransform (fun x => (starRingEnd ℂ) (H x))) :=
  differentiable_mellinTransform_of_support (a := 1 / 2) (b := 2 * N) (by norm_num)
    (Complex.continuous_conj.comp hH.continuous).continuousOn
    (fun x hx => by simp [hs x hx])

/-! ### Moving the outer line of a triple vertical integral -/

private theorem integrable_one_add_abs_sq_inv :
    Integrable (fun u : ℝ => ((1 + |u|) ^ (2 : ℕ))⁻¹) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  convert h using 1
  funext u
  norm_num

/-- Fubini for the three heights: the outer height can be integrated last. -/
private theorem triple_integral_swap {g : ℝ → ℝ → ℝ → ℂ} {K : ℝ}
    (hcont : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hbound : ∀ v y₁ y₂ : ℝ, ‖g v y₁ y₂‖ ≤
      K * ((1 + |v|) ^ (3 : ℕ))⁻¹ * ((1 + |y₁|) ^ (2 : ℕ))⁻¹ * ((1 + |y₂|) ^ (2 : ℕ))⁻¹) :
    ∫ v : ℝ, ∫ y₁ : ℝ, ∫ y₂ : ℝ, g v y₁ y₂ = ∫ y₁ : ℝ, ∫ y₂ : ℝ, ∫ v : ℝ, g v y₁ y₂ := by
  set m2 : ℝ → ℝ := fun u => ((1 + |u|) ^ (2 : ℕ))⁻¹ with hm2def
  set m3 : ℝ → ℝ := fun u => ((1 + |u|) ^ (3 : ℕ))⁻¹ with hm3def
  have hm2 : Integrable m2 := integrable_one_add_abs_sq_inv
  have hm3 : Integrable m3 := integrable_inv_one_add_abs_pow (n := 3) (by norm_num)
  have hm20 : ∀ u, 0 ≤ m2 u := fun u => by positivity
  have hm30 : ∀ u, 0 ≤ m3 u := fun u => by positivity
  set I₂ : ℝ := ∫ u, m2 u with hI₂
  -- Swap `v` and `y₁` for the function `∫ y₂, g`
  have hf1 : Integrable (Function.uncurry fun (v y₁ : ℝ) => ∫ y₂ : ℝ, g v y₁ y₂)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (v y₁ : ℝ) => ∫ y₂ : ℝ, g v y₁ y₂)
        (volume.prod volume) := by
      have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2) :=
        hcont.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop)
      exact (hc.aestronglyMeasurable (μ := (volume.prod volume).prod volume)).integral_prod_right'
    have hmaj : Integrable (fun p : ℝ × ℝ => (K * I₂) * (m3 p.1 * m2 p.2)) (volume.prod volume) :=
      (hm3.mul_prod hm2).const_mul _
    refine hmaj.mono' hmeas (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    have hb : ∀ y₂, ‖g p.1 p.2 y₂‖ ≤ (K * m3 p.1 * m2 p.2) * m2 y₂ := fun y₂ => hbound _ _ _
    calc ‖∫ y₂ : ℝ, g p.1 p.2 y₂‖ ≤ ∫ y₂ : ℝ, (K * m3 p.1 * m2 p.2) * m2 y₂ :=
          norm_integral_le_of_norm_le (hm2.const_mul _) (Eventually.of_forall hb)
      _ = (K * I₂) * (m3 p.1 * m2 p.2) := by
          rw [integral_const_mul, hI₂]
          ring
  rw [integral_integral_swap hf1]
  congr 1
  funext y₁
  -- Swap `v` and `y₂` for fixed `y₁`
  have hf2 : Integrable (Function.uncurry fun (v y₂ : ℝ) => g v y₁ y₂) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry fun (v y₂ : ℝ) => g v y₁ y₂) :=
      hcont.comp (f := fun p : ℝ × ℝ => (p.1, y₁, p.2)) (by fun_prop)
    have hmaj : Integrable (fun p : ℝ × ℝ => (K * m2 y₁) * (m3 p.1 * m2 p.2))
        (volume.prod volume) := (hm3.mul_prod hm2).const_mul _
    refine hmaj.mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    have := hbound p.1 y₁ p.2
    calc ‖g p.1 y₁ p.2‖ ≤ K * m3 p.1 * m2 y₁ * m2 p.2 := this
      _ = (K * m2 y₁) * (m3 p.1 * m2 p.2) := by ring
  exact integral_integral_swap hf2

/-- The triple vertical integral of `G(s, w₁, w₂)` (outer line `Re s = σ`, inner lines
`Re wᵢ = c₀`) does not depend on `σ ∈ [a, b]` when `G` is holomorphic in `s` on the strip,
continuous
on the lines and dominated by a product of integrable height weights. -/
private theorem triple_verticalIntegral_eq {G : ℂ → ℂ → ℂ → ℂ} {a b c₀ K : ℝ} (hab : a ≤ b)
    (hcont : ∀ σ ∈ Icc a b, Continuous (fun p : ℝ × ℝ × ℝ =>
      G ((σ : ℂ) + p.1 * Complex.I) ((c₀ : ℂ) + p.2.1 * Complex.I) ((c₀ : ℂ) + p.2.2 * Complex.I)))
    (hdiff : ∀ y₁ y₂ : ℝ, ∀ s : ℂ, s.re ∈ Icc a b →
      DifferentiableAt ℂ (fun s => G s ((c₀ : ℂ) + y₁ * Complex.I) ((c₀ : ℂ) + y₂ * Complex.I)) s)
    (hbound : ∀ σ ∈ Icc a b, ∀ v y₁ y₂ : ℝ,
      ‖G ((σ : ℂ) + v * Complex.I) ((c₀ : ℂ) + y₁ * Complex.I) ((c₀ : ℂ) + y₂ * Complex.I)‖ ≤
        K * ((1 + |v|) ^ (3 : ℕ))⁻¹ * ((1 + |y₁|) ^ (2 : ℕ))⁻¹ * ((1 + |y₂|) ^ (2 : ℕ))⁻¹) :
    verticalIntegral a (fun s => verticalIntegral c₀ (fun w₁ =>
        verticalIntegral c₀ (fun w₂ => G s w₁ w₂))) =
      verticalIntegral b (fun s => verticalIntegral c₀ (fun w₁ =>
        verticalIntegral c₀ (fun w₂ => G s w₁ w₂))) := by
  set c : ℂ := 1 / (2 * (Real.pi : ℂ)) with hc
  have hkey : ∀ σ ∈ Icc a b, verticalIntegral σ (fun s => verticalIntegral c₀ (fun w₁ =>
        verticalIntegral c₀ (fun w₂ => G s w₁ w₂))) =
      c * c * ∫ y₁ : ℝ, ∫ y₂ : ℝ, verticalIntegral σ (fun s =>
        G s ((c₀ : ℂ) + y₁ * Complex.I) ((c₀ : ℂ) + y₂ * Complex.I)) := by
    intro σ hσ
    have hsw := triple_integral_swap (g := fun v y₁ y₂ =>
      G ((σ : ℂ) + v * Complex.I) ((c₀ : ℂ) + y₁ * Complex.I) ((c₀ : ℂ) + y₂ * Complex.I))
      (hcont σ hσ) (hbound σ hσ)
    simp only [verticalIntegral, integral_const_mul]
    rw [hsw]
    simp only [← hc]
    ring
  rw [hkey a ⟨le_rfl, hab⟩, hkey b ⟨hab, le_rfl⟩]
  congr 3
  funext y₁
  congr 1
  funext y₂
  apply verticalIntegral_eq_of_strip_decay hab (hdiff y₁ y₂)
    (C := K * ((1 + |y₁|) ^ (2 : ℕ))⁻¹ * ((1 + |y₂|) ^ (2 : ℕ))⁻¹)
  intro σ hσ v
  have := hbound σ hσ v y₁ y₂
  calc _ ≤ K * ((1 + |v|) ^ (3 : ℕ))⁻¹ * ((1 + |y₁|) ^ (2 : ℕ))⁻¹ * ((1 + |y₂|) ^ (2 : ℕ))⁻¹ :=
        this
    _ = _ := by ring

/-! ### Bounds for the factors of the integrand -/

private theorem contDiff_logarithmicDerivative_iterate_and_eq_zero {H : ℝ → ℂ} {a b : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hs : ∀ x : ℝ, x ∉ Icc a b → H x = 0) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (logarithmicDerivative^[m] H) ∧
      ∀ x : ℝ, x ∉ Icc a b → (logarithmicDerivative^[m] H) x = 0 := by
  induction m with
  | zero => exact ⟨hH, hs⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply']
    set G := logarithmicDerivative^[m] H
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv G) := by
      have := ContDiff.iterate_deriv 1 h1
      simpa using this
    refine ⟨?_, ?_⟩
    · have : logarithmicDerivative G = fun x : ℝ => (x : ℂ) * deriv G x := rfl
      rw [this]
      exact (Complex.ofRealCLM.contDiff.comp contDiff_id).mul hd
    · intro x hx
      have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
      have hev : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact h2 y hy
      change (x : ℂ) * deriv G x = 0
      rw [hev.deriv_eq, deriv_const, mul_zero]

private theorem bddAbove_logarithmicDerivative_iterate {H : ℝ → ℂ} {a b : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hs : ∀ x : ℝ, x ∉ Icc a b → H x = 0) :
    BddAbove {c : ℝ | ∃ m : ℕ, m ≤ 12 ∧ ∃ x : ℝ, 0 < x ∧
      c = ‖(logarithmicDerivative^[m] H) x‖} := by
  have hb (m : ℕ) : ∃ C : ℝ, ∀ x : ℝ, ‖(logarithmicDerivative^[m] H) x‖ ≤ C := by
    obtain ⟨h1, h2⟩ := contDiff_logarithmicDerivative_iterate_and_eq_zero hH hs m
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
      h1.continuous.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [h2 x hx, norm_zero]
      exact le_max_right _ _
  choose C hC using hb
  refine ⟨∑ m ∈ Finset.range 13, |C m|, ?_⟩
  rintro c ⟨m, hm, x, _, rfl⟩
  calc ‖(logarithmicDerivative^[m] H) x‖ ≤ |C m| := (hC m x).trans (le_abs_self _)
    _ ≤ ∑ m ∈ Finset.range 13, |C m| :=
      Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))

private theorem conj_contDiff_and_support {H : ℝ → ℂ} {a b : ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hs : ∀ x : ℝ, x ∉ Icc a b → H x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (starRingEnd ℂ) (H x)) ∧
      ∀ x : ℝ, x ∉ Icc a b → (starRingEnd ℂ) (H x) = 0 := by
  refine ⟨?_, fun x hx => by rw [hs x hx, map_zero]⟩
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hH

private theorem norm_natCast_cpow_neg_le_one (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(n : ℂ) ^ (-w)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero]
    by_cases hw0 : -w = 0
    · rw [hw0, Complex.cpow_zero, norm_one]
    · rw [Complex.zero_cpow hw0, norm_zero]
      norm_num
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    simp only [Complex.neg_re]
    linarith

private theorem norm_ofReal_cpow_le {B : ℝ} (hB : 0 < B) {s : ℂ} (h1 : -1 ≤ s.re)
    (h2 : s.re ≤ 1) : ‖((B : ℝ) : ℂ) ^ s‖ ≤ B + B⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hB]
  rcases le_or_gt 1 B with hB1 | hB1
  · calc B ^ s.re ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 h2
      _ = B := Real.rpow_one B
      _ ≤ B + B⁻¹ := by have := inv_pos.mpr hB; linarith
  · calc B ^ s.re ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB1.le h1
      _ = B⁻¹ := by rw [Real.rpow_neg_one]
      _ ≤ B + B⁻¹ := by linarith

private theorem norm_squarefreeLegContinuation_le (hRP : RamanujanPetersson)
    (g : HolomorphicNewform) {v b r : ℕ} {d : ℤ}
    (hv : Odd v) (hb : Odd b) (hr : 1 ≤ r) (hd : IsFundamental d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 32) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℂ, 1 / 2 + ε ≤ z₁.re → z₁.re ≤ 3 → 1 / 2 + ε ≤ z₂.re →
      z₂.re ≤ 3 →
        ‖squarefreeLegContinuation g d (badPrimes g ∪ (v * b * r).primeFactors) z₁ z₂‖ ≤
          C * (1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2 := by
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_twistL_le_of_mem_strip hRP g
  obtain ⟨CE, hCE0, hCE⟩ := squarefreeLegResidual_norm_le hRP g
  set E : ℝ := CE * ε ^ (-(71 : ℤ)) * (8 : ℝ) ^ (v * b * r).primeFactors.card with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨CL * CL * E, by positivity, ?_⟩
  intro z₁ z₂ h1 h1' h2 h2'
  unfold squarefreeLegContinuation
  rw [norm_mul, norm_mul]
  have ha := hCL z₁ (by linarith) h1'
  have hb' := hCL z₂ (by linarith) h2'
  have hc := hCE v b r d ε z₁ z₂ hv hb hr hd hε0 hε1 h1 h2
  calc ‖twistL g d z₁‖ * ‖twistL g d z₂‖ *
        ‖squarefreeLegResidual g d (badPrimes g ∪ (v * b * r).primeFactors) z₁ z₂‖
      ≤ (CL * (1 + |z₁.im|) ^ 2) * (CL * (1 + |z₂.im|) ^ 2) * E := by
        gcongr
    _ = CL * CL * E * (1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2 := by ring

private theorem inv_pow_mul_pow_le {X : ℝ} (hX : 1 ≤ X) {k j : ℕ} (hkj : k + j ≤ 12) :
    (X ^ 12)⁻¹ * X ^ k ≤ (X ^ j)⁻¹ := by
  have hX0 : 0 < X := by linarith
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hX hkj

/-- The contour shift for one summand, with its factors abstracted. -/
private theorem verticalIntegral_triple_shift {M1 M2 Sh : ℂ → ℂ} {Lg : ℂ → ℂ → ℂ} {e1 e2 : ℕ}
    {B c₀ ε K1 K2 K3 K4 : ℝ} (hM1 : Differentiable ℂ M1) (hM2 : Differentiable ℂ M2)
    (hSh : Differentiable ℂ Sh) (hB : 0 < B) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hLg : DifferentiableOn ℂ (fun z : ℂ × ℂ => Lg z.1 z.2)
      {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re})
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 16) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 32)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4)
    (hbM1 : ∀ y : ℝ, ‖M1 ((c₀ : ℂ) + y * Complex.I)‖ ≤ K1 * ((1 + |y|) ^ 12)⁻¹)
    (hbM2 : ∀ y : ℝ, ‖M2 ((c₀ : ℂ) + y * Complex.I)‖ ≤ K2 * ((1 + |y|) ^ 12)⁻¹)
    (hbSh : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖Sh s‖ ≤ K3 * ((1 + |s.im|) ^ 12)⁻¹)
    (hbLg : ∀ z₁ z₂ : ℂ, 1 / 2 + ε ≤ z₁.re → z₁.re ≤ 3 → 1 / 2 + ε ≤ z₂.re → z₂.re ≤ 3 →
      ‖Lg z₁ z₂‖ ≤ K4 * (1 + |z₁.im|) ^ 2 * (1 + |z₂.im|) ^ 2) :
    verticalIntegral 1 (fun s => verticalIntegral c₀ (fun w₁ => verticalIntegral c₀ (fun w₂ =>
        M1 w₁ * M2 w₂ * (e1 : ℂ) ^ (-w₁) * (e2 : ℂ) ^ (-w₂) * Sh s * ((B : ℝ) : ℂ) ^ s *
          Lg (1 + s + w₁) (1 + s + w₂)))) =
      verticalIntegral (-1 / 2 + ε) (fun s => verticalIntegral c₀ (fun w₁ =>
        verticalIntegral c₀ (fun w₂ =>
          M1 w₁ * M2 w₂ * (e1 : ℂ) ^ (-w₁) * (e2 : ℂ) ^ (-w₂) * Sh s * ((B : ℝ) : ℂ) ^ s *
            Lg (1 + s + w₁) (1 + s + w₂)))) := by
  set G : ℂ → ℂ → ℂ → ℂ := fun s w₁ w₂ =>
    M1 w₁ * M2 w₂ * (e1 : ℂ) ^ (-w₁) * (e2 : ℂ) ^ (-w₂) * Sh s * ((B : ℝ) : ℂ) ^ s *
      Lg (1 + s + w₁) (1 + s + w₂) with hGdef
  have hab : -1 / 2 + ε ≤ 1 := by linarith
  have he1' : (e1 : ℂ) ≠ 0 := by exact_mod_cast (show e1 ≠ 0 by omega)
  have he2' : (e2 : ℂ) ≠ 0 := by exact_mod_cast (show e2 ≠ 0 by omega)
  have hB' : ((B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  -- the legs are evaluated in the region of holomorphy
  have hreg : ∀ s w₁ w₂ : ℂ, s.re ∈ Icc (-1 / 2 + ε) 1 → w₁.re = c₀ → w₂.re = c₀ →
      (1 + s + w₁, 1 + s + w₂) ∈ {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} := by
    intro s w₁ w₂ hs h1 h2
    simp only [mem_ofPred_eq, Complex.add_re, Complex.one_re, h1, h2]
    constructor <;> linarith [hs.1]
  have hopen : IsOpen {z : ℂ × ℂ | 1 / 2 < z.1.re ∧ 1 / 2 < z.2.re} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  have hLgAt : ∀ s w₁ w₂ : ℂ, s.re ∈ Icc (-1 / 2 + ε) 1 → w₁.re = c₀ → w₂.re = c₀ →
      DifferentiableAt ℂ (fun z : ℂ × ℂ => Lg z.1 z.2) (1 + s + w₁, 1 + s + w₂) :=
    fun s w₁ w₂ hs h1 h2 => hLg.differentiableAt (hopen.mem_nhds (hreg s w₁ w₂ hs h1 h2))
  have hre : ∀ y : ℝ, ((c₀ : ℂ) + y * Complex.I).re = c₀ := by intro y; simp
  have hres : ∀ σ v : ℝ, ((σ : ℂ) + v * Complex.I).re = σ := by intro σ v; simp
  have him : ∀ σ v : ℝ, ((σ : ℂ) + v * Complex.I).im = v := by intro σ v; simp
  symm
  apply triple_verticalIntegral_eq (G := G) (c₀ := c₀)
    (K := K1 * K2 * K3 * (B + B⁻¹) * K4) hab
  · -- continuity on the lines
    intro σ hσ
    have hcs : ∀ p : ℝ × ℝ × ℝ, (((σ : ℂ) + p.1 * Complex.I).re) ∈ Icc (-1 / 2 + ε) 1 := by
      intro p; rw [hres]; exact hσ
    have hlegs : Continuous (fun p : ℝ × ℝ × ℝ =>
        Lg (1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.1 * Complex.I))
          (1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.2 * Complex.I))) := by
      have hmap : Continuous (fun p : ℝ × ℝ × ℝ =>
          ((1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.1 * Complex.I)),
            (1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.2 * Complex.I)))) := by
        fun_prop
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hc := ContinuousAt.comp (x := p) (g := fun z : ℂ × ℂ => Lg z.1 z.2)
        (f := fun p : ℝ × ℝ × ℝ =>
          ((1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.1 * Complex.I)),
            (1 + ((σ : ℂ) + p.1 * Complex.I) + ((c₀ : ℂ) + p.2.2 * Complex.I))))
        (hLgAt _ _ _ (hcs p) (hre p.2.1) (hre p.2.2)).continuousAt hmap.continuousAt
      exact hc
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ => M1 ((c₀ : ℂ) + p.2.1 * Complex.I)) :=
      hM1.continuous.comp (by fun_prop)
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ => M2 ((c₀ : ℂ) + p.2.2 * Complex.I)) :=
      hM2.continuous.comp (by fun_prop)
    have h3 : Continuous (fun p : ℝ × ℝ × ℝ => (e1 : ℂ) ^ (-((c₀ : ℂ) + p.2.1 * Complex.I))) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => -((c₀ : ℂ) + p.2.1 * Complex.I))).const_cpow
        (Or.inl he1')
    have h4 : Continuous (fun p : ℝ × ℝ × ℝ => (e2 : ℂ) ^ (-((c₀ : ℂ) + p.2.2 * Complex.I))) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => -((c₀ : ℂ) + p.2.2 * Complex.I))).const_cpow
        (Or.inl he2')
    have h5 : Continuous (fun p : ℝ × ℝ × ℝ => Sh ((σ : ℂ) + p.1 * Complex.I)) :=
      hSh.continuous.comp (by fun_prop)
    have h6 : Continuous (fun p : ℝ × ℝ × ℝ => ((B : ℝ) : ℂ) ^ ((σ : ℂ) + p.1 * Complex.I)) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => ((σ : ℂ) + p.1 * Complex.I))).const_cpow
        (Or.inl hB')
    exact ((((((h1.mul h2).mul h3).mul h4).mul h5).mul h6).mul hlegs)
  · -- differentiability in `s`
    intro y₁ y₂ s hs
    have hmap : DifferentiableAt ℂ (fun s : ℂ =>
        (1 + s + ((c₀ : ℂ) + y₁ * Complex.I), 1 + s + ((c₀ : ℂ) + y₂ * Complex.I))) s := by
      fun_prop
    have hl := (hLgAt s _ _ hs (hre y₁) (hre y₂)).comp s hmap
    have h6 : DifferentiableAt ℂ (fun s : ℂ => ((B : ℝ) : ℂ) ^ s) s :=
      (differentiableAt_id.const_cpow (Or.inl hB'))
    have hl' : DifferentiableAt ℂ (fun s : ℂ => Lg (1 + s + ((c₀ : ℂ) + y₁ * Complex.I))
        (1 + s + ((c₀ : ℂ) + y₂ * Complex.I))) s := hl
    exact (((((((differentiableAt_const _).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul (differentiableAt_const _)).mul (hSh s)).mul h6).mul hl')
  · -- the product majorant
    intro σ hσ v y₁ y₂
    have hX (x : ℝ) : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hs1 : -1 ≤ ((σ : ℂ) + v * Complex.I).re := by rw [hres]; linarith [hσ.1]
    have hs2 : ((σ : ℂ) + v * Complex.I).re ≤ 1 := by rw [hres]; exact hσ.2
    have hb1 := hbM1 y₁
    have hb2 := hbM2 y₂
    have hb3 := hbSh _ hs1 hs2
    rw [him] at hb3
    have hb4 := hbLg (1 + ((σ : ℂ) + v * Complex.I) + ((c₀ : ℂ) + y₁ * Complex.I))
      (1 + ((σ : ℂ) + v * Complex.I) + ((c₀ : ℂ) + y₂ * Complex.I))
      (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
      (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
    have hi1 : (1 + ((σ : ℂ) + v * Complex.I) + ((c₀ : ℂ) + y₁ * Complex.I)).im = v + y₁ := by
      simp
    have hi2 : (1 + ((σ : ℂ) + v * Complex.I) + ((c₀ : ℂ) + y₂ * Complex.I)).im = v + y₂ := by
      simp
    rw [hi1, hi2] at hb4
    have hb5 := norm_ofReal_cpow_le hB hs1 hs2
    have hb6 := norm_natCast_cpow_neg_le_one e1 (show 0 ≤ ((c₀ : ℂ) + y₁ * Complex.I).re by
      rw [hre]; exact hc₀.le)
    have hb7 := norm_natCast_cpow_neg_le_one e2 (show 0 ≤ ((c₀ : ℂ) + y₂ * Complex.I).re by
      rw [hre]; exact hc₀.le)
    have hl1 : (1 + |v + y₁|) ^ 2 ≤ (1 + |v|) ^ 2 * (1 + |y₁|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_abs_add_le v y₁) 2
    have hl2 : (1 + |v + y₂|) ^ 2 ≤ (1 + |v|) ^ 2 * (1 + |y₂|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_abs_add_le v y₂) 2
    have hpv : ((1 + |v|) ^ 12)⁻¹ * (1 + |v|) ^ 4 ≤ ((1 + |v|) ^ 3)⁻¹ :=
      inv_pow_mul_pow_le (hX v) (by norm_num)
    have hp1 : ((1 + |y₁|) ^ 12)⁻¹ * (1 + |y₁|) ^ 2 ≤ ((1 + |y₁|) ^ 2)⁻¹ :=
      inv_pow_mul_pow_le (hX y₁) (by norm_num)
    have hp2 : ((1 + |y₂|) ^ 12)⁻¹ * (1 + |y₂|) ^ 2 ≤ ((1 + |y₂|) ^ 2)⁻¹ :=
      inv_pow_mul_pow_le (hX y₂) (by norm_num)
    have hBB : 0 ≤ B + B⁻¹ := by have := inv_pos.mpr hB; linarith
    simp only [hGdef, norm_mul]
    calc _ ≤ (K1 * ((1 + |y₁|) ^ 12)⁻¹) * (K2 * ((1 + |y₂|) ^ 12)⁻¹) * 1 * 1 *
          (K3 * ((1 + |v|) ^ 12)⁻¹) * (B + B⁻¹) *
          (K4 * ((1 + |v|) ^ 2 * (1 + |y₁|) ^ 2) * ((1 + |v|) ^ 2 * (1 + |y₂|) ^ 2)) := by
          gcongr
          exact hb4.trans (by gcongr)
      _ = K1 * K2 * K3 * (B + B⁻¹) * K4 * (((1 + |v|) ^ 12)⁻¹ * (1 + |v|) ^ 4) *
          (((1 + |y₁|) ^ 12)⁻¹ * (1 + |y₁|) ^ 2) * (((1 + |y₂|) ^ 12)⁻¹ * (1 + |y₂|) ^ 2) := by
          ring
      _ ≤ K1 * K2 * K3 * (B + B⁻¹) * K4 * ((1 + |v|) ^ 3)⁻¹ * ((1 + |y₁|) ^ 2)⁻¹ *
          ((1 + |y₂|) ^ 2)⁻¹ := by
          gcongr

/-- The contour shift for one summand of the transfer Mellin expression. -/
private theorem transferMellinTerm_shift (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {D N H0 R eps : ℝ} (hD : Real.exp 16 ≤ D) (hN1 : 1 ≤ N) (hND : N ≤ D ^ 2) (hH0 : 0 < H0)
    (hR : ∃ j : ℕ, R = 2 ^ j) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 32)
    (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hH1 : ContDiff ℝ (⊤ : ℕ∞) H1) (hH1s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H1 x = 0)
    (hH2 : ContDiff ℝ (⊤ : ℕ∞) H2) (hH2s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    {v b d e1 : ℕ} {ε : ℤ} {t : ℕ} (hv : Odd v) (hb : Odd b) (hb1 : 1 ≤ b)
    (hd : d ∣ natRadical b)
    (he1 : e1 ∈ (outsideSquarepartRadical v b * d * b ^ 2 / v).divisors)
    (hε : ε = 1 ∨ ε = -1) (ht : 1 ≤ t) :
    transferMellinTerm g D H0 R 1 w H1 H2 F v b d e1 ε t =
      transferMellinTerm g D H0 R (-1 / 2 + eps) w H1 H2 F v b d e1 ε t := by
  have hlogD : 16 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos 16) hD
    rwa [Real.log_exp] at this
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos 16) hD
  set L : ℝ := Real.log D with hL
  have hc₀ : 0 < 1 / L := by positivity
  have hc₀' : 1 / L ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  -- the index arithmetic
  set J : ℕ := outsideSquarepartRadical v b * d * b ^ 2 / v with hJ
  have he1J : e1 ∣ J ∧ J ≠ 0 := Nat.mem_divisors.mp he1
  have hJ0 : J ≠ 0 := he1J.2
  have he1pos : 1 ≤ e1 := Nat.pos_of_dvd_of_pos he1J.1 (Nat.pos_of_ne_zero hJ0)
  have he2pos : 1 ≤ J / e1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0) he1J.1) he1pos
  have hA0 : outsideSquarepartRadical v b * d ≠ 0 := by
    intro h
    apply hJ0
    rw [hJ, h, zero_mul, Nat.zero_div]
  have hApos : (0 : ℝ) < ((outsideSquarepartRadical v b * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hA0
  have hrad := natRadical_pos b
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hrad
  have hc1 : 1 ≤ natRadical b / d := Nat.div_pos (Nat.le_of_dvd hrad hd) hd0
  have hcR : (0 : ℝ) < ((natRadical b / d : ℕ) : ℝ) := by exact_mod_cast hc1
  have hm0 : ε * ((natRadical b / d : ℕ) : ℤ) * (t : ℤ) ≠ 0 := by
    have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
    have : ((natRadical b / d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast
        (show natRadical b / d ≠ 0 by omega)
    have : (t : ℤ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    positivity
  set m : ℤ := ε * ((natRadical b / d : ℕ) : ℤ) * (t : ℤ) with hm
  have hΔ := isFundamental_frequencyDiscriminant (squarefree_div_sq_squareRootOfSquarePart hm0)
  have hr1 : 1 ≤ squareRootOfSquarePart m := squareRootOfSquarePart_pos m
  have hα : 0 < (t : ℝ) * (b : ℝ) ^ 2 * D / (2 * ((natRadical b / d : ℕ) : ℝ) * H0) := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    have : (0 : ℝ) < b := by exact_mod_cast hb1
    positivity
  have hB : 0 < H0 / (((outsideSquarepartRadical v b * d : ℕ) : ℝ) * (b : ℝ) ^ 2) := by
    have : (0 : ℝ) < b := by exact_mod_cast hb1
    positivity
  -- the decay constants
  obtain ⟨CM, hCM0, hCM⟩ := mellinTransform_numerator_decay
  obtain ⟨CS, hCS0, hCS⟩ := shellMellinKernel_decay (-1) 1
  obtain ⟨CLg, hCLg0, hCLg⟩ :=
    norm_squarefreeLegContinuation_le (v := v) (b := b) (r := squareRootOfSquarePart m) hRP g hv hb
    hr1 hΔ heps0 heps1
  have hconj := conj_contDiff_and_support hH2 hH2s
  have hzpow (y : ℝ) : (1 + |y|) ^ (-12 : ℤ) = ((1 + |y|) ^ 12)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  unfold transferMellinTerm
  dsimp only
  congr 1
  refine verticalIntegral_triple_shift (K1 := |CM * numeratorSeminorm H1 * L|)
    (K2 := |CM * numeratorSeminorm (fun x => (starRingEnd ℂ) (H2 x)) * L|)
    (K3 := |CS * poissonSeminorm F * R ^ (-4 : ℤ)|) (K4 := CLg)
    (differentiable_mellinTransform_numerator hH1 hH1s)
    (differentiable_mellinTransform_conj hH2 hH2s)
    (differentiable_shellMellinKernel hF.continuous hFc _ _ _) hB he1pos he2pos
    (squarefreeLegContinuation_differentiableOn hRP g _ hΔ _ Finset.subset_union_left)
    hc₀ hc₀' heps0 heps1 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hCLg0 ?_ ?_ ?_ ?_
  · intro y
    have h := hCM D N y H1 hD hN1 hND hH1 hH1s (bddAbove_logarithmicDerivative_iterate hH1 hH1s)
    rw [hzpow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · intro y
    have h := hCM D N y _ hD hN1 hND hconj.1 hconj.2
      (bddAbove_logarithmicDerivative_iterate hconj.1 hconj.2)
    rw [hzpow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · intro s hs1 hs2
    have h := hCS F R _ ε s hF hFc hR hα (by rcases hε with h | h <;> simp [h]) hs1 hs2
    rw [hzpow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · exact hCLg

/-- Let `D ≥ e^16`, `1 ≤ U`, `1 ≤ N ≤ D²`, `H₀, R ∈ {2^j : j ≥ 0}` and `0 < ε ≤ 1/32`. Let `w`
be a finitely supported coefficient function, let `H₁, H₂` be smooth functions supported in
`[1/2, 2N]`, and let `F ∈ C_c^∞(ℝ)`. Then
`𝓘₁(D,U,N,H₀,R; w,H₁,H₂,F) = 𝓘_{-1/2+ε}(D,U,N,H₀,R; w,H₁,H₂,F)`. -/
theorem transferMellinExpression_one_eq_shift (hRP : RamanujanPetersson) (g : HolomorphicNewform)
    {D U N H0 R eps : ℝ} (hD : Real.exp 16 ≤ D)
    (hU1 : 1 ≤ U) (hN1 : 1 ≤ N) (hND : N ≤ D ^ 2)
    (hH0 : ∃ j : ℕ, H0 = 2 ^ j) (hR : ∃ j : ℕ, R = 2 ^ j)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 32) (w : ℕ →₀ ℂ) (H1 H2 F : ℝ → ℂ)
    (hH1 : ContDiff ℝ (⊤ : ℕ∞) H1) (hH1s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H1 x = 0)
    (hH2 : ContDiff ℝ (⊤ : ℕ∞) H2) (hH2s : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (2 * N) → H2 x = 0)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    transferMellinExpression g D U N H0 R 1 w H1 H2 F =
      transferMellinExpression g D U N H0 R (-1 / 2 + eps) w H1 H2 F := by
  classical
  have hD1 : 1 < D := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (16 : ℝ)
    linarith) hD
  have hH0pos : 0 < H0 := by
    obtain ⟨j, rfl⟩ := hH0
    positivity
  have hRpos : 0 < R := by
    obtain ⟨j, rfl⟩ := hR
    positivity
  have hcond : 1 < D ∧ 0 < U ∧ 0 < N ∧ 0 < H0 ∧ 0 < R :=
    ⟨hD1, by linarith, by linarith, hH0pos, hRpos⟩
  unfold transferMellinExpression
  rw [ite_eq_left hcond, ite_eq_left hcond]
  refine Finset.sum_congr rfl fun v hv => ?_
  refine Finset.sum_congr rfl fun b hb => ?_
  refine Finset.sum_congr rfl fun d hd => ?_
  refine Finset.sum_congr rfl fun e1 he1 => ?_
  refine Finset.sum_congr rfl fun ε hε => ?_
  refine Finset.sum_congr rfl fun t ht => ?_
  have hv' := (Finset.mem_filter.mp hv).2
  have hb' := Finset.mem_filter.mp hb
  have hd' := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
  have hε' : ε = 1 ∨ ε = -1 := by simpa using hε
  have ht' : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  exact transferMellinTerm_shift hRP g hD hN1 hND hH0pos hR heps0 heps1 w H1 H2 F hH1 hH1s hH2
    hH2s hF hFc (odd_of_coprime_badProduct hv') (odd_of_coprime_badProduct hb'.2.2.1)
    (Finset.mem_Icc.mp hb'.1).1 hd'.1 he1 hε' ht'


end AnalyticRankExpDecay

end
