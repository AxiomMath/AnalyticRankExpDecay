module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Analysis.Calculus.OfReal
import AnalyticRankExpDecay.Analysis.SpecialFunctions.Gamma.LogMoments
import AnalyticRankExpDecay.Detector.GlobalNorm
import AnalyticRankExpDecay.Detector.HeatSum.StripDecay
import AnalyticRankExpDecay.Detector.MonomialProfile
import AnalyticRankExpDecay.Detector.MonomialTruncation
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.Detector.TransferLiftBound
import AnalyticRankExpDecay.Twists.AtkinLi.Reduction
import AnalyticRankExpDecay.Twists.Convexity
import AnalyticRankExpDecay.Twists.RootNumbers
import Mathlib.Tactic.Lemma

/-!
# The homogeneous monomial band seminorm and the completed uninserted norm

Two estimates of the detector analysis. The first bounds the transfer seminorm of the homogeneous
monomial band profile `𝖧_{u,w,m}`, the difference of two monomial profiles: it is written as a
gamma integral of the band kernel (`Detector/MonomialTruncation`), its logarithmic derivatives are
computed explicitly, and Faà di Bruno's formula for `R ∘ (log + β)` turns the uniform kernel bounds
into `𝓜(𝖧_{u,w,m}) ≤ C (1 + m)^44 u^m`.

The second bounds the weighted norm of the completed central value `Λ*_{f,Δ}(1/L + it)` over the
native averaging family: pointwise, the completed value is compared with the twisted `L`-value
through the Gamma factor and the scale `√q_Δ / (2π) ≤ max 1 c · D`, and the global shifted
`L`-norm (`Detector/GlobalNorm`) concludes.

## Main results

* `monomialBandTransfer_seminorm_le`: `𝓜(𝖧_{u,w,m}) ≤ C (1 + m)^44 u^m`, with every derivative in
  the defining set bounded.
* `completed_weightedNorm_le`: `‖Λ*_{f,Δ}(1/L + it)‖_{2,Φ} ≤ C √D L (1 + |t|)²`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 9.1 (the seminorm of a
  dyadic-interval weight) and Lemma 10.1 (the global uninserted norm).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open Filter MeasureTheory Finset

open scoped Topology

/-! ### The homogeneous monomial band seminorm -/

/-- The difference of two monomial profiles is a gamma integral of the band kernel. -/
private lemma monomialProfile_sub_eq_integral_bandKernel {κ c cm u w t : ℝ} (hκ : 0 < κ)
    (hc : 0 < c)
    (hcm : 0 < cm) (hw : 0 < w) (hu : 0 < u) (ht : 0 < t) (m : ℕ) :
    monomialProfile κ c cm w m t - monomialProfile κ c cm u m t = (c ^ m)⁻¹ *
      ∫ x, monomialBandKernel (w * cm) (u * cm) m (c - Real.log t + Real.log x)
        ∂((gammaMeasure κ).restrict (Set.Ioi 0)) := by
  rw [monomialProfile_eq_integral_bandHalf hκ hc hcm hw ht, monomialProfile_eq_integral_bandHalf hκ
      hc hcm hu ht,
    ← mul_sub, ← integral_sub (bandHalf_integrable hκ _ m _) (bandHalf_integrable hκ _ m _)]
  congr 2
  funext x
  simp only [monomialBandKernel, bandHalf]
  ring

/-- Logarithmic derivatives of `t ↦ (c^m)⁻¹ Q(c - log t)` at `n > 0`. -/
private lemma logarithmicDerivative_iterate_comp_sub_log (c : ℝ) (m k : ℕ) {Q : ℝ → ℝ}
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) {n : ℝ} (hn : 0 < n) :
    ((logarithmicDerivative^[k])
        (fun t : ℝ => ((((c ^ m)⁻¹ * Q (c - Real.log t)) : ℝ) : ℂ))) n =
      ((((c ^ m)⁻¹ * ((-1) ^ k * iteratedDeriv k Q (c - Real.log n))) : ℝ) : ℂ) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono (fun x hx => ne_of_gt hx)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t : ℝ => ((((c ^ m)⁻¹ * Q (c - Real.log t)) : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (hQ.comp_contDiffOn (contDiffOn_const.sub hlog)))
  have h := Detector.logarithmicDerivative_iterate_exp_path_pos hG k hn 0
  rw [Real.exp_zero, mul_one] at h
  rw [h]
  have hfun : (fun σ : ℝ => ((((c ^ m)⁻¹ * Q (c - Real.log (n * Real.exp σ))) : ℝ) : ℂ)) =
      fun σ => ((((c ^ m)⁻¹ * Q ((c - Real.log n) - σ)) : ℝ) : ℂ) := by
    funext σ
    rw [Real.log_mul hn.ne' (Real.exp_pos σ).ne', Real.log_exp, sub_add_eq_sub_sub]
  rw [hfun, iteratedDeriv_ofReal_comp]
  dsimp only
  congr 1
  rw [iteratedDeriv_const_mul_field]
  congr 1
  rw [iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul, sub_zero]

/-- `iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f`. -/
private lemma iteratedDeriv_iteratedDeriv (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- Faà di Bruno for `R ∘ (log + β)` at `y ≥ a_e`, through Mathlib's composition bound. -/
private lemma abs_iteratedDeriv_comp_log_add_le {ae : ℝ} (hae : 0 < ae) {R : ℝ → ℝ}
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) R (Set.Ioi 0)) {β : ℝ}
    (hmaps : ∀ s, ae / 2 < s → 0 < Real.log s + β) {y : ℝ} (hy : ae ≤ y) {h : ℕ}
    (hh : h ≤ 32) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ i ≤ h, |iteratedDeriv i R (Real.log y + β)| ≤ CR) :
    |iteratedDeriv h (fun s => R (Real.log s + β)) y| ≤
      (Nat.factorial 32 : ℝ) * CR * (max 1 (32 / ae)) ^ 32 := by
  set S : Set ℝ := Set.Ioi (ae / 2) with hSdef
  have hS : IsOpen S := isOpen_Ioi
  have hyS : y ∈ S := by
    change ae / 2 < y
    linarith
  have hy0 : 0 < y := lt_of_lt_of_le hae hy
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Real.log s + β) S :=
    (Real.contDiffOn_log.mono (fun x hx => ne_of_gt (lt_trans (half_pos hae) hx))).add
      contDiffOn_const
  have hmaps' : Set.MapsTo (fun s => Real.log s + β) S (Set.Ioi 0) := fun s hs => hmaps s hs
  set Dc : ℝ := max 1 (32 / ae) with hDc
  have hDc1 : 1 ≤ Dc := le_max_left _ _
  have hcy : Real.log y + β ∈ Set.Ioi (0 : ℝ) := hmaps y hyS
  have hC : ∀ i ≤ h, ‖iteratedFDerivWithin ℝ i R (Set.Ioi 0) (Real.log y + β)‖ ≤ CR := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hcy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    exact hCR i hi
  have hderiv : deriv (fun s => Real.log s + β) = fun s => s⁻¹ := by
    funext s
    rw [deriv_add_const, Real.deriv_log]
  have hD : ∀ i, 1 ≤ i → i ≤ h →
      ‖iteratedFDerivWithin ℝ i (fun s => Real.log s + β) S y‖ ≤ Dc ^ i := by
    intro i hi1 hih
    rw [iteratedFDerivWithin_of_isOpen i hS hyS, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [iteratedDeriv_succ', hderiv]
    have hinv : (fun s : ℝ => s⁻¹) = fun s : ℝ => s ^ (-1 : ℤ) := by
      funext s; rw [zpow_neg_one]
    rw [hinv, iteratedDeriv_eq_iterate, iter_deriv_zpow]
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ l ∈ Finset.range j, |((-1 : ℤ) : ℝ) - (l : ℝ)| ≤ (32 : ℝ) ^ j := by
      calc
        ∏ l ∈ Finset.range j, |((-1 : ℤ) : ℝ) - (l : ℝ)| ≤ ∏ _l ∈ Finset.range j, (32 : ℝ) :=
          Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l hl => by
            have hl' : l < j := Finset.mem_range.mp hl
            have : |((-1 : ℤ) : ℝ) - (l : ℝ)| = (l : ℝ) + 1 := by
              push_cast
              rw [show (-1 : ℝ) - l = -((l : ℝ) + 1) by ring, abs_neg,
                abs_of_nonneg (by positivity)]
            rw [this]
            have : l + 1 ≤ 32 := by omega
            exact_mod_cast this)
        _ = (32 : ℝ) ^ j := by simp
    have hzp : |y ^ ((-1 : ℤ) - (j : ℤ))| ≤ (ae ^ (j + 1))⁻¹ := by
      rw [show (-1 : ℤ) - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, abs_inv, abs_of_pos (pow_pos hy0 _)]
      exact inv_anti₀ (pow_pos hae _) (pow_le_pow_left₀ hae.le hy _)
    have hp0 : 0 ≤ ∏ l ∈ Finset.range j, |((-1 : ℤ) : ℝ) - (l : ℝ)| :=
      Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    calc
      (∏ l ∈ Finset.range j, |((-1 : ℤ) : ℝ) - (l : ℝ)|) * |y ^ ((-1 : ℤ) - (j : ℤ))|
          ≤ (32 : ℝ) ^ j * (ae ^ (j + 1))⁻¹ := mul_le_mul hprod hzp (abs_nonneg _) (by positivity)
      _ ≤ (32 : ℝ) ^ (j + 1) * (ae ^ (j + 1))⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
      _ = (32 / ae) ^ (j + 1) := by rw [div_pow, div_eq_mul_inv]
      _ ≤ Dc ^ (j + 1) := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have key := norm_iteratedFDerivWithin_comp_le hR hc (n := h)
    (by exact_mod_cast (le_top : (h : ℕ∞) ≤ ⊤))
    isOpen_Ioi.uniqueDiffOn hS.uniqueDiffOn hmaps' hyS hC hD
  rw [iteratedFDerivWithin_of_isOpen h hS hyS, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs] at key
  calc
    |iteratedDeriv h (fun s => R (Real.log s + β)) y| ≤ (Nat.factorial h : ℝ) * CR * Dc ^ h := key
    _ ≤ (Nat.factorial 32 : ℝ) * CR * Dc ^ 32 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right _ hCR0)
          (pow_le_pow_right₀ hDc1 hh) (by positivity) (by positivity)
        exact_mod_cast Nat.factorial_le hh

/-- Derivative bounds for `R(c) = c^{-m} (-1)^k Q^{(k)}(c - ℓ)`, `Q` the gamma integral of the
band kernel: `|R^{(i)}(c₀)| ≤ K (1+m)^44 c₀^{-m} A₂^m` for `i ≤ 32`, `k ≤ 12`, `c₀ ≥ 1`. -/
private lemma abs_iteratedDeriv_inv_pow_mul_bandIntegral_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ Kall : ℝ, 0 ≤ Kall ∧ ∀ (A₁ A₂ : ℝ) (m k : ℕ) (ℓ c₀ : ℝ) (i : ℕ), 1 ≤ A₁ → A₁ ≤ A₂ →
      1 ≤ c₀ → i ≤ 32 → k ≤ 12 →
      |iteratedDeriv i (fun c => (c ^ m)⁻¹ * ((-1) ^ k * iteratedDeriv k
          (fun a => ∫ x, monomialBandKernel A₁ A₂ m (a + Real.log x)
            ∂((gammaMeasure κ).restrict (Set.Ioi 0))) (c - ℓ))) c₀| ≤
        Kall * (1 + (m : ℝ)) ^ 44 * ((c₀ ^ m)⁻¹ * A₂ ^ m) := by
  set ν : Measure ℝ := (gammaMeasure κ).restrict (Set.Ioi 0) with hν
  have : IsFiniteMeasure ν := GammaLaw.isFiniteMeasure_restrict hκ
  choose K hK0 hK using monomialBandKernel_iteratedDeriv_le
  set νU : ℝ := ν.real Set.univ with hνU
  have hνU0 : 0 ≤ νU := measureReal_nonneg
  set Stot : ℝ := ∑ i ∈ range 33, ∑ k ∈ range 13, ∑ j ∈ range (i + 1),
    (i.choose j : ℝ) * 33 ^ j * K (i - j + k) with hStot
  have hterm0 : ∀ i k j, 0 ≤ (i.choose j : ℝ) * 33 ^ j * K (i - j + k) := fun i k j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hK0 _)
  have hStot0 : 0 ≤ Stot :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => sum_nonneg fun j _ => hterm0 i k j
  refine ⟨Stot * νU, mul_nonneg hStot0 hνU0, ?_⟩
  intro A₁ A₂ m k ℓ c₀ i h1 h12 hc₀ hi hk
  have hA₂ : 1 ≤ A₂ := h1.trans h12
  have hc₀pos : 0 < c₀ := by linarith
  set Q : ℝ → ℝ := fun a => ∫ x, monomialBandKernel A₁ A₂ m (a + Real.log x) ∂ν with hQ
  have hbdd := monomialBandKernel_hasBoundedDerivs m h1 h12
  have hQs : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_integral_comp_add_log hκ hbdd
  have hQr : ∀ r a, |iteratedDeriv r Q a| ≤ K r * (1 + (m : ℝ)) ^ r * A₂ ^ m * νU := by
    intro r a
    rw [hQ, iteratedDeriv_integral_comp_add_log hκ r hbdd, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hK r A₁ A₂ m _ h1 h12
  have hQk : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k Q) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv k hQs
  set T : ℝ → ℝ := fun c => (-1) ^ k * iteratedDeriv k Q (c - ℓ) with hT
  set P : ℝ → ℝ := fun c => (c ^ m)⁻¹ with hP
  have hPa : ContDiffAt ℝ i P c₀ :=
    ((contDiff_id.pow m).contDiffAt).inv (pow_ne_zero m hc₀pos.ne')
  have hTa : ContDiffAt ℝ i T c₀ :=
    ((contDiff_const.mul (hQk.comp (contDiff_id.sub contDiff_const))).of_le
      (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).contDiffAt
  have hleib := iteratedDeriv_fun_mul hPa hTa
  have hfun : (fun c => (c ^ m)⁻¹ * ((-1) ^ k * iteratedDeriv k Q (c - ℓ))) =
      fun c => P c * T c := rfl
  rw [hfun, hleib]
  -- derivatives of the two factors
  have hdT : ∀ j, iteratedDeriv j T c₀ = (-1) ^ k * iteratedDeriv (j + k) Q (c₀ - ℓ) := by
    intro j
    rw [hT, iteratedDeriv_const_mul_field]
    congr 1
    have := congrFun (iteratedDeriv_comp_sub_const j (iteratedDeriv k Q) ℓ) c₀
    rw [this, iteratedDeriv_iteratedDeriv]
  have hPz : P = fun c : ℝ => c ^ (-(m : ℤ)) := by
    funext c; rw [hP, zpow_neg, zpow_natCast]
  have hdP : ∀ j ≤ 32, |iteratedDeriv j P c₀| ≤ 33 ^ j * (1 + (m : ℝ)) ^ j * (c₀ ^ m)⁻¹ := by
    intro j hj
    rw [hPz, iteratedDeriv_eq_iterate, iter_deriv_zpow, abs_mul, Finset.abs_prod]
    have hprod : ∏ l ∈ range j, |(((-(m : ℤ)) : ℤ) : ℝ) - (l : ℝ)| ≤
        (33 * (1 + (m : ℝ))) ^ j := by
      calc
        ∏ l ∈ range j, |(((-(m : ℤ)) : ℤ) : ℝ) - (l : ℝ)| ≤ ∏ _l ∈ range j, 33 * (1 + (m : ℝ)) :=
          prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l hl => by
            have hl' : l < j := mem_range.mp hl
            have : |(((-(m : ℤ)) : ℤ) : ℝ) - (l : ℝ)| = (m : ℝ) + l := by
              push_cast
              rw [show -(m : ℝ) - l = -((m : ℝ) + l) by ring, abs_neg,
                abs_of_nonneg (by positivity)]
            rw [this]
            have hl32 : (l : ℝ) ≤ 32 := by
              have : l ≤ 32 := by omega
              exact_mod_cast this
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        _ = (33 * (1 + (m : ℝ))) ^ j := by simp
    have hz : |c₀ ^ ((-(m : ℤ)) - (j : ℤ))| ≤ (c₀ ^ m)⁻¹ := by
      rw [show (-(m : ℤ)) - (j : ℤ) = -((m + j : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, abs_inv, abs_of_pos (pow_pos hc₀pos _)]
      exact inv_anti₀ (pow_pos hc₀pos _) (pow_le_pow_right₀ hc₀ (Nat.le_add_right m j))
    calc
      (∏ l ∈ range j, |(((-(m : ℤ)) : ℤ) : ℝ) - (l : ℝ)|) * |c₀ ^ ((-(m : ℤ)) - (j : ℤ))|
          ≤ (33 * (1 + (m : ℝ))) ^ j * (c₀ ^ m)⁻¹ :=
            mul_le_mul hprod hz (abs_nonneg _) (by positivity)
      _ = 33 ^ j * (1 + (m : ℝ)) ^ j * (c₀ ^ m)⁻¹ := by rw [mul_pow]
  set Z : ℝ := (1 + (m : ℝ)) ^ 44 * ((c₀ ^ m)⁻¹ * A₂ ^ m) * νU with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hm1 : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hterm : ∀ j ∈ range (i + 1),
      |(i.choose j : ℝ) * iteratedDeriv j P c₀ * iteratedDeriv (i - j) T c₀| ≤
        (i.choose j : ℝ) * 33 ^ j * K (i - j + k) * Z := by
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [abs_mul, abs_mul, Nat.abs_cast, hdT, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1' := hdP j (hji.trans hi)
    have h2' := hQr (i - j + k) (c₀ - ℓ)
    have hpow : (1 + (m : ℝ)) ^ j * (1 + (m : ℝ)) ^ (i - j + k) ≤ (1 + (m : ℝ)) ^ 44 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hm1 (by omega)
    have hK0' := hK0 (i - j + k)
    calc
      (i.choose j : ℝ) * |iteratedDeriv j P c₀| * |iteratedDeriv (i - j + k) Q (c₀ - ℓ)|
          ≤ (i.choose j : ℝ) * (33 ^ j * (1 + (m : ℝ)) ^ j * (c₀ ^ m)⁻¹) *
              (K (i - j + k) * (1 + (m : ℝ)) ^ (i - j + k) * A₂ ^ m * νU) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2'
              (abs_nonneg _)
            exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
      _ = (i.choose j : ℝ) * 33 ^ j * K (i - j + k) *
            (((1 + (m : ℝ)) ^ j * (1 + (m : ℝ)) ^ (i - j + k)) * ((c₀ ^ m)⁻¹ * A₂ ^ m) * νU) := by
            ring
      _ ≤ (i.choose j : ℝ) * 33 ^ j * K (i - j + k) * Z := by
            apply mul_le_mul_of_nonneg_left _ (hterm0 i k j)
            rw [hZ]
            apply mul_le_mul_of_nonneg_right _ hνU0
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_mul]
  have hsub : ∑ j ∈ range (i + 1), (i.choose j : ℝ) * 33 ^ j * K (i - j + k) ≤ Stot := by
    rw [hStot]
    calc
      ∑ j ∈ range (i + 1), (i.choose j : ℝ) * 33 ^ j * K (i - j + k)
          ≤ ∑ k' ∈ range 13, ∑ j ∈ range (i + 1), (i.choose j : ℝ) * 33 ^ j * K (i - j + k') :=
            single_le_sum (f := fun k' => ∑ j ∈ range (i + 1), (i.choose j : ℝ) * 33 ^ j *
              K (i - j + k')) (fun k' _ => sum_nonneg fun j _ => hterm0 i k' j)
              (mem_range.mpr (by omega))
      _ ≤ _ := single_le_sum (f := fun i' => ∑ k' ∈ range 13, ∑ j ∈ range (i' + 1),
              (i'.choose j : ℝ) * 33 ^ j * K (i' - j + k'))
              (fun i' _ => sum_nonneg fun k' _ => sum_nonneg fun j _ => hterm0 i' k' j)
              (mem_range.mpr (by omega))
  calc
    (∑ j ∈ range (i + 1), (i.choose j : ℝ) * 33 ^ j * K (i - j + k)) * Z ≤ Stot * Z :=
      mul_le_mul_of_nonneg_right hsub hZ0
    _ = Stot * νU * (1 + (m : ℝ)) ^ 44 * ((c₀ ^ m)⁻¹ * A₂ ^ m) := by rw [hZ]; ring

/-- `c₀^{-m} (u c₋)^m ≤ u^m e^{δ}` when `c₋ - c₀ ≤ δ` and `m ≤ c₀`. -/
private lemma inv_pow_mul_pow_le_pow_mul_exp {c₀ cm u δ : ℝ} {m : ℕ} (hc₀ : 0 < c₀) (hcm : 0 ≤ cm)
    (hu : 0 ≤ u)
    (hδ : 0 ≤ δ) (hdiff : cm - c₀ ≤ δ) (hmc : (m : ℝ) ≤ c₀) :
    (c₀ ^ m)⁻¹ * (u * cm) ^ m ≤ u ^ m * Real.exp δ := by
  have hq : cm / c₀ ≤ 1 + δ / c₀ := by
    rw [div_le_iff₀ hc₀, add_mul, one_mul, div_mul_cancel₀ _ hc₀.ne']
    linarith
  have hq0 : 0 ≤ cm / c₀ := by positivity
  have hpow : (cm / c₀) ^ m ≤ Real.exp δ := by
    calc
      (cm / c₀) ^ m ≤ (1 + δ / c₀) ^ m := pow_le_pow_left₀ hq0 hq m
      _ ≤ Real.exp (δ / c₀) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ / c₀)]) m
      _ = Real.exp (m * (δ / c₀)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp δ := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', div_le_iff₀ hc₀]
        nlinarith
  calc
    (c₀ ^ m)⁻¹ * (u * cm) ^ m = u ^ m * (cm / c₀) ^ m := by
      rw [mul_pow, div_pow]; field_simp
    _ ≤ u ^ m * Real.exp δ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Homogeneous monomial band seminorm.** For `D` above one fixed threshold, `268 ≤ m ≤ L/16`,
`u/2 ≤ w < u ≤ b` (with `b = 1/16`) and `w c_- ≥ 1`, the transfer seminorm
`𝓜(𝖧_{u,w,m})` is at most `C (1 + m)^44 u^m`. The conclusion records both that every
derivative in the defining set of `𝓜` is bounded by `C (1 + m)^44 u^m` (so that the supremum is
a genuine one, not the convention-value `0` of an unbounded set) and that
`𝓜(𝖧_{u,w,m}) ≤ C (1 + m)^44 u^m`. -/
theorem monomialBandTransfer_seminorm_le (f : HolomorphicNewform) {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (h0 : ae < a₀) (h01 : a₀ < a₁) (h1 : a₁ < af) :
    ∃ D₀ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      ∀ u w : ℝ, u / 2 ≤ w → w < u → u ≤ bandTop → 1 ≤ w * lowerLogScale f D a₀ →
        (∀ h : ℕ, h ≤ 32 → ∀ k : ℕ, k ≤ 12 → ∀ t x : ℝ,
          ‖iteratedDeriv h
              (fun s : ℝ => (logarithmicDerivative^[k]
                (fun y : ℝ => monomialBandTransferProfile f D ae a₀ a₁ af u w m s y)) x) t‖ ≤
            C * (1 + (m : ℝ)) ^ 44 * u ^ m) ∧
        transferSeminorm (monomialBandTransferProfile f D ae a₀ a₁ af u w m) ≤
          C * (1 + (m : ℝ)) ^ 44 * u ^ m := by
  classical
  have ha₀ : 0 < a₀ := lt_trans hae h0
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  obtain ⟨Clift, hClift, hlift⟩ :=
    Detector.transferLift_pointwise_and_seminorm_le (a₁ := a₁) h0 h1
  obtain ⟨Kall, hKall0, hKall⟩ := abs_iteratedDeriv_inv_pow_mul_bandIntegral_le hκ
  obtain ⟨D₁, Cs, hscale⟩ := logConductor_sub_logScale_le f (half_pos hae) (af := af)
  set δ₀ : ℝ := Real.log a₀ - Real.log ae with hδ₀def
  have hδ₀ : 0 ≤ δ₀ := by
    rw [hδ₀def, sub_nonneg]; exact Real.log_le_log hae h0.le
  set Dc : ℝ := max 1 (32 / ae) with hDc
  have hDc1 : 1 ≤ Dc := le_max_left _ _
  set C : ℝ := Clift * ((Nat.factorial 32 : ℝ) * (Kall * Real.exp δ₀) * Dc ^ 32) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max D₁ (Real.exp (2 * |Cs| + 2)), C, hC0, ?_⟩
  intro D hD m _hm hmL u w hwu hwu' _hub hwc
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hDexp : Real.exp (2 * |Cs| + 2) ≤ D := le_trans (le_max_right _ _) hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDexp
  have hL : 2 * |Cs| + 2 ≤ logScale D := by
    unfold logScale
    rw [← Real.log_exp (2 * |Cs| + 2)]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hCs := abs_nonneg Cs
  have hlevel_pos : (0 : ℝ) < (level f : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) f.one_le_q)
  set K0 : ℝ := Real.sqrt (level f : ℝ) * D / (2 * Real.pi) with hK0
  have hK0pos : 0 < K0 := by positivity
  set β : ℝ := Real.log K0 with hβ
  have hcE : ∀ s : ℝ, 0 < s → logConductor f D s = Real.log s + β := by
    intro s hs
    unfold logConductor conductorScale
    rw [show Real.sqrt (level f : ℝ) * D * s / (2 * Real.pi) = K0 * s by rw [hK0]; ring,
      Real.log_mul hK0pos.ne' hs.ne', hβ]
    ring
  have hcge : ∀ s ∈ Set.Icc (ae / 2) af, logScale D - |Cs| ≤ logConductor f D s := by
    intro s hs
    have h := hscale D hD1 s hs
    have := (abs_le.mp (h.trans (le_abs_self Cs))).1
    linarith
  have hhalf : 0 < ae / 2 := half_pos hae
  have hcmin : 2 ≤ Real.log (ae / 2) + β := by
    have h := hcge (ae / 2) ⟨le_rfl, by linarith⟩
    rw [hcE _ hhalf] at h
    linarith
  have hmaps : ∀ s, ae / 2 < s → 1 ≤ Real.log s + β := by
    intro s hs
    have := Real.log_le_log hhalf hs.le
    linarith
  set cm : ℝ := lowerLogScale f D a₀ with hcmdef
  have hcmE : cm = Real.log a₀ + β := by rw [hcmdef, lowerLogScale, hcE a₀ ha₀]
  have hcm0 : 0 < cm := by
    rw [hcmE]; have := hmaps a₀ (by linarith); linarith
  have hu : 0 < u := by
    by_contra hu
    push Not at hu
    linarith
  have hw : 0 < w := by linarith
  set A₁ : ℝ := w * cm with hA₁
  set A₂ : ℝ := u * cm with hA₂
  have h1A : 1 ≤ A₁ := hwc
  have h12A : A₁ ≤ A₂ := mul_le_mul_of_nonneg_right hwu'.le hcm0.le
  set κ : ℝ := halfWeight f with hκdef
  set W' : ℝ → ℝ → ℂ := fun y n =>
    ((monomialProfile κ (logConductor f D y) cm w m n : ℝ) : ℂ) -
      ((monomialProfile κ (logConductor f D y) cm u m n : ℝ) : ℂ) with hW'
  have hHdef : monomialBandTransferProfile f D ae a₀ a₁ af u w m =
      transferLift ae a₀ a₁ af (numeratorLength f D a₀ ae af w) W' := rfl
  -- joint smoothness on an open neighbourhood of `I^ext × (0, ∞)`
  set U : Set (ℝ × ℝ) := {p | ae / 2 < p.1} ∩ {p | 0 < p.2} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (logConductor f D p.1, p.2)) U := by
    have hl : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.log p.1 + β) U :=
      (Real.contDiffOn_log.comp contDiffOn_fst (fun p hp => by
        have : 0 < p.1 := lt_trans hhalf hp.1
        exact ne_of_gt this)).add contDiffOn_const
    refine (hl.prodMk contDiffOn_snd).congr ?_
    intro p hp
    simp only [hcE p.1 (lt_trans hhalf hp.1)]
  have hφmaps : Set.MapsTo (fun p : ℝ × ℝ => (logConductor f D p.1, p.2)) U
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    intro p hp
    refine ⟨?_, hp.2⟩
    change 0 < logConductor f D p.1
    rw [hcE p.1 (lt_trans hhalf hp.1)]
    have := hmaps p.1 hp.1
    linarith
  have hprof : ∀ v : ℝ, 0 < v → ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((monomialProfile κ (logConductor f D p.1) cm v m p.2 : ℝ) : ℂ)) U := by
    intro v hv
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((monomialProfile_contDiffOn hκ hcm0 hv m).comp hφ hφmaps)
  have hWs : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W') U := (hprof w hw).sub (hprof u hu)
  have hWat : ∀ p ∈ Set.Icc ae af ×ˢ Set.Ioi (0 : ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry W') p := by
    intro p hp
    have hpU : p ∈ U := ⟨show ae / 2 < p.1 by linarith [hp.1.1], hp.2⟩
    exact hWs.contDiffAt (hU.mem_nhds hpU)
  -- the band kernel integral
  set ν : MeasureTheory.Measure ℝ := (gammaMeasure κ).restrict (Set.Ioi 0) with hν
  set Q : ℝ → ℝ := fun a => ∫ x, monomialBandKernel A₁ A₂ m (a + Real.log x) ∂ν with hQ
  have hQs : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_integral_comp_add_log hκ
      (monomialBandKernel_hasBoundedDerivs m h1A h12A)
  -- raw bound
  set Araw : ℝ := (Nat.factorial 32 : ℝ) * (Kall * (1 + (m : ℝ)) ^ 44 * (u ^ m * Real.exp δ₀)) *
    Dc ^ 32 with hAraw
  have hAraw0 : 0 ≤ Araw := by positivity
  have hraw : ∀ h ≤ 32, ∀ k ≤ 12, ∀ y ∈ Set.Icc ae af, ∀ n ≥ (1 / 2 : ℝ),
      ‖iteratedDeriv h (fun z : ℝ =>
        ((logarithmicDerivative^[k]) (fun t : ℝ => W' z t)) n) y‖ ≤ Araw := by
    intro h hh k hk y hy n hn
    have hn0 : 0 < n := by linarith
    have hy0 : 0 < y := lt_of_lt_of_le hae hy.1
    have hQk' : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k Q) := by
      rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv k hQs
    set Rn : ℝ → ℝ := fun c => (c ^ m)⁻¹ * ((-1) ^ k * iteratedDeriv k Q (c - Real.log n))
      with hRn
    have hEq : Set.EqOn (fun z : ℝ => ((logarithmicDerivative^[k]) (fun t : ℝ => W' z t)) n)
        (fun z : ℝ => ((Rn (Real.log z + β) : ℝ) : ℂ)) (Set.Ioi (ae / 2)) := by
      intro z hz
      have hz0 : 0 < z := lt_trans hhalf hz
      have hcz : logConductor f D z = Real.log z + β := hcE z hz0
      have hczpos : 0 < logConductor f D z := by
        rw [hcz]; have := hmaps z hz; linarith
      have heq : Set.EqOn (fun t : ℝ => W' z t)
          (fun t : ℝ => (((logConductor f D z ^ m)⁻¹ *
            Q (logConductor f D z - Real.log t) : ℝ) : ℂ)) (Set.Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := ht
        simp only [hW', ← Complex.ofReal_sub]
        rw [monomialProfile_sub_eq_integral_bandKernel hκ hczpos hcm0 hw hu ht0 m]
      have h1 := LogJet.logarithmicDerivative_iterate_eqOn heq isOpen_Ioi k hn0
      simp only at h1 ⊢
      rw [h1, logarithmicDerivative_iterate_comp_sub_log _ m k hQs hn0, hcz]
    rw [hEq.iteratedDeriv_of_isOpen isOpen_Ioi h (show ae / 2 < y by linarith [hy.1]),
      iteratedDeriv_ofReal_comp, Complex.norm_real, Real.norm_eq_abs]
    have hRs : ContDiffOn ℝ (⊤ : ℕ∞) Rn (Set.Ioi 0) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun c : ℝ => (c ^ m)⁻¹) (Set.Ioi 0) :=
        (contDiffOn_id.pow m).inv (fun c hc => pow_ne_zero m (ne_of_gt hc))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun c : ℝ => (-1) ^ k * iteratedDeriv k Q (c - Real.log n)) :=
        contDiff_const.mul (hQk'.comp (contDiff_id.sub contDiff_const))
      exact h1.mul h2.contDiffOn
    set CR : ℝ := Kall * (1 + (m : ℝ)) ^ 44 * (u ^ m * Real.exp δ₀) with hCR
    have hCR0 : 0 ≤ CR := by positivity
    have hcy : logConductor f D y = Real.log y + β := hcE y hy0
    have hc₀ : 1 ≤ Real.log y + β := hmaps y (by linarith [hy.1])
    have hmc : (m : ℝ) ≤ Real.log y + β := by
      have := hcge y ⟨by linarith [hy.1], hy.2⟩
      rw [hcy] at this
      linarith
    have hratio : ((Real.log y + β) ^ m)⁻¹ * A₂ ^ m ≤ u ^ m * Real.exp δ₀ := by
      have hdiff : cm - (Real.log y + β) ≤ δ₀ := by
        rw [hcmE, hδ₀def]
        have := Real.log_le_log hae hy.1
        linarith
      exact inv_pow_mul_pow_le_pow_mul_exp (by linarith) hcm0.le hu.le hδ₀ hdiff hmc
    have hCRb : ∀ i ≤ h, |iteratedDeriv i Rn (Real.log y + β)| ≤ CR := by
      intro i hi
      have := hKall A₁ A₂ m k (Real.log n) (Real.log y + β) i h1A h12A hc₀ (hi.trans hh) hk
      refine this.trans ?_
      rw [hCR]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    have hb := abs_iteratedDeriv_comp_log_add_le hae hRs
        (fun s hs => by have := hmaps s hs; linarith)
      hy.1 hh hCR0 hCRb
    calc
      |iteratedDeriv h (fun z => Rn (Real.log z + β)) y| ≤
          (Nat.factorial 32 : ℝ) * CR * (max 1 (32 / ae)) ^ 32 := hb
      _ = Araw := by rw [hAraw, hCR, hDc]
  obtain ⟨hpt, hsem⟩ := hlift (numeratorLength f D a₀ ae af w) Araw W' hAraw0 hWat hraw
  have hfinal : Clift * Araw = C * (1 + (m : ℝ)) ^ 44 * u ^ m := by
    rw [hAraw, hCdef]; ring
  rw [hHdef]
  refine ⟨fun h hh k hk t x => (hpt h hh k hk t x).trans_eq hfinal, hsem.trans_eq hfinal⟩

/-! ### The completed uninserted norm -/

/-- A pointwise comparison `‖A Δ‖ ≤ K ‖B Δ‖` on the family passes to the weighted norms. -/
private lemma weightedNorm_le_const_mul {I : Finset ℤ} {Phi : ℝ → ℝ} {D K : ℝ}
    {A B : ℤ → ℂ} (hPhi : ∀ x, 0 ≤ Phi x) (hK : 0 ≤ K)
    (h : ∀ Δ ∈ I, ‖A Δ‖ ≤ K * ‖B Δ‖) :
    weightedNorm I Phi D A ≤ K * weightedNorm I Phi D B := by
  unfold weightedNorm
  have hK' : K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK).symm
  rw [hK', ← Real.sqrt_mul (sq_nonneg K)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Δ hΔ
  have h1 : ‖A Δ‖ ^ 2 ≤ (K * ‖B Δ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h Δ hΔ) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (hPhi (|(Δ : ℝ)| / D))
  nlinarith [h2]

/-- A uniform pointwise bound `‖A Δ‖ ≤ b` on a family contained in a fixed finite set `S`,
with a weight in `[0, P]`, bounds the weighted norm by `√(|S| P) b`. -/
private lemma weightedNorm_le_of_subset {I S : Finset ℤ} {Phi : ℝ → ℝ} {D b P : ℝ}
    {A : ℤ → ℂ} (hPhi : ∀ x, 0 ≤ Phi x) (hP : 0 ≤ P) (hPhi1 : ∀ x, Phi x ≤ P) (hb : 0 ≤ b)
    (hIS : I ⊆ S) (h : ∀ Δ ∈ I, ‖A Δ‖ ≤ b) :
    weightedNorm I Phi D A ≤ Real.sqrt ((S.card : ℝ) * P) * b := by
  unfold weightedNorm
  have hb' : b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
  rw [hb', ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hP)]
  apply Real.sqrt_le_sqrt
  calc
    ∑ Δ ∈ I, Phi (|(Δ : ℝ)| / D) * ‖A Δ‖ ^ 2 ≤ ∑ _Δ ∈ I, P * b ^ 2 := by
      apply Finset.sum_le_sum
      intro Δ hΔ
      have h1 : ‖A Δ‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h Δ hΔ) 2
      have h0 := hPhi (|(Δ : ℝ)| / D)
      have h01 := hPhi1 (|(Δ : ℝ)| / D)
      exact mul_le_mul h01 h1 (sq_nonneg _) hP
    _ = (I.card : ℝ) * P * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (S.card : ℝ) * P * b ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
      apply mul_le_mul_of_nonneg_right _ hP
      exact_mod_cast Finset.card_le_card hIS

/-- The real Gamma function is bounded on `[κ, κ + 1]` for `κ > 0`. -/
private lemma exists_Gamma_bound_Icc {κ : ℝ} (hκ : 0 < κ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ σ ∈ Set.Icc κ (κ + 1), ‖Real.Gamma σ‖ ≤ G := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc κ (κ + 1)) := by
    intro σ hσ
    have hσpos : 0 < σ := lt_of_lt_of_le hκ hσ.1
    refine (Real.differentiableAt_Gamma (fun m => ?_)).continuousAt.continuousWithinAt
    have : -(m : ℝ) ≤ 0 := by simp
    linarith
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max G 0, le_max_right _ _, fun σ hσ => (hG σ hσ).trans (le_max_left _ _)⟩

/-- The pointwise comparison of the completed central value with the twisted `L`-value on the
line `Re z = 1/L`: for fundamental `Δ` with `√q_Δ/(2π) ≤ R`, `1 ≤ R`, and `L ≥ 8`,
`‖Λ*_{f,Δ}(1/L + it)‖ ≤ R^{1/L} (G/‖Γ(κ)‖) ‖L(1/2 + 1/L + it, f ⊗ χ_Δ)‖`. -/
private lemma primitiveCentralCompletion_norm_le (f : HolomorphicNewform)
    {Δ : ℤ} {L : ℝ} (hL : 8 ≤ L) (t : ℝ) {R G : ℝ}
    (hR1 : 1 ≤ R)
    (hR : Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) ≤ R)
    (hG : ∀ σ ∈ Set.Icc ((weight f : ℝ) / 2) ((weight f : ℝ) / 2 + 1), ‖Real.Gamma σ‖ ≤ G) :
    ‖primitiveCentralCompletion f Δ (((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      R ^ (1 / L) * (G / ‖Complex.Gamma ((weight f : ℂ) / 2)‖) *
        ‖twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hLpos : 0 < L := by linarith
  have hx : 0 < 1 / L := one_div_pos.mpr hLpos
  have hx1 : 1 / L ≤ 1 := by
    rw [div_le_one hLpos]; linarith
  have hk : (2 : ℝ) ≤ (weight f : ℝ) := by
    exact_mod_cast f.two_le_k
  set z : ℂ := ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I with hz
  have hzre : z.re = 1 / L := by simp [z]
  have hre : ((weight f : ℂ) / 2 + z).re = (weight f : ℝ) / 2 + 1 / L := by
    rw [Complex.add_re, hzre]
    simp
  have hrepos : 0 < ((weight f : ℂ) / 2 + z).re := by
    rw [hre]; positivity
  rw [primitiveCentralCompletion_eq_gamma_mul_twistL f hrepos]
  have harg : (1 / 2 : ℂ) + z = (1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    rw [hz]; ring
  rw [harg, norm_mul, norm_mul, norm_div]
  have hlev : (0 : ℝ) < Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) := by
    apply div_pos _ (by positivity)
    apply Real.sqrt_pos.mpr
    exact_mod_cast (primitiveTwist f Δ).one_le_q
  have hcpow : ‖(((Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ z)‖ ≤
      R ^ (1 / L) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlev, hzre]
    exact Real.rpow_le_rpow hlev.le hR hx.le
  have hgam : ‖Complex.Gamma ((weight f : ℂ) / 2 + z)‖ ≤ G := by
    refine (Complex.Gamma.norm_le_Gamma_re hrepos).trans ?_
    rw [hre]
    refine le_trans (le_abs_self _) ?_
    have := hG ((weight f : ℝ) / 2 + 1 / L) ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using this
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG ((weight f : ℝ) / 2) ⟨le_rfl, by linarith⟩)
  have hRpow0 : 0 ≤ R ^ (1 / L) := Real.rpow_nonneg (by linarith) _
  have hdiv : ‖Complex.Gamma ((weight f : ℂ) / 2 + z)‖ / ‖Complex.Gamma ((weight f : ℂ) / 2)‖ ≤
      G / ‖Complex.Gamma ((weight f : ℂ) / 2)‖ :=
    div_le_div_of_nonneg_right hgam (norm_nonneg _)
  have hdiv0 : 0 ≤ G / ‖Complex.Gamma ((weight f : ℂ) / 2)‖ := div_nonneg hG0 (norm_nonneg _)
  gcongr

/-- `√q_Δ / (2π) ≤ max 1 c · D` for a fundamental `Δ` with `|Δ| ≤ a₁ D`, where
`c = √q_f · a₁ / (2π)` and `D ≥ 1`. -/
private lemma twistScale_le (f : HolomorphicNewform) {Δ : ℤ}
    (hfund : IsFundamental Δ) {a₁ D : ℝ} (hD : 1 ≤ D)
    (hΔ : |(Δ : ℝ)| ≤ a₁ * D) :
    Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi) ≤
      max 1 (Real.sqrt (level f : ℝ) * a₁ / (2 * Real.pi)) * D := by
  have hle : (level (primitiveTwist f Δ) : ℝ) ≤ (level f : ℝ) * (|(Δ : ℝ)|) ^ 2 := by
    have h := level_primitiveTwist_le f hfund
    have h' : ((level (primitiveTwist f Δ) : ℕ) : ℝ) ≤ ((level f * Δ.natAbs ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs] at h'
    simpa [Int.cast_abs] using h'
  have hsq : Real.sqrt (level (primitiveTwist f Δ) : ℝ) ≤ Real.sqrt (level f : ℝ) * |(Δ : ℝ)| := by
    calc
      Real.sqrt (level (primitiveTwist f Δ) : ℝ) ≤ Real.sqrt ((level f : ℝ) * |(Δ : ℝ)| ^ 2) :=
        Real.sqrt_le_sqrt hle
      _ = Real.sqrt (level f : ℝ) * |(Δ : ℝ)| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hq0 : 0 ≤ Real.sqrt (level f : ℝ) := Real.sqrt_nonneg _
  calc
    Real.sqrt (level (primitiveTwist f Δ) : ℝ) / (2 * Real.pi)
        ≤ Real.sqrt (level f : ℝ) * (a₁ * D) / (2 * Real.pi) := by
          apply div_le_div_of_nonneg_right _ h2pi.le
          exact hsq.trans (mul_le_mul_of_nonneg_left hΔ hq0)
    _ = (Real.sqrt (level f : ℝ) * a₁ / (2 * Real.pi)) * D := by ring
    _ ≤ max 1 (Real.sqrt (level f : ℝ) * a₁ / (2 * Real.pi)) * D :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **Completed uninserted norm.** For `L ≥ 8` and real `t`,
`‖Λ*_{f,Δ}(1/L + it)‖_{2,Φ} ≤ C √D L (1 + |t|)²`, the weighted norm being taken over the native
averaging family `𝒜_{f,s₀,r₀}(D)` with a smooth nonnegative weight `Φ` whose support lies in
`I = [a₀, a₁]`. -/
theorem completed_weightedNorm_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {s₀ r₀ : ℤ} (hs : s₀ = 1 ∨ s₀ = -1) (hr : IsCoprime r₀ (classModulus f : ℤ))
    (hsr : s₀ * r₀ ≡ 1 [ZMOD 4]) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀)
    (Φ : ℝ → ℝ) (hΦs : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hΦ : tsupport Φ ⊆ Set.Icc a₀ a₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 < D → 8 ≤ logScale D → ∀ t : ℝ,
      weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
          (fun Δ => primitiveCentralCompletion f Δ
            (((1 / logScale D : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤
        C * Real.sqrt D * logScale D * (1 + |t|) ^ 2 := by
  classical
  -- the weight
  have hΦnn : ∀ x, 0 ≤ Φ x := hΦ0
  have hΦsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := hΦs
  have hcpt : HasCompactSupport Φ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hΦ
  rcases le_or_gt a₀ a₁ with ha₀₁ | ha₁₀
  swap
  · -- empty support: the weight vanishes identically
    have hz : ∀ x, Φ x = 0 := by
      intro x
      by_contra hx
      have := hΦ (subset_tsupport _ hx)
      exact absurd (this.1.trans this.2) (not_le.mpr ha₁₀)
    refine ⟨0, le_rfl, fun D _ _ t => ?_⟩
    unfold weightedNorm
    simp [hz]
  have ha₁ : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  obtain ⟨P, hPb⟩ := hΦs.continuous.bddAbove_range_of_hasCompactSupport hcpt
  have hΦle : ∀ x, Φ x ≤ P := fun x => hPb ⟨x, rfl⟩
  have hPΦ0 : 0 ≤ P := (hΦ0 0).trans (hΦle 0)
  obtain ⟨D₀, Cb, hbig⟩ := twistL_globalNorm_le hRP f s₀ r₀ hs.symm hr hsr ha₀
    Φ hΦnn hΦsmooth hcpt
  -- the finite set of discriminants below the threshold
  set N : ℤ := ⌈a₁ * max D₀ 1⌉ with hN
  set S : Finset ℤ := (Finset.Icc (-N) N).filter IsFundamental with hS
  have hconv : ∀ Δ ∈ S, ∃ C : ℝ, ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖twistL f Δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ ((1 - σ) + 1) :=
    fun Δ _ => hRP.exists_norm_twistL_le f Δ 1 one_pos
  choose! Cc hCc using hconv
  set M : ℝ := ∑ Δ ∈ S, |Cc Δ| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun Δ _ => abs_nonneg _)
  -- the Gamma factor
  have hκ : 0 < (weight f : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (weight f : ℝ) := by exact_mod_cast f.two_le_k
    linarith
  obtain ⟨G, hG0, hG⟩ := exists_Gamma_bound_Icc hκ
  set c : ℝ := max 1 (Real.sqrt (level f : ℝ) * a₁ / (2 * Real.pi)) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hdiv0 : 0 ≤ G / ‖Complex.Gamma ((weight f : ℂ) / 2)‖ := div_nonneg hG0 (norm_nonneg _)
  set K : ℝ := c * Real.exp 1 * (G / ‖Complex.Gamma ((weight f : ℂ) / 2)‖) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos 1).le) hdiv0
  set C' : ℝ := max Cb 0 + Real.sqrt ((S.card : ℝ) * P) * M with hC'
  have hC'0 : 0 ≤ C' := add_nonneg (le_max_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hM0)
  refine ⟨K * C', mul_nonneg hK0 hC'0, ?_⟩
  intro D hD hL t
  set L := logScale D with hLdef
  have hLpos : 0 < L := by linarith
  have hD1 : 1 ≤ D := by
    by_contra hlt
    push Not at hlt
    have : Real.log D < 0 := Real.log_neg hD hlt
    have : L < 0 := by rw [hLdef]; exact this
    linarith
  have hx : 0 < 1 / L := one_div_pos.mpr hLpos
  have hx8 : 1 / L ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hL
  -- members of the family
  have hmem : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
      IsFundamental Δ ∧ |(Δ : ℝ)| ≤ a₁ * D := by
    intro Δ hΔ
    unfold nativeAveragingFamily at hΔ
    rw [Finset.mem_filter] at hΔ
    exact ⟨(localClass_fundamental_odd_coprime f hs.symm hr hsr hΔ.2.1).1, hΔ.2.2.2⟩
  -- `(c D)^{1/L} ≤ c e`
  have hRpow : (c * D) ^ (1 / L) ≤ c * Real.exp 1 := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    have h1 : c ^ (1 / L) ≤ c := by
      calc
        c ^ (1 / L) ≤ c ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by linarith [hx8])
        _ = c := Real.rpow_one c
    have h2 : D ^ (1 / L) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      have hlog : Real.log D = L := rfl
      rw [hlog]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
  -- Step 1: the completion against the twisted `L`-value
  have hstep1 : weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
        (fun Δ => primitiveCentralCompletion f Δ (((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤
      K * weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
        (fun Δ : ℤ => twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    apply weightedNorm_le_const_mul hΦnn hK0
    intro Δ hΔ
    obtain ⟨hfund, hΔle⟩ := hmem Δ hΔ
    have hR := twistScale_le f hfund hD1 hΔle
    have hcD1 : 1 ≤ c * D := by nlinarith
    refine (primitiveCentralCompletion_norm_le f hL t hcD1 hR hG).trans ?_
    have hn0 : 0 ≤ ‖twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_nonneg _
    have := mul_le_mul_of_nonneg_right hRpow hdiv0
    have := mul_le_mul_of_nonneg_right this hn0
    simpa [hK, mul_assoc] using this
  -- Step 2: the twisted `L`-values
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hT0 : 0 ≤ (1 + |t|) ^ 2 := by positivity
  have hsqD : 1 ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hD1
  have hP0 : 0 ≤ Real.sqrt D * L * (1 + |t|) ^ 2 := by positivity
  have hstep2 : weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
        (fun Δ : ℤ => twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≤
      C' * Real.sqrt D * L * (1 + |t|) ^ 2 := by
    by_cases hDD : D₀ ≤ D
    · have h := hbig D hDD (1 / L) t hx (hx8.trans (by norm_num))
      have hinv : (1 / L)⁻¹ = L := by rw [one_div, inv_inv]
      rw [hinv] at h
      have h1 := mul_le_mul_of_nonneg_right (le_max_left Cb 0) hP0
      have h2 : max Cb 0 * (Real.sqrt D * L * (1 + |t|) ^ 2) ≤
          C' * (Real.sqrt D * L * (1 + |t|) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hP0
        rw [hC']
        linarith [mul_nonneg (Real.sqrt_nonneg ((S.card : ℝ) * P)) hM0]
      calc
        _ ≤ Cb * Real.sqrt D * L * (1 + |t|) ^ 2 := h
        _ = Cb * (Real.sqrt D * L * (1 + |t|) ^ 2) := by ring
        _ ≤ C' * (Real.sqrt D * L * (1 + |t|) ^ 2) := h1.trans h2
        _ = C' * Real.sqrt D * L * (1 + |t|) ^ 2 := by ring
    · push Not at hDD
      have hsub : nativeAveragingFamily f s₀ r₀ D a₀ a₁ ⊆ S := by
        intro Δ hΔ
        obtain ⟨hfund, hΔle⟩ := hmem Δ hΔ
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨?_, hfund⟩
        have hle1 : |(Δ : ℝ)| ≤ a₁ * max D₀ 1 :=
          hΔle.trans (mul_le_mul_of_nonneg_left (hDD.le.trans (le_max_left _ _)) ha₁.le)
        have hle2 : |(Δ : ℝ)| ≤ (N : ℝ) := hle1.trans (Int.le_ceil _)
        have hle3 : |Δ| ≤ N := by
          have : ((|Δ| : ℤ) : ℝ) ≤ (N : ℝ) := by simpa [Int.cast_abs] using hle2
          exact_mod_cast this
        exact abs_le.mp hle3
      have hpt : ∀ Δ ∈ nativeAveragingFamily f s₀ r₀ D a₀ a₁,
          ‖twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            M * (1 + |t|) ^ 2 := by
        intro Δ hΔ
        have hΔS := hsub hΔ
        have harg : (1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I =
            (((1 / 2 + 1 / L : ℝ)) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        have hσ0 : (0 : ℝ) ≤ 1 / 2 + 1 / L := by linarith
        have hσ1 : 1 / 2 + 1 / L ≤ (1 : ℝ) := by linarith
        refine (hCc Δ hΔS (1 / 2 + 1 / L) t hσ0 hσ1).trans ?_
        have hexp : (1 + |t|) ^ ((1 - (1 / 2 + 1 / L)) + 1) ≤ (1 + |t|) ^ 2 := by
          calc
            (1 + |t|) ^ ((1 - (1 / 2 + 1 / L)) + 1) ≤ (1 + |t|) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
            _ = (1 + |t|) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hpos : 0 ≤ (1 + |t|) ^ ((1 - (1 / 2 + 1 / L)) + 1) :=
          Real.rpow_nonneg (by linarith) _
        have hCM : |Cc Δ| ≤ M := by
          rw [hM]
          exact Finset.single_le_sum (f := fun Δ => |Cc Δ|) (fun _ _ => abs_nonneg _) hΔS
        calc
          Cc Δ * (1 + |t|) ^ ((1 - (1 / 2 + 1 / L)) + 1)
              ≤ |Cc Δ| * (1 + |t|) ^ ((1 - (1 / 2 + 1 / L)) + 1) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hpos
          _ ≤ M * (1 + |t|) ^ 2 := mul_le_mul hCM hexp hpos hM0
      have h := weightedNorm_le_of_subset (D := D) hΦnn hPΦ0 hΦle (mul_nonneg hM0 hT0) hsub hpt
      have hSD : 1 ≤ Real.sqrt D * L := by nlinarith
      have hA0 : 0 ≤ Real.sqrt ((S.card : ℝ) * P) * M := mul_nonneg (Real.sqrt_nonneg _) hM0
      calc
        _ ≤ Real.sqrt ((S.card : ℝ) * P) * (M * (1 + |t|) ^ 2) := h
        _ = (Real.sqrt ((S.card : ℝ) * P) * M) * 1 * (1 + |t|) ^ 2 := by ring
        _ ≤ (Real.sqrt ((S.card : ℝ) * P) * M) * (Real.sqrt D * L) * (1 + |t|) ^ 2 := by
          gcongr
        _ ≤ C' * (Real.sqrt D * L) * (1 + |t|) ^ 2 := by
          gcongr
          rw [hC']
          linarith [le_max_right Cb 0]
        _ = C' * Real.sqrt D * L * (1 + |t|) ^ 2 := by ring
  calc
    _ ≤ K * weightedNorm (nativeAveragingFamily f s₀ r₀ D a₀ a₁) Φ D
        (fun Δ : ℤ => twistL f Δ ((1 / 2 : ℂ) + ((1 / L : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      hstep1
    _ ≤ K * (C' * Real.sqrt D * L * (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hK0
    _ = K * C' * Real.sqrt D * L * (1 + |t|) ^ 2 := by ring

end AnalyticRankExpDecay
