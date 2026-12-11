module

public import AnalyticRankExpDecay.Detector.Defs
public import AnalyticRankExpDecay.Mollifier.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

import AnalyticRankExpDecay.Analysis.Calculus.LogarithmicJets
import AnalyticRankExpDecay.Detector.BandTail
import AnalyticRankExpDecay.Detector.MonomialProfileDerivatives
import AnalyticRankExpDecay.Detector.TransferLift
import AnalyticRankExpDecay.SecondMoment.FixedEstimates
import Mathlib.Tactic.Lemma
import Mathlib.CategoryTheory.Category.Init
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The monomial transfer seminorm and the band truncation

Two estimates for the monomial pieces `𝖧_{b,m}` of the detector, for `D` above a fixed threshold
and `268 ≤ m ≤ L/16` (`L = log D`, `b = 1/16`).

* The transfer profile `𝖧_{b,m} = 𝒯_{Y_b} W_{b,m}` multiplies `(y, n) ↦ W_{b,m}(c_f(D, y), n)` by
  the averaging cutoff in `y` and by `m₂(n) = χ_low(n) ψ_num(n / Y_b)`. Its logarithmic
  `n`-derivatives are binomial sums of the profile slices `c ↦ c^{-m} J_j(λ - c)`
  (`Detector/MonomialProfileDerivatives`), whose `y`-derivatives are bounded uniformly; this
  bounds the transfer seminorm by `C (1 + m)^44`.
* Truncating the band coefficient sum of `W_{w,m} - W_{u,m}` at `2 Y_w` costs at most
  `C u^m D^C e^{-L²/4}` (`Detector/BandTail`, with `|λ_f(n)| ≤ d(n)` from `RamanujanPetersson`).

## Main results

* `monomialTransfer_seminorm_le`: `𝓜(𝖧_{b,m}) ≤ C (1 + m)^44`.
* `monomial_band_truncation_error_le`: the band truncation error is `≤ C u^m D^C e^{-L²/4}`.

## References

* *Exponential tails for analytic ranks of quadratic twists*, Lemma 9.1 (truncation and derivative
  estimates).
-/

@[expose] public section

namespace AnalyticRankExpDecay

open MeasureTheory Set Filter Topology Polynomial

private lemma contDiffAt_profileSlice_comp_log {κ cmin v β s₀ : ℝ} (hκ : 0 < κ) (hcmin : 0 < cmin)
    (hv : 0 < v)
    (hβ : 0 < β) (hs₀ : 0 < s₀) (hβs₀ : 1 ≤ β * s₀) (m j : ℕ) (lam : ℝ) {s : ℝ} (hs : s₀ < s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (((Real.Gamma κ)⁻¹ *
      profileSlice κ cmin v m j lam (Real.log (β * s)) : ℝ) : ℂ)) s := by
  have hs0 : 0 < s := lt_trans hs₀ hs
  have hpos : 0 < Real.log (β * s) :=
    Real.log_pos (lt_of_le_of_lt hβs₀ (mul_lt_mul_of_pos_left hs hβ))
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (profileSlice κ cmin v m j lam) (Real.log (β * s)) :=
    (profileSlice_contDiffOn hκ hcmin hv m j lam).contDiffAt (isOpen_Ioi.mem_nhds hpos)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => Real.log (β * s)) s :=
    (Real.contDiffAt_log.mpr (mul_pos hβ hs0).ne').comp s
        (contDiff_const.mul contDiff_id).contDiffAt
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => profileSlice κ cmin v m j lam (Real.log (β * s))) s :=
    ContDiffAt.comp (g := profileSlice κ cmin v m j lam) (f := fun s => Real.log (β * s)) s h1 h2
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp s (contDiffAt_const.mul h3)

private lemma norm_iteratedDeriv_profileSlice_comp_log_le {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (cmin v β τ s₀ t lam : ℝ) (m j i : ℕ), 0 < cmin → 0 < v → 0 < β →
      0 < τ → 0 < s₀ → 1 ≤ β * s₀ → s₀ < t → τ ≤ t →
      8 * (m : ℝ) ≤ Real.log (β * t) → (m : ℝ) + 32 ≤ Real.log (β * t) →
      -Real.log 2 ≤ lam → j ≤ 12 → i ≤ 32 →
      ‖iteratedDeriv i (fun s => (((Real.Gamma κ)⁻¹ *
          profileSlice κ cmin v m j lam (Real.log (β * s)) : ℝ) : ℂ)) t‖ ≤
        (Real.Gamma κ)⁻¹ * ((Nat.factorial 32 : ℝ) * (2 ^ 32 * M) * (32 / τ + 1) ^ 32) := by
  obtain ⟨M, hM0, hM⟩ := iteratedDerivWithin_profileSlice_comp_log_le hκ
  refine ⟨M, hM0, ?_⟩
  intro cmin v β τ s₀ t lam m j i hcmin hv hβ hτ hs₀ hβs₀ hst hτt hc8 hc32 hlam hj hi
  have hκ0 : 0 < κ := by linarith
  set g : ℝ → ℝ := fun s => (Real.Gamma κ)⁻¹ * profileSlice κ cmin v m j lam (Real.log (β * s))
  have hgc : ContDiffAt ℝ (⊤ : ℕ∞) g t := by
    have := contDiffAt_profileSlice_comp_log hκ0 hcmin hv hβ hs₀ hβs₀ m j lam hst
    have hg' : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => profileSlice κ cmin v m j lam
        (Real.log (β * s))) t := by
      have hs0 : 0 < t := lt_trans hs₀ hst
      have hpos : 0 < Real.log (β * t) :=
        Real.log_pos (lt_of_le_of_lt hβs₀ (mul_lt_mul_of_pos_left hst hβ))
      exact ((profileSlice_contDiffOn hκ0 hcmin hv m j lam).contDiffAt
          (isOpen_Ioi.mem_nhds hpos)).comp t
        ((Real.contDiffAt_log.mpr (mul_pos hβ hs0).ne').comp t
            (contDiff_const.mul contDiff_id).contDiffAt)
    exact contDiffAt_const.mul hg'
  have e1 : ‖iteratedDeriv i (fun s => ((g s : ℝ) : ℂ)) t‖ = ‖iteratedDeriv i g t‖ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hgc (WithTop.coe_le_coe.mpr le_top)
  rw [e1]
  have e2 : iteratedDeriv i g t = (Real.Gamma κ)⁻¹ *
      iteratedDeriv i (fun s => profileSlice κ cmin v m j lam (Real.log (β * s))) t :=
    iteratedDeriv_const_mul_field _ _
  rw [e2, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hκ0))]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (Real.Gamma_pos_of_pos hκ0)).le
  rw [← iteratedDerivWithin_of_isOpen (s := Ioi s₀) isOpen_Ioi hst]
  refine (hM cmin v β τ s₀ t lam m j i hcmin hv hβ hτ hs₀ hβs₀ hst hτt hc8 hc32 hlam hj hi).trans ?_
  have h1 : (i.factorial : ℝ) ≤ Nat.factorial 32 := by exact_mod_cast Nat.factorial_le hi
  have h2 : (32 / τ + 1) ^ i ≤ (32 / τ + 1) ^ 32 :=
    pow_le_pow_right₀ (by have : 0 ≤ 32 / τ := by positivity
                          linarith) hi
  have : 0 ≤ 2 ^ 32 * M := by positivity
  calc (i.factorial : ℝ) * (2 ^ 32 * M) * (32 / τ + 1) ^ i
      ≤ (Nat.factorial 32 : ℝ) * (2 ^ 32 * M) * (32 / τ + 1) ^ 32 := by gcongr
    _ = _ := rfl

private lemma iteratedDeriv_zero_fun (h : ℕ) (t : ℝ) :
    iteratedDeriv h (fun _ : ℝ => (0 : ℂ)) t = 0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [iteratedDeriv_succ', deriv_const']; exact ih

private lemma iteratedDeriv_eq_zero_of_eventuallyEq_zero {g : ℝ → ℂ} {t : ℝ}
    (hg : g =ᶠ[𝓝 t] fun _ => 0)
    (h : ℕ) : iteratedDeriv h g t = 0 := by
  rw [hg.iteratedDeriv_eq, iteratedDeriv_zero_fun]

private lemma averagingCutoff_eq_zero_of_not_mem {ae a₀ a₁ af : ℝ} (h0 : ae < a₀) (h1 : a₁ < af)
    {s : ℝ}
    (hs : s ∉ Icc ae af) : averagingCutoff ae a₀ a₁ af s = 0 := by
  unfold averagingCutoff
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · rw [detectorCutoff_eq_zero (show (s - ae) / (a₀ - ae) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
  · rw [detectorCutoff_eq_zero (show (af - s) / (af - a₁) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- **Full monomial seminorm.** For `D` above one fixed threshold and `268 ≤ m ≤ L/16`, with
`b = 1/16`, the transfer seminorm `𝓜(𝖧_{b,m})` is at most `C (1 + m)^44`. The conclusion
records both that every derivative in the defining set of `𝓜` is bounded by `C (1 + m)^44` (so
that the supremum is a genuine one, not the convention-value `0` of an unbounded set) and that
`𝓜(𝖧_{b,m}) ≤ C (1 + m)^44`. -/
theorem monomialTransfer_seminorm_le (f : HolomorphicNewform)
    {ae a₀ a₁ af : ℝ}
    (hae : 0 < ae) (h0 : ae < a₀) (h1 : a₁ < af) :
    ∃ D₀ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      (∀ h : ℕ, h ≤ 32 → ∀ k : ℕ, k ≤ 12 → ∀ t x : ℝ,
        ‖iteratedDeriv h
            (fun s : ℝ => (logarithmicDerivative^[k]
              (fun y : ℝ => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y)) x) t‖ ≤
          C * (1 + (m : ℝ)) ^ 44) ∧
      transferSeminorm (monomialTransferProfile f D ae a₀ a₁ af bandTop m) ≤
        C * (1 + (m : ℝ)) ^ 44 := by
  set κ := halfWeight f with hκdef
  have hκ1 : 1 ≤ κ := one_le_halfWeight f
  have hκ0 : 0 < κ := by linarith
  obtain ⟨MR, hMR0, hMR⟩ := norm_iteratedDeriv_profileSlice_comp_log_le hκ1
  choose Cω hCω hCωb using fun a => exists_norm_iteratedDeriv_averagingCutoff_le h0 h1 a
  choose Cm hCm hCmb using exists_norm_logDeriv_iterate_cutoff_mul_le
  set B₁ := (Real.Gamma κ)⁻¹ * ((Nat.factorial 32 : ℝ) * (2 ^ 32 * MR) * (32 / ae + 1) ^ 32)
  have hB₁ : 0 ≤ B₁ := by
    have := (inv_pos.mpr (Real.Gamma_pos_of_pos hκ0)).le; positivity
  set BQ := ∑ b ∈ Finset.range 13, 2 ^ 12 * Cm b * B₁
  have hBQ : 0 ≤ BQ := Finset.sum_nonneg fun b _ => by have := (hCm b).le; positivity
  set C := ∑ a ∈ Finset.range 33, 2 ^ 32 * Cω a * BQ
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun a _ => by have := (hCω a).le; positivity
  have hq : 0 < Real.sqrt (level f : ℝ) := Real.sqrt_pos.mpr (by
    have : (1:ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
    linarith)
  set γ := Real.log (Real.sqrt (level f : ℝ) * ae / (2 * Real.pi)) with hγ
  refine ⟨Real.exp (2 * |γ| + 64), C, hC0, ?_⟩
  intro D hD m _hm hmL
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hL : 2 * |γ| + 64 ≤ logScale D := by
    unfold logScale; rw [← Real.log_exp (2 * |γ| + 64)]
    exact Real.log_le_log (Real.exp_pos _) hD
  set β := Real.sqrt (level f : ℝ) * D / (2 * Real.pi) with hβdef
  have hβ : 0 < β := by positivity
  have hlc : ∀ s, logConductor f D s = Real.log (β * s) := by
    intro s; simp only [logConductor, conductorScale, hβdef]; congr 1; ring
  have hβae : Real.log (β * ae) = logScale D + γ := by
    simp only [hβdef, hγ, logScale]
    rw [← Real.log_mul hDpos.ne' (by positivity)]; congr 1; ring
  have hγabs : -|γ| ≤ γ := neg_abs_le γ
  have hct : ∀ t, ae ≤ t → logScale D + γ ≤ Real.log (β * t) := by
    intro t ht
    rw [← hβae]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ht hβ.le)
  have hβs₀ : 1 ≤ β * (ae / 2) := by
    have h2 : Real.log 2 ≤ Real.log (β * ae) := by
      rw [hβae]; have := Real.log_two_lt_d9; linarith
    have h3 : 2 ≤ β * ae := by
      rwa [Real.log_le_log_iff (by norm_num) (by positivity)] at h2
    linarith
  have hcpos : ∀ s, ae / 2 < s → 0 < logConductor f D s := by
    intro s hs
    rw [hlc]
    exact Real.log_pos (lt_of_le_of_lt hβs₀ (mul_lt_mul_of_pos_left hs hβ))
  set cm := lowerLogScale f D a₀ with hcm
  have hcm0 : 0 < cm := hcpos a₀ (by linarith)
  have hb : (0:ℝ) < bandTop := by unfold bandTop; norm_num
  set Y := (numeratorLength f D a₀ ae af bandTop : ℝ)
  set ω : ℝ → ℂ := fun s => (averagingCutoff ae a₀ a₁ af s : ℂ)
  set W : ℝ → ℝ → ℂ := fun s y => ((monomialProfile κ (logConductor f D s) cm bandTop m y : ℝ) : ℂ)
  have hH : ∀ s y, monomialTransferProfile f D ae a₀ a₁ af bandTop m s y = ω s *
      (lowerNumeratorCutoff Y y * W s y) := by
    intro s y
    simp only [monomialTransferProfile]
    rw [transferLift_eq_product h0 h1]
    simp only [ω, W, lowerNumeratorCutoff, Y, hκdef, hcm]
    ring
  have hωc : ContDiff ℝ (⊤ : ℕ∞) ω :=
    Complex.ofRealCLM.contDiff.comp (averagingCutoff_contDiff ae a₀ a₁ af)
  have hω0 : ∀ s, s ∉ Icc ae af → ω s = 0 := fun s hs => by
    simp only [ω]; rw [averagingCutoff_eq_zero_of_not_mem h0 h1 hs]; simp
  have hωd0 : ∀ a t, t ∉ Icc ae af → iteratedDeriv a ω t = 0 := by
    intro a t ht
    apply iteratedDeriv_eq_zero_of_eventuallyEq_zero
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    exact hω0 s hs
  have hpt : ∀ h : ℕ, h ≤ 32 → ∀ k : ℕ, k ≤ 12 → ∀ t x : ℝ,
      ‖iteratedDeriv h
          (fun s : ℝ => (logarithmicDerivative^[k]
            (fun y : ℝ => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y)) x) t‖ ≤ C := by
    intro h hh k hk t x
    set G := fun s : ℝ => (logarithmicDerivative^[k]
      (fun y : ℝ => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y)) x
    rcases lt_or_ge x (1 / 2) with hx | hx
    · -- below the lower cutoff everything vanishes
      have hG : G = fun _ => 0 := by
        funext s
        simp only [G]
        have := LogJet.logarithmicDerivative_iterate_eqOn
          (f := fun y => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y)
          (g := fun _ => (0 : ℂ)) (U := Iio (1 / 2))
          (fun y hy => by simp only; rw [hH, lowerNumeratorCutoff_of_lt Y hy]; ring) isOpen_Iio k hx
        rw [this, LogJet.logarithmicDerivative_iterate_const]; simp
      rw [hG, iteratedDeriv_zero_fun, norm_zero]; exact hC0
    -- the product structure in `s`
    set Q : ℝ → ℂ := fun s => (logarithmicDerivative^[k] (fun y => lowerNumeratorCutoff Y y * W s
        y)) x
    have hGQ : G = fun s => ω s * Q s := by
      funext s
      simp only [G, Q]
      by_cases hs : ae / 2 < s
      · have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => lowerNumeratorCutoff Y y * W s y) :=
          contDiff_mul_of_eq_zero_of_lt (lowerNumeratorCutoff_contDiff Y) (δ := 1 / 2) (by norm_num)
              (fun y hy => lowerNumeratorCutoff_of_lt Y hy)
            (monomialProfile_contDiffOn_Ioi hκ0 (hcpos s hs) hcm0 hb m)
        rw [show (fun y => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y) =
          fun y => ω s * (lowerNumeratorCutoff Y y * W s y) from funext (hH s)]
        exact LogJet.logarithmicDerivative_iterate_const_mul hsm k (ω s) x
      · have hs' : s ∉ Icc ae af := fun h' => hs (by linarith [h'.1])
        rw [hω0 s hs', zero_mul]
        rw [show (fun y => monomialTransferProfile f D ae a₀ a₁ af bandTop m s y) = fun _ => 0 by
          funext y; rw [hH, hω0 s hs', zero_mul]]
        rw [LogJet.logarithmicDerivative_iterate_const]; simp
    rcases le_or_gt t (ae / 2) with ht | ht
    · rw [iteratedDeriv_eq_zero_of_eventuallyEq_zero (g := G) ?_ h, norm_zero]
      · exact hC0
      filter_upwards [isOpen_Iio.mem_nhds
          (show t ∈ Iio ae by simp only [mem_Iio]; linarith)] with s hs
      rw [hGQ]; simp only
      rw [hω0 s (fun h' => by simp only [mem_Iio] at hs; linarith [h'.1]), zero_mul]
    -- `t > ae/2`
    set d : ℕ → ℂ := fun b => (logarithmicDerivative^[b] (lowerNumeratorCutoff Y)) x
    set Rr : ℕ → ℝ → ℂ := fun b s => (((Real.Gamma κ)⁻¹ *
      profileSlice κ cm bandTop m (k - b) (Real.log x) (Real.log (β * s)) : ℝ) : ℂ)
    set Qf : ℝ → ℂ := fun s => ∑ b ∈ Finset.range (k + 1), (k.choose b : ℂ) * d b * Rr b s
    have hQ : EqOn Q Qf (Ioi (ae / 2)) := by
      intro s hs
      simp only [Q, Qf, W, Rr, d]
      rw [logarithmicDerivative_iterate_lowerNumeratorCutoff_mul hκ0 (hcpos s hs) hcm0 hb m k Y hx,
          hlc s]
    have hRc : ∀ b, ∀ s, ae / 2 < s → ContDiffAt ℝ (⊤ : ℕ∞) (Rr b) s := fun b s hs =>
      contDiffAt_profileSlice_comp_log hκ0 hcm0 hb hβ (by linarith) hβs₀ m (k - b) (Real.log x) hs
    have hQfc : ContDiffOn ℝ (⊤ : ℕ∞) Qf (Ioi (ae / 2)) := by
      intro s hs
      apply ContDiffAt.contDiffWithinAt
      exact ContDiffAt.sum fun b _ => contDiffAt_const.mul (hRc b s hs)
    have htU : t ∈ Ioi (ae / 2) := ht
    have hev : G =ᶠ[𝓝 t] fun s => ω s * Qf s := by
      filter_upwards [isOpen_Ioi.mem_nhds htU] with s hs
      rw [hGQ]; simp only; rw [hQ hs]
    rw [hev.iteratedDeriv_eq]
    have hL := norm_iteratedFDerivWithin_mul_le hωc.contDiffOn hQfc isOpen_Ioi.uniqueDiffOn htU
      (n := h) (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi htU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
    simp only [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi htU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
    refine hL.trans ?_
    -- bound on the derivatives of `Qf` on the window
    have hQb : ∀ i, i ≤ 32 → t ∈ Icc ae af → ‖iteratedDeriv i Qf t‖ ≤ BQ := by
      intro i hi htI
      have hsum : iteratedDeriv i Qf t =
          ∑ b ∈ Finset.range (k + 1), (k.choose b : ℂ) * d b * iteratedDeriv i (Rr b) t := by
        rw [iteratedDeriv_fun_sum (fun b _ => (contDiffAt_const.mul (hRc b t ht)).of_le
          (WithTop.coe_le_coe.mpr le_top))]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact iteratedDeriv_const_mul _ ((hRc b t ht).of_le (WithTop.coe_le_coe.mpr le_top))
      rw [hsum]
      refine (norm_sum_le _ _).trans ?_
      have hsub : Finset.range (k + 1) ⊆ Finset.range 13 := Finset.range_subset_range.mpr (by omega)
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by
        have := (hCm b).le; positivity)
      apply Finset.sum_le_sum
      intro b hbk
      have hbk' : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbk)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hch : (k.choose b : ℝ) ≤ 2 ^ 12 := by
        have : k.choose b ≤ 2 ^ k := Nat.choose_le_two_pow k b
        have : (2:ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hk
        exact_mod_cast (by omega : k.choose b ≤ 2 ^ 12)
      have hd : ‖d b‖ ≤ Cm b := hCmb b Y x
      have hR : ‖iteratedDeriv i (Rr b) t‖ ≤ B₁ := by
        have hct' := hct t htI.1
        have hc8 : 8 * (m : ℝ) ≤ Real.log (β * t) := by linarith
        have hc32 : (m : ℝ) + 32 ≤ Real.log (β * t) := by
          have : 0 ≤ |γ| := abs_nonneg γ
          linarith
        have hlam : -Real.log 2 ≤ Real.log x := by
          rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
        exact hMR cm bandTop β ae (ae / 2) t (Real.log x) m (k - b) i hcm0 hb hβ hae (by linarith)
          hβs₀ ht htI.1 hc8 hc32 hlam (by omega) hi
      have hCmb0 := (hCm b).le
      calc (k.choose b : ℝ) * ‖d b‖ * ‖iteratedDeriv i (Rr b) t‖ ≤ 2 ^ 12 * Cm b * B₁ := by
            gcongr
        _ = _ := rfl
    have hsub : Finset.range (h + 1) ⊆ Finset.range 33 := Finset.range_subset_range.mpr (by omega)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => by
      have := (hCω a).le; positivity)
    apply Finset.sum_le_sum
    intro a ha
    have ha' : a ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hch : (h.choose a : ℝ) ≤ 2 ^ 32 := by
      have : h.choose a ≤ 2 ^ h := Nat.choose_le_two_pow h a
      have : (2:ℕ) ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hh
      exact_mod_cast (by omega : h.choose a ≤ 2 ^ 32)
    by_cases htI : t ∈ Icc ae af
    · have h1' := hCωb a t
      have h2' := hQb (h - a) (by omega) htI
      have hCω0 := (hCω a).le
      calc (h.choose a : ℝ) * ‖iteratedDeriv a ω t‖ * ‖iteratedDeriv (h - a) Qf t‖
          ≤ 2 ^ 32 * Cω a * BQ := by gcongr
        _ = _ := rfl
    · rw [hωd0 a t htI, norm_zero, mul_zero, zero_mul]
      have := (hCω a).le; positivity
  have hC1 : C ≤ C * (1 + (m : ℝ)) ^ 44 := by
    have : 1 ≤ (1 + (m : ℝ)) ^ 44 := one_le_pow₀
        (by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith)
    exact le_mul_of_one_le_right hC0 this
  refine ⟨fun h hh k hk t x => (hpt h hh k hk t x).trans hC1, ?_⟩
  unfold transferSeminorm
  apply csSup_le
  · exact ⟨_, 0, Nat.zero_le _, 0, Nat.zero_le _, 0, 0, rfl⟩
  · rintro a ⟨h, hh, k, hk, t, x, rfl⟩
    exact (hpt h hh k hk t x).trans hC1

/-- **Homogeneous band tail.** For `D` above the fixed analytic threshold, `268 ≤ m ≤ L/16` and
`0 < u/2 ≤ w < u ≤ b`, for every `y ∈ I^ext` and every coefficient-weight sequence `ξ` of modulus
at most one, truncating the band coefficient sum
`∑_{n ≥ 1} λ_f(n) ξ(n) n^{-1/2} (W_{w,m} - W_{u,m})(c_f(D, y), n)` to
`∑_{n = 1}^{2 Y_w} λ_f(n) ξ(n) n^{-1/2} (W_{w,m} - W_{u,m})(c_f(D, y), n) ψ_num(n / Y_w)` has error
at most `C u^m D^C e^{-L²/4}`. -/
theorem monomial_band_truncation_error_le (hRP : RamanujanPetersson) (f : HolomorphicNewform)
    {ae a₀ af : ℝ} (hae : 0 < ae)
    (h0 : ae < a₀) (h1 : a₀ < af) :
    ∃ D₀ C : ℝ, 0 < C ∧ ∀ D : ℝ, D₀ ≤ D → ∀ m : ℕ, 268 ≤ m → (m : ℝ) ≤ logScale D / 16 →
      ∀ u w : ℝ, 0 < u / 2 → u / 2 ≤ w → w < u → u ≤ bandTop →
      ∀ y ∈ Set.Icc ae af, ∀ ξ : ℕ → ℂ, (∀ n, ‖ξ n‖ ≤ 1) →
        ‖(∑' n : ℕ,
            ((normalizedHeckeCoeff f (n + 1) : ℝ) : ℂ) * ξ (n + 1) *
              ((((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) w m
                  ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
                ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) u m
                  ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) -
          ∑ n ∈ Finset.Icc 1 (2 * numeratorLength f D a₀ ae af w),
            ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) w m
                  (n : ℝ) : ℝ) : ℂ) -
                ((monomialProfile (halfWeight f) (logConductor f D y) (lowerLogScale f D a₀) u m
                  (n : ℝ) : ℝ) : ℂ)) *
              ((numeratorCutoff ((n : ℝ) / (numeratorLength f D a₀ ae af w : ℝ)) : ℝ) : ℂ)‖ ≤
          C * u ^ m * D ^ C * Real.exp (-(logScale D ^ 2 / 4)) := by
  classical
  have hκ : 0 < halfWeight f := lt_of_lt_of_le one_pos (one_le_halfWeight f)
  set q' := Real.sqrt (level f : ℝ) with hq'
  have hq1 : (1:ℝ) ≤ (level f : ℝ) := by exact_mod_cast f.one_le_q
  have hq'pos : 0 < q' := Real.sqrt_pos.mpr (by linarith)
  set γ : ℝ → ℝ := fun y => Real.log (q' * y / (2 * Real.pi)) with hγ
  have hlogc : ∀ D y : ℝ, 0 < D → 0 < y → logConductor f D y = Real.log D + γ y := by
    intro D y hD hy
    simp only [logConductor, conductorScale, hγ]
    rw [show q' * D * y / (2 * Real.pi) = D * (q' * y / (2 * Real.pi)) by ring]
    exact Real.log_mul hD.ne' (by positivity)
  have hγmono : ∀ y, ae ≤ y → γ ae ≤ γ y := fun y hy =>
    Real.log_le_log (by positivity) (by gcongr)
  set β := γ a₀ - γ ae with hβ
  have hβ0 : 0 ≤ β := by have := hγmono a₀ h0.le; linarith
  have haf : 0 < af := by linarith
  set κ₁ := q' * af / (2 * Real.pi) with hκ₁
  have hκ₁pos : 0 < κ₁ := by positivity
  set K := gammaHalfMoment (halfWeight f) with hK
  have hK0 : 0 ≤ K := gammaHalfMoment_nonneg hκ
  set C₁ := Real.exp (β / 8) * K * 128 * (κ₁ ^ 2 + 8 * κ₁ ^ 3) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨Real.exp (2 * (|γ ae| + |γ a₀|) + 2), C₁ + 3, by positivity, ?_⟩
  intro D hD m _hm268 hmL u w hu2 huw hwu hub y hy ξ hξ
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hD1 : 1 ≤ D := le_trans (Real.one_le_exp (by positivity)) hD
  set L := logScale D with hL
  have hLge : 2 * (|γ ae| + |γ a₀|) + 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hD
    rwa [Real.log_exp] at this
  have hy0 : 0 < y := lt_of_lt_of_le hae hy.1
  set c := logConductor f D y with hc
  set cmin := lowerLogScale f D a₀ with hcmin
  have hcL : c = L + γ y := hlogc D y hDpos hy0
  have hcminL : cmin = L + γ a₀ := hlogc D a₀ hDpos (hae.trans h0)
  have hγy := hγmono y hy.1
  have hab1 := neg_abs_le (γ ae)
  have hab2 := neg_abs_le (γ a₀)
  have hab3 := abs_nonneg (γ ae)
  have hab4 := abs_nonneg (γ a₀)
  have hcge : L / 2 ≤ c := by linarith
  have hcminge : L / 2 ≤ cmin := by linarith
  have hLpos : 0 < L := by linarith
  have hcpos : 0 < c := by linarith
  have hcminpos : 0 < cmin := by linarith
  have hu : 0 < u := by linarith
  have hw : 0 < w := by linarith
  -- the conductor scale and the extended scale
  have hcs : conductorScale f D y = Real.exp c := by
    rw [hc, logConductor, Real.exp_log (by unfold conductorScale; positivity)]
  have hcs_le : conductorScale f D y ≤ κ₁ * D := by
    unfold conductorScale
    rw [hκ₁, ← hq']
    have : q' * D * y ≤ q' * D * af := by gcongr; exact hy.2
    calc q' * D * y / (2 * Real.pi) ≤ q' * D * af / (2 * Real.pi) := by gcongr
      _ = _ := by ring
  have hext : conductorScale f D y ≤ extendedScale f D ae af := by
    apply le_csSup
    · refine ⟨κ₁ * D, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      unfold conductorScale
      rw [hκ₁, ← hq']
      have : q' * D * z ≤ q' * D * af := by gcongr; exact hz.2
      calc q' * D * z / (2 * Real.pi) ≤ q' * D * af / (2 * Real.pi) := by gcongr
        _ = _ := by ring
    · exact ⟨y, hy, rfl⟩
  set E := Real.exp (w * cmin / 2 - c) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set N := numeratorLength f D a₀ ae af w with hN
  have hNge : extendedScale f D ae af * Real.exp (-(w * cmin / 2)) * L ^ 2 ≤ (N : ℝ) :=
    Nat.le_ceil _
  have hextpos : 0 < extendedScale f D ae af := lt_of_lt_of_le
      (by rw [hcs]; exact Real.exp_pos _) hext
  have hNposR : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hNge
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hEN : L ^ 2 ≤ E * N := by
    have h1 : E * (extendedScale f D ae af * Real.exp (-(w * cmin / 2)) * L ^ 2) =
        extendedScale f D ae af * Real.exp (-c) * L ^ 2 := by
      rw [hE]
      have : Real.exp (w * cmin / 2 - c) * Real.exp (-(w * cmin / 2)) = Real.exp (-c) := by
        rw [← Real.exp_add]; ring_nf
      calc _ = extendedScale f D ae af * (Real.exp (w * cmin / 2 - c) * Real.exp (-(w * cmin / 2)))
            * L ^ 2 := by ring
        _ = _ := by rw [this]
    have h2 : 1 ≤ extendedScale f D ae af * Real.exp (-c) := by
      have := mul_le_mul_of_nonneg_right hext (Real.exp_pos (-c)).le
      rwa [hcs, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc L ^ 2 = 1 * L ^ 2 := by ring
      _ ≤ extendedScale f D ae af * Real.exp (-c) * L ^ 2 := by gcongr
      _ = E * (extendedScale f D ae af * Real.exp (-(w * cmin / 2)) * L ^ 2) := h1.symm
      _ ≤ E * N := by gcongr
  -- the coefficient weights
  have ha_le : ∀ n, ‖((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ (n:ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [normalizedHeckeCoeff]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hlam := abs_normalizedHeckeCoeff_le_divisorFunction hRP f n hn
    have hd : (divisorFunction 2 n : ℝ) ≤ (n:ℝ) ^ 2 := by
      have : divisorFunction 2 n ≤ n ^ 2 := by
        unfold divisorFunction
        rw [ite_eq_right (by omega)]
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Fintype.card_piFinset_const, Nat.card_Icc]
        simp
      exact_mod_cast this
    have hp : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hp0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hp0]
    calc |normalizedHeckeCoeff f n| * ‖ξ n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (n:ℝ) ^ 2 * 1 * 1 := by
          gcongr
          · exact hlam.trans hd
          · exact hξ n
      _ = _ := by ring
  have hcore := norm_band_tsum_sub_sum_le hκ hcpos hcminpos hw hwu.le m N hNpos
    (fun n => ((normalizedHeckeCoeff f n : ℝ) : ℂ) * ξ n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
    ha_le
  beta_reduce at hcore
  have hEinv : E⁻¹ ≤ κ₁ * D := by
    rw [hE, ← Real.exp_neg]
    have hwc := mul_pos hw hcminpos
    calc Real.exp (-(w * cmin / 2 - c)) ≤ Real.exp c := by
          apply Real.exp_le_exp.mpr; linarith
      _ = conductorScale f D y := hcs.symm
      _ ≤ _ := hcs_le
  have hdiff : cmin - c ≤ β := by rw [hcminL, hcL, hβ]; linarith
  exact hcore.trans (band_tail_le_gaussian hu hcge hLpos hcminpos hdiff hβ0 hmL hE0 hEinv hEN hD1
    hκ₁pos hK0)

end AnalyticRankExpDecay
