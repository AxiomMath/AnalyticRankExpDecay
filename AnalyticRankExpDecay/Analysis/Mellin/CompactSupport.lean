module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.MellinTransform

public import AnalyticRankExpDecay.Analysis.Transforms

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinInversion

import AnalyticRankExpDecay.Analysis.Complex.LineIntegrals
import AnalyticRankExpDecay.Analysis.Mellin.Decay
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Mellin inversion for compactly supported smooth functions on `(0, ∞)`

For `Φ` smooth on `(0, ∞)` and supported in `[a, b] ⊂ (0, ∞)`, the substitution `x = e^{-u}` makes
the Mellin transform on the line `Re w = σ` the Fourier transform of the compactly supported smooth
function `u ↦ e^{-σu} Φ(e^{-u})`. Hence the Mellin transform is continuous and integrable on every
vertical line, and Mellin inversion holds there (with the normalization `dw/2πi` of
`verticalIntegral`). A vertical integral of a `tsum` of powers `P_i^{-w}` can be interchanged with
the sum, which evaluates triple vertical integrals against double Dirichlet series.

## Main definitions

* `expPullback`: the exponential pullback `u ↦ e^{-σu} Φ(e^{-u})`.
* `MellinPair`: a Mellin pair on the line `Re w = τ`.

## Main results

* `mellin_vertical_continuous_integrable`: the Mellin transform is continuous and integrable on
  vertical lines.
* `verticalIntegral_mellin_inversion`: Mellin inversion on the line `Re w = σ`.
* `verticalIntegral_tsum`: interchanging a vertical integral with a `tsum` of powers.
* `mellinPair_of_compact`: a compactly supported smooth function gives a Mellin pair.
* `triple_vertical_eval`: the triple vertical integral against a double Dirichlet series.
-/

@[expose] public section

open MeasureTheory Set Filter

open scoped FourierTransform SchwartzMap Topology

namespace AnalyticRankExpDecay.MellinCompact

variable {Φ : ℝ → ℂ} {a b : ℝ}

/-- The exponential pullback `u ↦ e^{-σu} Φ(e^{-u})`. -/
noncomputable def expPullback (Φ : ℝ → ℂ) (σ : ℝ) (u : ℝ) : ℂ :=
  Real.exp (-σ * u) • Φ (Real.exp (-u))

theorem expPullback_contDiff (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Ioi 0)) (σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (expPullback Φ σ) := by
  unfold expPullback
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Real.exp (-u)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Φ (Real.exp (-u))) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    exact ContDiffAt.comp (g := Φ) (f := fun u : ℝ => Real.exp (-u)) u
      (hΦ.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos _))) he.contDiffAt
  exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul hc)

theorem expPullback_hasCompactSupport (ha : 0 < a) (hs : Function.support Φ ⊆ Icc a b)
    (σ : ℝ) : HasCompactSupport (expPullback Φ σ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -Real.log b) (b := -Real.log a)) ?_
  intro u hu
  have hΦu : Φ (Real.exp (-u)) ≠ 0 := by
    intro h; apply hu; simp [expPullback, h]
  obtain ⟨h1, h2⟩ := hs hΦu
  have hb : 0 < b := lt_of_lt_of_le ha (h1.trans h2)
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log ha h1
    rw [Real.log_exp] at this; linarith

theorem mellin_vertical_eq (Φ : ℝ → ℂ) (σ y : ℝ) :
    mellin Φ ((σ : ℂ) + (y : ℂ) * Complex.I) = 𝓕 (expPullback Φ σ) (y / (2 * Real.pi)) := by
  have h1 : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
  have h2 : ((σ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [mellin_eq_fourier, h1, h2]
  rfl

theorem mellin_vertical_continuous_integrable (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Ioi 0))
    (ha : 0 < a) (hs : Function.support Φ ⊆ Icc a b) (σ : ℝ) :
    Continuous (fun y : ℝ => mellinTransform Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) ∧
      Integrable (fun y : ℝ => mellinTransform Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 ((expPullback_hasCompactSupport ha hs σ).toSchwartzMap
    (expPullback_contDiff hΦ σ))
  have hG : (G : ℝ → ℂ) = 𝓕 (expPullback Φ σ) := by
    simp only [G, SchwartzMap.fourier_coe]; rfl
  have he : (fun y : ℝ => mellinTransform Φ ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y => G (y / (2 * Real.pi)) := by
    funext y; rw [mellinTransform_eq_mellin, mellin_vertical_eq, hG]
  rw [he]
  exact ⟨G.continuous.comp (continuous_id.div_const _),
    G.integrable.comp_div (by positivity)⟩

/-- Mellin inversion on the vertical line `Re w = σ`. -/
theorem verticalIntegral_mellin_inversion (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Ioi 0))
    (ha : 0 < a) (hs : Function.support Φ ⊆ Icc a b) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    verticalIntegral σ (fun w => mellinTransform Φ w * (x : ℂ) ^ (-w)) = Φ x := by
  have hconv : MellinConvergent Φ σ := by
    unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • Φ t) (Icc a b) := by
      simp_rw [smul_eq_mul]
      apply ContinuousOn.mul
      · intro t ht
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        exact Or.inl (by simp; linarith [ht.1])
      · exact hΦ.continuousOn.mono (fun t ht => lt_of_lt_of_le ha ht.1)
    have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • Φ t) (Icc a b) :=
      hcont.integrableOn_Icc
    refine (hint.integrable_of_forall_notMem_eq_zero (fun t ht => ?_)).integrableOn
    have : Φ t = 0 := by
      by_contra h; exact ht (hs h)
    simp [this]
  have hvi : Complex.VerticalIntegrable (mellin Φ) σ := by
    have := (mellin_vertical_continuous_integrable hΦ ha hs σ).2
    simpa [Complex.VerticalIntegrable, mellinTransform_eq_mellin] using this
  have hcx : ContinuousAt Φ x := hΦ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)
  rw [← mellinInv_mellin_eq σ Φ hx hconv hvi hcx]
  unfold verticalIntegral mellinInv
  rw [Complex.real_smul]
  push_cast
  congr 1
  congr 1
  funext y
  rw [mellinTransform_eq_mellin, smul_eq_mul, mul_comm]

/-- A vertical integral of a `tsum` of powers, interchanged. -/
theorem verticalIntegral_tsum {ι : Type*} [Countable ι] (B : ℂ → ℂ) (τ : ℝ)
    (hBc : Continuous (fun y : ℝ => B ((τ : ℂ) + (y : ℂ) * Complex.I)))
    (hBi : Integrable (fun y : ℝ => B ((τ : ℂ) + (y : ℂ) * Complex.I)))
    (c : ι → ℂ) (P : ι → ℝ) (hP : ∀ i, 0 < P i)
    (hsum : Summable (fun i => ‖c i‖ * P i ^ (-τ))) :
    verticalIntegral τ (fun w => ∑' i, c i * (B w * (P i : ℂ) ^ (-w))) =
      ∑' i, c i * verticalIntegral τ (fun w => B w * (P i : ℂ) ^ (-w)) := by
  have hnorm (i : ι) (y : ℝ) :
      ‖(P i : ℂ) ^ (-((τ : ℂ) + (y : ℂ) * Complex.I))‖ = P i ^ (-τ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hP i)]
    simp
  let f : ι → ℝ → ℂ := fun i y =>
    c i * (B ((τ : ℂ) + (y : ℂ) * Complex.I) * (P i : ℂ) ^ (-((τ : ℂ) + (y : ℂ) * Complex.I)))
  have hfnorm (i : ι) (y : ℝ) : ‖f i y‖ = ‖c i‖ * P i ^ (-τ) *
      ‖B ((τ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    simp only [f, norm_mul, hnorm]; ring
  have hcont_pow (i : ι) : Continuous (fun y : ℝ =>
      (P i : ℂ) ^ (-((τ : ℂ) + (y : ℂ) * Complex.I))) := by
    apply Continuous.const_cpow (by fun_prop)
    left; exact_mod_cast (hP i).ne'
  have hint (i : ι) : Integrable (f i) := by
    refine Integrable.mono' (hBi.norm.const_mul (‖c i‖ * P i ^ (-τ))) ?_ ?_
    · exact (continuous_const.mul (hBc.mul (hcont_pow i))).aestronglyMeasurable
    · filter_upwards [] with y
      rw [hfnorm]
  have hsumi : Summable (fun i => ∫ y, ‖f i y‖) := by
    have : (fun i => ∫ y, ‖f i y‖) =
        fun i => (‖c i‖ * P i ^ (-τ)) * ∫ y : ℝ, ‖B ((τ : ℂ) + (y : ℂ) * Complex.I)‖ := by
      funext i
      simp_rw [hfnorm]
      rw [integral_const_mul]
    rw [this]
    exact hsum.mul_right _
  unfold verticalIntegral
  rw [← integral_tsum_of_summable_integral_norm hint hsumi]
  rw [← tsum_mul_left]
  congr 1
  funext i
  simp only [f]
  rw [integral_const_mul]
  ring

/-- A Mellin pair on the line `Re w = τ`: `M` is continuous and integrable there, and inverts
to the bounded function `Φ` on `(0, ∞)`. -/
structure MellinPair (M : ℂ → ℂ) (Φ : ℝ → ℂ) (τ : ℝ) : Prop where
  cont : Continuous (fun y : ℝ => M ((τ : ℂ) + (y : ℂ) * Complex.I))
  integ : Integrable (fun y : ℝ => M ((τ : ℂ) + (y : ℂ) * Complex.I))
  inv : ∀ x : ℝ, 0 < x → verticalIntegral τ (fun w => M w * (x : ℂ) ^ (-w)) = Φ x
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Φ x‖ ≤ C

theorem mellinPair_of_compact (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Ioi 0)) (ha : 0 < a)
    (hs : Function.support Φ ⊆ Icc a b) (τ : ℝ) : MellinPair (mellinTransform Φ) Φ τ := by
  obtain ⟨hc, hi⟩ := mellin_vertical_continuous_integrable hΦ ha hs τ
  refine ⟨hc, hi, fun x hx => verticalIntegral_mellin_inversion hΦ ha hs τ hx, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hΦ.continuousOn.mono (fun t ht => lt_of_lt_of_le ha ht.1))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact (hC x hx).trans (le_max_left _ _)
  · have : Φ x = 0 := by by_contra h; exact hx (hs h)
    rw [this, norm_zero]; exact le_max_right _ _

private lemma norm_natCast_cpow_line {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := Complex.norm_natCast_cpow_of_pos (by omega) z

private lemma norm_natCast_cpow_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} {x : ℝ} (h : z.re ≤ x) :
    ‖(n : ℂ) ^ z‖ ≤ (n : ℝ) ^ x := by
  rw [norm_natCast_cpow_line hn]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

private lemma natCast_cpow_split {n : ℕ} (hn : 1 ≤ n) (u v : ℂ) :
    (n : ℂ) ^ (-(u + v)) = (n : ℂ) ^ (-u) * (n : ℂ) ^ (-v) := by
  rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast (show n ≠ 0 by omega))]

private lemma inv_mul_div_rpow_neg {q1 q2 : ℕ} (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) {X : ℝ} (hX : 0 < X)
    (σ : ℝ) :
    ((q1 * q2 : ℕ) : ℝ)⁻¹ * (((q1 * q2 : ℕ) : ℝ) / X) ^ (-σ) =
      X ^ σ * ((q1 : ℝ) ^ (-(1 + σ)) * (q2 : ℝ) ^ (-(1 + σ))) := by
  have hq1 : (0 : ℝ) < q1 := by exact_mod_cast (show 0 < q1 by omega)
  have hq2 : (0 : ℝ) < q2 := by exact_mod_cast (show 0 < q2 by omega)
  push_cast
  rw [Real.div_rpow (by positivity) hX.le, Real.mul_rpow hq1.le hq2.le, Real.rpow_neg hX.le,
    Real.rpow_neg hq1.le, Real.rpow_neg hq2.le, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_add hq1, Real.rpow_add hq2, Real.rpow_one,
    Real.rpow_one]
  field_simp

/-- Evaluation of the triple vertical integral against a double Dirichlet series. -/
theorem triple_vertical_eval {M1 M2 K : ℂ → ℂ} {Φ1 Φ2 Φ3 : ℝ → ℂ} {σ τ : ℝ}
    (hτ : 0 ≤ τ) (h1 : MellinPair M1 Φ1 τ) (h2 : MellinPair M2 Φ2 τ) (h3 : MellinPair K Φ3 σ)
    (e1 e2 : ℕ) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (X : ℝ) (hX : 0 < X) (a : ℕ × ℕ → ℂ)
    (ha : ∀ r, a r ≠ 0 → 1 ≤ r.1 ∧ 1 ≤ r.2)
    (hsum : Summable (fun r : ℕ × ℕ =>
      ‖a r‖ * ((r.1 : ℝ) ^ (-(1 + σ)) * (r.2 : ℝ) ^ (-(1 + σ)))))
    (Leg : ℂ → ℂ → ℂ)
    (hLeg : ∀ s w1 w2 : ℂ, s.re = σ → w1.re = τ → w2.re = τ →
      Leg (1 + s + w1) (1 + s + w2) =
        ∑' r : ℕ × ℕ, a r * (r.1 : ℂ) ^ (-(1 + s + w1)) * (r.2 : ℂ) ^ (-(1 + s + w2))) :
    verticalIntegral σ (fun s => verticalIntegral τ (fun w1 => verticalIntegral τ (fun w2 =>
      M1 w1 * M2 w2 * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * K s * ((X : ℝ) : ℂ) ^ s *
        Leg (1 + s + w1) (1 + s + w2)))) =
      ∑' r : ℕ × ℕ, a r * ((r.1 * r.2 : ℕ) : ℂ)⁻¹ * Φ1 ((e1 * r.1 : ℕ) : ℝ) *
        Φ2 ((e2 * r.2 : ℕ) : ℝ) * Φ3 (((r.1 * r.2 : ℕ) : ℝ) / X) := by
  obtain ⟨C1, hC1, hb1⟩ := h1.bdd
  obtain ⟨C2, hC2, hb2⟩ := h2.bdd
  -- positive versions of the bases
  let q1 : ℕ × ℕ → ℕ := fun r => max r.1 1
  let q2 : ℕ × ℕ → ℕ := fun r => max r.2 1
  have hq1 (r : ℕ × ℕ) : 1 ≤ q1 r := le_max_right _ _
  have hq2 (r : ℕ × ℕ) : 1 ≤ q2 r := le_max_right _ _
  have hq1e (r : ℕ × ℕ) (h : a r ≠ 0) : q1 r = r.1 := max_eq_left (ha r h).1
  have hq2e (r : ℕ × ℕ) (h : a r ≠ 0) : q2 r = r.2 := max_eq_left (ha r h).2
  let P1 : ℕ × ℕ → ℝ := fun r => ((e1 * q1 r : ℕ) : ℝ)
  let P2 : ℕ × ℕ → ℝ := fun r => ((e2 * q2 r : ℕ) : ℝ)
  let Q : ℕ × ℕ → ℝ := fun r => ((q1 r * q2 r : ℕ) : ℝ) / X
  have hP1 (r) : 0 < P1 r := by
    have := hq1 r; simp only [P1]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hP2 (r) : 0 < P2 r := by
    have := hq2 r; simp only [P2]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hQ (r) : 0 < Q r := by
    have := hq1 r; have := hq2 r
    simp only [Q]; apply div_pos _ hX; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  -- base summability with the positive versions
  let base : ℕ × ℕ → ℝ := fun r =>
    ‖a r‖ * ((q1 r : ℝ) ^ (-(1 + σ)) * (q2 r : ℝ) ^ (-(1 + σ)))
  have hbase : Summable base := by
    refine hsum.congr (fun r => ?_)
    by_cases h : a r = 0
    · simp [base, h]
    · simp only [base, hq1e r h, hq2e r h]
  have hbase0 (r) : 0 ≤ base r := by simp only [base]; positivity
  have hq1c (r : ℕ × ℕ) : ((q1 r : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show q1 r ≠ 0 by have := hq1 r; omega)
  have hq2c (r : ℕ × ℕ) : ((q2 r : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show q2 r ≠ 0 by have := hq2 r; omega)
  have hP1c (r : ℕ × ℕ) : ((P1 r : ℝ) : ℂ) = (e1 : ℂ) * (q1 r : ℂ) := by simp [P1]
  have hP2c (r : ℕ × ℕ) : ((P2 r : ℝ) : ℂ) = (e2 : ℂ) * (q2 r : ℂ) := by simp [P2]
  have hP1n (r : ℕ × ℕ) : ((P1 r : ℝ) : ℂ) = ((e1 * q1 r : ℕ) : ℂ) := by simp [P1]
  have hP2n (r : ℕ × ℕ) : ((P2 r : ℝ) : ℂ) = ((e2 * q2 r : ℕ) : ℂ) := by simp [P2]
  have hP1le (r : ℕ × ℕ) : P1 r ^ (-τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by
      have := hq1 r; simp only [P1]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))) (by linarith)
  have hP2le (r : ℕ × ℕ) : P2 r ^ (-τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by
      have := hq2 r; simp only [P2]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))) (by linarith)
  -- Step A: innermost integral
  let cA : ℂ → ℂ → ℕ × ℕ → ℂ := fun s w1 r => a r * (M1 w1 * (e1 : ℂ) ^ (-w1) * K s *
    ((X : ℝ) : ℂ) ^ s * (q1 r : ℂ) ^ (-(1 + s + w1)) * (q2 r : ℂ) ^ (-(1 + s)))
  have hA : ∀ s w1 : ℂ, s.re = σ → w1.re = τ →
      verticalIntegral τ (fun w2 => M1 w1 * M2 w2 * (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * K s *
        ((X : ℝ) : ℂ) ^ s * Leg (1 + s + w1) (1 + s + w2)) =
      ∑' r, cA s w1 r * Φ2 (P2 r) := by
    intro s w1 hs hw1
    rw [verticalIntegral_congr
      (H := fun w2 => ∑' r, cA s w1 r * (M2 w2 * ((P2 r : ℝ) : ℂ) ^ (-w2)))]
    · rw [verticalIntegral_tsum M2 τ h2.cont h2.integ (cA s w1) P2 hP2]
      · congr 1; funext r; rw [h2.inv _ (hP2 r)]
      · refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
          (hbase.mul_left (‖M1 w1‖ * ‖K s‖ * X ^ σ))
        have e1n : ‖(e1 : ℂ) ^ (-w1)‖ ≤ 1 := by
          calc _ ≤ (e1 : ℝ) ^ (0 : ℝ) := norm_natCast_cpow_le he1 (by simp [hw1]; linarith)
            _ = 1 := Real.rpow_zero _
        have q1n : ‖(q1 r : ℂ) ^ (-(1 + s + w1))‖ ≤ (q1 r : ℝ) ^ (-(1 + σ)) :=
          norm_natCast_cpow_le (hq1 r) (by simp [hs, hw1]; linarith)
        have q2n : ‖(q2 r : ℂ) ^ (-(1 + s))‖ ≤ (q2 r : ℝ) ^ (-(1 + σ)) :=
          norm_natCast_cpow_le (hq2 r) (by simp [hs])
        have Xn : ‖((X : ℝ) : ℂ) ^ s‖ = X ^ σ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hs]
        simp only [cA, norm_mul, Xn, base]
        calc ‖a r‖ * (‖M1 w1‖ * ‖(e1 : ℂ) ^ (-w1)‖ * ‖K s‖ * X ^ σ *
              ‖(q1 r : ℂ) ^ (-(1 + s + w1))‖ * ‖(q2 r : ℂ) ^ (-(1 + s))‖) * P2 r ^ (-τ)
            ≤ ‖a r‖ * (‖M1 w1‖ * 1 * ‖K s‖ * X ^ σ *
              (q1 r : ℝ) ^ (-(1 + σ)) * (q2 r : ℝ) ^ (-(1 + σ))) * 1 := by
              gcongr
              · exact hP2le r
          _ = _ := by ring
    · intro y
      have hw2 : ((τ : ℂ) + (y : ℂ) * Complex.I).re = τ := by simp
      rw [hLeg s w1 _ hs hw1 hw2, ← tsum_mul_left]
      congr 1
      funext r
      by_cases h : a r = 0
      · simp [cA, h]
      have e1r := hq1e r h
      have e2r := hq2e r h
      simp only [cA]
      rw [hP2n, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, e1r, e2r,
        natCast_cpow_split (ha r h).2 (1 + s)]
      ring
  -- Step B: middle integral
  let cB : ℂ → ℕ × ℕ → ℂ := fun s r => a r * (K s * ((X : ℝ) : ℂ) ^ s *
    (q1 r : ℂ) ^ (-(1 + s)) * (q2 r : ℂ) ^ (-(1 + s)) * Φ2 (P2 r))
  have hB : ∀ s : ℂ, s.re = σ →
      verticalIntegral τ (fun w1 => verticalIntegral τ (fun w2 => M1 w1 * M2 w2 *
        (e1 : ℂ) ^ (-w1) * (e2 : ℂ) ^ (-w2) * K s * ((X : ℝ) : ℂ) ^ s *
          Leg (1 + s + w1) (1 + s + w2))) =
      ∑' r, cB s r * Φ1 (P1 r) := by
    intro s hs
    rw [verticalIntegral_congr (H := fun w1 => ∑' r, cB s r * (M1 w1 * ((P1 r : ℝ) : ℂ) ^ (-w1)))]
    · rw [verticalIntegral_tsum M1 τ h1.cont h1.integ (cB s) P1 hP1]
      · congr 1; funext r; rw [h1.inv _ (hP1 r)]
      · refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
          (hbase.mul_left (‖K s‖ * X ^ σ * C2))
        have q1n : ‖(q1 r : ℂ) ^ (-(1 + s))‖ ≤ (q1 r : ℝ) ^ (-(1 + σ)) :=
          norm_natCast_cpow_le (hq1 r) (by simp [hs])
        have q2n : ‖(q2 r : ℂ) ^ (-(1 + s))‖ ≤ (q2 r : ℝ) ^ (-(1 + σ)) :=
          norm_natCast_cpow_le (hq2 r) (by simp [hs])
        have Xn : ‖((X : ℝ) : ℂ) ^ s‖ = X ^ σ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hs]
        simp only [cB, norm_mul, Xn, base]
        calc ‖a r‖ * (‖K s‖ * X ^ σ * ‖(q1 r : ℂ) ^ (-(1 + s))‖ * ‖(q2 r : ℂ) ^ (-(1 + s))‖ *
              ‖Φ2 (P2 r)‖) * P1 r ^ (-τ)
            ≤ ‖a r‖ * (‖K s‖ * X ^ σ * (q1 r : ℝ) ^ (-(1 + σ)) * (q2 r : ℝ) ^ (-(1 + σ)) *
              C2) * 1 := by
              gcongr
              · exact hb2 _
              · exact hP1le r
          _ = _ := by ring
    · intro y
      have hw1 : ((τ : ℂ) + (y : ℂ) * Complex.I).re = τ := by simp
      rw [hA s _ hs hw1]
      congr 1
      funext r
      simp only [cA, cB]
      rw [hP1n, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, natCast_cpow_split (hq1 r) (1 + s)]
      ring
  -- Step C: outer integral
  let cC : ℕ × ℕ → ℂ := fun r => a r * ((q1 r * q2 r : ℕ) : ℂ)⁻¹ * Φ1 (P1 r) * Φ2 (P2 r)
  have hQpow : ∀ (r : ℕ × ℕ) (s : ℂ), ((X : ℝ) : ℂ) ^ s * (q1 r : ℂ) ^ (-(1 + s)) *
      (q2 r : ℂ) ^ (-(1 + s)) = ((q1 r * q2 r : ℕ) : ℂ)⁻¹ * ((Q r : ℝ) : ℂ) ^ (-s) := by
    intro r s
    have hQe : ((Q r : ℝ) : ℂ) = (((q1 r * q2 r : ℕ) : ℝ) : ℂ) * ((X⁻¹ : ℝ) : ℂ) := by
      simp only [Q, div_eq_mul_inv]; push_cast; ring
    have hXinv : ((X⁻¹ : ℝ) : ℂ) ^ (-s) = ((X : ℝ) : ℂ) ^ s := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]
    have hqs (q : ℕ) (hq : 1 ≤ q) : (q : ℂ) ^ (-(1 + s)) = (q : ℂ)⁻¹ * (q : ℂ) ^ (-s) := by
      rw [natCast_cpow_split hq 1 s, Complex.cpow_neg_one]
    have hprod : ((((q1 r * q2 r : ℕ) : ℝ)) : ℂ) ^ (-s) =
        (q1 r : ℂ) ^ (-s) * (q2 r : ℂ) ^ (-s) := by
      rw [Complex.ofReal_natCast, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [hQe, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), hXinv, hprod,
      hqs _ (hq1 r), hqs _ (hq2 r), Nat.cast_mul, mul_inv]
    ring
  rw [verticalIntegral_congr (H := fun s => ∑' r, cC r * (K s * ((Q r : ℝ) : ℂ) ^ (-s)))]
  · rw [verticalIntegral_tsum K σ h3.cont h3.integ cC Q hQ]
    · congr 1
      funext r
      rw [h3.inv _ (hQ r)]
      by_cases h : a r = 0
      · simp [cC, h]
      simp only [cC, P1, P2, Q, hq1e r h, hq2e r h]
    · refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
        (hbase.mul_left (C1 * C2 * X ^ σ))
      have hinv : ‖((q1 r * q2 r : ℕ) : ℂ)⁻¹‖ = ((q1 r * q2 r : ℕ) : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      simp only [cC, norm_mul, hinv, base]
      have hr := inv_mul_div_rpow_neg (hq1 r) (hq2 r) hX σ
      calc ‖a r‖ * ((q1 r * q2 r : ℕ) : ℝ)⁻¹ * ‖Φ1 (P1 r)‖ * ‖Φ2 (P2 r)‖ * Q r ^ (-σ)
          = ‖a r‖ * ‖Φ1 (P1 r)‖ * ‖Φ2 (P2 r)‖ *
              (((q1 r * q2 r : ℕ) : ℝ)⁻¹ * (((q1 r * q2 r : ℕ) : ℝ) / X) ^ (-σ)) := by
            simp only [Q]; ring
        _ ≤ ‖a r‖ * C1 * C2 * (((q1 r * q2 r : ℕ) : ℝ)⁻¹ *
              (((q1 r * q2 r : ℕ) : ℝ) / X) ^ (-σ)) := by
            gcongr
            · exact hb1 _
            · exact hb2 _
        _ = _ := by rw [hr]; ring
  · intro y
    have hs : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
    rw [hB _ hs]
    congr 1
    funext r
    simp only [cB, cC]
    linear_combination (a r * K ((σ : ℂ) + (y : ℂ) * Complex.I) * Φ1 (P1 r) * Φ2 (P2 r)) *
      hQpow r ((σ : ℂ) + (y : ℂ) * Complex.I)

end AnalyticRankExpDecay.MellinCompact

end
